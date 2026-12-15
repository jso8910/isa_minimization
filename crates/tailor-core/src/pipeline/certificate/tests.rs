use super::*;
use crate::pipeline::{Mapping, Memory, Model, netlist::Tie, yosys};
use std::{process::Command, time::Duration};

const FIXTURE: &str = include_str!("../../../../../tests/fixtures/pipeline-late-selector.v");

fn liberty() -> &'static Path {
    Path::new(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/NangateOpenCellLibrary_typical.lib"
    ))
}

fn later(seconds: u64) -> Instant {
    Instant::now() + Duration::from_secs(seconds)
}

fn binding() -> Binding {
    Binding {
        module: "late_selector".into(),
        clock: "clk".into(),
        reset: "rst".into(),
        instruction: "inst".into(),
        decode_word: "decode".into(),
        decode_valid: "valid".into(),
        architectural_state: vec!["architect".into(), "reset_captured".into()],
        protected_controls: vec!["hold".into()],
        handshake: None,
        memory: Memory {
            fetch_address: "pc".into(),
            data_address: "addr".into(),
            read_data: "dram".into(),
            write_data: "data".into(),
            mode: "mode".into(),
            read_enable: "read".into(),
            write_enable: "write".into(),
        },
    }
}

/// Elaborate a fixture and run a test on its model. Keep the files on failure.
fn with_model(
    name: &str,
    source: &str,
    test: impl FnOnce(&mut Model, &mut Bdd, &Path) -> Result<()>,
) -> Result<()> {
    if ["yosys", "abc", "verilator"]
        .iter()
        .any(|tool| Command::new(tool).arg("-V").output().is_err())
    {
        return Ok(());
    }
    let dir = std::env::temp_dir().join(format!("tailor-{name}-{}", std::process::id()));
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("fixture.v"), source)?;
    yosys(
        &dir,
        "import",
        "read_verilog fixture.v\nproc\nopt_expr\nopt_clean\nwrite_json design.json\n",
        later(60),
    )?;
    let mut bdd = Bdd::new();
    let mut model = Model::new(
        binding(),
        &dir.join("design.json"),
        &dir.join("model"),
        &mut bdd,
        1,
        liberty(),
        later(60),
        Mapping::Fast,
    )?;
    test(&mut model, &mut bdd, &dir)?;
    fs::remove_dir_all(dir)?;
    Ok(())
}

/// Replay as the targets do, using only the saved method and edits.
fn replay(model: &Model, bdd: &Bdd, legal: Id, saved: &Path, scratch: &Path) -> Result<()> {
    let method: ProofMethod =
        serde_json::from_slice(&fs::read(saved.join("pipeline-proof.json"))?)?;
    let edits: Vec<Edit> = serde_json::from_slice(&fs::read(saved.join("pipeline-edits.json"))?)?;
    method.certify(
        &model.design,
        &model.binding,
        &edits,
        bdd,
        legal,
        scratch,
        later(60),
    )
}

/// Tie every consumer of a net in cells of one kind to zero.
fn ties(model: &Model, kind: &str, net: &str, index: usize) -> Result<Vec<Edit>> {
    let bit = model.design.net(net)?[index];
    let mut edits = vec![];
    for (name, cell) in model.design.cells.iter().filter(|(_, c)| c.kind == kind) {
        for pin in &cell.input_pins {
            for (index, _) in cell.pin(pin).iter().enumerate().filter(|(_, b)| **b == bit) {
                edits.push(Edit::Tie(Tie {
                    cell: name.clone(),
                    pin: pin.clone(),
                    index,
                    value: false,
                    unconditional_taint: false,
                }));
            }
        }
    }
    Ok(edits)
}

#[test]
fn saved_policies_round_trip_and_reject_malformed_nodes() -> Result<()> {
    let mut bdd = Bdd::new();
    let a = bdd.cube(0xf0, 0x30);
    let b = bdd.cube(0x8000_0001, 1);
    let either = bdd.or(a, b);
    for root in [0, 1, a, either] {
        let saved = SavedPolicy::save(&bdd, root);
        let json = serde_json::to_string(&saved)?;
        assert_eq!(serde_json::from_str::<SavedPolicy>(&json)?, saved);
        assert_eq!(saved.load(&mut bdd)?, root);
        // Another diagram numbers its nodes differently.
        let mut other = Bdd::new();
        other.cube(0x0f0f, 5);
        let copy = saved.load(&mut other)?;
        for word in [0, 0x30, 1, 0x8000_0001, u32::MAX] {
            assert_eq!(other.test(copy, word), bdd.test(root, word));
        }
    }
    for nodes in [vec![(32, 0, 1)], vec![(3, 2, 1)]] {
        assert!(SavedPolicy { root: 1, nodes }.load(&mut bdd).is_err());
    }
    let dangling = SavedPolicy {
        root: 2,
        nodes: vec![],
    };
    assert!(dangling.load(&mut bdd).is_err());
    Ok(())
}

#[test]
fn proof_methods_keep_their_saved_names() -> Result<()> {
    for (name, method) in [
        ("\"taint\"", ProofMethod::Taint),
        ("\"miter\"", ProofMethod::Miter),
        ("\"input_constants\"", ProofMethod::InputConstants),
    ] {
        assert_eq!(serde_json::from_str::<ProofMethod>(name)?, method);
        assert_eq!(serde_json::to_string(&method)?, name);
    }
    Ok(())
}

#[test]
fn area_credit_follows_measurements_conservatively() {
    let mut credit = Credit::default();
    assert_eq!(credit.reduction(4, 1000.), 3.);
    assert_eq!(credit.reduction(1000, 1000.), 50.);
    // A policy without ties says nothing about the value of a tie.
    credit.record(1, (0, 90.));
    assert_eq!(credit.reduction(4, 1000.), 3.);
    credit.record(2, (10, 20.));
    assert_eq!(credit.reduction(4, 1000.), 8.);
    // Do not extrapolate past the largest measured reduction or the cap.
    assert_eq!(credit.reduction(100, 1000.), 20.);
    assert_eq!(credit.reduction(100, 100.), 5.);
    // Scatter lowers the credit below the least-squares slope.
    credit.record(3, (10, 0.));
    assert!(credit.reduction(4, 1000.) < 4.);
    // Repeating a policy replaces its sample.
    let before = credit.reduction(4, 1000.);
    credit.record(3, (10, 0.));
    assert_eq!(credit.reduction(4, 1000.), before);
    let mut useless = Credit::default();
    useless.record(2, (50, 0.));
    assert_eq!(useless.reduction(50, 1000.), 0.);
}

#[test]
fn registry_prefers_small_areas_and_drops_dominated_certificates() {
    let mut bdd = Bdd::new();
    let wide = bdd.cube(1, 0);
    let narrow = bdd.cube(3, 0);
    let other = bdd.cube(1, 1);
    let mut registry = Registry::default();
    let mut add = |legal, area| {
        let certificate = Certificate {
            excluded: bdd.not(legal),
            legal,
            edits: vec![],
            area,
            method: ProofMethod::Taint,
            proof: PathBuf::new(),
            ties: 0,
            traced: 0,
            precision: 0,
        };
        registry.insert(&bdd, certificate)
    };
    assert!(add(narrow, 80.));
    assert!(add(wide, 90.));
    assert!(!add(narrow, 95.));
    assert!(add(wide, 70.));
    assert_eq!(registry.len(), 1);
    assert_eq!(registry.applicable(&bdd, narrow).map(|c| c.area), Some(70.));
    assert!(registry.applicable(&bdd, other).is_none());
    assert!(registry.applicable(&bdd, 1).is_none());
}

#[test]
fn emitted_edits_are_reused_for_subsets_only() -> Result<()> {
    with_model("subset-reuse", FIXTURE, |model, bdd, dir| {
        let wide = bdd.cube(1, 0);
        let narrow = bdd.cube(3, 0);
        let first = dir.join("wide");
        let result = model.emit_certified(&first, bdd, wide, liberty(), later(90))?;
        assert!(result.area < model.baseline);
        assert!(model.register(bdd, &result)?);
        assert!(
            !model.register(bdd, &result)?,
            "the same proof adds nothing"
        );
        assert!(model.estimate(bdd, narrow) <= result.area);
        assert!(model.estimate(bdd, 1) > result.area);
        // The registered proof must not depend on the emission directory.
        fs::remove_dir_all(&first)?;

        // Below 20 seconds no trace proposal runs, which leaves the reused
        // edits as the floor.
        let reused = model.reuse(&dir.join("reuse"), bdd, narrow, later(60))?;
        assert_eq!(reused.edits, result.edits);
        let Some((_, ProofMethod::Subset(proof))) = &reused.proof else {
            panic!("expected a subset proof")
        };
        assert_eq!(proof.legal, SavedPolicy::save(bdd, wide));
        let second = dir.join("narrow");
        let strict = model.emit_certified(&second, bdd, narrow, liberty(), later(90))?;
        assert!(strict.area <= result.area);
        replay(model, bdd, narrow, &second, &dir.join("replay"))?;
        // Nothing carries over to a policy with more words.
        let broad = model.reuse(&dir.join("broad"), bdd, 1, later(60))?;
        assert!(broad.edits.is_empty() && broad.proof.is_none());

        let check = |proof: &SubsetProof, edits: &[Edit], legal, name: &str| {
            proof.certify(
                &model.design,
                &model.binding,
                edits,
                bdd,
                legal,
                &dir.join(name),
                later(60),
            )
        };
        check(proof, &result.edits, narrow, "intact")?;
        // The superset policy itself must still be covered.
        let err = check(proof, &result.edits, 1, "superset").unwrap_err();
        assert!(err.to_string().contains("not a subset"));
        // Widening the saved policy leaves a proof that does not complete.
        let mut widened = (**proof).clone();
        widened.legal = SavedPolicy::save(bdd, 1);
        assert!(check(&widened, &result.edits, narrow, "widened").is_err());
        assert!(fs::read_to_string(dir.join("widened/proof.log"))?.contains("was asserted"));
        let mut nested = (**proof).clone();
        nested.method = ProofMethod::Subset(proof.clone());
        assert!(check(&nested, &result.edits, narrow, "nested").is_err());
        // A changed edit set fails the repeated proof.
        let mut edits = result.edits.clone();
        for edit in &mut edits {
            if let Edit::Tie(tie) = edit {
                tie.value = !tie.value;
            }
        }
        assert!(check(proof, &edits, narrow, "edits").is_err());
        Ok(())
    })
}

#[test]
fn miter_proofs_are_reused_with_their_method() -> Result<()> {
    with_model("miter-reuse", FIXTURE, |model, bdd, dir| {
        // These differences cancel, which the taint model cannot show. Tie
        // the whole operand: a single bit does not change the mapped area.
        let mut edits = vec![];
        for bit in 16..24 {
            edits.extend(ties(model, "$add", "dram", bit)?);
        }
        assert_eq!(edits.len(), 16);
        let wide = bdd.cube(2, 0);
        let trial = model
            .try_edits(
                &dir.join("trial"),
                bdd,
                wide,
                liberty(),
                &edits,
                model.baseline,
                later(90),
            )
            .context("the miter trial failed")?;
        assert_eq!(trial.method, ProofMethod::Miter);
        let result = Certified {
            area: trial.area,
            edits: edits.clone(),
            traced: 0,
            precision: 0,
            method: trial.method,
            legal: SavedPolicy::save(bdd, wide),
            dir: trial.proof,
            ties: 0,
            sample: (0, 0.),
            owner: model.identity.clone(),
        };
        assert!(model.register(bdd, &result)?);
        let narrow = bdd.cube(6, 0);
        let out = dir.join("narrow");
        let strict = model.emit_certified(&out, bdd, narrow, liberty(), later(19))?;
        assert!(strict.area <= result.area);
        assert!(matches!(&strict.method,
            ProofMethod::Subset(proof) if proof.method == ProofMethod::Miter));
        assert!(out.join("miter.sv").is_file());
        replay(model, bdd, narrow, &out, &dir.join("replay"))?;
        // Claiming the weaker model proved the edits does not pass.
        let path = out.join("pipeline-proof.json");
        let saved = fs::read_to_string(&path)?;
        fs::write(&path, saved.replace("\"miter\"", "\"taint\""))?;
        assert!(replay(model, bdd, narrow, &out, &dir.join("relabeled")).is_err());
        // Tying only one of the two adds changes the architectural result.
        fs::write(&path, saved)?;
        let half: Vec<Edit> = edits.iter().step_by(2).cloned().collect();
        crate::write(&out.join("pipeline-edits.json"), &half)?;
        assert!(replay(model, bdd, narrow, &out, &dir.join("half")).is_err());
        Ok(())
    })
}

#[test]
fn reuse_still_checks_decode_under_the_smaller_policy() -> Result<()> {
    // Fetch legality implies decode legality here for bit 0 but not bit 1.
    let source = FIXTURE.replace("decode <= inst;", "decode <= {inst[31:2],1'b1,inst[0]};");
    assert_ne!(source, FIXTURE);
    with_model("decode-reuse", &source, |model, bdd, dir| {
        let wide = bdd.cube(1, 0);
        let result = model.emit_certified(&dir.join("wide"), bdd, wide, liberty(), later(90))?;
        assert!(model.register(bdd, &result)?);
        let narrow = bdd.cube(3, 0);
        let out = dir.join("narrow");
        let err = model
            .emit_certified(&out, bdd, narrow, liberty(), later(60))
            .err()
            .context("an illegal decode word was accepted")?;
        assert!(format!("{err:#}").contains("decode legality"));
        let proof = SubsetProof {
            method: result.method.clone(),
            legal: SavedPolicy::save(bdd, wide),
        };
        assert!(
            proof
                .certify(
                    &model.design,
                    &model.binding,
                    &result.edits,
                    bdd,
                    narrow,
                    &dir.join("replay"),
                    later(60),
                )
                .is_err()
        );
        Ok(())
    })
}

#[test]
fn labelled_anchors_keep_several_certificates() -> Result<()> {
    let source = FIXTURE.replace(
        "delayed_mode ? dram[15:8] : dram[7:0]",
        "delayed_mode ? dram[15:8] * dram[7:0] : dram[7:0]",
    );
    assert_ne!(source, FIXTURE);
    with_model("anchors", &source, |model, bdd, dir| {
        let wide = bdd.cube(1, 0);
        let narrow = bdd.cube(3, 0);
        assert!(
            model
                .propose_anchor(bdd, "../up", wide, liberty(), later(60))
                .is_err()
        );
        // The multiplier is live without a restriction.
        assert_eq!(
            model.propose_anchor(bdd, "all", 1, liberty(), later(60))?,
            0
        );
        assert!(dir.join("model/anchor.all/rejected.txt").is_file());
        assert_eq!(
            model.propose_anchor(bdd, "even", wide, liberty(), later(60))?,
            1
        );
        assert!(
            model
                .propose_anchor(bdd, "even", wide, liberty(), later(60))
                .is_err()
        );
        // An existing proof already covers these edits for a subset.
        assert_eq!(
            model.propose_anchor(bdd, "four", narrow, liberty(), later(60))?,
            0
        );
        model.propose(bdd, wide, liberty(), later(60))?;
        let area = model
            .certificates
            .applicable(bdd, narrow)
            .context("missing anchor")?
            .area;
        let out = dir.join("narrow");
        let strict = model.emit_certified(&out, bdd, narrow, liberty(), later(19))?;
        assert!(strict.area <= area && area < model.baseline);
        replay(model, bdd, narrow, &out, &dir.join("replay"))?;

        // Proofs stay with the model that made them.
        let mut other = Model::new(
            binding(),
            &dir.join("design.json"),
            &dir.join("other"),
            bdd,
            1,
            liberty(),
            later(60),
            Mapping::Fast,
        )?;
        assert!(other.register(bdd, &strict).is_err());
        Ok(())
    })
}

#[test]
fn model_can_be_shared_by_parallel_estimates() {
    fn shared<T: Sync>() {}
    shared::<Model>();
}
