#[allow(dead_code, unused_imports)]
#[path = "../examples/arm32/isa.rs"]
mod arm32;

use std::{
    fs,
    path::PathBuf,
    time::{SystemTime, UNIX_EPOCH},
};

use isa_minimization::{
    candidate_io::{read_candidate, write_max_candidate},
    isa_optimization::ISACandidate,
    isa_specification::{ISA, StackDirection, StackPointer},
};

fn isa() -> ISA {
    ISA {
        registers: arm32::registers(),
        instructions: arm32::instructions(),
        sp: StackPointer {
            register: arm32::gpr(12),
            stack_size: 32,
            direction: StackDirection::Downwards,
        },
        pc: arm32::gpr(15),
    }
}

fn candidate_path() -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "tailor-candidate-{}-{nonce}.json",
        std::process::id()
    ))
}

#[test]
fn maximal_arm32_candidate_round_trips_through_json() {
    let isa = isa();
    let path = candidate_path();
    write_max_candidate(&path, &isa).unwrap();
    let loaded = read_candidate(&path, &isa).unwrap();
    assert_eq!(loaded, ISACandidate::max_isa(&isa));
    fs::remove_file(path).unwrap();
}

#[test]
fn candidate_file_rejects_unknown_forms_and_restricted_mandatory_forms() {
    let isa = isa();
    let path = candidate_path();
    write_max_candidate(&path, &isa).unwrap();
    let mut file: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    file["active_forms"]["swap_ops"] = serde_json::json!(["missing"]);
    fs::write(&path, serde_json::to_vec(&file).unwrap()).unwrap();
    assert!(
        read_candidate(&path, &isa)
            .unwrap_err()
            .contains("unknown form")
    );

    file["active_forms"]["swap_ops"] = serde_json::json!(["base"]);
    file["active_forms"]["branch_ops_bx"] = serde_json::json!([]);
    fs::write(&path, serde_json::to_vec(&file).unwrap()).unwrap();
    assert!(
        read_candidate(&path, &isa)
            .unwrap_err()
            .contains("unrestrictable")
    );
    fs::remove_file(path).unwrap();
}

#[test]
fn candidate_file_rejects_wrong_pattern_width() {
    let isa = isa();
    let path = candidate_path();
    write_max_candidate(&path, &isa).unwrap();
    let mut file: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    file["field_uses"]["cond"]["patterns"] = serde_json::json!(["1"]);
    fs::write(&path, serde_json::to_vec(&file).unwrap()).unwrap();
    assert!(
        read_candidate(&path, &isa)
            .unwrap_err()
            .contains("4-bit pattern")
    );
    fs::remove_file(path).unwrap();
}
