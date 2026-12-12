#[path = "arm32/isa.rs"]
mod arm32;
#[path = "arm32/rewrite_util.rs"]
mod rewrite_util;

use std::{
    collections::{HashMap, HashSet},
    env, fs,
    path::PathBuf,
    process::Command,
};

use isa_minimization::{
    bit::BitPattern,
    candidate_io::{read_candidate, write_candidate},
    isa_optimization::IsaOptimizationManager,
    isa_specification::{DecodedInstruction, FieldUses, ISA, StackDirection, StackPointer},
    program_rewrite::ProgramRewriteUtil,
};
use rand::{SeedableRng, rngs::StdRng};

fn usage() -> ! {
    eprintln!(
        "Usage: cargo run --example arm32_optimize -- <program.bin> --output <candidate.json> \
         [--generations N] [--population N] [--elite N] [--seed N] \
         [--netlist FILE] [--stdcell FILE] [--netlist-output FILE]\n       \
         cargo run --example arm32_optimize -- --source <program.c> --workdir <directory> \
         --output <candidate.json> [same options]"
    );
    eprintln!("program.bin is text with one 32-bit binary instruction per line");
    std::process::exit(2)
}

fn positive_usize(value: Option<&String>) -> usize {
    let number = value
        .unwrap_or_else(|| usage())
        .parse::<usize>()
        .unwrap_or_else(|_| usage());
    if number == 0 {
        usage();
    }
    number
}

fn main() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut program = None;
    let mut source = None;
    let mut workdir = None;
    let mut output = None;
    let mut netlist_output = None;
    let mut generations = 10_000;
    let mut population = 50;
    let mut elite = 4;
    let mut seed = 0xA32;
    let mut netlist = repo.join("examples/arm32_core_syn.v");
    let mut stdcell = repo.join("examples/NangateOpenCellLibrary_typical.lib");
    let args: Vec<_> = env::args().skip(1).collect();
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--source" => {
                index += 1;
                source = Some(PathBuf::from(args.get(index).unwrap_or_else(|| usage())));
            }
            "--workdir" => {
                index += 1;
                workdir = Some(PathBuf::from(args.get(index).unwrap_or_else(|| usage())));
            }
            "--output" => {
                index += 1;
                output = Some(PathBuf::from(args.get(index).unwrap_or_else(|| usage())));
            }
            "--netlist-output" => {
                index += 1;
                netlist_output = Some(PathBuf::from(args.get(index).unwrap_or_else(|| usage())));
            }
            "--generations" => {
                index += 1;
                generations = positive_usize(args.get(index));
            }
            "--population" => {
                index += 1;
                population = positive_usize(args.get(index));
            }
            "--elite" => {
                index += 1;
                elite = positive_usize(args.get(index));
            }
            "--seed" => {
                index += 1;
                let value = args.get(index).unwrap_or_else(|| usage());
                seed = if let Some(hex) = value.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16).unwrap_or_else(|_| usage())
                } else {
                    value.parse::<u64>().unwrap_or_else(|_| usage())
                };
            }
            "--netlist" => {
                index += 1;
                netlist = PathBuf::from(args.get(index).unwrap_or_else(|| usage()));
            }
            "--stdcell" => {
                index += 1;
                stdcell = PathBuf::from(args.get(index).unwrap_or_else(|| usage()));
            }
            value if !value.starts_with('-') && program.is_none() => {
                program = Some(PathBuf::from(value));
            }
            _ => usage(),
        }
        index += 1;
    }
    if population < 3 || elite > population {
        usage();
    }
    let output = output.unwrap_or_else(|| usage());
    let netlist_output = netlist_output.unwrap_or_else(|| output.with_extension("v"));
    if netlist_output == output || netlist_output == netlist {
        usage();
    }
    let isa = ISA {
        registers: arm32::registers(),
        instructions: arm32::instructions(),
        sp: StackPointer {
            register: arm32::gpr(13),
            stack_size: 32,
            direction: StackDirection::Downwards,
        },
        pc: arm32::gpr(15),
    };
    let mut decoded_program = match (program, source, workdir) {
        (Some(program), None, None) => DecodedInstruction::decode_program(
            program.to_str().expect("program path must be UTF-8"),
            &isa,
        )
        .unwrap_or_else(|err| panic!("read {}: {err}", program.display())),
        (None, Some(source), Some(workdir)) => {
            fs::create_dir_all(&workdir)
                .unwrap_or_else(|err| panic!("create {}: {err}", workdir.display()));
            let workdir = workdir
                .canonicalize()
                .expect("resolve optimization workdir");
            let source = source.canonicalize().expect("resolve C source");
            let newlib_source = repo.join("examples/arm32/newlib");
            assert_ne!(
                workdir.join("newlib"),
                newlib_source,
                "optimization workdir must not be the repository's ARM32 example directory"
            );
            let mut util = rewrite_util::Arm32Rewrite::new(newlib_source, &workdir);
            let mut build_script = Command::new(repo.join("examples/arm32/compile-program.sh"));
            build_script.arg(source);
            let library_files = util.library_files();
            let assembly = util.compile_program_to_asm(build_script);
            util.asm_preproc(&assembly, &library_files);
            let elf = util.assemble_and_link(&assembly, &library_files);
            util.read_elf(&elf, &isa)
        }
        _ => usage(),
    };
    // Binary inputs must carry the same PC-dependency metadata as linked C
    // inputs, so candidate generation preserves these concrete encodings too.
    for instruction in &mut decoded_program {
        rewrite_util::preserve_pc_dependent_instruction(instruction);
    }
    assert!(!decoded_program.is_empty(), "program input is empty");
    let mandatory_forms = HashMap::from([
        ("load_ops".to_string(), HashSet::new()),
        ("store_ops".to_string(), HashSet::new()),
        ("arithmetic_s0_reg_op2".to_string(), HashSet::new()),
        ("arithmetic_s0_imm_op2".to_string(), HashSet::new()),
        ("logical_s0_reg_op2".to_string(), HashSet::new()),
        ("logical_s0_imm_op2".to_string(), HashSet::new()),
        ("move_s0_imm_op2".to_string(), HashSet::new()),
        ("move_s0_reg_op2".to_string(), HashSet::new()),
        ("dproc_s1_reg_op2".to_string(), HashSet::new()),
        ("dproc_s1_imm_op2".to_string(), HashSet::new()),
    ]);
    let mut manager = IsaOptimizationManager::new(
        &isa,
        StdRng::seed_from_u64(seed),
        mandatory_forms,
        netlist.to_str().expect("netlist path must be UTF-8"),
        stdcell.to_str().expect("standard-cell path must be UTF-8"),
        decoded_program,
        population,
        elite,
        0.5,
        0.5,
        0.05,
        0.01,
    )
    .with_fixed_field_uses(HashMap::from([(
        "op2_shift_type".to_string(),
        FieldUses::Uses {
            name: "op2_shift_type".to_string(),
            patterns: HashSet::from([BitPattern::parse("xx")]),
            len: 2,
        },
    )]));
    let candidate = manager.optimize_generations(generations);
    if let Some(parent) = output
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
    {
        fs::create_dir_all(parent)
            .unwrap_or_else(|err| panic!("create {}: {err}", parent.display()));
    }
    write_candidate(&output, &candidate).unwrap_or_else(|err| panic!("{err}"));
    read_candidate(&output, &isa).unwrap_or_else(|err| panic!("invalid output candidate: {err}"));
    let commented_gates = manager
        .write_candidate_gatelist(
            &candidate,
            netlist_output
                .to_str()
                .expect("netlist output path must be UTF-8"),
        )
        .unwrap_or_else(|err| panic!("write optimized netlist: {err}"));
    println!(
        "Optimized netlist: {} ({commented_gates} gates commented out)",
        netlist_output.display()
    );
    println!("{}", output.display());
}
