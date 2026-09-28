#[path = "arm32/isa.rs"]
mod isa;
#[path = "arm32/rewrite_util.rs"]
mod rewrite_util;

use std::{env, fs, path::PathBuf, process::Command};

use isa_minimization::{
    candidate_io::{read_candidate, write_max_candidate},
    isa_specification::{ISA, StackDirection, StackPointer},
    program_rewrite::{RewriteGrouping, rewrite_program},
};

fn arm32_isa() -> ISA {
    ISA {
        registers: isa::registers(),
        instructions: isa::instructions(),
        sp: StackPointer {
            register: isa::gpr(12),
            stack_size: 32,
            direction: StackDirection::Downwards,
        },
        pc: isa::gpr(15),
    }
}

fn usage() -> ! {
    eprintln!(
        "Usage: cargo run --example arm32_rewrite -- <program.c> --candidate <file.json> --workdir <directory> [--rewrite-instructions N]"
    );
    eprintln!("       cargo run --example arm32_rewrite -- --emit-max-candidate <file.json>");
    std::process::exit(2)
}

fn main() {
    let isa = arm32_isa();
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() == 2 && args[0] == "--emit-max-candidate" {
        let path = PathBuf::from(&args[1]);
        write_max_candidate(&path, &isa).unwrap_or_else(|err| panic!("{err}"));
        println!("{}", path.display());
        return;
    }
    let mut source = None;
    let mut candidate_path = None;
    let mut workdir = None;
    let mut grouping = RewriteGrouping::BasicBlocks;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--candidate" => {
                index += 1;
                candidate_path = Some(PathBuf::from(args.get(index).unwrap_or_else(|| usage())));
            }
            "--workdir" => {
                index += 1;
                workdir = Some(PathBuf::from(args.get(index).unwrap_or_else(|| usage())));
            }
            "--rewrite-instructions" => {
                index += 1;
                let count: usize = args
                    .get(index)
                    .unwrap_or_else(|| usage())
                    .parse()
                    .unwrap_or_else(|_| usage());
                if count == 0 {
                    usage();
                }
                grouping = RewriteGrouping::Instructions(count);
            }
            value if !value.starts_with('-') && source.is_none() => {
                source = Some(PathBuf::from(value))
            }
            _ => usage(),
        }
        index += 1;
    }
    let source = source.unwrap_or_else(|| usage());
    let candidate_path = candidate_path.unwrap_or_else(|| usage());
    let workdir = workdir.unwrap_or_else(|| usage());
    fs::create_dir_all(&workdir)
        .unwrap_or_else(|err| panic!("create {}: {err}", workdir.display()));
    let workdir = workdir.canonicalize().expect("resolve rewrite workdir");
    let source = source.canonicalize().expect("resolve C source");
    let candidate = read_candidate(&candidate_path, &isa).unwrap_or_else(|err| panic!("{err}"));
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let newlib_source = repo.join("examples/arm32/newlib");
    assert_ne!(
        workdir.join("newlib"),
        newlib_source,
        "rewrite workdir must not be the repository's ARM32 example directory"
    );
    let util = rewrite_util::Arm32Rewrite::new(newlib_source, &workdir);
    let mut build_script = Command::new(repo.join("examples/arm32/compile-program.sh"));
    build_script.arg(source);
    let elf = rewrite_program(build_script, candidate, &isa, util, grouping);
    println!("{}", elf.display());
}
