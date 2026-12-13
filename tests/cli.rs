use std::process::Command;

#[test]
fn binary_entrypoint_runs() {
    let output = Command::new(env!("CARGO_BIN_EXE_tailor"))
        .arg("--help")
        .output()
        .expect("TAILOR should run");
    assert!(output.status.success());
    let help = String::from_utf8(output.stdout).unwrap();
    for command in ["optimize", "rewrite", "specialize", "verify"] {
        assert!(help.contains(command), "missing {command}");
    }
    assert!(output.stderr.is_empty());
}
