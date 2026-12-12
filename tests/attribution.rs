//! Keep the hand-maintained dependency register in sync with Cargo's lockfile.
//! Reviewers still need to check credits, licenses and non-Cargo sources.
#[test]
fn locked_dependencies_have_versioned_credits() {
    let credits = include_str!("../docs/attribution.md");
    let mut missing = Vec::new();
    for package in include_str!("../Cargo.lock").split("[[package]]").skip(1) {
        if !package.contains("source = ") {
            continue;
        }
        let field = |key: &str| {
            package
                .lines()
                .find_map(|line| line.strip_prefix(key))
                .unwrap()
                .trim_matches('"')
        };
        let name = field("name = ");
        let version = field("version = ");
        let url = format!("https://crates.io/crates/{name}/{version})");
        if !credits.contains(&url) {
            missing.push(format!("{name} {version}"));
        }
    }
    assert!(
        missing.is_empty(),
        "Update docs/attribution.md for {missing:?}"
    );
}
