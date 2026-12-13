//! Build-time registration. An external target can link this crate and supply
//! its own factories without introducing a dependency back into the engine.
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{ffi::OsString, fs, path::PathBuf};

pub const MANIFEST: &str = "target.json";

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Identity {
    pub id: String,
    pub config: Value,
}

pub struct Request {
    pub args: Vec<OsString>,
    pub config: Option<PathBuf>,
    pub saved: Option<Identity>,
}

pub trait TargetFactory {
    fn id(&self) -> &'static str;
    fn run(&self, request: Request) -> Result<()>;
}

pub fn dispatch(
    args: impl IntoIterator<Item = OsString>,
    factories: &[&dyn TargetFactory],
    default: &str,
) -> Result<()> {
    let mut args = args.into_iter();
    let mut rest = vec![args.next().unwrap_or_else(|| "tailor".into())];
    let mut id = None;
    let mut config = None;
    while let Some(arg) = args.next() {
        if arg == "--" {
            rest.push(arg);
            rest.extend(args);
            break;
        }
        let flag = arg.to_str().unwrap_or_default();
        if flag == "--target" || flag.starts_with("--target=") {
            ensure!(id.is_none(), "--target specified twice");
            let value = flag
                .strip_prefix("--target=")
                .map(OsString::from)
                .or_else(|| args.next());
            id = Some(
                value
                    .context("--target needs an identifier")?
                    .into_string()
                    .map_err(|_| anyhow::anyhow!("target identifier must be UTF-8"))?,
            );
        } else if flag == "--target-config" || flag.starts_with("--target-config=") {
            ensure!(config.is_none(), "--target-config specified twice");
            config = Some(PathBuf::from(
                flag.strip_prefix("--target-config=")
                    .map(OsString::from)
                    .or_else(|| args.next())
                    .context("--target-config needs a file")?,
            ));
        } else {
            rest.push(arg);
        }
    }
    let mut saved: Option<Identity> = None;
    if let Some(verify) = rest.iter().position(|arg| arg == "verify") {
        // A target may accept flags before its artifact directory. Look
        // for a manifest rather than assuming the first argument is a path.
        for arg in &rest[verify + 1..] {
            let dir = PathBuf::from(arg);
            if arg.to_string_lossy().starts_with('-') || !dir.is_dir() {
                continue;
            }
            let path = dir.join(MANIFEST);
            match fs::read(&path) {
                Ok(bytes) => {
                    ensure!(
                        saved.is_none(),
                        "multiple target manifests supplied to verify"
                    );
                    saved = Some(
                        serde_json::from_slice(&bytes)
                            .with_context(|| format!("read {}", path.display()))?,
                    );
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(e.into()),
            }
        }
    }
    if let (Some(requested), Some(saved)) = (&id, &saved) {
        ensure!(
            requested == &saved.id,
            "--target differs from the saved target"
        );
    }
    let id = id
        .as_deref()
        .or(saved.as_ref().map(|i| i.id.as_str()))
        .unwrap_or(default);
    let Some(factory) = factories.iter().find(|factory| factory.id() == id) else {
        bail!(
            "unknown target {id}; available: {}",
            factories
                .iter()
                .map(|f| f.id())
                .collect::<Vec<_>>()
                .join(", ")
        );
    };
    factory.run(Request {
        args: rest,
        config,
        saved,
    })
}

/// Checks executable legality and architectural behavior independently of
/// gate replay. Each target defines observations through its execution type.
pub trait ExecutionBackend {
    type Image;
    type Execution;

    fn validate(
        &self,
        image: &Self::Image,
        bdd: &crate::bdd::Bdd,
        legal: crate::bdd::Id,
    ) -> Result<()>;

    fn execute(
        &self,
        image: &Self::Image,
        limit: u64,
        end: std::time::Instant,
    ) -> Result<Self::Execution>;

    fn same(&self, expected: &Self::Execution, result: &Self::Execution) -> bool;

    fn execute_legal(
        &self,
        image: &Self::Image,
        bdd: &crate::bdd::Bdd,
        legal: crate::bdd::Id,
        limit: u64,
        end: std::time::Instant,
    ) -> Result<Self::Execution> {
        self.validate(image, bdd, legal)?;
        self.execute(image, limit, end)
    }
}
