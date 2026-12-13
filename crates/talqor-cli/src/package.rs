use std::collections::BTreeMap;
use std::env;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

pub const MANIFEST_FILE_NAME: &str = "talqor.toml";
pub const LOCK_FILE_NAME: &str = "talqor.lock";
pub const DEFAULT_REGISTRY_NAME: &str = "default";
const LOCK_FORMAT_VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageError {
    Io(String),
    Toml(String),
    Json(String),
    InvalidPackageName(String),
    InvalidManifest(String),
    InvalidRegistry(String),
    Http(String),
    Protocol(String),
}

impl fmt::Display for PackageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PackageError::Io(msg) => write!(f, "io error: {}", msg),
            PackageError::Toml(msg) => write!(f, "toml error: {}", msg),
            PackageError::Json(msg) => write!(f, "json error: {}", msg),
            PackageError::InvalidPackageName(msg) => write!(f, "invalid package name: {}", msg),
            PackageError::InvalidManifest(msg) => write!(f, "invalid manifest: {}", msg),
            PackageError::InvalidRegistry(msg) => write!(f, "invalid registry: {}", msg),
            PackageError::Http(msg) => write!(f, "http error: {}", msg),
            PackageError::Protocol(msg) => write!(f, "protocol error: {}", msg),
        }
    }
}

impl std::error::Error for PackageError {}

impl From<io::Error> for PackageError {
    fn from(error: io::Error) -> Self {
        PackageError::Io(error.to_string())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageManifest {
    pub package: PackageSection,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub dependencies: BTreeMap<String, DependencySpec>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub registries: BTreeMap<String, RegistryConfig>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageSection {
    pub name: String,
    pub version: String,
    pub entry: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub edition: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub authors: Vec<String>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub license: String,
    #[serde(default = "default_true", skip_serializing_if = "is_true")]
    pub publish: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum DependencySpec {
    Version(String),
    Detailed(DependencyDetail),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DependencyDetail {
    pub version: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub registry: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub features: Vec<String>,
    #[serde(default, skip_serializing_if = "is_false")]
    pub optional: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegistryConfig {
    pub index: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub publish: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub token_env: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageLock {
    #[serde(default = "default_lock_format")]
    pub format: u32,
    #[serde(default = "default_generated_by")]
    pub generated_by: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub packages: Vec<LockedPackage>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockedPackage {
    pub name: String,
    pub version: String,
    pub source: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub checksum: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dependencies: Vec<LockedDependency>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct LockedDependency {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageCacheLayout {
    root: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageBundle {
    pub manifest_toml: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub files: Vec<PackageBundleFile>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageBundleFile {
    pub path: String,
    pub contents_hex: String,
}

impl PackageManifest {
    pub fn new(name: impl Into<String>) -> Result<Self, PackageError> {
        let name = name.into();
        validate_package_name(&name)?;
        Ok(Self {
            package: PackageSection {
                name,
                version: "0.1.0".to_string(),
                entry: "src/lib.tq".to_string(),
                edition: String::new(),
                description: String::new(),
                authors: Vec::new(),
                license: String::new(),
                publish: true,
            },
            dependencies: BTreeMap::new(),
            registries: BTreeMap::new(),
        })
    }

    pub fn from_toml_str(input: &str) -> Result<Self, PackageError> {
        let manifest =
            toml::from_str::<Self>(input).map_err(|error| PackageError::Toml(error.to_string()))?;
        manifest.validate()?;
        Ok(manifest)
    }

    pub fn to_toml_string(&self) -> Result<String, PackageError> {
        self.validate()?;
        toml::to_string_pretty(self).map_err(|error| PackageError::Toml(error.to_string()))
    }

    pub fn read_from(path: &Path) -> Result<Self, PackageError> {
        let text = fs::read_to_string(path).map_err(|error| {
            PackageError::Io(format!("cannot read '{}': {}", path.display(), error))
        })?;
        Self::from_toml_str(&text)
    }

    pub fn write_to(&self, path: &Path) -> Result<(), PackageError> {
        let text = self.to_toml_string()?;
        write_text_file(path, &text)
    }

    pub fn validate(&self) -> Result<(), PackageError> {
        validate_package_name(&self.package.name)?;
        if self.package.version.trim().is_empty() {
            return Err(PackageError::InvalidManifest(
                "package.version must not be empty".to_string(),
            ));
        }
        if self.package.entry.trim().is_empty() {
            return Err(PackageError::InvalidManifest(
                "package.entry must not be empty".to_string(),
            ));
        }

        for (name, spec) in &self.dependencies {
            validate_package_name(name)?;
            if spec.version_req().trim().is_empty() {
                return Err(PackageError::InvalidManifest(format!(
                    "dependency '{}' is missing a version requirement",
                    name
                )));
            }
            if let Some(registry) = spec.registry_name() {
                validate_registry_name(registry)?;
            }
        }

        for (name, registry) in &self.registries {
            validate_registry_name(name)?;
            if registry.index.trim().is_empty() {
                return Err(PackageError::InvalidRegistry(format!(
                    "registry '{}' is missing an index URL",
                    name
                )));
            }
        }

        Ok(())
    }

    pub fn add_dependency(
        &mut self,
        name: impl Into<String>,
        spec: DependencySpec,
    ) -> Result<(), PackageError> {
        let name = name.into();
        validate_package_name(&name)?;
        if spec.version_req().trim().is_empty() {
            return Err(PackageError::InvalidManifest(format!(
                "dependency '{}' is missing a version requirement",
                name
            )));
        }
        self.dependencies.insert(name, spec);
        Ok(())
    }

    pub fn remove_dependency(&mut self, name: &str) -> bool {
        self.dependencies.remove(name).is_some()
    }

    pub fn set_registry(
        &mut self,
        name: impl Into<String>,
        config: RegistryConfig,
    ) -> Result<(), PackageError> {
        let name = name.into();
        validate_registry_name(&name)?;
        if config.index.trim().is_empty() {
            return Err(PackageError::InvalidRegistry(format!(
                "registry '{}' is missing an index URL",
                name
            )));
        }
        self.registries.insert(name, config);
        Ok(())
    }

    pub fn with_default_registry(mut self, index: impl Into<String>) -> Result<Self, PackageError> {
        self.set_registry(
            DEFAULT_REGISTRY_NAME,
            RegistryConfig {
                index: index.into(),
                publish: None,
                token_env: None,
            },
        )?;
        Ok(self)
    }
}

impl DependencySpec {
    pub fn version(version: impl Into<String>) -> Self {
        DependencySpec::Version(version.into())
    }

    pub fn detailed(version: impl Into<String>) -> Self {
        DependencySpec::Detailed(DependencyDetail {
            version: version.into(),
            registry: None,
            path: None,
            features: Vec::new(),
            optional: false,
        })
    }

    pub fn version_req(&self) -> &str {
        match self {
            DependencySpec::Version(version) => version,
            DependencySpec::Detailed(detail) => &detail.version,
        }
    }

    pub fn registry_name(&self) -> Option<&str> {
        match self {
            DependencySpec::Version(_) => None,
            DependencySpec::Detailed(detail) => detail.registry.as_deref(),
        }
    }
}

impl PackageLock {
    pub fn new() -> Self {
        Self {
            format: default_lock_format(),
            generated_by: default_generated_by(),
            packages: Vec::new(),
        }
    }

    pub fn from_json_str(input: &str) -> Result<Self, PackageError> {
        let mut lock = serde_json::from_str::<Self>(input)
            .map_err(|error| PackageError::Json(error.to_string()))?;
        lock.sort();
        Ok(lock)
    }

    pub fn to_json_string(&self) -> Result<String, PackageError> {
        let mut snapshot = self.clone();
        snapshot.sort();
        serde_json::to_string_pretty(&snapshot)
            .map_err(|error| PackageError::Json(error.to_string()))
    }

    pub fn read_from(path: &Path) -> Result<Self, PackageError> {
        let text = fs::read_to_string(path).map_err(|error| {
            PackageError::Io(format!("cannot read '{}': {}", path.display(), error))
        })?;
        Self::from_json_str(&text)
    }

    pub fn write_to(&self, path: &Path) -> Result<(), PackageError> {
        let text = self.to_json_string()?;
        write_text_file(path, &text)
    }

    pub fn add_or_replace(&mut self, package: LockedPackage) -> Result<(), PackageError> {
        validate_package_name(&package.name)?;
        if package.version.trim().is_empty() {
            return Err(PackageError::InvalidManifest(format!(
                "locked package '{}' is missing a version",
                package.name
            )));
        }
        if package.source.trim().is_empty() {
            return Err(PackageError::InvalidManifest(format!(
                "locked package '{}' is missing a source",
                package.name
            )));
        }

        let index = self
            .packages
            .iter()
            .position(|item| item.name == package.name && item.version == package.version);
        match index {
            Some(index) => self.packages[index] = package,
            None => self.packages.push(package),
        }
        self.sort();
        Ok(())
    }

    pub fn sort(&mut self) {
        for package in &mut self.packages {
            package.dependencies.sort();
        }
        self.packages
            .sort_by(|left, right| (&left.name, &left.version).cmp(&(&right.name, &right.version)));
    }
}

impl LockedPackage {
    pub fn new(
        name: impl Into<String>,
        version: impl Into<String>,
        source: impl Into<String>,
    ) -> Result<Self, PackageError> {
        let name = name.into();
        let version = version.into();
        let source = source.into();
        validate_package_name(&name)?;
        if version.trim().is_empty() {
            return Err(PackageError::InvalidManifest(format!(
                "locked package '{}' is missing a version",
                name
            )));
        }
        if source.trim().is_empty() {
            return Err(PackageError::InvalidManifest(format!(
                "locked package '{}' is missing a source",
                name
            )));
        }

        Ok(Self {
            name,
            version,
            source,
            checksum: None,
            dependencies: Vec::new(),
        })
    }
}

impl PackageCacheLayout {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    pub fn discover() -> Result<Self, PackageError> {
        if let Ok(path) = env::var("TALQOR_HOME") {
            if !path.trim().is_empty() {
                return Ok(Self::new(PathBuf::from(path).join("cache")));
            }
        }

        #[cfg(windows)]
        {
            if let Ok(local_app_data) = env::var("LOCALAPPDATA") {
                if !local_app_data.trim().is_empty() {
                    return Ok(Self::new(
                        PathBuf::from(local_app_data).join("Talqor").join("cache"),
                    ));
                }
            }
        }

        if let Ok(xdg_cache_home) = env::var("XDG_CACHE_HOME") {
            if !xdg_cache_home.trim().is_empty() {
                return Ok(Self::new(PathBuf::from(xdg_cache_home).join("talqor")));
            }
        }

        if let Ok(home) = env::var("HOME") {
            if !home.trim().is_empty() {
                return Ok(Self::new(PathBuf::from(home).join(".cache").join("talqor")));
            }
        }

        Err(PackageError::Io(
            "cannot determine a Talqor cache directory; set TALQOR_HOME".to_string(),
        ))
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn packages_dir(&self) -> PathBuf {
        self.root.join("packages")
    }

    pub fn archives_dir(&self) -> PathBuf {
        self.root.join("archives")
    }

    pub fn registries_dir(&self) -> PathBuf {
        self.root.join("registries")
    }

    pub fn package_dir(&self, name: &str) -> PathBuf {
        self.packages_dir().join(safe_path_segment(name))
    }

    pub fn package_manifest_path(&self, name: &str) -> PathBuf {
        self.package_dir(name).join(MANIFEST_FILE_NAME)
    }

    pub fn package_sources_dir(&self, name: &str) -> PathBuf {
        self.package_dir(name).join("src")
    }

    pub fn package_entry_path(&self, name: &str) -> PathBuf {
        self.package_sources_dir(name).join("lib.tq")
    }

    pub fn archive_path(&self, name: &str, version: &str) -> PathBuf {
        self.archives_dir()
            .join(safe_path_segment(name))
            .join(format!("{}.tqpkg", safe_path_segment(version)))
    }

    pub fn registry_dir(&self, name: &str) -> PathBuf {
        self.registries_dir().join(safe_path_segment(name))
    }

    pub fn registry_index_path(&self, name: &str) -> PathBuf {
        self.registry_dir(name).join("index.json")
    }

    pub fn ensure(&self) -> Result<(), PackageError> {
        fs::create_dir_all(self.packages_dir())?;
        fs::create_dir_all(self.archives_dir())?;
        fs::create_dir_all(self.registries_dir())?;
        Ok(())
    }
}

pub fn manifest_path(project_root: &Path) -> PathBuf {
    project_root.join(MANIFEST_FILE_NAME)
}

pub fn lockfile_path(project_root: &Path) -> PathBuf {
    project_root.join(LOCK_FILE_NAME)
}

pub fn resolve_search_path(path: &Path) -> PathBuf {
    if path.as_os_str().is_empty() {
        return PathBuf::new();
    }

    let combined = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };

    let mut normalized = PathBuf::new();
    for component in combined.components() {
        match component {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                let can_pop = matches!(
                    normalized.components().next_back(),
                    Some(std::path::Component::Normal(_))
                );
                if can_pop {
                    normalized.pop();
                } else if !normalized.has_root() {
                    normalized.push(component);
                }
            }
            _ => normalized.push(component),
        }
    }
    if normalized.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        normalized
    }
}

pub fn find_project_root(start: &Path) -> Option<PathBuf> {
    if start.as_os_str().is_empty() {
        return None;
    }

    let resolved = resolve_search_path(start);
    let mut current = if resolved.is_dir() {
        resolved
    } else {
        resolved.parent()?.to_path_buf()
    };

    loop {
        if manifest_path(&current).exists() {
            return Some(current);
        }
        if !current.pop() {
            return None;
        }
    }
}

pub fn init_project_files(
    project_root: &Path,
    package_name: &str,
) -> Result<PackageManifest, PackageError> {
    fs::create_dir_all(project_root)?;

    let manifest_file = manifest_path(project_root);
    if manifest_file.exists() {
        return Err(PackageError::InvalidManifest(format!(
            "'{}' already exists",
            manifest_file.display()
        )));
    }

    let manifest = PackageManifest::new(package_name)?;
    manifest.write_to(&manifest_file)?;

    let lock_file = lockfile_path(project_root);
    if !lock_file.exists() {
        PackageLock::new().write_to(&lock_file)?;
    }

    Ok(manifest)
}

pub fn load_project_manifest(project_root: &Path) -> Result<PackageManifest, PackageError> {
    PackageManifest::read_from(&manifest_path(project_root))
}

pub fn load_project_lockfile(project_root: &Path) -> Result<PackageLock, PackageError> {
    let path = lockfile_path(project_root);
    if !path.exists() {
        return Ok(PackageLock::new());
    }
    PackageLock::read_from(&path)
}

pub fn add_dependency_to_project(
    project_root: &Path,
    name: &str,
    spec: DependencySpec,
) -> Result<PackageManifest, PackageError> {
    let path = manifest_path(project_root);
    let mut manifest = PackageManifest::read_from(&path)?;
    manifest.add_dependency(name.to_string(), spec)?;
    manifest.write_to(&path)?;
    Ok(manifest)
}

pub fn remove_dependency_from_project(
    project_root: &Path,
    name: &str,
) -> Result<(PackageManifest, bool), PackageError> {
    let path = manifest_path(project_root);
    let mut manifest = PackageManifest::read_from(&path)?;
    let removed = manifest.remove_dependency(name);
    manifest.write_to(&path)?;
    Ok((manifest, removed))
}

pub fn encode_bundle_from_project(project_root: &Path) -> Result<Vec<u8>, PackageError> {
    let manifest = load_project_manifest(project_root)?;
    let manifest_toml = manifest.to_toml_string()?;
    let mut files = Vec::new();
    collect_bundle_files(project_root, project_root, &mut files)?;
    files.sort_by(|left, right| left.path.cmp(&right.path));

    serde_json::to_vec_pretty(&PackageBundle {
        manifest_toml,
        files,
    })
    .map_err(|error| PackageError::Json(error.to_string()))
}

pub fn decode_bundle(bytes: &[u8]) -> Result<PackageBundle, PackageError> {
    serde_json::from_slice(bytes).map_err(|error| PackageError::Json(error.to_string()))
}

pub fn install_bundle_into(
    project_root: &Path,
    package_name: &str,
    version: &str,
    bundle: &PackageBundle,
) -> Result<PathBuf, PackageError> {
    validate_package_name(package_name)?;
    let install_root = project_root
        .join(".talqor")
        .join("packages")
        .join(safe_path_segment(package_name))
        .join(safe_path_segment(version));
    if install_root.exists() {
        fs::remove_dir_all(&install_root)?;
    }
    fs::create_dir_all(&install_root)?;

    let manifest = PackageManifest::from_toml_str(&bundle.manifest_toml)?;
    manifest.write_to(&install_root.join(MANIFEST_FILE_NAME))?;

    for file in &bundle.files {
        let relative = normalized_bundle_path(&file.path)?;
        let bytes = decode_hex(&file.contents_hex)?;
        write_bytes_file(&install_root.join(relative), &bytes)?;
    }

    Ok(install_root)
}

pub fn validate_package_name(name: &str) -> Result<(), PackageError> {
    if name.trim().is_empty() {
        return Err(PackageError::InvalidPackageName(
            "package name must not be empty".to_string(),
        ));
    }

    if !name
        .chars()
        .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.'))
    {
        return Err(PackageError::InvalidPackageName(format!(
            "'{}' may contain only ASCII letters, digits, '-', '_' and '.'",
            name
        )));
    }

    Ok(())
}

pub fn validate_registry_name(name: &str) -> Result<(), PackageError> {
    if name.trim().is_empty() {
        return Err(PackageError::InvalidRegistry(
            "registry name must not be empty".to_string(),
        ));
    }

    if !name
        .chars()
        .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_'))
    {
        return Err(PackageError::InvalidRegistry(format!(
            "'{}' may contain only ASCII letters, digits, '-' and '_'",
            name
        )));
    }

    Ok(())
}

pub(crate) fn read_text_file(path: &Path) -> Result<String, PackageError> {
    fs::read_to_string(path)
        .map_err(|error| PackageError::Io(format!("cannot read '{}': {}", path.display(), error)))
}

pub(crate) fn write_text_file(path: &Path, contents: &str) -> Result<(), PackageError> {
    write_bytes_file(path, contents.as_bytes())
}

pub(crate) fn write_bytes_file(path: &Path, contents: &[u8]) -> Result<(), PackageError> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }

    let temp_path = temp_sibling_path(path);
    fs::write(&temp_path, contents)?;
    if path.exists() {
        fs::remove_file(path)?;
    }
    fs::rename(&temp_path, path)?;
    Ok(())
}

fn temp_sibling_path(path: &Path) -> PathBuf {
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or(0);
    let file_name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("talqor.tmp");
    path.with_file_name(format!("{}.{}.tmp", file_name, stamp))
}

fn safe_path_segment(value: &str) -> String {
    value
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.') {
                ch
            } else {
                '_'
            }
        })
        .collect()
}

fn collect_bundle_files(
    project_root: &Path,
    current: &Path,
    files: &mut Vec<PackageBundleFile>,
) -> Result<(), PackageError> {
    for entry in fs::read_dir(current)? {
        let entry = entry?;
        let path = entry.path();
        let file_type = entry.file_type()?;
        if file_type.is_dir() {
            let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
                continue;
            };
            if matches!(name, ".git" | ".talqor" | "target") {
                continue;
            }
            collect_bundle_files(project_root, &path, files)?;
            continue;
        }
        if !file_type.is_file() {
            continue;
        }
        let relative = path
            .strip_prefix(project_root)
            .map_err(|error| PackageError::Io(error.to_string()))?
            .to_string_lossy()
            .replace('\\', "/");
        if matches!(relative.as_str(), LOCK_FILE_NAME) {
            continue;
        }
        let bytes = fs::read(&path)?;
        files.push(PackageBundleFile {
            path: relative,
            contents_hex: encode_hex(&bytes),
        });
    }
    Ok(())
}

fn normalized_bundle_path(path: &str) -> Result<PathBuf, PackageError> {
    if path.trim().is_empty() {
        return Err(PackageError::Protocol(
            "package bundle contains an empty path".to_string(),
        ));
    }
    let relative = PathBuf::from(path.replace('\\', "/"));
    if relative.is_absolute()
        || relative
            .components()
            .any(|component| matches!(component, std::path::Component::ParentDir))
    {
        return Err(PackageError::Protocol(format!(
            "package bundle path '{}' escapes the install root",
            path
        )));
    }
    Ok(relative)
}

fn encode_hex(bytes: &[u8]) -> String {
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        output.push(hex_char(byte >> 4));
        output.push(hex_char(byte & 0x0f));
    }
    output
}

fn decode_hex(text: &str) -> Result<Vec<u8>, PackageError> {
    if text.len() % 2 != 0 {
        return Err(PackageError::Protocol(
            "hex payload has an odd number of characters".to_string(),
        ));
    }

    let mut output = Vec::with_capacity(text.len() / 2);
    let bytes = text.as_bytes();
    let mut index = 0usize;
    while index < bytes.len() {
        let high = decode_hex_digit(bytes[index])?;
        let low = decode_hex_digit(bytes[index + 1])?;
        output.push((high << 4) | low);
        index += 2;
    }
    Ok(output)
}

fn hex_char(value: u8) -> char {
    match value {
        0..=9 => (b'0' + value) as char,
        10..=15 => (b'a' + (value - 10)) as char,
        _ => '0',
    }
}

fn decode_hex_digit(byte: u8) -> Result<u8, PackageError> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        b'A'..=b'F' => Ok(byte - b'A' + 10),
        _ => Err(PackageError::Protocol(format!(
            "invalid hex digit '{}'",
            byte as char
        ))),
    }
}

fn default_true() -> bool {
    true
}

fn is_true(value: &bool) -> bool {
    *value
}

fn is_false(value: &bool) -> bool {
    !*value
}

fn default_lock_format() -> u32 {
    LOCK_FORMAT_VERSION
}

fn default_generated_by() -> String {
    format!("talqor-cli/{}", env!("CARGO_PKG_VERSION"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn manifest_toml_round_trip_preserves_dependencies_and_registries() {
        let mut manifest = PackageManifest::new("demo-app").unwrap();
        manifest.package.description = "Demo package".to_string();
        manifest
            .add_dependency("json", DependencySpec::version("^1.0"))
            .unwrap();
        manifest
            .add_dependency(
                "numpy",
                DependencySpec::Detailed(DependencyDetail {
                    version: "^0.1".to_string(),
                    registry: Some("community".to_string()),
                    path: None,
                    features: vec!["simd".to_string()],
                    optional: false,
                }),
            )
            .unwrap();
        manifest
            .set_registry(
                "community",
                RegistryConfig {
                    index: "http://127.0.0.1:9000".to_string(),
                    publish: Some("http://127.0.0.1:9000/api/v1/publish".to_string()),
                    token_env: Some("TALQOR_TOKEN".to_string()),
                },
            )
            .unwrap();

        let encoded = manifest.to_toml_string().unwrap();
        let decoded = PackageManifest::from_toml_str(&encoded).unwrap();
        assert_eq!(decoded, manifest);
    }

    #[test]
    fn lockfile_json_round_trip_is_sorted_and_stable() {
        let mut lock = PackageLock::new();

        let mut scipy =
            LockedPackage::new("scipy", "0.1.0", "registry+http://localhost:9000").unwrap();
        scipy.dependencies.push(LockedDependency {
            name: "numpy".to_string(),
            version: "0.1.0".to_string(),
        });
        let numpy = LockedPackage::new("numpy", "0.1.0", "registry+http://localhost:9000").unwrap();

        lock.add_or_replace(scipy).unwrap();
        lock.add_or_replace(numpy).unwrap();

        let encoded = lock.to_json_string().unwrap();
        let decoded = PackageLock::from_json_str(&encoded).unwrap();

        assert_eq!(decoded.packages[0].name, "numpy");
        assert_eq!(decoded.packages[1].name, "scipy");
        assert_eq!(decoded, lock);
    }

    #[test]
    fn init_project_files_creates_manifest_and_lockfile() {
        let root = test_dir("package-init");
        let manifest = init_project_files(&root, "demo").unwrap();
        let manifest_path = manifest_path(&root);
        let lock_path = lockfile_path(&root);

        assert_eq!(manifest.package.name, "demo");
        assert_eq!(manifest.package.entry, "src/lib.tq");
        assert!(manifest_path.exists());
        assert!(lock_path.exists());

        let discovered = find_project_root(&root.join("src").join("main.tq")).unwrap();
        assert_eq!(discovered, root);

        let _ = fs::remove_dir_all(&discovered);
    }

    #[test]
    fn cache_layout_uses_deterministic_paths() {
        let layout = PackageCacheLayout::new(PathBuf::from("C:/talqor/cache"));
        assert_eq!(
            layout.package_manifest_path("numpy"),
            PathBuf::from("C:/talqor/cache/packages/numpy/talqor.toml")
        );
        assert_eq!(
            layout.package_entry_path("numpy"),
            PathBuf::from("C:/talqor/cache/packages/numpy/src/lib.tq")
        );
        assert_eq!(
            layout.archive_path("pandas", "0.2.0"),
            PathBuf::from("C:/talqor/cache/archives/pandas/0.2.0.tqpkg")
        );
        assert_eq!(
            layout.registry_index_path("default"),
            PathBuf::from("C:/talqor/cache/registries/default/index.json")
        );
    }

    #[test]
    fn find_project_root_resolves_relative_paths_from_subdirectory() {
        static CWD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
        struct CurrentDirGuard(PathBuf);
        impl Drop for CurrentDirGuard {
            fn drop(&mut self) {
                let _ = env::set_current_dir(&self.0);
            }
        }

        let _lock = CWD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let original_cwd = env::current_dir().unwrap();
        let _guard = CurrentDirGuard(original_cwd);

        let root = test_dir("find-root-relative");
        init_project_files(&root, "relative-demo").unwrap();
        let subdir = root.join("sub");
        let nested_dir = subdir.join("nested");
        fs::create_dir_all(&nested_dir).unwrap();
        let script = nested_dir.join("script.tq");
        fs::write(&script, "print(1);\n").unwrap();

        env::set_current_dir(&subdir).unwrap();

        assert_eq!(find_project_root(Path::new("nested/script.tq")), Some(root.clone()));
        assert_eq!(find_project_root(Path::new("local.tq")), Some(root.clone()));
        assert_eq!(find_project_root(Path::new(".")), Some(root.clone()));
        assert_eq!(resolve_search_path(Path::new("")), PathBuf::new());
        assert_eq!(find_project_root(Path::new("")), None);

        drop(_guard);
        let _ = fs::remove_dir_all(&root);
    }

    fn test_dir(label: &str) -> PathBuf {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|duration| duration.as_nanos())
            .unwrap_or(0);
        let path = env::temp_dir().join(format!("talqor-cli-{}-{}", label, stamp));
        if path.exists() {
            fs::remove_dir_all(&path).unwrap();
        }
        fs::create_dir_all(&path).unwrap();
        path
    }
}
