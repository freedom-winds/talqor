use std::fs;
use std::io::{Cursor, Read};
use std::path::{Path, PathBuf};
use std::process;
use std::time::{SystemTime, UNIX_EPOCH};

use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use zip::ZipArchive;

#[derive(Debug, Clone, Copy)]
enum ImportFormat {
    Npy,
    Npz,
    Safetensors,
    Onnx,
    TokenizerJson,
    TokenizerVocab,
    TokenizerMerges,
    TokenizerBundle,
    Csv,
    Jsonl,
    Parquet,
    Arrow,
    PytorchWeights,
    ModelConfig,
}

impl ImportFormat {
    fn parse(raw: &str) -> Option<Self> {
        match raw.to_ascii_lowercase().as_str() {
            "npy" => Some(Self::Npy),
            "npz" => Some(Self::Npz),
            "safetensors" => Some(Self::Safetensors),
            "onnx" => Some(Self::Onnx),
            "tokenizer_json" | "tokenizer-json" => Some(Self::TokenizerJson),
            "tokenizer_vocab" | "tokenizer-vocab" => Some(Self::TokenizerVocab),
            "tokenizer_merges" | "tokenizer-merges" => Some(Self::TokenizerMerges),
            "tokenizer_bundle" | "tokenizer-bundle" | "tokenizer" => Some(Self::TokenizerBundle),
            "csv" => Some(Self::Csv),
            "jsonl" => Some(Self::Jsonl),
            "parquet" => Some(Self::Parquet),
            "arrow" => Some(Self::Arrow),
            "pytorch_weights" | "pytorch-weights" => Some(Self::PytorchWeights),
            "model_config" | "model-config" => Some(Self::ModelConfig),
            _ => None,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Npy => "npy",
            Self::Npz => "npz",
            Self::Safetensors => "safetensors",
            Self::Onnx => "onnx",
            Self::TokenizerJson => "tokenizer_json",
            Self::TokenizerVocab => "tokenizer_vocab",
            Self::TokenizerMerges => "tokenizer_merges",
            Self::TokenizerBundle => "tokenizer_bundle",
            Self::Csv => "csv",
            Self::Jsonl => "jsonl",
            Self::Parquet => "parquet",
            Self::Arrow => "arrow",
            Self::PytorchWeights => "pytorch_weights",
            Self::ModelConfig => "model_config",
        }
    }
}

#[derive(Serialize)]
struct ImportedAsset {
    format: String,
    source: String,
    imported_at_ms: i64,
    size_bytes: u64,
    sha256: String,
    metadata: Value,
}

#[derive(Debug)]
struct NpyParsed {
    descr: String,
    fortran_order: bool,
    shape: Vec<i64>,
    numel: usize,
    preview: Vec<f64>,
}

pub fn cmd_import(args: &[String]) {
    if args.len() < 2 {
        print_usage_and_exit();
    }

    let Some(format) = ImportFormat::parse(&args[0]) else {
        eprintln!(
            "import error: unknown format '{}'\nexpected one of: npy|npz|safetensors|onnx|tokenizer_json|tokenizer_vocab|tokenizer_merges|tokenizer_bundle|csv|jsonl|parquet|arrow|pytorch_weights|model_config",
            args[0]
        );
        process::exit(1);
    };

    let input = PathBuf::from(&args[1]);
    let mut output = default_output_path(&input);
    let mut tokenizer_vocab = None::<PathBuf>;
    let mut tokenizer_merges = None::<PathBuf>;

    let mut index = 2usize;
    while index < args.len() {
        match args[index].as_str() {
            "-o" | "--output" => {
                let Some(path) = args.get(index + 1) else {
                    eprintln!("import error: --output requires a value");
                    process::exit(1);
                };
                output = PathBuf::from(path);
                index += 2;
            }
            "--vocab" => {
                let Some(path) = args.get(index + 1) else {
                    eprintln!("import error: --vocab requires a value");
                    process::exit(1);
                };
                tokenizer_vocab = Some(PathBuf::from(path));
                index += 2;
            }
            "--merges" => {
                let Some(path) = args.get(index + 1) else {
                    eprintln!("import error: --merges requires a value");
                    process::exit(1);
                };
                tokenizer_merges = Some(PathBuf::from(path));
                index += 2;
            }
            other => {
                eprintln!("import error: unknown argument '{}'", other);
                process::exit(1);
            }
        }
    }

    let data = read_file_or_exit(&input);
    let metadata = match build_metadata(
        format,
        &input,
        &data,
        tokenizer_vocab.as_deref(),
        tokenizer_merges.as_deref(),
    ) {
        Ok(meta) => meta,
        Err(error) => {
            eprintln!("import error: {}", error);
            process::exit(1);
        }
    };

    let asset = ImportedAsset {
        format: format.as_str().to_string(),
        source: input.display().to_string(),
        imported_at_ms: now_ms(),
        size_bytes: data.len() as u64,
        sha256: sha256_hex(&data),
        metadata,
    };

    if let Some(parent) = output.parent() {
        if let Err(error) = fs::create_dir_all(parent) {
            eprintln!(
                "import error: cannot create output directory '{}': {}",
                parent.display(),
                error
            );
            process::exit(1);
        }
    }
    let json = match serde_json::to_string_pretty(&asset) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("import error: cannot serialize asset: {}", error);
            process::exit(1);
        }
    };
    if let Err(error) = fs::write(&output, json) {
        eprintln!(
            "import error: cannot write output '{}': {}",
            output.display(),
            error
        );
        process::exit(1);
    }
    println!("imported {} -> {}", format.as_str(), output.display());
}

fn print_usage_and_exit() -> ! {
    eprintln!(
        "usage: talqor import <format> <input> [--output file] [--vocab file] [--merges file]"
    );
    process::exit(1);
}

fn default_output_path(input: &Path) -> PathBuf {
    PathBuf::from(format!("{}.talqor.asset.json", input.display()))
}

fn read_file_or_exit(path: &Path) -> Vec<u8> {
    match fs::read(path) {
        Ok(bytes) => bytes,
        Err(error) => {
            eprintln!("import error: cannot read '{}': {}", path.display(), error);
            process::exit(1);
        }
    }
}

fn now_ms() -> i64 {
    let duration = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    duration.as_millis() as i64
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    let digest = hasher.finalize();
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        let high = byte >> 4;
        let low = byte & 0x0f;
        out.push(match high {
            0..=9 => (b'0' + high) as char,
            _ => (b'a' + (high - 10)) as char,
        });
        out.push(match low {
            0..=9 => (b'0' + low) as char,
            _ => (b'a' + (low - 10)) as char,
        });
    }
    out
}

fn build_metadata(
    format: ImportFormat,
    input: &Path,
    data: &[u8],
    tokenizer_vocab: Option<&Path>,
    tokenizer_merges: Option<&Path>,
) -> Result<Value, String> {
    match format {
        ImportFormat::Npy => {
            let parsed = parse_npy_bytes(data)?;
            Ok(json!({
                "shape": parsed.shape,
                "dtype": parsed.descr,
                "fortran_order": parsed.fortran_order,
                "numel": parsed.numel,
                "preview": parsed.preview
            }))
        }
        ImportFormat::Npz => parse_npz_bytes(data),
        ImportFormat::Safetensors => parse_safetensors_bytes(data),
        ImportFormat::Csv => parse_csv_bytes(data),
        ImportFormat::Jsonl => parse_jsonl_bytes(data),
        ImportFormat::TokenizerJson => parse_json_asset(data, "tokenizer_json"),
        ImportFormat::TokenizerVocab => {
            let lines = text_lines(data);
            Ok(json!({
                "line_count": lines.len(),
                "preview": lines.into_iter().take(32).collect::<Vec<_>>()
            }))
        }
        ImportFormat::TokenizerMerges => {
            let lines = text_lines(data);
            Ok(json!({
                "line_count": lines.len(),
                "preview": lines.into_iter().take(64).collect::<Vec<_>>()
            }))
        }
        ImportFormat::TokenizerBundle => {
            let tokenizer_json = parse_json_asset(data, "tokenizer_bundle")?;
            let vocab = tokenizer_vocab
                .map(read_file_or_exit)
                .map(|b| text_lines(&b))
                .unwrap_or_default();
            let merges = tokenizer_merges
                .map(read_file_or_exit)
                .map(|b| text_lines(&b))
                .unwrap_or_default();
            Ok(json!({
                "tokenizer_json": tokenizer_json,
                "vocab_line_count": vocab.len(),
                "merges_line_count": merges.len(),
                "vocab_preview": vocab.into_iter().take(32).collect::<Vec<_>>(),
                "merges_preview": merges.into_iter().take(64).collect::<Vec<_>>()
            }))
        }
        ImportFormat::ModelConfig => parse_json_asset(data, "model_config"),
        ImportFormat::Onnx
        | ImportFormat::Parquet
        | ImportFormat::Arrow
        | ImportFormat::PytorchWeights => Ok(json!({
            "mode": "opaque_binary",
            "note": "binary imported as opaque artifact metadata",
            "source_file": input.display().to_string()
        })),
    }
}

fn parse_json_asset(data: &[u8], label: &str) -> Result<Value, String> {
    let parsed = serde_json::from_slice::<Value>(data)
        .map_err(|error| format!("{} parse error: {}", label, error))?;
    Ok(json!({
        "root_type": json_type_name(&parsed),
        "content": parsed
    }))
}

fn json_type_name(value: &Value) -> &'static str {
    match value {
        Value::Null => "null",
        Value::Bool(_) => "bool",
        Value::Number(_) => "number",
        Value::String(_) => "string",
        Value::Array(_) => "array",
        Value::Object(_) => "object",
    }
}

fn parse_csv_bytes(data: &[u8]) -> Result<Value, String> {
    let text =
        std::str::from_utf8(data).map_err(|error| format!("csv is not valid utf-8: {}", error))?;
    let rows = text
        .lines()
        .map(|line| {
            line.split(',')
                .map(|cell| cell.trim().to_string())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let row_count = rows.len();
    let column_count = rows.iter().map(|row| row.len()).max().unwrap_or(0);
    Ok(json!({
        "row_count": row_count,
        "column_count": column_count,
        "header": rows.get(0).cloned().unwrap_or_default(),
        "preview_rows": rows.into_iter().skip(1).take(20).collect::<Vec<_>>()
    }))
}

fn parse_jsonl_bytes(data: &[u8]) -> Result<Value, String> {
    let text = std::str::from_utf8(data)
        .map_err(|error| format!("jsonl is not valid utf-8: {}", error))?;
    let mut parsed = Vec::<Value>::new();
    for (line_index, line) in text.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let value = serde_json::from_str::<Value>(line)
            .map_err(|error| format!("jsonl parse error on line {}: {}", line_index + 1, error))?;
        parsed.push(value);
    }
    Ok(json!({
        "row_count": parsed.len(),
        "preview_rows": parsed.into_iter().take(32).collect::<Vec<_>>()
    }))
}

fn parse_npz_bytes(data: &[u8]) -> Result<Value, String> {
    let mut archive = ZipArchive::new(Cursor::new(data))
        .map_err(|error| format!("npz zip parse error: {}", error))?;
    let mut entries = Vec::<Value>::new();
    for i in 0..archive.len() {
        let mut file = archive
            .by_index(i)
            .map_err(|error| format!("npz entry read error: {}", error))?;
        let name = file.name().to_string();
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)
            .map_err(|error| format!("npz entry '{}' read error: {}", name, error))?;
        if name.ends_with(".npy") {
            let parsed = parse_npy_bytes(&bytes)?;
            entries.push(json!({
                "name": name,
                "kind": "npy",
                "shape": parsed.shape,
                "dtype": parsed.descr,
                "fortran_order": parsed.fortran_order,
                "numel": parsed.numel,
                "preview": parsed.preview
            }));
        } else {
            entries.push(json!({
                "name": name,
                "kind": "binary",
                "size_bytes": bytes.len()
            }));
        }
    }
    Ok(json!({
        "entry_count": entries.len(),
        "entries": entries
    }))
}

fn parse_safetensors_bytes(data: &[u8]) -> Result<Value, String> {
    if data.len() < 8 {
        return Err("safetensors file is too small".to_string());
    }
    let mut len_bytes = [0_u8; 8];
    len_bytes.copy_from_slice(&data[0..8]);
    let header_len = u64::from_le_bytes(len_bytes) as usize;
    let header_start = 8usize;
    let header_end = header_start
        .checked_add(header_len)
        .ok_or_else(|| "safetensors header length overflow".to_string())?;
    if header_end > data.len() {
        return Err("safetensors header length exceeds file size".to_string());
    }
    let header = serde_json::from_slice::<Value>(&data[header_start..header_end])
        .map_err(|error| format!("safetensors header parse error: {}", error))?;
    let tensor_count = header
        .as_object()
        .map(|object| {
            object
                .keys()
                .filter(|key| key.as_str() != "__metadata__")
                .count()
        })
        .unwrap_or(0);
    Ok(json!({
        "header_len": header_len,
        "tensor_count": tensor_count,
        "header": header
    }))
}

fn parse_npy_bytes(data: &[u8]) -> Result<NpyParsed, String> {
    if data.len() < 10 {
        return Err("npy file is too small".to_string());
    }
    if &data[0..6] != b"\x93NUMPY" {
        return Err("npy magic header mismatch".to_string());
    }
    let major = data[6];
    let minor = data[7];
    let (header_start, header_len): (usize, usize) = match major {
        1 => {
            if data.len() < 10 {
                return Err("npy v1 header is truncated".to_string());
            }
            (10, u16::from_le_bytes([data[8], data[9]]) as usize)
        }
        2 | 3 => {
            if data.len() < 12 {
                return Err("npy v2/v3 header is truncated".to_string());
            }
            (
                12,
                u32::from_le_bytes([data[8], data[9], data[10], data[11]]) as usize,
            )
        }
        _ => return Err(format!("unsupported npy version {}.{}", major, minor)),
    };
    let header_end = header_start
        .checked_add(header_len)
        .ok_or_else(|| "npy header length overflow".to_string())?;
    if header_end > data.len() {
        return Err("npy header extends beyond file size".to_string());
    }
    let header = std::str::from_utf8(&data[header_start..header_end])
        .map_err(|error| format!("npy header is not utf-8: {}", error))?;
    let descr = npy_extract_string_field(header, "descr")
        .ok_or_else(|| "npy header missing 'descr'".to_string())?;
    let fortran_order = npy_extract_bool_field(header, "fortran_order")
        .ok_or_else(|| "npy header missing 'fortran_order'".to_string())?;
    let shape =
        npy_extract_shape_field(header).ok_or_else(|| "npy header missing 'shape'".to_string())?;
    let numel = if shape.is_empty() {
        1usize
    } else {
        let mut total = 1usize;
        for &dim in &shape {
            if dim <= 0 {
                return Err(format!("npy shape has non-positive dimension {}", dim));
            }
            total = total
                .checked_mul(dim as usize)
                .ok_or_else(|| "npy numel overflow".to_string())?;
        }
        total
    };
    let payload = &data[header_end..];
    let values = npy_decode_values(payload, &descr, numel)?;
    let preview = values.into_iter().take(128).collect::<Vec<_>>();
    Ok(NpyParsed {
        descr,
        fortran_order,
        shape,
        numel,
        preview,
    })
}

fn npy_extract_string_field(header: &str, key: &str) -> Option<String> {
    let pattern = format!("'{}'", key);
    let key_pos = header.find(&pattern)?;
    let rest = &header[key_pos + pattern.len()..];
    let first_quote = rest.find('\'')?;
    let value_start = first_quote + 1;
    let value_rest = &rest[value_start..];
    let end_quote = value_rest.find('\'')?;
    Some(value_rest[..end_quote].to_string())
}

fn npy_extract_bool_field(header: &str, key: &str) -> Option<bool> {
    let pattern = format!("'{}'", key);
    let key_pos = header.find(&pattern)?;
    let rest = &header[key_pos + pattern.len()..];
    if rest.contains("True") {
        Some(true)
    } else if rest.contains("False") {
        Some(false)
    } else {
        None
    }
}

fn npy_extract_shape_field(header: &str) -> Option<Vec<i64>> {
    let key = "'shape'";
    let key_pos = header.find(key)?;
    let rest = &header[key_pos + key.len()..];
    let open = rest.find('(')?;
    let close = rest[open + 1..].find(')')?;
    let inside = &rest[open + 1..open + 1 + close];
    let dims = inside
        .split(',')
        .map(|part| part.trim())
        .filter(|part| !part.is_empty())
        .map(|part| part.parse::<i64>().ok())
        .collect::<Option<Vec<_>>>()?;
    Some(dims)
}

fn npy_decode_values(payload: &[u8], descr: &str, numel: usize) -> Result<Vec<f64>, String> {
    match descr {
        "<f8" | "|f8" | "f8" => decode_f64(payload, numel),
        "<f4" | "|f4" | "f4" => decode_f32(payload, numel),
        "<i8" | "|i8" | "i8" => decode_i64(payload, numel),
        "<i4" | "|i4" | "i4" => decode_i32(payload, numel),
        "|u1" | "<u1" | "u1" => decode_u8(payload, numel),
        "|i1" | "<i1" | "i1" => decode_i8(payload, numel),
        "|b1" | "|?" | "?" => decode_bool(payload, numel),
        other => Err(format!("unsupported npy dtype '{}'", other)),
    }
}

fn decode_f64(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    let needed = numel
        .checked_mul(8)
        .ok_or_else(|| "npy payload size overflow".to_string())?;
    if payload.len() < needed {
        return Err("npy payload truncated for f64".to_string());
    }
    let mut out = Vec::with_capacity(numel);
    for i in 0..numel {
        let base = i * 8;
        let mut bytes = [0_u8; 8];
        bytes.copy_from_slice(&payload[base..base + 8]);
        out.push(f64::from_le_bytes(bytes));
    }
    Ok(out)
}

fn decode_f32(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    let needed = numel
        .checked_mul(4)
        .ok_or_else(|| "npy payload size overflow".to_string())?;
    if payload.len() < needed {
        return Err("npy payload truncated for f32".to_string());
    }
    let mut out = Vec::with_capacity(numel);
    for i in 0..numel {
        let base = i * 4;
        let mut bytes = [0_u8; 4];
        bytes.copy_from_slice(&payload[base..base + 4]);
        out.push(f32::from_le_bytes(bytes) as f64);
    }
    Ok(out)
}

fn decode_i64(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    let needed = numel
        .checked_mul(8)
        .ok_or_else(|| "npy payload size overflow".to_string())?;
    if payload.len() < needed {
        return Err("npy payload truncated for i64".to_string());
    }
    let mut out = Vec::with_capacity(numel);
    for i in 0..numel {
        let base = i * 8;
        let mut bytes = [0_u8; 8];
        bytes.copy_from_slice(&payload[base..base + 8]);
        out.push(i64::from_le_bytes(bytes) as f64);
    }
    Ok(out)
}

fn decode_i32(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    let needed = numel
        .checked_mul(4)
        .ok_or_else(|| "npy payload size overflow".to_string())?;
    if payload.len() < needed {
        return Err("npy payload truncated for i32".to_string());
    }
    let mut out = Vec::with_capacity(numel);
    for i in 0..numel {
        let base = i * 4;
        let mut bytes = [0_u8; 4];
        bytes.copy_from_slice(&payload[base..base + 4]);
        out.push(i32::from_le_bytes(bytes) as f64);
    }
    Ok(out)
}

fn decode_u8(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    if payload.len() < numel {
        return Err("npy payload truncated for u8".to_string());
    }
    Ok(payload.iter().take(numel).map(|v| *v as f64).collect())
}

fn decode_i8(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    if payload.len() < numel {
        return Err("npy payload truncated for i8".to_string());
    }
    Ok(payload
        .iter()
        .take(numel)
        .map(|v| (*v as i8) as f64)
        .collect())
}

fn decode_bool(payload: &[u8], numel: usize) -> Result<Vec<f64>, String> {
    if payload.len() < numel {
        return Err("npy payload truncated for bool".to_string());
    }
    Ok(payload
        .iter()
        .take(numel)
        .map(|v| if *v == 0 { 0.0 } else { 1.0 })
        .collect())
}

fn text_lines(bytes: &[u8]) -> Vec<String> {
    String::from_utf8_lossy(bytes)
        .lines()
        .map(|line| line.to_string())
        .collect::<Vec<_>>()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn npy_shape_and_dtype_are_parsed() {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(b"\x93NUMPY");
        bytes.push(1); // major
        bytes.push(0); // minor
        let header = "{'descr': '<f8', 'fortran_order': False, 'shape': (2, 2), }            \n";
        bytes.extend_from_slice(&(header.len() as u16).to_le_bytes());
        bytes.extend_from_slice(header.as_bytes());
        for value in [1.0_f64, 2.0, 3.0, 4.0] {
            bytes.extend_from_slice(&value.to_le_bytes());
        }

        let parsed = parse_npy_bytes(&bytes).expect("npy parse should succeed");
        assert_eq!(parsed.descr, "<f8");
        assert_eq!(parsed.shape, vec![2, 2]);
        assert_eq!(parsed.numel, 4);
        assert_eq!(parsed.preview, vec![1.0, 2.0, 3.0, 4.0]);
    }
}
