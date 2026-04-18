# ADR 0010: Ecosystem Format Compatibility

- Status: Accepted
- Classification: 2.0-foundation
- Date: 2026-04-18

## Context

Talqor 2.0 targets AI-native execution while remaining practical for teams that
already own model/data assets in the Python ecosystem.

Phase 0 requires freezing compatibility strategy so later package and tooling
work does not drift into Python-runtime dependency.

## Decision

### 1. Compatibility by formats, not syntax emulation

Talqor 2.0 prioritizes import/export compatibility for common ecosystem
artifacts and explicitly does not target full Python syntax or runtime
compatibility.

### 2. First-wave required formats

The first required compatibility wave for 2.0 includes:

- tensor/weight formats: `npy`, `npz`, `safetensors`
- model graph format: `ONNX`
- tokenizer artifacts: tokenizer JSON, vocab/merges
- tabular/dataset formats: `CSV`, `JSONL`, `Parquet`, `Arrow`

### 3. Import tooling boundary

Import/conversion flows are CLI-driven and offline-transform oriented. Talqor
must support deterministic conversion flows without requiring embedded Python as
the primary execution path.

### 4. Runtime ownership after import

Imported assets become Talqor-managed runtime/package assets with explicit
versioned metadata. Runtime loading should not depend on live Python objects.

### 5. Test and fixture policy

Each supported format requires:

- canonical fixtures checked into repository test assets;
- round-trip or golden-output validation tests;
- compatibility version notes in documentation.

### 6. Versioning principle

Compatibility is "best-effort with explicit support matrix", not "all versions
forever". Talqor docs must publish supported ranges for key formats and update
them release-by-release.

## Consequences

### Good

- Aligns with the 2.0 principle: Talqor-native execution first.
- Makes migration from Python projects practical without inheriting Python
  runtime coupling.
- Gives Workstream D and F a stable target surface.

### Costs

- Ongoing fixture maintenance and format-version testing overhead.
- Conversion edge cases will require explicit user-facing diagnostics.

## Rejected Alternatives

- "Python bridge first" compatibility strategy: rejected; conflicts with 2.0
  execution goals.
- No compatibility commitments before runtime completion: rejected; would delay
  ecosystem adoption and create late-stage API churn.
- Supporting only ONNX while ignoring data/tokenizer formats: rejected; too
  narrow for real migration workflows.

## Open Questions (deferred)

1. Packaging layout for co-shipping model, tokenizer, and preprocessing assets.
2. Whether model import should emit Talqor package templates by default.
3. Long-term support level for additional weight formats.

## References

- `docs/tech/2.0-long-term-goal.md`
- `docs/tech/2.0-ai-roadmap.md` (Phase 0, Phase 5)
- `docs/tech/2.0-execution-plan.md` (Workstream D, F)
- `docs/tech/2.0-hand-off.md` (Guardrails)
