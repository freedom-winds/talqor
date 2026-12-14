//! Runtime — C ABI functions called by compiled Talqor code.
//!
//! Per tech route S6, the runtime is lightweight and provides only
//! language-essential capabilities. These functions are registered as
//! symbols in the Cranelift JIT module.
//!
//! Phase 2: objects, collections, closures, iterators, exceptions.

use std::alloc::{alloc_zeroed, dealloc, handle_alloc_error, Layout};
use std::cell::RefCell;
use std::fmt::Write as _;
use std::mem::{align_of, size_of};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use sha1::Sha1;
use sha2::{Digest, Sha256};

#[path = "runtime_tensor.rs"]
mod runtime_tensor;
pub use runtime_tensor::*;

// ---------------------------------------------------------------------------
// Optional runtime counters (v1.4)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct RuntimeCounters {
    pub allocation_count: u64,
    pub allocation_bytes: u64,
    pub list_capacity_grows: u64,
    pub bounds_checks: u64,
    pub runtime_intrinsic_calls: u64,
    pub arc_retain_calls: u64,
    pub arc_release_calls: u64,
    pub arc_deallocations: u64,
    pub string_allocations: u64,
    pub string_bytes_copied: u64,
    pub task_allocations: u64,
    pub task_allocation_bytes: u64,
    pub task_polls: u64,
    pub task_cancellations: u64,
    pub ready_await_fast_path_hits: u64,
    pub await_ready_results: u64,
    pub await_pending_results: u64,
    pub await_error_results: u64,
    pub string_builder_grows: u64,
    pub text_sink_appends: u64,
    pub text_sink_len_reads: u64,
    pub text_sink_clears: u64,
    pub text_materializations: u64,
    pub direct_numeric_appends: u64,
    pub static_string_view_hits: u64,
    pub borrowed_slice_hits: u64,
    pub borrowed_slice_invalidations: u64,
    pub typed_container_hits: u64,
    pub typed_container_materializations: u64,
    pub fused_element_loads: u64,
    pub reserved_list_pushes: u64,
    pub region_allocations: u64,
    pub region_allocation_bytes: u64,
    pub json_literal_specialization_hits: u64,
    pub sync_shadow_clone_hits: u64,
    pub task_elisions: u64,
    pub numeric_format_temp_strings: u64,
}

static RUNTIME_COUNTERS_ENABLED: AtomicBool = AtomicBool::new(false);
#[cfg(test)]
std::thread_local! {
    // Unit tests execute runtime calls concurrently in one process. Keep the
    // opt-in bit local to the test thread so unrelated runtime tests cannot
    // contaminate an absolute counter snapshot while a counter test holds the
    // reset/snapshot lock. Production binaries retain the process-wide flag.
    static TEST_RUNTIME_COUNTERS_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
static ALLOCATION_COUNT: AtomicU64 = AtomicU64::new(0);
static ALLOCATION_BYTES: AtomicU64 = AtomicU64::new(0);
static LIST_CAPACITY_GROWS: AtomicU64 = AtomicU64::new(0);
static BOUNDS_CHECKS: AtomicU64 = AtomicU64::new(0);
static RUNTIME_INTRINSIC_CALLS: AtomicU64 = AtomicU64::new(0);
static ARC_RETAIN_CALLS: AtomicU64 = AtomicU64::new(0);
static ARC_RELEASE_CALLS: AtomicU64 = AtomicU64::new(0);
static ARC_DEALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static STRING_ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static STRING_BYTES_COPIED: AtomicU64 = AtomicU64::new(0);
static TASK_ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static TASK_ALLOCATION_BYTES: AtomicU64 = AtomicU64::new(0);
static TASK_POLLS: AtomicU64 = AtomicU64::new(0);
static TASK_CANCELLATIONS: AtomicU64 = AtomicU64::new(0);
static READY_AWAIT_FAST_PATH_HITS: AtomicU64 = AtomicU64::new(0);
static AWAIT_READY_RESULTS: AtomicU64 = AtomicU64::new(0);
static AWAIT_PENDING_RESULTS: AtomicU64 = AtomicU64::new(0);
static AWAIT_ERROR_RESULTS: AtomicU64 = AtomicU64::new(0);
static STRING_BUILDER_GROWS: AtomicU64 = AtomicU64::new(0);
static TEXT_SINK_APPENDS: AtomicU64 = AtomicU64::new(0);
static TEXT_SINK_LEN_READS: AtomicU64 = AtomicU64::new(0);
static TEXT_SINK_CLEARS: AtomicU64 = AtomicU64::new(0);
static TEXT_MATERIALIZATIONS: AtomicU64 = AtomicU64::new(0);
static DIRECT_NUMERIC_APPENDS: AtomicU64 = AtomicU64::new(0);
static STATIC_STRING_VIEW_HITS: AtomicU64 = AtomicU64::new(0);
static BORROWED_SLICE_HITS: AtomicU64 = AtomicU64::new(0);
static BORROWED_SLICE_INVALIDATIONS: AtomicU64 = AtomicU64::new(0);
static TYPED_CONTAINER_HITS: AtomicU64 = AtomicU64::new(0);
static TYPED_CONTAINER_MATERIALIZATIONS: AtomicU64 = AtomicU64::new(0);
static FUSED_ELEMENT_LOADS: AtomicU64 = AtomicU64::new(0);
static RESERVED_LIST_PUSHES: AtomicU64 = AtomicU64::new(0);
static REGION_ALLOCATIONS: AtomicU64 = AtomicU64::new(0);
static REGION_ALLOCATION_BYTES: AtomicU64 = AtomicU64::new(0);
static JSON_LITERAL_SPECIALIZATION_HITS: AtomicU64 = AtomicU64::new(0);
static SYNC_SHADOW_CLONE_HITS: AtomicU64 = AtomicU64::new(0);
static TASK_ELISIONS: AtomicU64 = AtomicU64::new(0);
static NUMERIC_FORMAT_TEMP_STRINGS: AtomicU64 = AtomicU64::new(0);

pub fn runtime_counters_set_enabled(enabled: bool) {
    RUNTIME_COUNTERS_ENABLED.store(enabled, Ordering::Relaxed);
    #[cfg(test)]
    TEST_RUNTIME_COUNTERS_ENABLED.with(|value| value.set(enabled));
}

pub fn runtime_counters_enabled() -> bool {
    #[cfg(test)]
    {
        return TEST_RUNTIME_COUNTERS_ENABLED.with(std::cell::Cell::get);
    }
    #[cfg(not(test))]
    {
        RUNTIME_COUNTERS_ENABLED.load(Ordering::Relaxed)
    }
}

pub fn runtime_counters_reset() {
    ALLOCATION_COUNT.store(0, Ordering::Relaxed);
    ALLOCATION_BYTES.store(0, Ordering::Relaxed);
    LIST_CAPACITY_GROWS.store(0, Ordering::Relaxed);
    BOUNDS_CHECKS.store(0, Ordering::Relaxed);
    RUNTIME_INTRINSIC_CALLS.store(0, Ordering::Relaxed);
    ARC_RETAIN_CALLS.store(0, Ordering::Relaxed);
    ARC_RELEASE_CALLS.store(0, Ordering::Relaxed);
    ARC_DEALLOCATIONS.store(0, Ordering::Relaxed);
    STRING_ALLOCATIONS.store(0, Ordering::Relaxed);
    STRING_BYTES_COPIED.store(0, Ordering::Relaxed);
    TASK_ALLOCATIONS.store(0, Ordering::Relaxed);
    TASK_ALLOCATION_BYTES.store(0, Ordering::Relaxed);
    TASK_POLLS.store(0, Ordering::Relaxed);
    TASK_CANCELLATIONS.store(0, Ordering::Relaxed);
    READY_AWAIT_FAST_PATH_HITS.store(0, Ordering::Relaxed);
    AWAIT_READY_RESULTS.store(0, Ordering::Relaxed);
    AWAIT_PENDING_RESULTS.store(0, Ordering::Relaxed);
    AWAIT_ERROR_RESULTS.store(0, Ordering::Relaxed);
    STRING_BUILDER_GROWS.store(0, Ordering::Relaxed);
    TEXT_SINK_APPENDS.store(0, Ordering::Relaxed);
    TEXT_SINK_LEN_READS.store(0, Ordering::Relaxed);
    TEXT_SINK_CLEARS.store(0, Ordering::Relaxed);
    TEXT_MATERIALIZATIONS.store(0, Ordering::Relaxed);
    DIRECT_NUMERIC_APPENDS.store(0, Ordering::Relaxed);
    STATIC_STRING_VIEW_HITS.store(0, Ordering::Relaxed);
    BORROWED_SLICE_HITS.store(0, Ordering::Relaxed);
    BORROWED_SLICE_INVALIDATIONS.store(0, Ordering::Relaxed);
    TYPED_CONTAINER_HITS.store(0, Ordering::Relaxed);
    TYPED_CONTAINER_MATERIALIZATIONS.store(0, Ordering::Relaxed);
    FUSED_ELEMENT_LOADS.store(0, Ordering::Relaxed);
    RESERVED_LIST_PUSHES.store(0, Ordering::Relaxed);
    REGION_ALLOCATIONS.store(0, Ordering::Relaxed);
    REGION_ALLOCATION_BYTES.store(0, Ordering::Relaxed);
    JSON_LITERAL_SPECIALIZATION_HITS.store(0, Ordering::Relaxed);
    SYNC_SHADOW_CLONE_HITS.store(0, Ordering::Relaxed);
    TASK_ELISIONS.store(0, Ordering::Relaxed);
    NUMERIC_FORMAT_TEMP_STRINGS.store(0, Ordering::Relaxed);
}

pub fn runtime_counters_snapshot() -> RuntimeCounters {
    RuntimeCounters {
        allocation_count: ALLOCATION_COUNT.load(Ordering::Relaxed),
        allocation_bytes: ALLOCATION_BYTES.load(Ordering::Relaxed),
        list_capacity_grows: LIST_CAPACITY_GROWS.load(Ordering::Relaxed),
        bounds_checks: BOUNDS_CHECKS.load(Ordering::Relaxed),
        runtime_intrinsic_calls: RUNTIME_INTRINSIC_CALLS.load(Ordering::Relaxed),
        arc_retain_calls: ARC_RETAIN_CALLS.load(Ordering::Relaxed),
        arc_release_calls: ARC_RELEASE_CALLS.load(Ordering::Relaxed),
        arc_deallocations: ARC_DEALLOCATIONS.load(Ordering::Relaxed),
        string_allocations: STRING_ALLOCATIONS.load(Ordering::Relaxed),
        string_bytes_copied: STRING_BYTES_COPIED.load(Ordering::Relaxed),
        task_allocations: TASK_ALLOCATIONS.load(Ordering::Relaxed),
        task_allocation_bytes: TASK_ALLOCATION_BYTES.load(Ordering::Relaxed),
        task_polls: TASK_POLLS.load(Ordering::Relaxed),
        task_cancellations: TASK_CANCELLATIONS.load(Ordering::Relaxed),
        ready_await_fast_path_hits: READY_AWAIT_FAST_PATH_HITS.load(Ordering::Relaxed),
        await_ready_results: AWAIT_READY_RESULTS.load(Ordering::Relaxed),
        await_pending_results: AWAIT_PENDING_RESULTS.load(Ordering::Relaxed),
        await_error_results: AWAIT_ERROR_RESULTS.load(Ordering::Relaxed),
        string_builder_grows: STRING_BUILDER_GROWS.load(Ordering::Relaxed),
        text_sink_appends: TEXT_SINK_APPENDS.load(Ordering::Relaxed),
        text_sink_len_reads: TEXT_SINK_LEN_READS.load(Ordering::Relaxed),
        text_sink_clears: TEXT_SINK_CLEARS.load(Ordering::Relaxed),
        text_materializations: TEXT_MATERIALIZATIONS.load(Ordering::Relaxed),
        direct_numeric_appends: DIRECT_NUMERIC_APPENDS.load(Ordering::Relaxed),
        static_string_view_hits: STATIC_STRING_VIEW_HITS.load(Ordering::Relaxed),
        borrowed_slice_hits: BORROWED_SLICE_HITS.load(Ordering::Relaxed),
        borrowed_slice_invalidations: BORROWED_SLICE_INVALIDATIONS.load(Ordering::Relaxed),
        typed_container_hits: TYPED_CONTAINER_HITS.load(Ordering::Relaxed),
        typed_container_materializations: TYPED_CONTAINER_MATERIALIZATIONS.load(Ordering::Relaxed),
        fused_element_loads: FUSED_ELEMENT_LOADS.load(Ordering::Relaxed),
        reserved_list_pushes: RESERVED_LIST_PUSHES.load(Ordering::Relaxed),
        region_allocations: REGION_ALLOCATIONS.load(Ordering::Relaxed),
        region_allocation_bytes: REGION_ALLOCATION_BYTES.load(Ordering::Relaxed),
        json_literal_specialization_hits: JSON_LITERAL_SPECIALIZATION_HITS.load(Ordering::Relaxed),
        sync_shadow_clone_hits: SYNC_SHADOW_CLONE_HITS.load(Ordering::Relaxed),
        task_elisions: TASK_ELISIONS.load(Ordering::Relaxed),
        numeric_format_temp_strings: NUMERIC_FORMAT_TEMP_STRINGS.load(Ordering::Relaxed),
    }
}

pub fn runtime_counters_json() -> String {
    let counters = runtime_counters_snapshot();
    serde_json::json!({
        "allocation_count": counters.allocation_count,
        "allocation_bytes": counters.allocation_bytes,
        "list_capacity_grows": counters.list_capacity_grows,
        "bounds_checks": counters.bounds_checks,
        "runtime_intrinsic_calls": counters.runtime_intrinsic_calls,
        "arc_retain_calls": counters.arc_retain_calls,
        "arc_release_calls": counters.arc_release_calls,
        "arc_deallocations": counters.arc_deallocations,
        "string_allocations": counters.string_allocations,
        "string_bytes_copied": counters.string_bytes_copied,
        "task_allocations": counters.task_allocations,
        "task_allocation_bytes": counters.task_allocation_bytes,
        "task_polls": counters.task_polls,
        "task_cancellations": counters.task_cancellations,
        "ready_await_fast_path_hits": counters.ready_await_fast_path_hits,
        "await_ready_results": counters.await_ready_results,
        "await_pending_results": counters.await_pending_results,
        "await_error_results": counters.await_error_results,
        "string_builder_grows": counters.string_builder_grows,
        "text_sink_appends": counters.text_sink_appends,
        "text_sink_len_reads": counters.text_sink_len_reads,
        "text_sink_clears": counters.text_sink_clears,
        "text_materializations": counters.text_materializations,
        "direct_numeric_appends": counters.direct_numeric_appends,
        "static_string_view_hits": counters.static_string_view_hits,
        "borrowed_slice_hits": counters.borrowed_slice_hits,
        "borrowed_slice_invalidations": counters.borrowed_slice_invalidations,
        "typed_container_hits": counters.typed_container_hits,
        "typed_container_materializations": counters.typed_container_materializations,
        "fused_element_loads": counters.fused_element_loads,
        "reserved_list_pushes": counters.reserved_list_pushes,
        "region_allocations": counters.region_allocations,
        "region_allocation_bytes": counters.region_allocation_bytes,
        "json_literal_specialization_hits": counters.json_literal_specialization_hits,
        "sync_shadow_clone_hits": counters.sync_shadow_clone_hits,
        "task_elisions": counters.task_elisions,
        "numeric_format_temp_strings": counters.numeric_format_temp_strings,
        "text_sink_direct_byte_appends": counters.string_bytes_copied,
        "text_sink_heap_materializations": counters.text_materializations,
        "text_sink_capacity_growths": counters.string_builder_grows,
        "text_sink_terminal_users": counters.text_materializations,
        "typed_buffer_allocations": counters.typed_container_hits,
        "typed_buffer_stores": counters.reserved_list_pushes,
        "generic_list_materializations": counters.typed_container_materializations,
        "typed_buffer_escape_fallbacks": counters.borrowed_slice_invalidations,
        "raw_slice_loads": counters.borrowed_slice_hits,
        "typed_buffer_loads": counters.typed_container_hits,
        "fused_unchecked_loads": counters.fused_element_loads,
        "runtime_element_load_fallbacks": counters.runtime_intrinsic_calls.saturating_sub(counters.borrowed_slice_hits + counters.fused_element_loads),
        "sync_shadow_inlined_calls": counters.sync_shadow_clone_hits,
        "ready_chain_direct_exprs": counters.task_elisions,
        "pending_runtime_preserved": counters.await_pending_results,
    })
    .to_string()
}

#[no_mangle]
pub extern "C" fn talqor_runtime_counters_enable(enabled: i64) {
    runtime_counters_set_enabled(enabled != 0);
}

#[no_mangle]
pub extern "C" fn talqor_runtime_counters_reset() {
    runtime_counters_reset();
}

fn counter_add(counter: &AtomicU64, amount: u64) {
    if runtime_counters_enabled() {
        counter.fetch_add(amount, Ordering::Relaxed);
    }
}

fn counter_inc(counter: &AtomicU64) {
    counter_add(counter, 1);
}

fn note_arc_deallocation() {
    counter_inc(&ARC_DEALLOCATIONS);
}

fn note_allocation(bytes: usize) {
    if runtime_counters_enabled() {
        ALLOCATION_COUNT.fetch_add(1, Ordering::Relaxed);
        ALLOCATION_BYTES.fetch_add(bytes as u64, Ordering::Relaxed);
    }
}

fn note_string_allocation(bytes: usize) {
    if runtime_counters_enabled() {
        STRING_ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        note_allocation(size_of::<String>() + bytes);
    }
}

fn note_task_allocation(bytes: usize) {
    if runtime_counters_enabled() {
        TASK_ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        TASK_ALLOCATION_BYTES.fetch_add(bytes as u64, Ordering::Relaxed);
        note_allocation(bytes);
    }
}

// ---------------------------------------------------------------------------
// Type tags for heterogeneous storage (collections, closures)
// ---------------------------------------------------------------------------

pub const TAG_INT: i64 = 0;
pub const TAG_FLOAT: i64 = 1;
pub const TAG_BOOL: i64 = 2;
pub const TAG_STRING: i64 = 3;
pub const TAG_NONE: i64 = 4;
pub const TAG_OBJECT: i64 = 5;
pub const TAG_LIST: i64 = 6;
pub const TAG_TUPLE: i64 = 7;
pub const TAG_DICT: i64 = 8;
pub const TAG_VECTOR: i64 = 9;
pub const TAG_CLOSURE: i64 = 10;
pub const TAG_ITERATOR: i64 = 11;
pub const TAG_TASK: i64 = 12;
pub const TAG_PYOBJECT: i64 = 13;
pub const TAG_TENSOR: i64 = 14;

/// ARC-managed string allocation. The pointer exposed through the runtime ABI
/// always addresses this header; generated code must not assume a Rust
/// `String` starts at the returned address.
#[repr(C)]
pub struct TalqorString {
    // Keep the payload first for compatibility with existing runtime helpers
    // that borrow the pointer as `*const String`. The allocation itself is a
    // TalqorString and ARC uses the complete header.
    pub value: String,
    pub ref_count: i64,
}

pub const IMMORTAL_STRING_REFCOUNT: i64 = i64::MAX;

// Task status codes — match ADR 0003 and codegen expectations.
// Exposed to generated code as i64 for a uniform Cranelift signature.
pub const TASK_PENDING: i64 = 0;
pub const TASK_READY: i64 = 1;
pub const TASK_ERROR: i64 = 2;

fn string_ptr(text: impl Into<String>) -> i64 {
    let text = text.into();
    note_string_allocation(text.len());
    Box::into_raw(Box::new(TalqorString {
        value: text,
        ref_count: 1,
    })) as i64
}

#[inline]
unsafe fn string_ref<'a>(ptr: i64) -> &'a String {
    &(*(ptr as *const TalqorString)).value
}

fn clone_string(ptr: i64) -> String {
    if ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(ptr) }.clone()
    }
}

fn raise_runtime_error(message: impl Into<String>) {
    let msg_ptr = string_ptr(message.into());
    talqor_raise(msg_ptr);
    talqor_arc_release(TAG_STRING, msg_ptr);
}

fn digest_hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let high = byte >> 4;
        let low = byte & 0x0f;
        text.push(match high {
            0..=9 => (b'0' + high) as char,
            _ => (b'a' + (high - 10)) as char,
        });
        text.push(match low {
            0..=9 => (b'0' + low) as char,
            _ => (b'a' + (low - 10)) as char,
        });
    }
    text
}

fn json_to_tagged(value: &serde_json::Value) -> (i64, i64) {
    match value {
        serde_json::Value::Null => (TAG_NONE, 0),
        serde_json::Value::Bool(v) => (TAG_BOOL, if *v { 1 } else { 0 }),
        serde_json::Value::Number(v) => {
            if let Some(int_value) = v.as_i64() {
                (TAG_INT, int_value)
            } else if let Some(float_value) = v.as_f64() {
                (TAG_FLOAT, float_value.to_bits() as i64)
            } else {
                (TAG_NONE, 0)
            }
        }
        serde_json::Value::String(v) => (TAG_STRING, string_ptr(v.clone())),
        serde_json::Value::Array(items) => {
            let list_ptr = talqor_list_new();
            for item in items {
                let (tag, data) = json_to_tagged(item);
                talqor_list_push(list_ptr, tag, data);
                talqor_arc_release(tag, data);
            }
            (TAG_LIST, list_ptr)
        }
        serde_json::Value::Object(entries) => {
            let dict_ptr = talqor_dict_new();
            for (key, item) in entries {
                let key_ptr = string_ptr(key.clone());
                let (tag, data) = json_to_tagged(item);
                talqor_dict_set(dict_ptr, key_ptr, tag, data);
                talqor_arc_release(TAG_STRING, key_ptr);
                talqor_arc_release(tag, data);
            }
            (TAG_DICT, dict_ptr)
        }
    }
}

fn tagged_to_json(tag: i64, data: i64) -> serde_json::Value {
    match tag {
        TAG_NONE => serde_json::Value::Null,
        TAG_BOOL => serde_json::Value::Bool(data != 0),
        TAG_INT => serde_json::Value::Number(serde_json::Number::from(data)),
        TAG_FLOAT => serde_json::Number::from_f64(f64::from_bits(data as u64))
            .map(serde_json::Value::Number)
            .unwrap_or(serde_json::Value::Null),
        TAG_STRING => serde_json::Value::String(clone_string(data)),
        TAG_LIST => {
            if data == 0 {
                return serde_json::Value::Array(Vec::new());
            }
            let list = unsafe { &*(data as *const TalqorList) };
            let mut values = Vec::with_capacity(list.data.len());
            for index in 0..list.data.len() {
                values.push(tagged_to_json(list.tags[index], list.data[index]));
            }
            serde_json::Value::Array(values)
        }
        TAG_DICT => {
            let mut map = serde_json::Map::new();
            if data == 0 {
                return serde_json::Value::Object(map);
            }
            let dict = unsafe { &*(data as *const TalqorDict) };
            for index in 0..dict.keys.len() {
                map.insert(
                    dict.keys[index].clone(),
                    tagged_to_json(dict.value_tags[index], dict.value_data[index]),
                );
            }
            serde_json::Value::Object(map)
        }
        _ => serde_json::Value::Null,
    }
}

fn list_number_to_f64(list: &TalqorList, index: usize) -> f64 {
    match list.tags.get(index).copied().unwrap_or(TAG_NONE) {
        TAG_INT => list.data.get(index).copied().unwrap_or(0) as f64,
        TAG_FLOAT => f64::from_bits(list.data.get(index).copied().unwrap_or(0) as u64),
        TAG_BOOL => {
            if list.data.get(index).copied().unwrap_or(0) != 0 {
                1.0
            } else {
                0.0
            }
        }
        _ => 0.0,
    }
}

// ---------------------------------------------------------------------------
// Object model — fixed-offset #[repr(C)] classes and boxed structures (ADR 0013)
// ---------------------------------------------------------------------------

/// Type metadata flags stored in `TalqorTypeMeta::flags`.
pub const META_IS_STRUCTURE: i64 = 1 << 0;
pub const META_HAS_DYNAMIC_TAGS: i64 = 1 << 1;
pub const META_NO_ARC_SLOTS: i64 = 1 << 2;
pub const META_MAY_CYCLE: i64 = 1 << 3;

/// Sentinel static slot tags for 2-slot `TyKind::Any` / `ScalarNullable` fields:
/// `SLOT_TAG_DYNAMIC_PAYLOAD` sits at `slot_idx` and its runtime `TAG_*` sits at `slot_idx + 1`.
pub const SLOT_TAG_DYNAMIC_PAYLOAD: i64 = -1;
pub const SLOT_TAG_DYNAMIC_TAG: i64 = -2;

#[inline]
pub const fn is_arc_tag(tag: i64) -> bool {
    matches!(
        tag,
        TAG_STRING
            | TAG_OBJECT
            | TAG_LIST
            | TAG_TUPLE
            | TAG_DICT
            | TAG_VECTOR
            | TAG_CLOSURE
            | TAG_ITERATOR
            | TAG_TASK
            | TAG_PYOBJECT
            | TAG_TENSOR
    )
}

/// Static (or inline dynamic) class/struct layout & vtable descriptor pointed to
/// by `TalqorObjectHeader::vtable_ptr`.
///
/// Memory layout (`32` bytes header + trailing `slot_tags: [i64; num_slots]` when `!META_HAS_DYNAMIC_TAGS`):
/// - `+0`:  `type_id: i64`
/// - `+8`:  `num_slots: i64`
/// - `+16`: `flags: i64`
/// - `+24`: `vtable_len: i64`
/// - `+32`: `slot_tags: [i64; num_slots]`
#[repr(C)]
pub struct TalqorTypeMeta {
    pub type_id: i64,
    pub num_slots: i64,
    pub flags: i64,
    pub vtable_len: i64,
}

/// Unified contiguous `#[repr(C)]` heap object header for all `TAG_OBJECT` values.
///
/// Memory layout:
/// - `+0`:  `ref_count: i64`
/// - `+8`:  `type_id: i64`
/// - `+16`: `vtable_ptr: i64` (`*const TalqorTypeMeta`)
/// - `+24 .. +(24 + 8 * num_slots)`: inline 8-byte payload slots (`i64` / `f64` bits / pointer)
///
/// When `META_HAS_DYNAMIC_TAGS != 0` (`talqor_obj_new` / `talqor_struct_new`):
/// - `+(24 + 8 * num_slots) .. +(24 + 16 * num_slots)`: mutable `dynamic_tags: [i64; num_slots]` (initialized to `TAG_NONE`)
/// - `+(24 + 16 * num_slots) .. +(56 + 16 * num_slots)`: inline `TalqorTypeMeta`
#[repr(C)]
pub struct TalqorObjectHeader {
    pub ref_count: i64,
    pub type_id: i64,
    pub vtable_ptr: i64,
}

pub type TalqorObject = TalqorObjectHeader;

pub const TALQOR_OBJ_HEADER_BYTES: usize = size_of::<TalqorObjectHeader>();
pub const TALQOR_TYPE_META_HEADER_BYTES: usize = size_of::<TalqorTypeMeta>();

#[inline]
unsafe fn obj_meta<'a>(ptr: i64) -> (&'a TalqorObjectHeader, &'a TalqorTypeMeta) {
    let header = &*(ptr as *const TalqorObjectHeader);
    let meta = &*(header.vtable_ptr as *const TalqorTypeMeta);
    (header, meta)
}

#[inline]
unsafe fn meta_static_tags_ptr(meta: *const TalqorTypeMeta) -> *const i64 {
    (meta as *const u8).add(TALQOR_TYPE_META_HEADER_BYTES) as *const i64
}

#[inline]
unsafe fn obj_slots_ptr(ptr: i64) -> *const i64 {
    (ptr as *const u8).add(TALQOR_OBJ_HEADER_BYTES) as *const i64
}

#[inline]
unsafe fn obj_slots_mut_ptr(ptr: i64) -> *mut i64 {
    (ptr as *mut u8).add(TALQOR_OBJ_HEADER_BYTES) as *mut i64
}

#[inline]
unsafe fn obj_dynamic_tags_mut_ptr(ptr: i64, num_slots: usize) -> *mut i64 {
    obj_slots_mut_ptr(ptr).add(num_slots)
}

#[inline]
unsafe fn obj_slot_effective_tag(
    vals_ptr: *const i64,
    meta: &TalqorTypeMeta,
    num_slots: usize,
    idx: usize,
) -> i64 {
    if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
        *vals_ptr.add(num_slots + idx)
    } else {
        let static_tag = *meta_static_tags_ptr(meta as *const TalqorTypeMeta).add(idx);
        if static_tag == SLOT_TAG_DYNAMIC_PAYLOAD {
            if idx + 1 < num_slots {
                *vals_ptr.add(idx + 1)
            } else {
                TAG_NONE
            }
        } else if static_tag == SLOT_TAG_DYNAMIC_TAG {
            TAG_INT
        } else {
            static_tag
        }
    }
}

#[inline]
fn fixed_object_layout(num_slots: usize) -> Layout {
    let total_bytes = num_slots
        .checked_mul(size_of::<i64>())
        .and_then(|s| s.checked_add(TALQOR_OBJ_HEADER_BYTES))
        .expect("fixed object size overflow");
    Layout::from_size_align(total_bytes, align_of::<i64>()).expect("valid fixed object layout")
}

#[inline]
fn dynamic_object_layout(num_slots: usize) -> (Layout, usize) {
    let meta_offset = num_slots
        .checked_mul(size_of::<i64>() * 2)
        .and_then(|s| s.checked_add(TALQOR_OBJ_HEADER_BYTES))
        .expect("dynamic object size overflow");
    let total_bytes = meta_offset
        .checked_add(TALQOR_TYPE_META_HEADER_BYTES)
        .expect("dynamic object meta overflow");
    let layout =
        Layout::from_size_align(total_bytes, align_of::<i64>()).expect("valid dynamic object layout");
    (layout, meta_offset)
}

#[no_mangle]
pub extern "C" fn talqor_null_obj_error() {
    raise_runtime_error("null object dereference");
}

#[no_mangle]
pub extern "C" fn talqor_obj_alloc_meta(meta_ptr: i64) -> i64 {
    if meta_ptr == 0 {
        raise_runtime_error("null type metadata");
        return 0;
    }
    let meta = unsafe { &*(meta_ptr as *const TalqorTypeMeta) };
    let num_slots = meta.num_slots.max(0) as usize;
    let layout = fixed_object_layout(num_slots);
    note_allocation(layout.size());
    let raw = unsafe { alloc_zeroed(layout) };
    if raw.is_null() {
        handle_alloc_error(layout);
    }
    let header = raw as *mut TalqorObjectHeader;
    unsafe {
        (*header).ref_count = 1;
        (*header).type_id = meta.type_id;
        (*header).vtable_ptr = meta_ptr;
    }
    raw as i64
}

fn alloc_dynamic_tagged_object(class_id: i64, num_fields: i64, is_structure: bool) -> i64 {
    let num_slots = num_fields.max(0) as usize;
    let (layout, meta_offset) = dynamic_object_layout(num_slots);
    note_allocation(layout.size());
    let raw = unsafe { alloc_zeroed(layout) };
    if raw.is_null() {
        handle_alloc_error(layout);
    }
    unsafe {
        let inline_meta = raw.add(meta_offset) as *mut TalqorTypeMeta;
        (*inline_meta).type_id = class_id;
        (*inline_meta).num_slots = num_slots as i64;
        (*inline_meta).flags =
            META_HAS_DYNAMIC_TAGS | if is_structure { META_IS_STRUCTURE } else { 0 };
        (*inline_meta).vtable_len = 0;

        let header = raw as *mut TalqorObjectHeader;
        (*header).ref_count = 1;
        (*header).type_id = class_id;
        (*header).vtable_ptr = inline_meta as i64;

        if num_slots > 0 {
            let tags_ptr = obj_dynamic_tags_mut_ptr(raw as i64, num_slots);
            std::slice::from_raw_parts_mut(tags_ptr, num_slots).fill(TAG_NONE);
        }
    }
    raw as i64
}

#[no_mangle]
pub extern "C" fn talqor_obj_new(class_id: i64, num_fields: i64) -> i64 {
    alloc_dynamic_tagged_object(class_id, num_fields, false)
}

#[no_mangle]
pub extern "C" fn talqor_struct_new(class_id: i64, num_fields: i64) -> i64 {
    alloc_dynamic_tagged_object(class_id, num_fields, true)
}

#[no_mangle]
pub extern "C" fn talqor_struct_box_meta(src_stack_ptr: i64, meta_ptr: i64) -> i64 {
    if src_stack_ptr == 0 || meta_ptr == 0 {
        raise_runtime_error("null struct dereference");
        return 0;
    }
    let box_ptr = talqor_obj_alloc_meta(meta_ptr);
    if box_ptr == 0 {
        return 0;
    }
    unsafe {
        let meta = &*(meta_ptr as *const TalqorTypeMeta);
        let num_slots = meta.num_slots.max(0) as usize;
        if num_slots > 0 {
            let src_words = src_stack_ptr as *const i64;
            let dst_words = obj_slots_mut_ptr(box_ptr);
            std::ptr::copy_nonoverlapping(src_words, dst_words, num_slots);
            if (meta.flags & META_NO_ARC_SLOTS) == 0 && (meta.flags & META_HAS_DYNAMIC_TAGS) == 0 {
                let static_tags = meta_static_tags_ptr(meta_ptr as *const TalqorTypeMeta);
                for i in 0..num_slots {
                    let st = *static_tags.add(i);
                    let val = *src_words.add(i);
                    if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                        if val != 0 && i + 1 < num_slots {
                            let rt_tag = *src_words.add(i + 1);
                            if is_arc_tag(rt_tag) {
                                talqor_arc_retain(rt_tag, val);
                            }
                        }
                    } else if val != 0 && is_arc_tag(st) {
                        talqor_arc_retain(st, val);
                    }
                }
            }
        }
    }
    box_ptr
}

#[no_mangle]
pub extern "C" fn talqor_struct_unbox_meta(dst_stack_ptr: i64, box_ptr: i64, meta_ptr: i64) {
    if dst_stack_ptr == 0 || box_ptr == 0 || meta_ptr == 0 {
        raise_runtime_error("null struct dereference");
        return;
    }
    unsafe {
        let meta = &*(meta_ptr as *const TalqorTypeMeta);
        let num_slots = meta.num_slots.max(0) as usize;
        if num_slots == 0 {
            return;
        }
        let src_words = obj_slots_ptr(box_ptr);
        let dst_words = dst_stack_ptr as *mut i64;
        if (meta.flags & META_NO_ARC_SLOTS) != 0 || (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
            if src_words != dst_words as *const i64 {
                std::ptr::copy(src_words, dst_words, num_slots);
            }
            return;
        }
        let static_tags = meta_static_tags_ptr(meta_ptr as *const TalqorTypeMeta);
        let mut i = 0;
        while i < num_slots {
            let st = *static_tags.add(i);
            if st == SLOT_TAG_DYNAMIC_PAYLOAD && i + 1 < num_slots {
                let new_val = *src_words.add(i);
                let new_tag = *src_words.add(i + 1);
                if new_val != 0 && is_arc_tag(new_tag) {
                    talqor_arc_retain(new_tag, new_val);
                }
                let old_val = *dst_words.add(i);
                let old_tag = *dst_words.add(i + 1);
                *dst_words.add(i) = new_val;
                *dst_words.add(i + 1) = new_tag;
                if old_val != 0 && is_arc_tag(old_tag) {
                    talqor_arc_release(old_tag, old_val);
                }
                i += 2;
                continue;
            }
            let new_val = *src_words.add(i);
            if is_arc_tag(st) {
                if new_val != 0 {
                    talqor_arc_retain(st, new_val);
                }
                let old_val = *dst_words.add(i);
                *dst_words.add(i) = new_val;
                if old_val != 0 {
                    talqor_arc_release(st, old_val);
                }
            } else {
                *dst_words.add(i) = new_val;
            }
            i += 1;
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_get(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return 0;
    }
    if idx < 0 {
        return 0;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_ptr(ptr);
            let value = *vals.add(i);
            let tag = obj_slot_effective_tag(vals, meta, num_slots, i);
            if value != 0 && is_arc_tag(tag) {
                talqor_arc_retain(tag, value);
            }
            value
        } else {
            0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_get_f64(ptr: i64, idx: i64) -> f64 {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return 0.0;
    }
    if idx < 0 {
        return 0.0;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            f64::from_bits((*obj_slots_ptr(ptr).add(i)) as u64)
        } else {
            0.0
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_get_tag(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return TAG_NONE;
    }
    if idx < 0 {
        return TAG_NONE;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            obj_slot_effective_tag(obj_slots_ptr(ptr), meta, num_slots, i)
        } else {
            TAG_NONE
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_set(ptr: i64, idx: i64, val: i64) {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return;
    }
    if idx < 0 {
        return;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_mut_ptr(ptr);
            let old_val = *vals.add(i);
            let old_tag = obj_slot_effective_tag(vals as *const i64, meta, num_slots, i);
            if old_val != 0 && is_arc_tag(old_tag) {
                talqor_arc_release(old_tag, old_val);
            }
            *vals.add(i) = val;
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_set_f64(ptr: i64, idx: i64, val: f64) {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return;
    }
    if idx < 0 {
        return;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_mut_ptr(ptr);
            let old_val = *vals.add(i);
            let old_tag = obj_slot_effective_tag(vals as *const i64, meta, num_slots, i);
            if old_val != 0 && is_arc_tag(old_tag) {
                talqor_arc_release(old_tag, old_val);
            }
            *vals.add(i) = val.to_bits() as i64;
            if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                *obj_dynamic_tags_mut_ptr(ptr, num_slots).add(i) = TAG_FLOAT;
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_set_tag(ptr: i64, idx: i64, tag: i64) {
    if ptr == 0 {
        raise_runtime_error("null object dereference");
        return;
    }
    if idx < 0 {
        return;
    }
    unsafe {
        let (_, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let i = idx as usize;
        if i < num_slots {
            let vals = obj_slots_mut_ptr(ptr);
            let cur = *vals.add(i);
            if cur != 0 && is_arc_tag(tag) {
                talqor_arc_retain(tag, cur);
            }
            if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
                *obj_dynamic_tags_mut_ptr(ptr, num_slots).add(i) = tag;
            } else {
                let st = *meta_static_tags_ptr(meta as *const TalqorTypeMeta).add(i);
                if st == SLOT_TAG_DYNAMIC_PAYLOAD && i + 1 < num_slots {
                    *vals.add(i + 1) = tag;
                }
            }
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_obj_clone(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    unsafe {
        let (header, meta) = obj_meta(ptr);
        let num_slots = meta.num_slots.max(0) as usize;
        let src_vals = obj_slots_ptr(ptr);
        for i in 0..num_slots {
            let val = *src_vals.add(i);
            if val != 0 {
                let tag = obj_slot_effective_tag(src_vals, meta, num_slots, i);
                if is_arc_tag(tag) {
                    talqor_arc_retain(tag, val);
                }
            }
        }
        if (meta.flags & META_HAS_DYNAMIC_TAGS) != 0 {
            let is_structure = (meta.flags & META_IS_STRUCTURE) != 0;
            let clone = alloc_dynamic_tagged_object(header.type_id, num_slots as i64, is_structure);
            if num_slots > 0 {
                std::ptr::copy_nonoverlapping(src_vals, obj_slots_mut_ptr(clone), num_slots * 2);
            }
            clone
        } else {
            let clone = talqor_obj_alloc_meta(header.vtable_ptr);
            if num_slots > 0 {
                std::ptr::copy_nonoverlapping(src_vals, obj_slots_mut_ptr(clone), num_slots);
            }
            clone
        }
    }
}

// ---------------------------------------------------------------------------
// Fixed-offset object / stack-struct runtime intrinsic fallbacks
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_alloc_fixed(type_id: i64, num_slots: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_obj_new(type_id, num_slots)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_struct_stack_alloc(
    _slot_id: i64,
    type_id: i64,
    byte_size: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let num_slots = ((byte_size.max(8) + 7) / 8).max(1);
    let box_ptr = talqor_struct_new(type_id, num_slots);
    box_ptr + (TALQOR_OBJ_HEADER_BYTES as i64)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_load_i64(
    base_ptr: i64,
    byte_offset: i64,
    check_null: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 && check_null != 0 {
        talqor_null_obj_error();
        return 0;
    }
    if base_ptr == 0 {
        return 0;
    }
    unsafe {
        let addr = (base_ptr as *const u8).offset(byte_offset as isize) as *const i64;
        addr.read_unaligned()
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_load_f64(
    base_ptr: i64,
    byte_offset: i64,
    check_null: i64,
) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 && check_null != 0 {
        talqor_null_obj_error();
        return 0.0;
    }
    if base_ptr == 0 {
        return 0.0;
    }
    unsafe {
        let addr = (base_ptr as *const u8).offset(byte_offset as isize) as *const f64;
        addr.read_unaligned()
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_store_i64(
    base_ptr: i64,
    byte_offset: i64,
    val: i64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    unsafe {
        let addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut i64;
        addr.write_unaligned(val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_mem_store_f64(
    base_ptr: i64,
    byte_offset: i64,
    val: f64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    unsafe {
        let addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut f64;
        addr.write_unaligned(val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_load_ptr(
    base_ptr: i64,
    byte_offset: i64,
    tag: i64,
    check_null: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return 0;
    }
    unsafe {
        let addr = (base_ptr as *const u8).offset(byte_offset as isize) as *const i64;
        let val = addr.read_unaligned();
        if val != 0 && is_arc_tag(tag) {
            talqor_arc_retain(tag, val);
        }
        val
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_obj_store_ptr(
    base_ptr: i64,
    byte_offset: i64,
    tag: i64,
    new_ptr: i64,
    retain_new: i64,
    check_null: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if base_ptr == 0 {
        if check_null != 0 {
            talqor_null_obj_error();
        }
        return;
    }
    if retain_new != 0 && new_ptr != 0 && is_arc_tag(tag) {
        talqor_arc_retain(tag, new_ptr);
    }
    unsafe {
        let addr = (base_ptr as *mut u8).offset(byte_offset as isize) as *mut i64;
        let old = addr.read_unaligned();
        addr.write_unaligned(new_ptr);
        if old != 0 && is_arc_tag(tag) {
            talqor_arc_release(tag, old);
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_struct_box(_src_stack_ptr: i64, _type_id: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    raise_runtime_error("unlowered struct_box/unbox intrinsic fallback");
    0
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_struct_unbox(
    _dst_stack_ptr: i64,
    _box_ptr: i64,
    _type_id: i64,
) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    raise_runtime_error("unlowered struct_box/unbox intrinsic fallback");
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_ptr_offset(base_ptr: i64, byte_offset: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    base_ptr.wrapping_add(byte_offset)
}

// ---------------------------------------------------------------------------
// List
// ---------------------------------------------------------------------------

#[repr(C)]
pub struct TalqorList {
    pub ref_count: i64,
    pub len: i64,
    pub data_ptr: *const i64,
    pub tags: Vec<i64>,
    pub data: Vec<i64>,
}

fn talqor_list_sync_header(list: &mut TalqorList) {
    list.len = list.data.len() as i64;
    list.data_ptr = list.data.as_ptr();
}

#[no_mangle]
pub extern "C" fn talqor_list_new() -> i64 {
    note_allocation(size_of::<TalqorList>());
    let list = Box::new(TalqorList {
        ref_count: 1,
        len: 0,
        data_ptr: std::ptr::null(),
        tags: Vec::new(),
        data: Vec::new(),
    });
    Box::into_raw(list) as i64
}

#[no_mangle]
pub extern "C" fn talqor_list_with_capacity(capacity: i64) -> i64 {
    let cap = capacity.max(0) as usize;
    note_allocation(size_of::<TalqorList>() + cap * size_of::<i64>() * 2);
    let data = Vec::with_capacity(cap);
    let list = Box::new(TalqorList {
        ref_count: 1,
        len: 0,
        data_ptr: data.as_ptr(),
        tags: Vec::with_capacity(cap),
        data,
    });
    Box::into_raw(list) as i64
}

#[no_mangle]
pub extern "C" fn talqor_list_push(ptr: i64, tag: i64, data: i64) {
    if ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    talqor_arc_retain(tag, data);
    let before = list.data.capacity();
    list.tags.push(tag);
    list.data.push(data);
    talqor_list_sync_header(list);
    if list.data.capacity() > before {
        counter_inc(&LIST_CAPACITY_GROWS);
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_push_f64(ptr: i64, val: f64) {
    if ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    let before = list.data.capacity();
    list.tags.push(TAG_FLOAT);
    list.data.push(val.to_bits() as i64);
    talqor_list_sync_header(list);
    if list.data.capacity() > before {
        counter_inc(&LIST_CAPACITY_GROWS);
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    list.len
}

#[no_mangle]
pub extern "C" fn talqor_list_get_tag(ptr: i64, idx: i64) -> i64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return TAG_NONE;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let len = list.data.len() as i64;
    let i = if idx < 0 {
        (len + idx) as usize
    } else {
        idx as usize
    };
    if i < list.tags.len() {
        list.tags[i]
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_get_data(ptr: i64, idx: i64) -> i64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let len = list.data.len() as i64;
    let i = if idx < 0 {
        (len + idx) as usize
    } else {
        idx as usize
    };
    if i < list.data.len() {
        let value = list.data[i];
        talqor_arc_retain(list.tags[i], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_get_data_f64(ptr: i64, idx: i64) -> f64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return 0.0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let len = list.data.len() as i64;
    let i = if idx < 0 {
        (len + idx) as usize
    } else {
        idx as usize
    };
    if i < list.data.len() {
        f64::from_bits(list.data[i] as u64)
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_set(ptr: i64, idx: i64, tag: i64, data: i64) {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    let len = list.data.len() as i64;
    let i = if idx < 0 {
        (len + idx) as usize
    } else {
        idx as usize
    };
    if i < list.data.len() {
        talqor_arc_retain(tag, data);
        talqor_arc_release(list.tags[i], list.data[i]);
        list.tags[i] = tag;
        list.data[i] = data;
    }
}

#[no_mangle]
pub extern "C" fn talqor_list_set_f64(ptr: i64, idx: i64, val: f64) {
    talqor_list_set(ptr, idx, TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_list_slice(ptr: i64, start: i64, end: i64) -> i64 {
    if ptr == 0 {
        return talqor_list_new();
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let raw_len = list.data.len().min(list.tags.len());
    let len = raw_len as i64;
    let s = if start < 0 {
        len.saturating_add(start).clamp(0, len) as usize
    } else {
        start.min(len) as usize
    };
    let e = if end < 0 {
        len.saturating_add(end).clamp(0, len) as usize
    } else {
        end.min(len) as usize
    }
    .max(s);
    let data = list.data[s..e].to_vec();
    for (&tag, &value) in list.tags[s..e].iter().zip(&data) {
        talqor_arc_retain(tag, value);
    }
    let result = Box::new(TalqorList {
        ref_count: 1,
        len: (e - s) as i64,
        data_ptr: data.as_ptr(),
        tags: list.tags[s..e].to_vec(),
        data,
    });
    note_allocation(size_of::<TalqorList>() + (e - s) * size_of::<i64>() * 2);
    Box::into_raw(result) as i64
}

// ---------------------------------------------------------------------------
// Tuple
// ---------------------------------------------------------------------------

pub struct TalqorTuple {
    pub ref_count: i64,
    pub tags: Vec<i64>,
    pub data: Vec<i64>,
}

#[no_mangle]
pub extern "C" fn talqor_tuple_new(size: i64) -> i64 {
    let len = size.max(0) as usize;
    note_allocation(size_of::<TalqorTuple>() + len * size_of::<i64>() * 2);
    let tup = Box::new(TalqorTuple {
        ref_count: 1,
        tags: vec![TAG_NONE; len],
        data: vec![0; len],
    });
    Box::into_raw(tup) as i64
}

#[no_mangle]
pub extern "C" fn talqor_tuple_set(ptr: i64, idx: i64, tag: i64, data: i64) {
    if ptr == 0 {
        return;
    }
    let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
    let i = idx as usize;
    if i < tup.data.len() {
        talqor_arc_retain(tag, data);
        talqor_arc_release(tup.tags[i], tup.data[i]);
        tup.tags[i] = tag;
        tup.data[i] = data;
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_set_f64(ptr: i64, idx: i64, val: f64) {
    if ptr == 0 {
        return;
    }
    let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
    let i = idx as usize;
    if i < tup.data.len() {
        tup.tags[i] = TAG_FLOAT;
        tup.data[i] = val.to_bits() as i64;
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_get_tag(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        return TAG_NONE;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    let i = idx as usize;
    if i < tup.tags.len() {
        tup.tags[i]
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_get_data(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    let i = idx as usize;
    if i < tup.data.len() {
        let value = tup.data[i];
        talqor_arc_retain(tup.tags[i], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_get_data_f64(ptr: i64, idx: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    let i = idx as usize;
    if i < tup.data.len() {
        f64::from_bits(tup.data[i] as u64)
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_tuple_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    tup.data.len() as i64
}

// ---------------------------------------------------------------------------
// Dict
// ---------------------------------------------------------------------------

pub struct TalqorDict {
    pub ref_count: i64,
    pub keys: Vec<String>,
    pub value_tags: Vec<i64>,
    pub value_data: Vec<i64>,
}

#[no_mangle]
pub extern "C" fn talqor_dict_new() -> i64 {
    note_allocation(size_of::<TalqorDict>());
    let dict = Box::new(TalqorDict {
        ref_count: 1,
        keys: Vec::new(),
        value_tags: Vec::new(),
        value_data: Vec::new(),
    });
    Box::into_raw(dict) as i64
}

#[no_mangle]
pub extern "C" fn talqor_dict_set(ptr: i64, key_ptr: i64, tag: i64, data: i64) {
    if ptr == 0 {
        return;
    }
    let dict = unsafe { &mut *(ptr as *mut TalqorDict) };
    let key = if key_ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(key_ptr) }.clone()
    };
    // Check if key already exists
    if let Some(pos) = dict.keys.iter().position(|k| k == &key) {
        talqor_arc_retain(tag, data);
        talqor_arc_release(dict.value_tags[pos], dict.value_data[pos]);
        dict.value_tags[pos] = tag;
        dict.value_data[pos] = data;
    } else {
        talqor_arc_retain(tag, data);
        dict.keys.push(key);
        dict.value_tags.push(tag);
        dict.value_data.push(data);
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_set_f64(ptr: i64, key_ptr: i64, val: f64) {
    talqor_dict_set(ptr, key_ptr, TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_dict_get_tag(ptr: i64, key_ptr: i64) -> i64 {
    if ptr == 0 {
        return TAG_NONE;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    let key = if key_ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(key_ptr) }.clone()
    };
    if let Some(pos) = dict.keys.iter().position(|k| k == &key) {
        dict.value_tags[pos]
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_get_data(ptr: i64, key_ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    let key = if key_ptr == 0 {
        String::new()
    } else {
        unsafe { string_ref(key_ptr) }.clone()
    };
    if let Some(pos) = dict.keys.iter().position(|k| k == &key) {
        let value = dict.value_data[pos];
        talqor_arc_retain(dict.value_tags[pos], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_dict_get_data_f64(ptr: i64, key_ptr: i64) -> f64 {
    let data = talqor_dict_get_data(ptr, key_ptr);
    f64::from_bits(data as u64)
}

#[no_mangle]
pub extern "C" fn talqor_dict_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    dict.keys.len() as i64
}

// ---------------------------------------------------------------------------
// Vector (homogeneous f64)
// ---------------------------------------------------------------------------

#[repr(C)]
pub struct TalqorVector {
    pub ref_count: i64,
    pub len: i64,
    pub data_ptr: *const f64,
    pub elements: Vec<f64>,
}

fn talqor_vec_sync_header(vec: &mut TalqorVector) {
    vec.len = vec.elements.len() as i64;
    vec.data_ptr = vec.elements.as_ptr();
}

fn talqor_vec_box_with_capacity(capacity: usize) -> Box<TalqorVector> {
    note_allocation(size_of::<TalqorVector>() + capacity * size_of::<f64>());
    let elements = Vec::with_capacity(capacity);
    Box::new(TalqorVector {
        ref_count: 1,
        len: 0,
        data_ptr: elements.as_ptr(),
        elements,
    })
}

fn talqor_vec_from_elements(elements: Vec<f64>) -> i64 {
    note_allocation(size_of::<TalqorVector>() + elements.capacity() * size_of::<f64>());
    let len = elements.len() as i64;
    let data_ptr = elements.as_ptr();
    Box::into_raw(Box::new(TalqorVector {
        ref_count: 1,
        len,
        data_ptr,
        elements,
    })) as i64
}

#[no_mangle]
pub extern "C" fn talqor_vec_new() -> i64 {
    Box::into_raw(talqor_vec_box_with_capacity(0)) as i64
}

#[no_mangle]
pub extern "C" fn talqor_vec_with_capacity(capacity: i64) -> i64 {
    Box::into_raw(talqor_vec_box_with_capacity(capacity.max(0) as usize)) as i64
}

#[no_mangle]
pub extern "C" fn talqor_vec_push(ptr: i64, val: f64) {
    if ptr == 0 {
        return;
    }
    let v = unsafe { &mut *(ptr as *mut TalqorVector) };
    v.elements.push(val);
    talqor_vec_sync_header(v);
}

#[no_mangle]
pub extern "C" fn talqor_vec_get(ptr: i64, idx: i64) -> f64 {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return 0.0;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    let len = v.elements.len() as i64;
    let i = if idx < 0 {
        (len + idx) as usize
    } else {
        idx as usize
    };
    if i < v.elements.len() {
        v.elements[i]
    } else {
        0.0
    }
}

#[no_mangle]
pub extern "C" fn talqor_vec_set(ptr: i64, idx: i64, val: f64) {
    counter_inc(&BOUNDS_CHECKS);
    if ptr == 0 {
        return;
    }
    let v = unsafe { &mut *(ptr as *mut TalqorVector) };
    let len = v.elements.len() as i64;
    let norm = if idx < 0 {
        len.saturating_add(idx)
    } else {
        idx
    };
    if norm >= 0 && (norm as usize) < v.elements.len() {
        v.elements[norm as usize] = val;
    }
}

#[no_mangle]
pub extern "C" fn talqor_vec_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    v.len
}

// ---------------------------------------------------------------------------
// Closure
// ---------------------------------------------------------------------------

pub struct TalqorClosure {
    pub ref_count: i64,
    pub func_ptr: i64,      // function address
    pub captures: Vec<i64>, // captured values
    pub capture_tags: Vec<i64>,
}

#[no_mangle]
pub extern "C" fn talqor_closure_new(func_ptr: i64, num_captures: i64) -> i64 {
    let captures = num_captures.max(0) as usize;
    note_allocation(size_of::<TalqorClosure>() + captures * size_of::<i64>() * 2);
    let c = Box::new(TalqorClosure {
        ref_count: 1,
        func_ptr,
        captures: vec![0; captures],
        capture_tags: vec![TAG_NONE; captures],
    });
    Box::into_raw(c) as i64
}

#[no_mangle]
pub extern "C" fn talqor_closure_get_func(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let c = unsafe { &*(ptr as *const TalqorClosure) };
    c.func_ptr
}

#[no_mangle]
pub extern "C" fn talqor_closure_get_env(ptr: i64, idx: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let c = unsafe { &*(ptr as *const TalqorClosure) };
    let i = idx as usize;
    if i < c.captures.len() {
        let value = c.captures[i];
        talqor_arc_retain(c.capture_tags[i], value);
        value
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_closure_set_env(ptr: i64, idx: i64, val: i64) {
    if ptr == 0 {
        return;
    }
    let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
    let i = idx as usize;
    if i < c.captures.len() {
        talqor_arc_release(c.capture_tags[i], c.captures[i]);
        c.captures[i] = val;
    }
}

#[no_mangle]
pub extern "C" fn talqor_closure_set_env_tag(ptr: i64, idx: i64, tag: i64) {
    if ptr == 0 {
        return;
    }
    let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
    let i = idx as usize;
    if i < c.capture_tags.len() {
        talqor_arc_retain(tag, c.captures[i]);
        c.capture_tags[i] = tag;
    }
}

// ---------------------------------------------------------------------------
// Iterator (eager, list-backed)
// ---------------------------------------------------------------------------

pub struct TalqorIterator {
    pub ref_count: i64,
    pub list_ptr: i64, // pointer to TalqorList
    pub index: usize,
}

thread_local! {
    static ITER_RESULT: RefCell<Option<(Vec<i64>, Vec<i64>)>> = RefCell::new(None);
}

#[no_mangle]
pub extern "C" fn talqor_iter_begin() {
    ITER_RESULT.with(|r| {
        *r.borrow_mut() = Some((Vec::new(), Vec::new()));
    });
}

#[no_mangle]
pub extern "C" fn talqor_iter_yield(tag: i64, data: i64) {
    ITER_RESULT.with(|r| {
        if let Some((tags, datas)) = r.borrow_mut().as_mut() {
            tags.push(tag);
            datas.push(data);
        }
    });
}

#[no_mangle]
pub extern "C" fn talqor_iter_yield_f64(val: f64) {
    talqor_iter_yield(TAG_FLOAT, val.to_bits() as i64);
}

#[no_mangle]
pub extern "C" fn talqor_iter_end() -> i64 {
    ITER_RESULT.with(|r| {
        if let Some((tags, data)) = r.borrow_mut().take() {
            note_allocation(
                size_of::<TalqorList>() + (tags.capacity() + data.capacity()) * size_of::<i64>(),
            );
            let list = Box::new(TalqorList {
                ref_count: 1,
                len: data.len() as i64,
                data_ptr: data.as_ptr(),
                tags,
                data,
            });
            let list_ptr = Box::into_raw(list) as i64;
            note_allocation(size_of::<TalqorIterator>());
            let iter = Box::new(TalqorIterator {
                ref_count: 1,
                list_ptr,
                index: 0,
            });
            Box::into_raw(iter) as i64
        } else {
            0
        }
    })
}

#[no_mangle]
pub extern "C" fn talqor_iter_from_list(list_ptr: i64) -> i64 {
    note_allocation(size_of::<TalqorIterator>());
    let iter = Box::new(TalqorIterator {
        ref_count: 1,
        list_ptr,
        index: 0,
    });
    Box::into_raw(iter) as i64
}

#[no_mangle]
pub extern "C" fn talqor_iter_from_range(start: i64, stop: i64, step: i64) -> i64 {
    note_allocation(size_of::<TalqorList>());
    let list = Box::new(TalqorList {
        ref_count: 1,
        len: 0,
        data_ptr: std::ptr::null(),
        tags: Vec::new(),
        data: Vec::new(),
    });
    let list_ptr = Box::into_raw(list) as i64;
    let list_ref = unsafe { &mut *(list_ptr as *mut TalqorList) };
    let mut i = start;
    if step > 0 {
        while i < stop {
            list_ref.tags.push(TAG_INT);
            list_ref.data.push(i);
            let Some(next) = i.checked_add(step) else {
                break;
            };
            i = next;
        }
    } else if step < 0 {
        while i > stop {
            list_ref.tags.push(TAG_INT);
            list_ref.data.push(i);
            let Some(next) = i.checked_add(step) else {
                break;
            };
            i = next;
        }
    }
    talqor_list_sync_header(list_ref);
    note_allocation(size_of::<TalqorIterator>());
    let iter = Box::new(TalqorIterator {
        ref_count: 1,
        list_ptr,
        index: 0,
    });
    Box::into_raw(iter) as i64
}

#[no_mangle]
pub extern "C" fn talqor_iter_has_next(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let iter = unsafe { &*(ptr as *const TalqorIterator) };
    if iter.list_ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(iter.list_ptr as *const TalqorList) };
    if iter.index < list.data.len() {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_iter_next_tag(ptr: i64) -> i64 {
    if ptr == 0 {
        return TAG_NONE;
    }
    let iter = unsafe { &*(ptr as *const TalqorIterator) };
    if iter.list_ptr == 0 {
        return TAG_NONE;
    }
    let list = unsafe { &*(iter.list_ptr as *const TalqorList) };
    if iter.index < list.tags.len() {
        list.tags[iter.index]
    } else {
        TAG_NONE
    }
}

#[no_mangle]
pub extern "C" fn talqor_iter_next_data(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let iter = unsafe { &mut *(ptr as *mut TalqorIterator) };
    if iter.list_ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(iter.list_ptr as *const TalqorList) };
    if iter.index < list.data.len() {
        let val = list.data[iter.index];
        talqor_arc_retain(list.tags[iter.index], val);
        iter.index += 1;
        val
    } else {
        0
    }
}

// ---------------------------------------------------------------------------
// Exception handling (thread-local flag)
// ---------------------------------------------------------------------------

thread_local! {
    static PENDING_EXCEPTION: RefCell<Option<i64>> = RefCell::new(None);
}

#[no_mangle]
pub extern "C" fn talqor_raise(msg_ptr: i64) {
    PENDING_EXCEPTION.with(|e| {
        talqor_arc_retain(TAG_STRING, msg_ptr);
        let previous = e.borrow_mut().replace(msg_ptr);
        if let Some(previous) = previous {
            talqor_arc_release(TAG_STRING, previous);
        }
    });
}

#[no_mangle]
pub extern "C" fn talqor_has_exception() -> i64 {
    PENDING_EXCEPTION.with(|e| if e.borrow().is_some() { 1 } else { 0 })
}

#[no_mangle]
pub extern "C" fn talqor_get_exception() -> i64 {
    PENDING_EXCEPTION.with(|e| {
        let value = e.borrow().unwrap_or(0);
        talqor_arc_retain(TAG_STRING, value);
        value
    })
}

#[no_mangle]
pub extern "C" fn talqor_clear_exception() {
    PENDING_EXCEPTION.with(|e| {
        if let Some(value) = e.borrow_mut().take() {
            talqor_arc_release(TAG_STRING, value);
        }
    });
}

#[no_mangle]
pub extern "C" fn talqor_giveup(msg_ptr: i64) {
    let msg = if msg_ptr == 0 {
        "giveup".to_string()
    } else {
        unsafe { &*(msg_ptr as *const String) }.clone()
    };
    eprintln!("FATAL: {}", msg);
    std::process::exit(1);
}

// ---------------------------------------------------------------------------
// Print / Write functions (multi-arg print support)
// ---------------------------------------------------------------------------

/// Print an i64 value followed by newline (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_int(val: i64) {
    println!("{}", val);
}

/// Print an f64 value followed by newline (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_float(val: f64) {
    if val.fract() == 0.0 && val.is_finite() {
        println!("{:.1}", val);
    } else {
        println!("{}", val);
    }
}

/// Print a bool (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_bool(val: i64) {
    println!("{}", if val != 0 { "true" } else { "false" });
}

/// Print a heap string (legacy single-arg).
#[no_mangle]
pub extern "C" fn talqor_print_str(ptr: i64) {
    if ptr == 0 {
        println!("none");
        return;
    }
    let s = unsafe { &*(ptr as *const String) };
    println!("{}", s);
}

// -- Write functions (no newline, for multi-arg print) --

#[no_mangle]
pub extern "C" fn talqor_write_int(val: i64) {
    print!("{}", val);
}

#[no_mangle]
pub extern "C" fn talqor_write_float(val: f64) {
    if val.fract() == 0.0 && val.is_finite() {
        print!("{:.1}", val);
    } else {
        print!("{}", val);
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_bool(val: i64) {
    print!("{}", if val != 0 { "true" } else { "false" });
}

#[no_mangle]
pub extern "C" fn talqor_write_str(ptr: i64) {
    if ptr == 0 {
        print!("none");
    } else {
        let s = unsafe { &*(ptr as *const String) };
        print!("{}", s);
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_obj(ptr: i64) {
    if ptr == 0 {
        print!("none");
        return;
    }
    let header = unsafe { &*(ptr as *const TalqorObjectHeader) };
    let is_structure = if header.vtable_ptr != 0 {
        let meta = unsafe { &*(header.vtable_ptr as *const TalqorTypeMeta) };
        (meta.flags & META_IS_STRUCTURE) != 0
    } else {
        false
    };
    if is_structure {
        print!("<structure@{:x}>", ptr);
    } else {
        print!("<object@{:x}>", ptr);
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_tagged(tag: i64, data: i64) {
    match tag {
        TAG_INT => print!("{}", data),
        TAG_FLOAT => {
            let f = f64::from_bits(data as u64);
            if f.fract() == 0.0 && f.is_finite() {
                print!("{:.1}", f);
            } else {
                print!("{}", f);
            }
        }
        TAG_BOOL => print!("{}", if data != 0 { "true" } else { "false" }),
        TAG_STRING => {
            if data == 0 {
                print!("none");
            } else {
                let s = unsafe { &*(data as *const String) };
                print!("{}", s);
            }
        }
        TAG_NONE => print!("none"),
        TAG_OBJECT => talqor_write_obj(data),
        TAG_LIST => talqor_write_list(data),
        TAG_TUPLE => talqor_write_tuple(data),
        TAG_DICT => talqor_write_dict(data),
        TAG_VECTOR => talqor_write_vec(data),
        TAG_TENSOR => talqor_write_tensor(data),
        _ => print!("<unknown>"),
    }
}

#[no_mangle]
pub extern "C" fn talqor_write_list(ptr: i64) {
    if ptr == 0 {
        print!("[]");
        return;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    print!("[");
    for (i, (tag, data)) in list.tags.iter().zip(list.data.iter()).enumerate() {
        if i > 0 {
            print!(", ");
        }
        if *tag == TAG_STRING && *data != 0 {
            let s = unsafe { &*(*data as *const String) };
            print!("\"{}\"", s);
        } else {
            talqor_write_tagged(*tag, *data);
        }
    }
    print!("]");
}

#[no_mangle]
pub extern "C" fn talqor_write_tuple(ptr: i64) {
    if ptr == 0 {
        print!("()");
        return;
    }
    let tup = unsafe { &*(ptr as *const TalqorTuple) };
    print!("(");
    for (i, (tag, data)) in tup.tags.iter().zip(tup.data.iter()).enumerate() {
        if i > 0 {
            print!(", ");
        }
        talqor_write_tagged(*tag, *data);
    }
    if tup.data.len() == 1 {
        print!(",");
    }
    print!(")");
}

#[no_mangle]
pub extern "C" fn talqor_write_dict(ptr: i64) {
    if ptr == 0 {
        print!("{{}}");
        return;
    }
    let dict = unsafe { &*(ptr as *const TalqorDict) };
    print!("{{");
    for (i, key) in dict.keys.iter().enumerate() {
        if i > 0 {
            print!(", ");
        }
        print!("\"{}\": ", key);
        talqor_write_tagged(dict.value_tags[i], dict.value_data[i]);
    }
    print!("}}");
}

#[no_mangle]
pub extern "C" fn talqor_write_vec(ptr: i64) {
    if ptr == 0 {
        print!("vector[]");
        return;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    print!("vector[");
    for (i, val) in v.elements.iter().enumerate() {
        if i > 0 {
            print!(", ");
        }
        if val.fract() == 0.0 && val.is_finite() {
            print!("{:.1}", val);
        } else {
            print!("{}", val);
        }
    }
    print!("]");
}

#[no_mangle]
pub extern "C" fn talqor_write_space() {
    print!(" ");
}

#[no_mangle]
pub extern "C" fn talqor_write_newline() {
    println!();
}

// ---------------------------------------------------------------------------
// Built-in functions
// ---------------------------------------------------------------------------

/// Convert i64 to a heap-allocated String, return pointer as i64.
#[no_mangle]
pub extern "C" fn talqor_str_from_int(val: i64) -> i64 {
    counter_inc(&NUMERIC_FORMAT_TEMP_STRINGS);
    let s = val.to_string();
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s)
}

/// Convert f64 to a heap-allocated String, return pointer as i64.
#[no_mangle]
pub extern "C" fn talqor_str_from_float(val: f64) -> i64 {
    counter_inc(&NUMERIC_FORMAT_TEMP_STRINGS);
    let s = if val.fract() == 0.0 && val.is_finite() {
        format!("{:.1}", val)
    } else {
        val.to_string()
    };
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s)
}

#[no_mangle]
pub extern "C" fn talqor_str_from_bool(val: i64) -> i64 {
    counter_inc(&NUMERIC_FORMAT_TEMP_STRINGS);
    let s = if val != 0 {
        "true".to_string()
    } else {
        "false".to_string()
    };
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s)
}

/// Concatenate two heap Strings, return new heap String pointer.
#[no_mangle]
pub extern "C" fn talqor_str_concat(a: i64, b: i64) -> i64 {
    let a_str = if a == 0 {
        ""
    } else {
        unsafe { &*(a as *const String) }.as_str()
    };
    let b_str = if b == 0 {
        ""
    } else {
        unsafe { &*(b as *const String) }.as_str()
    };
    let mut result = String::with_capacity(a_str.len() + b_str.len());
    result.push_str(a_str);
    result.push_str(b_str);
    counter_add(&STRING_BYTES_COPIED, (a_str.len() + b_str.len()) as u64);
    string_ptr(result)
}

/// Create a heap String from raw UTF-8 bytes.
#[no_mangle]
pub extern "C" fn talqor_str_lit(ptr: *const u8, len: i64) -> i64 {
    if ptr.is_null() || len <= 0 {
        return string_ptr(String::new());
    }
    let s = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len as usize)) };
    counter_add(&STRING_BYTES_COPIED, s.len() as u64);
    string_ptr(s.to_string())
}

/// Construct the stable header for a compiler-hoisted literal. The compiler
/// calls this once in a function entry pool; loop uses only load the resulting
/// opaque handle. Immortal headers intentionally live for process lifetime.
#[no_mangle]
pub extern "C" fn talqor_str_lit_immortal(ptr: *const u8, len: i64) -> i64 {
    if ptr.is_null() || len < 0 {
        return 0;
    }
    let text =
        unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len as usize)) };
    note_string_allocation(text.len());
    Box::into_raw(Box::new(TalqorString {
        value: text.to_string(),
        ref_count: IMMORTAL_STRING_REFCOUNT,
    })) as i64
}

#[no_mangle]
pub extern "C" fn talqor_str_eq(a: i64, b: i64) -> i64 {
    let a_str = if a == 0 {
        ""
    } else {
        unsafe { &*(a as *const String) }.as_str()
    };
    let b_str = if b == 0 {
        ""
    } else {
        unsafe { &*(b as *const String) }.as_str()
    };
    if a_str == b_str {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_len(ptr: i64) -> i64 {
    if ptr == 0 {
        return 0;
    }
    let s = unsafe { &*(ptr as *const String) };
    s.len() as i64
}

/// range(stop) or range(start, stop) or range(start, stop, step) -> iterator
#[no_mangle]
pub extern "C" fn talqor_range(start: i64, stop: i64, step: i64) -> i64 {
    talqor_iter_from_range(start, stop, step)
}

// ---------------------------------------------------------------------------
// v1.4 runtime-specialized intrinsic fallbacks
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_len_known(ptr: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_list_len(ptr)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_push_reserved(ptr: i64, tag: i64, data: i64) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&RESERVED_LIST_PUSHES);
    if ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    if list.data.len() < list.data.capacity() && list.tags.len() < list.tags.capacity() {
        talqor_arc_retain(tag, data);
        list.tags.push(tag);
        list.data.push(data);
        talqor_list_sync_header(list);
    } else {
        talqor_list_push(ptr, tag, data);
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_iter_next_fast(iter: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_iter_next_data(iter)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_get_data_fused_i64(ptr: i64, idx: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&FUSED_ELEMENT_LOADS);
    counter_inc(&TYPED_CONTAINER_HITS);
    if ptr == 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    let len = list.data.len() as i64;
    let normalized = if idx < 0 { len + idx } else { idx };
    if normalized < 0 {
        return 0;
    }
    list.data.get(normalized as usize).copied().unwrap_or(0)
}

/// Allocates the physical storage used by a proof-specialized `Buffer<i64>`.
/// No tag plane is allocated: the optimizing pass guarantees homogeneous i64
/// elements and prevents the value from reaching a generic-list observer.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_new(capacity: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TYPED_CONTAINER_HITS);
    let cap = capacity.max(0) as usize;
    note_allocation(size_of::<TalqorList>() + cap * size_of::<i64>());
    let data = Vec::with_capacity(cap);
    let list = Box::new(TalqorList {
        ref_count: 1,
        len: 0,
        data_ptr: data.as_ptr(),
        tags: Vec::new(),
        data,
    });
    Box::into_raw(list) as i64
}

/// Safe ABI fallback for backends that do not implement the direct store.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_push_unchecked(ptr: i64, data: i64) {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&RESERVED_LIST_PUSHES);
    if ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(ptr as *mut TalqorList) };
    debug_assert!(list.data.len() < list.data.capacity());
    if list.data.len() < list.data.capacity() {
        list.data.push(data);
        talqor_list_sync_header(list);
    }
}

/// Safe ABI fallback for backends that do not implement the raw slice load.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_load_unchecked(ptr: i64, idx: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&BORROWED_SLICE_HITS);
    if ptr == 0 || idx < 0 {
        return 0;
    }
    let list = unsafe { &*(ptr as *const TalqorList) };
    list.data.get(idx as usize).copied().unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_i64_clear(ptr: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if ptr != 0 {
        let list = unsafe { &mut *(ptr as *mut TalqorList) };
        list.data.clear();
        list.len = 0;
    }
    ptr
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_f64_new(capacity: i64) -> i64 {
    talqor_intrinsic_buffer_i64_new(capacity)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_f64_push_unchecked(ptr: i64, value: f64) {
    talqor_intrinsic_buffer_i64_push_unchecked(ptr, value.to_bits() as i64)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_f64_load_unchecked(ptr: i64, idx: i64) -> f64 {
    f64::from_bits(talqor_intrinsic_buffer_i64_load_unchecked(ptr, idx) as u64)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_bool_new(capacity: i64) -> i64 {
    talqor_intrinsic_buffer_i64_new(capacity)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_bool_push_unchecked(ptr: i64, value: i64) {
    talqor_intrinsic_buffer_i64_push_unchecked(ptr, i64::from(value != 0))
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_buffer_bool_load_unchecked(ptr: i64, idx: i64) -> i64 {
    i64::from(talqor_intrinsic_buffer_i64_load_unchecked(ptr, idx) != 0)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_list_pipeline_fusion_hit(_marker: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TYPED_CONTAINER_HITS);
    0
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_vector_len_known(ptr: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    talqor_vec_len(ptr)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_vector_get_unchecked_guarded(ptr: i64, idx: i64) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if ptr == 0 {
        return 0.0;
    }
    let v = unsafe { &*(ptr as *const TalqorVector) };
    let len = v.elements.len() as i64;
    let normalized = if idx < 0 { len + idx } else { idx };
    if normalized < 0 {
        return 0.0;
    }
    v.elements.get(normalized as usize).copied().unwrap_or(0.0)
}

/// Raw vector element load used only after MIR has proved `0 <= idx < len`
/// and that no operation in the loop can invalidate the vector data pointer.
/// Unlike the guarded compatibility intrinsic, this performs no per-element
/// null, sign, or bounds checks.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_vector_load_unchecked(ptr: i64, idx: i64) -> f64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&FUSED_ELEMENT_LOADS);
    counter_inc(&TYPED_CONTAINER_HITS);
    unsafe {
        let vector = &*(ptr as *const TalqorVector);
        *vector.data_ptr.add(idx as usize)
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_new(capacity: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    let cap = capacity.max(0) as usize;
    let mut value = String::new();
    value.reserve(cap);
    note_string_allocation(cap);
    Box::into_raw(Box::new(TalqorString {
        value,
        ref_count: 1,
    })) as i64
}

fn note_builder_growth(before_capacity: usize, after_capacity: usize) {
    if after_capacity > before_capacity {
        counter_inc(&STRING_BUILDER_GROWS);
    }
}

fn note_builder_append(before_capacity: usize, after_capacity: usize, appended_bytes: usize) {
    note_builder_growth(before_capacity, after_capacity);
    counter_inc(&TEXT_SINK_APPENDS);
    counter_add(&STRING_BYTES_COPIED, appended_bytes as u64);
}

fn mutable_builder(builder: i64) -> i64 {
    if builder != 0
        && unsafe { (*(builder as *const TalqorString)).ref_count == IMMORTAL_STRING_REFCOUNT }
    {
        string_ptr(clone_string(builder))
    } else {
        builder
    }
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_literal(
    builder: i64,
    ptr: *const u8,
    len: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if builder == 0 {
        return builder;
    }
    if ptr.is_null() {
        return builder;
    }
    let len = len.max(0) as usize;
    if len == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let text = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(ptr, len)) };
    let builder_ref = unsafe { &mut *(builder as *mut String) };
    let before_capacity = builder_ref.capacity();
    builder_ref.push_str(text);
    counter_inc(&STATIC_STRING_VIEW_HITS);
    note_builder_append(before_capacity, builder_ref.capacity(), len);
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_value(builder: i64, value: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    if builder == 0 || value == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let value_ref = unsafe { &*(value as *const String) };
    let builder_ref = unsafe { &mut *(builder as *mut String) };
    let before_capacity = builder_ref.capacity();
    builder_ref.push_str(value_ref);
    note_builder_append(before_capacity, builder_ref.capacity(), value_ref.len());
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_int(builder: i64, value: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let builder_ref = unsafe { &mut *(builder as *mut String) };
    let before_capacity = builder_ref.capacity();
    let appended = append_i64_decimal(builder_ref, value);
    note_builder_append(before_capacity, builder_ref.capacity(), appended);
    builder
}

fn append_i64_decimal(out: &mut String, value: i64) -> usize {
    let mut digits = [0_u8; 20];
    let mut cursor = digits.len();
    let mut magnitude = value.unsigned_abs();
    loop {
        cursor -= 1;
        digits[cursor] = b'0' + (magnitude % 10) as u8;
        magnitude /= 10;
        if magnitude == 0 {
            break;
        }
    }
    if value < 0 {
        out.push('-');
    }
    // The buffer contains decimal ASCII only, therefore it is valid UTF-8.
    unsafe { out.as_mut_vec().extend_from_slice(&digits[cursor..]) };
    digits.len() - cursor + usize::from(value < 0)
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_decorated_int(
    builder: i64,
    prefix_ptr: *const u8,
    prefix_len: i64,
    value: i64,
    suffix_ptr: *const u8,
    suffix_len: i64,
) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let prefix_len = prefix_len.max(0) as usize;
    let suffix_len = suffix_len.max(0) as usize;
    let builder_ref = unsafe { &mut *(builder as *mut String) };
    let before_capacity = builder_ref.capacity();
    let before_len = builder_ref.len();
    if prefix_len != 0 && !prefix_ptr.is_null() {
        let prefix = unsafe { std::slice::from_raw_parts(prefix_ptr, prefix_len) };
        unsafe { builder_ref.as_mut_vec().extend_from_slice(prefix) };
        counter_inc(&STATIC_STRING_VIEW_HITS);
    }
    append_i64_decimal(builder_ref, value);
    if suffix_len != 0 && !suffix_ptr.is_null() {
        let suffix = unsafe { std::slice::from_raw_parts(suffix_ptr, suffix_len) };
        unsafe { builder_ref.as_mut_vec().extend_from_slice(suffix) };
        counter_inc(&STATIC_STRING_VIEW_HITS);
    }
    note_builder_append(
        before_capacity,
        builder_ref.capacity(),
        builder_ref.len().saturating_sub(before_len),
    );
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_float(builder: i64, value: f64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let builder_ref = unsafe { &mut *(builder as *mut String) };
    let before_capacity = builder_ref.capacity();
    let before_len = builder_ref.len();
    if value.fract() == 0.0 && value.is_finite() {
        let _ = write!(builder_ref, "{:.1}", value);
    } else {
        let _ = write!(builder_ref, "{}", value);
    }
    note_builder_append(
        before_capacity,
        builder_ref.capacity(),
        builder_ref.len().saturating_sub(before_len),
    );
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_append_bool(builder: i64, value: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&DIRECT_NUMERIC_APPENDS);
    if builder == 0 {
        return builder;
    }
    let builder = mutable_builder(builder);
    let text = if value != 0 { "true" } else { "false" };
    let builder_ref = unsafe { &mut *(builder as *mut String) };
    let before_capacity = builder_ref.capacity();
    builder_ref.push_str(text);
    note_builder_append(before_capacity, builder_ref.capacity(), text.len());
    builder
}

/// Read the current TextSink length without materializing a separate String.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_len(builder: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TEXT_SINK_LEN_READS);
    if builder == 0 {
        return 0;
    }
    unsafe { (&*(builder as *const String)).len() as i64 }
}

/// Reset a TextSink while retaining its allocation for subsequent appends.
#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_clear(builder: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TEXT_SINK_CLEARS);
    let builder = mutable_builder(builder);
    if builder != 0 {
        unsafe { (&mut *(builder as *mut String)).clear() };
    }
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_string_builder_finish(builder: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&TEXT_MATERIALIZATIONS);
    builder
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_task_elision_hit(_marker: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&SYNC_SHADOW_CLONE_HITS);
    counter_inc(&TASK_ELISIONS);
    0
}

#[no_mangle]
pub extern "C" fn talqor_intrinsic_json_literal_specialization_hit(_marker: i64) -> i64 {
    counter_inc(&RUNTIME_INTRINSIC_CALLS);
    counter_inc(&JSON_LITERAL_SPECIALIZATION_HITS);
    0
}

#[no_mangle]
pub extern "C" fn talqor_task_note_await_ready() {
    counter_inc(&AWAIT_READY_RESULTS);
}

#[no_mangle]
pub extern "C" fn talqor_task_note_await_pending() {
    counter_inc(&AWAIT_PENDING_RESULTS);
}

#[no_mangle]
pub extern "C" fn talqor_task_note_await_error() {
    counter_inc(&AWAIT_ERROR_RESULTS);
}

/// Integer power
#[no_mangle]
pub extern "C" fn talqor_pow_int(base: i64, exp: i64) -> i64 {
    if exp < 0 {
        return 0;
    }
    let mut result: i64 = 1;
    let mut b = base;
    let mut e = exp;
    while e > 0 {
        if e & 1 == 1 {
            result = result.wrapping_mul(b);
        }
        b = b.wrapping_mul(b);
        e >>= 1;
    }
    result
}

#[no_mangle]
pub extern "C" fn talqor_int_decimal_len(value: i64) -> i64 {
    if value == i64::MIN {
        return 20;
    }
    let mut n = if value < 0 { -value } else { value };
    let mut digits = 1;
    while n >= 10 {
        digits += 1;
        n /= 10;
    }
    if value < 0 {
        digits + 1
    } else {
        digits
    }
}

/// Float power
#[no_mangle]
pub extern "C" fn talqor_pow_float(base: f64, exp: f64) -> f64 {
    base.powf(exp)
}

/// IEEE-754 / C `fmod` float remainder
#[no_mangle]
pub extern "C" fn talqor_fmod(a: f64, b: f64) -> f64 {
    a % b
}

/// Generic len() for any tagged type
#[no_mangle]
pub extern "C" fn talqor_len(tag: i64, ptr: i64) -> i64 {
    match tag {
        TAG_LIST => talqor_list_len(ptr),
        TAG_TUPLE => talqor_tuple_len(ptr),
        TAG_DICT => talqor_dict_len(ptr),
        TAG_VECTOR => talqor_vec_len(ptr),
        TAG_TENSOR => talqor_tensor_numel(ptr),
        TAG_STRING => talqor_str_len(ptr),
        _ => 0,
    }
}

/// type() — returns a string describing the type
#[no_mangle]
pub extern "C" fn talqor_type_of(tag: i64) -> i64 {
    let name = match tag {
        TAG_INT => "Number.int32",
        TAG_FLOAT => "Number.float64",
        TAG_BOOL => "Const.bool",
        TAG_STRING => "Character.string",
        TAG_NONE => "Const.none",
        TAG_OBJECT => "Extended.Class",
        TAG_LIST => "Dataset.list",
        TAG_TUPLE => "Dataset.tuple",
        TAG_DICT => "Dataset.dict",
        TAG_VECTOR => "Dataset.vector",
        TAG_CLOSURE => "Extended.Function",
        TAG_ITERATOR => "Extended.Iterator",
        TAG_TASK => "Extended.AsyncTask",
        TAG_PYOBJECT => "Extended.PyObject",
        TAG_TENSOR => "Dataset.tensor",
        _ => "unknown",
    };
    string_ptr(name)
}

/// int(value) — convert to integer
/// Takes (tag, data) as the tagged value
#[no_mangle]
pub extern "C" fn talqor_int_cast(tag: i64, data: i64) -> i64 {
    match tag {
        TAG_INT => data,
        TAG_FLOAT => {
            let f = f64::from_bits(data as u64);
            f as i64
        }
        TAG_BOOL => data,
        TAG_STRING => {
            if data == 0 {
                return 0;
            }
            let s = unsafe { &*(data as *const String) };
            s.trim()
                .parse::<i64>()
                .unwrap_or_else(|_| s.trim().parse::<f64>().map(|f| f as i64).unwrap_or(0))
        }
        _ => 0,
    }
}

/// float(value) — convert to float
/// Takes (tag, data) as the tagged value
#[no_mangle]
pub extern "C" fn talqor_float_cast(tag: i64, data: i64) -> f64 {
    match tag {
        TAG_INT => data as f64,
        TAG_FLOAT => f64::from_bits(data as u64),
        TAG_BOOL => data as f64,
        TAG_STRING => {
            if data == 0 {
                return 0.0;
            }
            let s = unsafe { &*(data as *const String) };
            s.trim().parse::<f64>().unwrap_or(0.0)
        }
        _ => 0.0,
    }
}

/// append(list, value) — append a tagged value to a list
#[no_mangle]
pub extern "C" fn talqor_append(list_ptr: i64, tag: i64, data: i64) {
    if list_ptr == 0 {
        return;
    }
    let list = unsafe { &mut *(list_ptr as *mut TalqorList) };
    talqor_arc_retain(tag, data);
    let before = list.data.capacity();
    list.tags.push(tag);
    list.data.push(data);
    talqor_list_sync_header(list);
    if list.data.capacity() > before {
        counter_inc(&LIST_CAPACITY_GROWS);
    }
}

// ---------------------------------------------------------------------------
// ARC — Automatic Reference Counting
// ---------------------------------------------------------------------------

/// Increment the reference count of a heap object.
/// Uses the type tag to determine the concrete type.
#[no_mangle]
pub extern "C" fn talqor_arc_retain(tag: i64, ptr: i64) {
    if ptr == 0 {
        return;
    }
    counter_inc(&ARC_RETAIN_CALLS);
    match tag {
        TAG_STRING => {
            let string = unsafe { &mut *(ptr as *mut TalqorString) };
            if string.ref_count == IMMORTAL_STRING_REFCOUNT {
                return;
            }
            string.ref_count += 1;
        }
        TAG_OBJECT => {
            let obj = unsafe { &mut *(ptr as *mut TalqorObject) };
            obj.ref_count += 1;
        }
        TAG_LIST => {
            let list = unsafe { &mut *(ptr as *mut TalqorList) };
            list.ref_count += 1;
        }
        TAG_TUPLE => {
            let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
            tup.ref_count += 1;
        }
        TAG_DICT => {
            let dict = unsafe { &mut *(ptr as *mut TalqorDict) };
            dict.ref_count += 1;
        }
        TAG_VECTOR => {
            let vec = unsafe { &mut *(ptr as *mut TalqorVector) };
            vec.ref_count += 1;
        }
        TAG_CLOSURE => {
            let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
            c.ref_count += 1;
        }
        TAG_ITERATOR => {
            let iter = unsafe { &mut *(ptr as *mut TalqorIterator) };
            iter.ref_count += 1;
        }
        TAG_TASK => {
            let task = unsafe { &mut *(ptr as *mut TalqorTask) };
            task.ref_count += 1;
        }
        TAG_PYOBJECT => {
            #[cfg(feature = "python")]
            {
                let obj = unsafe { &mut *(ptr as *mut TalqorPyObject) };
                obj.ref_count += 1;
            }
        }
        TAG_TENSOR => {
            talqor_tensor_retain_internal(ptr);
        }
        _ => {}
    }
}

/// Decrement the reference count and free if it reaches zero.
#[no_mangle]
pub extern "C" fn talqor_arc_release(tag: i64, ptr: i64) {
    if ptr == 0 {
        return;
    }
    counter_inc(&ARC_RELEASE_CALLS);
    match tag {
        TAG_STRING => {
            let string = unsafe { &mut *(ptr as *mut TalqorString) };
            if string.ref_count == IMMORTAL_STRING_REFCOUNT {
                return;
            }
            debug_assert!(
                string.ref_count > 0,
                "ARC double-release TAG_STRING ptr={:#x} rc={}",
                ptr,
                string.ref_count
            );
            if string.ref_count <= 0 {
                return;
            }
            string.ref_count -= 1;
            if string.ref_count <= 0 {
                note_arc_deallocation();
                unsafe {
                    drop(Box::from_raw(ptr as *mut TalqorString));
                }
            }
        }
        TAG_OBJECT => {
            let header = unsafe { &mut *(ptr as *mut TalqorObjectHeader) };
            debug_assert!(
                header.ref_count > 0,
                "ARC double-release TAG_OBJECT ptr={:#x} rc={}",
                ptr,
                header.ref_count
            );
            if header.ref_count <= 0 {
                return;
            }
            header.ref_count -= 1;
            if header.ref_count <= 0 {
                note_arc_deallocation();
                unsafe {
                    let meta_ptr = header.vtable_ptr as *const TalqorTypeMeta;
                    let num_slots = (*meta_ptr).num_slots.max(0) as usize;
                    let flags = (*meta_ptr).flags;
                    if (flags & META_HAS_DYNAMIC_TAGS) != 0 {
                        let vals = obj_slots_ptr(ptr);
                        let tags = vals.add(num_slots);
                        for i in 0..num_slots {
                            let v = *vals.add(i);
                            if v != 0 {
                                let t = *tags.add(i);
                                if is_arc_tag(t) {
                                    talqor_arc_release(t, v);
                                }
                            }
                        }
                        let (layout, _) = dynamic_object_layout(num_slots);
                        dealloc(ptr as *mut u8, layout);
                    } else {
                        if (flags & META_NO_ARC_SLOTS) == 0 {
                            let vals = obj_slots_ptr(ptr);
                            let static_tags = meta_static_tags_ptr(meta_ptr);
                            for i in 0..num_slots {
                                let st = *static_tags.add(i);
                                let v = *vals.add(i);
                                if st == SLOT_TAG_DYNAMIC_PAYLOAD {
                                    if v != 0 && i + 1 < num_slots {
                                        let rt_tag = *vals.add(i + 1);
                                        if is_arc_tag(rt_tag) {
                                            talqor_arc_release(rt_tag, v);
                                        }
                                    }
                                } else if v != 0 && is_arc_tag(st) {
                                    talqor_arc_release(st, v);
                                }
                            }
                        }
                        let layout = fixed_object_layout(num_slots);
                        dealloc(ptr as *mut u8, layout);
                    }
                }
            }
        }
        TAG_LIST => {
            let list = unsafe { &mut *(ptr as *mut TalqorList) };
            debug_assert!(
                list.ref_count > 0,
                "ARC double-release TAG_LIST ptr={:#x} rc={}",
                ptr,
                list.ref_count
            );
            if list.ref_count <= 0 {
                return;
            }
            list.ref_count -= 1;
            if list.ref_count <= 0 {
                note_arc_deallocation();
                let list = unsafe { Box::from_raw(ptr as *mut TalqorList) };
                for (&element_tag, &element) in list.tags.iter().zip(&list.data) {
                    talqor_arc_release(element_tag, element);
                }
                drop(list);
            }
        }
        TAG_TUPLE => {
            let tup = unsafe { &mut *(ptr as *mut TalqorTuple) };
            tup.ref_count -= 1;
            if tup.ref_count <= 0 {
                note_arc_deallocation();
                let tup = unsafe { Box::from_raw(ptr as *mut TalqorTuple) };
                for (&element_tag, &element) in tup.tags.iter().zip(&tup.data) {
                    talqor_arc_release(element_tag, element);
                }
                drop(tup);
            }
        }
        TAG_DICT => {
            let dict = unsafe { &mut *(ptr as *mut TalqorDict) };
            dict.ref_count -= 1;
            if dict.ref_count <= 0 {
                note_arc_deallocation();
                let dict = unsafe { Box::from_raw(ptr as *mut TalqorDict) };
                for (&value_tag, &value) in dict.value_tags.iter().zip(&dict.value_data) {
                    talqor_arc_release(value_tag, value);
                }
                drop(dict);
            }
        }
        TAG_VECTOR => {
            let vec = unsafe { &mut *(ptr as *mut TalqorVector) };
            vec.ref_count -= 1;
            if vec.ref_count <= 0 {
                note_arc_deallocation();
                unsafe {
                    drop(Box::from_raw(ptr as *mut TalqorVector));
                }
            }
        }
        TAG_CLOSURE => {
            let c = unsafe { &mut *(ptr as *mut TalqorClosure) };
            c.ref_count -= 1;
            if c.ref_count <= 0 {
                note_arc_deallocation();
                let closure = unsafe { Box::from_raw(ptr as *mut TalqorClosure) };
                for (&capture_tag, &capture) in closure.capture_tags.iter().zip(&closure.captures) {
                    talqor_arc_release(capture_tag, capture);
                }
                drop(closure);
            }
        }
        TAG_ITERATOR => {
            let iter = unsafe { &mut *(ptr as *mut TalqorIterator) };
            iter.ref_count -= 1;
            if iter.ref_count <= 0 {
                note_arc_deallocation();
                // Also release the backing list
                if iter.list_ptr != 0 {
                    talqor_arc_release(TAG_LIST, iter.list_ptr);
                }
                unsafe {
                    drop(Box::from_raw(ptr as *mut TalqorIterator));
                }
            }
        }
        TAG_TASK => {
            let task = unsafe { &mut *(ptr as *mut TalqorTask) };
            task.ref_count -= 1;
            if task.ref_count <= 0 {
                note_arc_deallocation();
                talqor_arc_release(task.result_tag, task.result_val);
                talqor_arc_release(task.error_tag, task.error_val);
                for (&slot_tag, &slot_value) in
                    task.local_ptr_tags.iter().zip(&task.local_ptr_values)
                {
                    talqor_arc_release(slot_tag, slot_value);
                }
                if task.awaiting != 0 {
                    let child = task.awaiting;
                    task.awaiting = 0;
                    talqor_arc_release(TAG_TASK, child);
                }
                if task.io_state != 0 {
                    unsafe {
                        drop(Box::from_raw(
                            task.io_state
                                as *mut std::sync::Arc<std::sync::Mutex<TalqorIoReadLineState>>,
                        ));
                    }
                    task.io_state = 0;
                }
                unsafe {
                    drop(Box::from_raw(ptr as *mut TalqorTask));
                }
            }
        }
        TAG_PYOBJECT => {
            #[cfg(feature = "python")]
            {
                let obj = unsafe { &mut *(ptr as *mut TalqorPyObject) };
                obj.ref_count -= 1;
                if obj.ref_count <= 0 {
                    note_arc_deallocation();
                    unsafe {
                        drop(Box::from_raw(ptr as *mut TalqorPyObject));
                    }
                }
            }
        }
        TAG_TENSOR => {
            talqor_tensor_release_internal(ptr);
        }
        _ => {}
    }
}

/// Flush stdout (useful after write_* calls without newline)
#[no_mangle]
pub extern "C" fn talqor_flush() {
    use std::io::Write;
    let _ = std::io::stdout().flush();
}

// ---------------------------------------------------------------------------
// Stdlib: math functions (Phase 3)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_math_sqrt(x: f64) -> f64 {
    x.sqrt()
}

#[no_mangle]
pub extern "C" fn talqor_math_sin(x: f64) -> f64 {
    x.sin()
}

#[no_mangle]
pub extern "C" fn talqor_math_cos(x: f64) -> f64 {
    x.cos()
}

#[no_mangle]
pub extern "C" fn talqor_math_tan(x: f64) -> f64 {
    x.tan()
}

#[no_mangle]
pub extern "C" fn talqor_math_asin(x: f64) -> f64 {
    x.asin()
}

#[no_mangle]
pub extern "C" fn talqor_math_acos(x: f64) -> f64 {
    x.acos()
}

#[no_mangle]
pub extern "C" fn talqor_math_atan(x: f64) -> f64 {
    x.atan()
}

#[no_mangle]
pub extern "C" fn talqor_math_atan2(y: f64, x: f64) -> f64 {
    y.atan2(x)
}

#[no_mangle]
pub extern "C" fn talqor_math_log(x: f64) -> f64 {
    x.ln()
}

#[no_mangle]
pub extern "C" fn talqor_math_log10(x: f64) -> f64 {
    x.log10()
}

#[no_mangle]
pub extern "C" fn talqor_math_log2(x: f64) -> f64 {
    x.log2()
}

#[no_mangle]
pub extern "C" fn talqor_math_exp(x: f64) -> f64 {
    x.exp()
}

#[no_mangle]
pub extern "C" fn talqor_math_floor(x: f64) -> f64 {
    x.floor()
}

#[no_mangle]
pub extern "C" fn talqor_math_ceil(x: f64) -> f64 {
    x.ceil()
}

#[no_mangle]
pub extern "C" fn talqor_math_round(x: f64) -> f64 {
    x.round()
}

#[no_mangle]
pub extern "C" fn talqor_math_abs_f64(x: f64) -> f64 {
    x.abs()
}

#[no_mangle]
pub extern "C" fn talqor_math_abs_i64(x: i64) -> i64 {
    x.wrapping_abs()
}

#[no_mangle]
pub extern "C" fn talqor_math_min_i64(a: i64, b: i64) -> i64 {
    a.min(b)
}

#[no_mangle]
pub extern "C" fn talqor_math_max_i64(a: i64, b: i64) -> i64 {
    a.max(b)
}

#[no_mangle]
pub extern "C" fn talqor_math_min_f64(a: f64, b: f64) -> f64 {
    a.min(b)
}

#[no_mangle]
pub extern "C" fn talqor_math_max_f64(a: f64, b: f64) -> f64 {
    a.max(b)
}

// ---------------------------------------------------------------------------
// Stdlib: string functions (Phase 3)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_str_upper(ptr: i64) -> i64 {
    if ptr == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s = unsafe { &*(ptr as *const String) };
    let out = s.to_uppercase();
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_lower(ptr: i64) -> i64 {
    if ptr == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s = unsafe { &*(ptr as *const String) };
    let out = s.to_lowercase();
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_trim(ptr: i64) -> i64 {
    if ptr == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s = unsafe { &*(ptr as *const String) };
    let out = s.trim().to_string();
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_contains(s: i64, needle: i64) -> i64 {
    if s == 0 || needle == 0 {
        return 0;
    }
    let s_str = unsafe { &*(s as *const String) };
    let n_str = unsafe { &*(needle as *const String) };
    if s_str.contains(n_str.as_str()) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_starts_with(s: i64, prefix: i64) -> i64 {
    if s == 0 || prefix == 0 {
        return 0;
    }
    let s_str = unsafe { &*(s as *const String) };
    let p_str = unsafe { &*(prefix as *const String) };
    if s_str.starts_with(p_str.as_str()) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_ends_with(s: i64, suffix: i64) -> i64 {
    if s == 0 || suffix == 0 {
        return 0;
    }
    let s_str = unsafe { &*(s as *const String) };
    let su_str = unsafe { &*(suffix as *const String) };
    if s_str.ends_with(su_str.as_str()) {
        1
    } else {
        0
    }
}

#[no_mangle]
pub extern "C" fn talqor_str_replace(s: i64, from: i64, to: i64) -> i64 {
    if s == 0 {
        return talqor_str_lit(b"".as_ptr(), 0);
    }
    let s_str = unsafe { &*(s as *const String) };
    let from_str = if from == 0 {
        ""
    } else {
        unsafe { &*(from as *const String) }.as_str()
    };
    let to_str = if to == 0 {
        ""
    } else {
        unsafe { &*(to as *const String) }.as_str()
    };
    let out = s_str.replace(from_str, to_str);
    counter_add(&STRING_BYTES_COPIED, out.len() as u64);
    string_ptr(out)
}

#[no_mangle]
pub extern "C" fn talqor_str_split(s: i64, sep: i64) -> i64 {
    let list_ptr = talqor_list_new();
    if s == 0 {
        return list_ptr;
    }
    let s_str = unsafe { &*(s as *const String) };
    let sep_str = if sep == 0 {
        " "
    } else {
        unsafe { &*(sep as *const String) }.as_str()
    };
    for part in s_str.split(sep_str) {
        counter_add(&STRING_BYTES_COPIED, part.len() as u64);
        let part_ptr = string_ptr(part.to_string());
        talqor_list_push(list_ptr, TAG_STRING, part_ptr);
        talqor_arc_release(TAG_STRING, part_ptr);
    }
    list_ptr
}

// ---------------------------------------------------------------------------
// Stdlib: io functions (Phase 3)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_io_read_line() -> i64 {
    let mut line = String::new();
    match std::io::stdin().read_line(&mut line) {
        Ok(_) => {
            while line.ends_with('\n') || line.ends_with('\r') {
                line.pop();
            }
            string_ptr(line)
        }
        Err(_) => string_ptr(String::new()),
    }
}

#[no_mangle]
pub extern "C" fn talqor_io_read_file(path_ptr: i64) -> i64 {
    if path_ptr == 0 {
        return string_ptr(String::new());
    }
    let path = unsafe { &*(path_ptr as *const String) };
    match std::fs::read_to_string(path.as_str()) {
        Ok(content) => string_ptr(content),
        Err(_) => string_ptr(String::new()),
    }
}

#[no_mangle]
pub extern "C" fn talqor_io_write_file(path_ptr: i64, content_ptr: i64) -> i64 {
    if path_ptr == 0 {
        return 0;
    }
    let path = unsafe { &*(path_ptr as *const String) };
    let content = if content_ptr == 0 {
        ""
    } else {
        unsafe { &*(content_ptr as *const String) }.as_str()
    };
    match std::fs::write(path.as_str(), content) {
        Ok(_) => 1,
        Err(_) => 0,
    }
}

#[no_mangle]
pub extern "C" fn talqor_io_file_exists(path_ptr: i64) -> i64 {
    if path_ptr == 0 {
        return 0;
    }
    let path = unsafe { &*(path_ptr as *const String) };
    if std::path::Path::new(path.as_str()).exists() {
        1
    } else {
        0
    }
}

// ---------------------------------------------------------------------------
// Stdlib: json / sys / path / scientific kernels / brook web (v1.1)
// ---------------------------------------------------------------------------

#[no_mangle]
pub extern "C" fn talqor_json_loads_object(src_ptr: i64) -> i64 {
    let source = clone_string(src_ptr);
    match serde_json::from_str::<serde_json::Value>(&source) {
        Ok(serde_json::Value::Object(map)) => {
            let (tag, data) = json_to_tagged(&serde_json::Value::Object(map));
            debug_assert_eq!(tag, TAG_DICT);
            data
        }
        Ok(_) => {
            raise_runtime_error("json.loads_object expected a JSON object root");
            talqor_dict_new()
        }
        Err(error) => {
            raise_runtime_error(format!("json parse error: {}", error));
            talqor_dict_new()
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_json_loads_array(src_ptr: i64) -> i64 {
    let source = clone_string(src_ptr);
    match serde_json::from_str::<serde_json::Value>(&source) {
        Ok(serde_json::Value::Array(items)) => {
            let (tag, data) = json_to_tagged(&serde_json::Value::Array(items));
            debug_assert_eq!(tag, TAG_LIST);
            data
        }
        Ok(_) => {
            raise_runtime_error("json.loads_array expected a JSON array root");
            talqor_list_new()
        }
        Err(error) => {
            raise_runtime_error(format!("json parse error: {}", error));
            talqor_list_new()
        }
    }
}

fn talqor_json_write(value: serde_json::Value, pretty: bool, empty: &str) -> i64 {
    let encoded = if pretty {
        serde_json::to_string_pretty(&value)
    } else {
        serde_json::to_string(&value)
    };
    match encoded {
        Ok(text) => string_ptr(text),
        Err(error) => {
            raise_runtime_error(format!("json encode error: {}", error));
            string_ptr(empty)
        }
    }
}

#[no_mangle]
pub extern "C" fn talqor_json_dumps_dict(dict_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_DICT, dict_ptr), false, "{}")
}

#[no_mangle]
pub extern "C" fn talqor_json_dumps_list(list_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_LIST, list_ptr), false, "[]")
}

#[no_mangle]
pub extern "C" fn talqor_json_pretty_dict(dict_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_DICT, dict_ptr), true, "{}")
}

#[no_mangle]
pub extern "C" fn talqor_json_pretty_list(list_ptr: i64) -> i64 {
    talqor_json_write(tagged_to_json(TAG_LIST, list_ptr), true, "[]")
}

#[no_mangle]
pub extern "C" fn talqor_sys_arg_count() -> i64 {
    std::env::args().count() as i64
}

#[no_mangle]
pub extern "C" fn talqor_sys_arg_at(index: i64) -> i64 {
    if index < 0 {
        return string_ptr("");
    }
    let args: Vec<String> = std::env::args().collect();
    args.get(index as usize)
        .cloned()
        .map(string_ptr)
        .unwrap_or_else(|| string_ptr(""))
}

#[no_mangle]
pub extern "C" fn talqor_sys_cwd() -> i64 {
    match std::env::current_dir() {
        Ok(path) => string_ptr(path.to_string_lossy().to_string()),
        Err(_) => string_ptr(""),
    }
}

#[no_mangle]
pub extern "C" fn talqor_sys_env(name_ptr: i64) -> i64 {
    match std::env::var(clone_string(name_ptr)) {
        Ok(value) => string_ptr(value),
        Err(_) => string_ptr(""),
    }
}

#[no_mangle]
pub extern "C" fn talqor_path_join(base_ptr: i64, child_ptr: i64) -> i64 {
    let mut path = PathBuf::from(clone_string(base_ptr));
    path.push(clone_string(child_ptr));
    string_ptr(path.to_string_lossy().to_string())
}

#[no_mangle]
pub extern "C" fn talqor_path_basename(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .file_name()
        .map(|name| name.to_string_lossy().to_string())
        .unwrap_or_default();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_dirname(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .parent()
        .map(|parent| parent.to_string_lossy().to_string())
        .unwrap_or_else(|| ".".to_string());
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_stem(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .file_stem()
        .map(|stem| stem.to_string_lossy().to_string())
        .unwrap_or_default();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_extension(path_ptr: i64) -> i64 {
    let path_string = clone_string(path_ptr);
    let path = Path::new(&path_string);
    let value = path
        .extension()
        .map(|ext| ext.to_string_lossy().to_string())
        .unwrap_or_default();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_path_normalize(path_ptr: i64) -> i64 {
    let path = PathBuf::from(clone_string(path_ptr));
    let value = path
        .components()
        .collect::<PathBuf>()
        .to_string_lossy()
        .to_string();
    string_ptr(value)
}

#[no_mangle]
pub extern "C" fn talqor_time_now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_millis() as i64)
        .unwrap_or(0)
}

#[no_mangle]
pub extern "C" fn talqor_time_now_unix() -> f64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_secs_f64())
        .unwrap_or(0.0)
}

#[no_mangle]
pub extern "C" fn talqor_time_sleep_ms(ms: i64) {
    if ms <= 0 {
        return;
    }
    std::thread::sleep(std::time::Duration::from_millis(ms as u64));
}

#[no_mangle]
pub extern "C" fn talqor_hash_sha1(value_ptr: i64) -> i64 {
    let value = clone_string(value_ptr);
    let mut hasher = Sha1::new();
    hasher.update(value.as_bytes());
    let digest = hasher.finalize();
    string_ptr(digest_hex(&digest))
}

#[no_mangle]
pub extern "C" fn talqor_hash_sha256(value_ptr: i64) -> i64 {
    let value = clone_string(value_ptr);
    let mut hasher = Sha256::new();
    hasher.update(value.as_bytes());
    let digest = hasher.finalize();
    string_ptr(digest_hex(&digest))
}

#[no_mangle]
pub extern "C" fn talqor_vec_from_list(list_ptr: i64) -> i64 {
    if list_ptr == 0 {
        return talqor_vec_new();
    }
    let list = unsafe { &*(list_ptr as *const TalqorList) };
    let mut elements = Vec::with_capacity(list.data.len());
    for index in 0..list.data.len() {
        elements.push(list_number_to_f64(list, index));
    }
    talqor_vec_from_elements(elements)
}

#[no_mangle]
pub extern "C" fn talqor_vec_sum(ptr: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    vec.elements.iter().copied().sum()
}

#[no_mangle]
pub extern "C" fn talqor_vec_mean(ptr: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    let values = vec.elements.as_slice();
    if values.is_empty() {
        0.0
    } else {
        values.iter().copied().sum::<f64>() / values.len() as f64
    }
}

#[no_mangle]
pub extern "C" fn talqor_vec_dot(lhs_ptr: i64, rhs_ptr: i64) -> f64 {
    if lhs_ptr == 0 || rhs_ptr == 0 {
        return 0.0;
    }
    let lhs = unsafe { &*(lhs_ptr as *const TalqorVector) };
    let rhs = unsafe { &*(rhs_ptr as *const TalqorVector) };
    let lhs_values = lhs.elements.as_slice();
    let rhs_values = rhs.elements.as_slice();
    let len = lhs_values.len().min(rhs_values.len());
    let mut sum = 0.0;
    for index in 0..len {
        sum += lhs_values[index] * rhs_values[index];
    }
    sum
}

fn talqor_vec_binary(lhs_ptr: i64, rhs_ptr: i64, op: impl Fn(f64, f64) -> f64) -> i64 {
    if lhs_ptr == 0 || rhs_ptr == 0 {
        return talqor_vec_new();
    }
    let lhs = unsafe { &*(lhs_ptr as *const TalqorVector) };
    let rhs = unsafe { &*(rhs_ptr as *const TalqorVector) };
    let lhs_values = lhs.elements.as_slice();
    let rhs_values = rhs.elements.as_slice();
    let len = lhs_values.len().min(rhs_values.len());
    let mut out = vec![0.0; len];
    for index in 0..len {
        out[index] = op(lhs_values[index], rhs_values[index]);
    }
    talqor_vec_from_elements(out)
}

#[no_mangle]
pub extern "C" fn talqor_vec_add(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    talqor_vec_binary(lhs_ptr, rhs_ptr, |left, right| left + right)
}

#[no_mangle]
pub extern "C" fn talqor_vec_sub(lhs_ptr: i64, rhs_ptr: i64) -> i64 {
    talqor_vec_binary(lhs_ptr, rhs_ptr, |left, right| left - right)
}

#[no_mangle]
pub extern "C" fn talqor_vec_scale(ptr: i64, factor: f64) -> i64 {
    if ptr == 0 {
        return talqor_vec_new();
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    let values = vec.elements.as_slice();
    let mut out = vec![0.0; values.len()];
    for index in 0..values.len() {
        out[index] = values[index] * factor;
    }
    talqor_vec_from_elements(out)
}

#[no_mangle]
pub extern "C" fn talqor_vec_std(ptr: i64) -> f64 {
    if ptr == 0 {
        return 0.0;
    }
    let vec = unsafe { &*(ptr as *const TalqorVector) };
    let values = vec.elements.as_slice();
    if values.is_empty() {
        return 0.0;
    }
    let mean = values.iter().copied().sum::<f64>() / values.len() as f64;
    let mut squared_delta_sum = 0.0;
    for value in values {
        let delta = *value - mean;
        squared_delta_sum += delta * delta;
    }
    let variance = squared_delta_sum / values.len() as f64;
    variance.sqrt()
}

struct TalqorBrookRoute {
    method: String,
    path: String,
    body: String,
    content_type: &'static str,
}

struct TalqorBrookApp {
    addr: String,
    routes: Vec<TalqorBrookRoute>,
}

fn talqor_brook_upsert_route(
    app: &mut TalqorBrookApp,
    method: String,
    path: String,
    body: String,
    content_type: &'static str,
) {
    if let Some(route) = app
        .routes
        .iter_mut()
        .find(|route| route.method == method && route.path == path)
    {
        route.body = body;
        route.content_type = content_type;
        return;
    }
    app.routes.push(TalqorBrookRoute {
        method,
        path,
        body,
        content_type,
    });
}

#[no_mangle]
pub extern "C" fn talqor_brook_new(addr_ptr: i64) -> i64 {
    let addr = clone_string(addr_ptr);
    let addr = if addr.is_empty() {
        "127.0.0.1:8080".to_string()
    } else {
        addr
    };
    Box::into_raw(Box::new(TalqorBrookApp {
        addr,
        routes: Vec::new(),
    })) as i64
}

#[no_mangle]
pub extern "C" fn talqor_brook_text(app_ptr: i64, path_ptr: i64, body_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    talqor_brook_upsert_route(
        app,
        "GET".to_string(),
        clone_string(path_ptr),
        clone_string(body_ptr),
        "text/plain; charset=utf-8",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_object(app_ptr: i64, path_ptr: i64, dict_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_dict(dict_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        "GET".to_string(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_array(app_ptr: i64, path_ptr: i64, list_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_list(list_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        "GET".to_string(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_text_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    body_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        clone_string(body_ptr),
        "text/plain; charset=utf-8",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_html_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    body_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        clone_string(body_ptr),
        "text/html; charset=utf-8",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_object_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    dict_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_dict(dict_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_json_array_method(
    app_ptr: i64,
    method_ptr: i64,
    path_ptr: i64,
    list_ptr: i64,
) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &mut *(app_ptr as *mut TalqorBrookApp) };
    let body_ptr = talqor_json_dumps_list(list_ptr);
    let body = clone_string(body_ptr);
    talqor_arc_release(TAG_STRING, body_ptr);
    talqor_brook_upsert_route(
        app,
        clone_string(method_ptr).to_uppercase(),
        clone_string(path_ptr),
        body,
        "application/json",
    );
}

#[no_mangle]
pub extern "C" fn talqor_brook_run(app_ptr: i64) {
    if app_ptr == 0 {
        return;
    }
    let app = unsafe { &*(app_ptr as *const TalqorBrookApp) };
    let server = match tiny_http::Server::http(&app.addr) {
        Ok(server) => server,
        Err(error) => {
            raise_runtime_error(format!("brook bind error on {}: {}", app.addr, error));
            return;
        }
    };

    println!("brook listening on http://{}", app.addr);
    for request in server.incoming_requests() {
        let method = request.method().as_str().to_uppercase();
        let route = app
            .routes
            .iter()
            .find(|route| route.method == method && route.path == request.url());
        let response = if let Some(route) = route {
            let header = tiny_http::Header::from_bytes(
                b"Content-Type".as_slice(),
                route.content_type.as_bytes(),
            );
            let mut response = tiny_http::Response::from_string(route.body.clone())
                .with_status_code(tiny_http::StatusCode(200));
            if let Ok(header) = header {
                response = response.with_header(header);
            }
            response
        } else {
            tiny_http::Response::from_string("not found")
                .with_status_code(tiny_http::StatusCode(404))
        };
        let _ = request.respond(response);
    }
}

// ---------------------------------------------------------------------------
// Phase 4: Async task runtime (ADR 0003)
// ---------------------------------------------------------------------------
//
// The task ABI is intentionally tiny: one heap struct per task, polled by a
// single-threaded cooperative scheduler. A task's resume function is a
// compiler-emitted `f__resume(task) -> i64` that returns one of the TASK_*
// status codes. Timer waits park the host thread; there are no OS-level
// async primitives in v1.

/// Task "kind" tells the scheduler how to poll special built-in tasks
/// whose resume function is supplied by the runtime (timers, I/O stubs).
/// User-defined async functions all use `TASK_KIND_USER`.
pub const TASK_KIND_USER: i64 = 0;
pub const TASK_KIND_TIMER: i64 = 1;
pub const TASK_KIND_READY: i64 = 2; // already READY at construction (value literal task)
pub const TASK_KIND_IO_READ_LINE: i64 = 3;

const TASK_INLINE_I64_SLOTS: usize = 4;
const TASK_INLINE_F64_SLOTS: usize = 2;

struct TalqorIoReadLineState {
    line: Option<String>,
    error: Option<String>,
}

pub struct TalqorTask {
    pub ref_count: i64,
    pub kind: i64,
    pub state: i64,  // resume state id; 0 = first entry
    pub status: i64, // TASK_PENDING / READY / ERROR
    pub result_tag: i64,
    pub result_val: i64, // bit-packed i64/f64/bool
    pub error_tag: i64,
    pub error_val: i64,
    pub awaiting: i64,        // child task pointer (owned +1), or 0
    pub resume_fn: i64,       // function pointer to f__resume, or 0
    pub local_i64_len: usize, // total visible i64 slot count
    pub local_f64_len: usize, // total visible f64 slot count
    pub inline_i64: [i64; TASK_INLINE_I64_SLOTS],
    pub inline_f64: [f64; TASK_INLINE_F64_SLOTS],
    pub locals_i64: Vec<i64>, // overflow scalar locals above inline capacity
    pub locals_f64: Vec<f64>, // overflow float locals above inline capacity
    pub local_ptr_tags: Vec<i64>,
    pub local_ptr_values: Vec<i64>,
    pub timer_deadline_ms: i64, // 0 = no timer
    pub io_state: i64,          // task-kind-specific host state, or 0
}

impl TalqorTask {
    pub fn i64_slot_count(&self) -> usize {
        self.local_i64_len
    }

    pub fn f64_slot_count(&self) -> usize {
        self.local_f64_len
    }

    fn set_local_i64(&mut self, slot: i64, value: i64) {
        if slot < 0 {
            return;
        }
        let i = slot as usize;
        if i >= self.local_i64_len {
            return;
        }
        if i < TASK_INLINE_I64_SLOTS {
            self.inline_i64[i] = value;
        } else if let Some(slot) = self.locals_i64.get_mut(i - TASK_INLINE_I64_SLOTS) {
            *slot = value;
        }
    }

    fn get_local_i64(&self, slot: i64) -> i64 {
        if slot < 0 {
            return 0;
        }
        let i = slot as usize;
        if i >= self.local_i64_len {
            return 0;
        }
        if i < TASK_INLINE_I64_SLOTS {
            self.inline_i64[i]
        } else {
            self.locals_i64
                .get(i - TASK_INLINE_I64_SLOTS)
                .copied()
                .unwrap_or(0)
        }
    }

    fn set_local_f64(&mut self, slot: i64, value: f64) {
        if slot < 0 {
            return;
        }
        let i = slot as usize;
        if i >= self.local_f64_len {
            return;
        }
        if i < TASK_INLINE_F64_SLOTS {
            self.inline_f64[i] = value;
        } else if let Some(slot) = self.locals_f64.get_mut(i - TASK_INLINE_F64_SLOTS) {
            *slot = value;
        }
    }

    fn get_local_f64(&self, slot: i64) -> f64 {
        if slot < 0 {
            return 0.0;
        }
        let i = slot as usize;
        if i >= self.local_f64_len {
            return 0.0;
        }
        if i < TASK_INLINE_F64_SLOTS {
            self.inline_f64[i]
        } else {
            self.locals_f64
                .get(i - TASK_INLINE_F64_SLOTS)
                .copied()
                .unwrap_or(0.0)
        }
    }
}

fn task_heap_i64_slots(total_slots: usize) -> usize {
    total_slots.saturating_sub(TASK_INLINE_I64_SLOTS)
}

fn task_heap_f64_slots(total_slots: usize) -> usize {
    total_slots.saturating_sub(TASK_INLINE_F64_SLOTS)
}

fn task_allocation_bytes(i64_slots: usize, f64_slots: usize) -> usize {
    size_of::<TalqorTask>()
        + task_heap_i64_slots(i64_slots) * size_of::<i64>()
        + task_heap_f64_slots(f64_slots) * size_of::<f64>()
}

fn talqor_task_object(
    kind: i64,
    status: i64,
    result_tag: i64,
    result_val: i64,
    resume_fn: i64,
    i64_slots: usize,
    f64_slots: usize,
    timer_deadline_ms: i64,
    io_state: i64,
) -> TalqorTask {
    TalqorTask {
        ref_count: 1,
        kind,
        state: 0,
        status,
        result_tag,
        result_val,
        error_tag: TAG_NONE,
        error_val: 0,
        awaiting: 0,
        resume_fn,
        local_i64_len: i64_slots,
        local_f64_len: f64_slots,
        inline_i64: [0; TASK_INLINE_I64_SLOTS],
        inline_f64: [0.0; TASK_INLINE_F64_SLOTS],
        locals_i64: vec![0; task_heap_i64_slots(i64_slots)],
        locals_f64: vec![0.0; task_heap_f64_slots(f64_slots)],
        local_ptr_tags: Vec::new(),
        local_ptr_values: Vec::new(),
        timer_deadline_ms,
        io_state,
    }
}

fn now_ms() -> i64 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

/// Allocate a fresh user task. `num_i64_slots` / `num_f64_slots` size the
/// spill tables; the MIR builder computes these from the source function.
#[no_mangle]
pub extern "C" fn talqor_task_new(resume_fn: i64, num_i64_slots: i64, num_f64_slots: i64) -> i64 {
    let i64_slots = num_i64_slots.max(0) as usize;
    let f64_slots = num_f64_slots.max(0) as usize;
    note_task_allocation(task_allocation_bytes(i64_slots, f64_slots));
    let task = Box::new(talqor_task_object(
        TASK_KIND_USER,
        TASK_PENDING,
        TAG_NONE,
        0,
        resume_fn,
        i64_slots,
        f64_slots,
        0,
        0,
    ));
    Box::into_raw(task) as i64
}

/// Allocate a task with tagged, owning pointer spill slots. Kept separate
/// from `talqor_task_new` so the existing three-argument runtime ABI remains
/// compatible while async lowering adopts pointer-aware frames.
#[no_mangle]
pub extern "C" fn talqor_task_new_with_ptrs(
    resume_fn: i64,
    num_i64_slots: i64,
    num_f64_slots: i64,
    num_ptr_slots: i64,
) -> i64 {
    let i64_slots = num_i64_slots.max(0) as usize;
    let f64_slots = num_f64_slots.max(0) as usize;
    let ptr_slots = num_ptr_slots.max(0) as usize;
    note_task_allocation(
        task_allocation_bytes(i64_slots, f64_slots) + ptr_slots * size_of::<i64>() * 2,
    );
    let mut task = talqor_task_object(
        TASK_KIND_USER,
        TASK_PENDING,
        TAG_NONE,
        0,
        resume_fn,
        i64_slots,
        f64_slots,
        0,
        0,
    );
    task.local_ptr_tags = vec![TAG_NONE; ptr_slots];
    task.local_ptr_values = vec![0; ptr_slots];
    Box::into_raw(Box::new(task)) as i64
}

/// Construct a timer task that becomes READY after `ms` milliseconds.
#[no_mangle]
pub extern "C" fn talqor_timer_new(ms: i64) -> i64 {
    if ms <= 0 {
        note_task_allocation(task_allocation_bytes(0, 0));
        let task = Box::new(talqor_task_object(
            TASK_KIND_READY,
            TASK_READY,
            TAG_NONE,
            0,
            0,
            0,
            0,
            0,
            0,
        ));
        return Box::into_raw(task) as i64;
    }

    let deadline = now_ms().saturating_add(ms.max(0));
    note_task_allocation(task_allocation_bytes(0, 0));
    let task = Box::new(talqor_task_object(
        TASK_KIND_TIMER,
        TASK_PENDING,
        TAG_NONE,
        0,
        0,
        0,
        0,
        deadline,
        0,
    ));
    Box::into_raw(task) as i64
}

/// Construct an async stdin-line task. The blocking host read runs on a
/// helper thread; the scheduler polls a shared state cell until a line or
/// error is published.
#[no_mangle]
pub extern "C" fn talqor_io_read_line_async() -> i64 {
    use std::sync::{Arc, Mutex};

    let shared = Arc::new(Mutex::new(TalqorIoReadLineState {
        line: None,
        error: None,
    }));
    let thread_shared = Arc::clone(&shared);
    std::thread::spawn(move || {
        let mut line = String::new();
        let result = std::io::stdin().read_line(&mut line);
        let mut state = thread_shared.lock().unwrap_or_else(|e| e.into_inner());
        match result {
            Ok(_) => {
                if line.ends_with('\n') {
                    line.pop();
                    if line.ends_with('\r') {
                        line.pop();
                    }
                }
                state.line = Some(line);
            }
            Err(e) => {
                state.error = Some(format!("io_read_line_async failed: {}", e));
            }
        }
    });

    note_task_allocation(
        task_allocation_bytes(0, 0)
            + size_of::<std::sync::Arc<std::sync::Mutex<TalqorIoReadLineState>>>(),
    );
    let task = Box::new(talqor_task_object(
        TASK_KIND_IO_READ_LINE,
        TASK_PENDING,
        TAG_NONE,
        0,
        0,
        0,
        0,
        0,
        Box::into_raw(Box::new(shared)) as i64,
    ));
    Box::into_raw(task) as i64
}

// ---- state-machine helpers called from compiler-generated code ----

#[no_mangle]
pub extern "C" fn talqor_task_get_state(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    unsafe { (*(task_ptr as *const TalqorTask)).state }
}

#[no_mangle]
pub extern "C" fn talqor_task_set_state(task_ptr: i64, state: i64) {
    if task_ptr == 0 {
        return;
    }
    unsafe {
        (*(task_ptr as *mut TalqorTask)).state = state;
    }
}

#[no_mangle]
pub extern "C" fn talqor_task_set_local_i64(task_ptr: i64, slot: i64, value: i64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    task.set_local_i64(slot, value);
}

#[no_mangle]
pub extern "C" fn talqor_task_get_local_i64(task_ptr: i64, slot: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    task.get_local_i64(slot)
}

#[no_mangle]
pub extern "C" fn talqor_task_set_local_f64(task_ptr: i64, slot: i64, value: f64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    task.set_local_f64(slot, value);
}

#[no_mangle]
pub extern "C" fn talqor_task_get_local_f64(task_ptr: i64, slot: i64) -> f64 {
    if task_ptr == 0 {
        return 0.0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    task.get_local_f64(slot)
}

/// Store an owning pointer in an async frame slot.
#[no_mangle]
pub extern "C" fn talqor_task_set_local_ptr(task_ptr: i64, slot: i64, tag: i64, value: i64) {
    if task_ptr == 0 || slot < 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    let index = slot as usize;
    if index >= task.local_ptr_values.len() {
        return;
    }
    talqor_arc_retain(tag, value);
    talqor_arc_release(task.local_ptr_tags[index], task.local_ptr_values[index]);
    task.local_ptr_tags[index] = tag;
    task.local_ptr_values[index] = value;
}

/// Borrow a pointer spill slot. The task frame remains its owner.
#[no_mangle]
pub extern "C" fn talqor_task_get_local_ptr(task_ptr: i64, slot: i64) -> i64 {
    if task_ptr == 0 || slot < 0 {
        return 0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    task.local_ptr_values
        .get(slot as usize)
        .copied()
        .unwrap_or(0)
}

/// Set the child task that this task is awaiting. Transfers one ref to
/// the `awaiting` slot — the caller should not release its own reference
/// to `child`. Any prior `awaiting` child is released.
#[no_mangle]
pub extern "C" fn talqor_task_set_awaiting(task_ptr: i64, child: i64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    if task.awaiting != 0 && task.awaiting != child {
        let prev = task.awaiting;
        task.awaiting = 0;
        talqor_arc_release(TAG_TASK, prev);
    }
    task.awaiting = child;
}

/// Read the current awaiting child task pointer (or 0 if none). Used by
/// compiled resume code to re-fetch the child after a suspension.
#[no_mangle]
pub extern "C" fn talqor_task_get_awaiting(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    unsafe { (*(task_ptr as *const TalqorTask)).awaiting }
}

/// Copy a child task's error payload onto self-task's error slot and mark
/// self as ERROR. Clears and releases the awaiting child. Called by
/// compiled resume code when the awaited child is in status ERROR.
#[no_mangle]
pub extern "C" fn talqor_task_propagate_error(task_ptr: i64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    let child_ptr = task.awaiting;
    if child_ptr != 0 {
        let child = unsafe { &*(child_ptr as *const TalqorTask) };
        talqor_arc_retain(child.error_tag, child.error_val);
        talqor_arc_release(task.error_tag, task.error_val);
        task.error_tag = child.error_tag;
        task.error_val = child.error_val;
        task.awaiting = 0;
        talqor_arc_release(TAG_TASK, child_ptr);
    }
    task.status = TASK_ERROR;
}

/// Called by compiled resume code right after a `suspend` to read the
/// awaited child task's result. Returns:
///   0 — child still pending (caller should also return TASK_PENDING)
///   1 — child ready, `*out_i64` populated with the i64-packed result
///   2 — child errored, self-task marked ERROR, caller must return TASK_ERROR
/// After a READY or ERROR outcome, the awaiting child is cleared and released.
#[no_mangle]
pub extern "C" fn talqor_task_await_result(task_ptr: i64, out_i64: i64) -> i64 {
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    if task.awaiting == 0 {
        return TASK_ERROR;
    }
    // Drive the child forward.
    let child_status = talqor_task_poll(task.awaiting);
    if child_status == TASK_PENDING {
        talqor_task_note_await_pending();
        TASK_PENDING
    } else if child_status == TASK_READY {
        counter_inc(&READY_AWAIT_FAST_PATH_HITS);
        talqor_task_note_await_ready();
        let child = unsafe { &*(task.awaiting as *const TalqorTask) };
        let val = child.result_val;
        talqor_arc_retain(child.result_tag, val);
        if out_i64 != 0 {
            unsafe {
                *(out_i64 as *mut i64) = val;
            }
        }
        let prev = task.awaiting;
        task.awaiting = 0;
        talqor_arc_release(TAG_TASK, prev);
        TASK_READY
    } else {
        talqor_task_note_await_error();
        // Propagate error payload up and mark self-task errored.
        let child = unsafe { &*(task.awaiting as *const TalqorTask) };
        talqor_arc_retain(child.error_tag, child.error_val);
        talqor_arc_release(task.error_tag, task.error_val);
        task.error_tag = child.error_tag;
        task.error_val = child.error_val;
        task.status = TASK_ERROR;
        let prev = task.awaiting;
        task.awaiting = 0;
        talqor_arc_release(TAG_TASK, prev);
        TASK_ERROR
    }
}

/// Compiled resume code calls this just before returning `TASK_READY`
/// to publish the final result into the task's result slot.
#[no_mangle]
pub extern "C" fn talqor_task_set_result_i64(task_ptr: i64, tag: i64, value: i64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    talqor_arc_retain(tag, value);
    talqor_arc_release(task.result_tag, task.result_val);
    task.result_tag = tag;
    task.result_val = value;
    task.status = TASK_READY;
}

#[no_mangle]
pub extern "C" fn talqor_task_set_result_f64(task_ptr: i64, value: f64) {
    if task_ptr == 0 {
        return;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    talqor_arc_release(task.result_tag, task.result_val);
    task.result_tag = TAG_FLOAT;
    task.result_val = value.to_bits() as i64;
    task.status = TASK_READY;
}

/// Read back a task's i64-packed result. For f64 results the caller
/// must `f64::from_bits` the returned value.
#[no_mangle]
pub extern "C" fn talqor_task_get_result_i64(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return 0;
    }
    let task = unsafe { &*(task_ptr as *const TalqorTask) };
    talqor_arc_retain(task.result_tag, task.result_val);
    task.result_val
}

#[no_mangle]
pub extern "C" fn talqor_task_get_result_f64(task_ptr: i64) -> f64 {
    if task_ptr == 0 {
        return 0.0;
    }
    let bits = unsafe { (*(task_ptr as *const TalqorTask)).result_val };
    f64::from_bits(bits as u64)
}

#[no_mangle]
pub extern "C" fn talqor_task_get_status(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    unsafe { (*(task_ptr as *const TalqorTask)).status }
}

/// Cancel a task and synchronously tear down resources owned by its suspended
/// frame. Cancellation is idempotent. The task object itself remains alive
/// until its final `TAG_TASK` reference is released, so callers may safely
/// inspect the terminal status after requesting cancellation.
#[no_mangle]
pub extern "C" fn talqor_task_cancel(task_ptr: i64) -> i64 {
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    let task = unsafe { &mut *(task_ptr as *mut TalqorTask) };
    if task.status != TASK_PENDING {
        return task.status;
    }
    counter_inc(&TASK_CANCELLATIONS);

    let child = task.awaiting;
    task.awaiting = 0;
    if child != 0 && child != task_ptr {
        talqor_task_cancel(child);
        talqor_arc_release(TAG_TASK, child);
    }
    for index in 0..task.local_ptr_values.len() {
        let tag = task.local_ptr_tags[index];
        let value = task.local_ptr_values[index];
        task.local_ptr_tags[index] = TAG_NONE;
        task.local_ptr_values[index] = 0;
        talqor_arc_release(tag, value);
    }
    talqor_arc_release(task.result_tag, task.result_val);
    task.result_tag = TAG_NONE;
    task.result_val = 0;
    talqor_arc_release(task.error_tag, task.error_val);
    task.error_tag = TAG_NONE;
    task.error_val = 0;
    task.status = TASK_ERROR;
    TASK_ERROR
}

/// Poll a task once. Drives any awaited child, checks timer deadlines,
/// and invokes the resume function for user tasks.
#[no_mangle]
pub extern "C" fn talqor_task_poll(task_ptr: i64) -> i64 {
    counter_inc(&TASK_POLLS);
    if task_ptr == 0 {
        return TASK_ERROR;
    }
    // Raw pointer — we re-borrow as needed to keep the borrow checker happy
    // across the potential resume_fn call-through.
    let kind = unsafe { (*(task_ptr as *const TalqorTask)).kind };
    let status = unsafe { (*(task_ptr as *const TalqorTask)).status };
    if status == TASK_READY || status == TASK_ERROR {
        return status;
    }
    if kind == TASK_KIND_READY {
        TASK_READY
    } else if kind == TASK_KIND_TIMER {
        let deadline = unsafe { (*(task_ptr as *const TalqorTask)).timer_deadline_ms };
        if now_ms() >= deadline {
            unsafe {
                let t = &mut *(task_ptr as *mut TalqorTask);
                t.status = TASK_READY;
                t.result_tag = TAG_NONE;
                t.result_val = 0;
            }
            TASK_READY
        } else {
            TASK_PENDING
        }
    } else if kind == TASK_KIND_IO_READ_LINE {
        use std::sync::{Arc, Mutex};

        let shared_ptr = unsafe { (*(task_ptr as *const TalqorTask)).io_state };
        if shared_ptr == 0 {
            return TASK_ERROR;
        }
        let shared = unsafe { &*(shared_ptr as *const Arc<Mutex<TalqorIoReadLineState>>) };
        let mut state = shared.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(err) = state.error.take() {
            let err_ptr = string_ptr(err);
            unsafe {
                let task = &mut *(task_ptr as *mut TalqorTask);
                task.status = TASK_ERROR;
                task.error_tag = TAG_STRING;
                task.error_val = err_ptr;
            }
            TASK_ERROR
        } else if let Some(line) = state.line.take() {
            let line_ptr = string_ptr(line);
            unsafe {
                let task = &mut *(task_ptr as *mut TalqorTask);
                task.status = TASK_READY;
                task.result_tag = TAG_STRING;
                task.result_val = line_ptr;
            }
            TASK_READY
        } else {
            TASK_PENDING
        }
    } else {
        let fn_ptr = unsafe { (*(task_ptr as *const TalqorTask)).resume_fn };
        if fn_ptr == 0 {
            return TASK_ERROR;
        }
        let f: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(fn_ptr as usize) };
        let rc = f(task_ptr);
        if rc == TASK_READY || rc == TASK_ERROR {
            unsafe {
                (*(task_ptr as *mut TalqorTask)).status = rc;
            }
        }
        rc
    }
}

/// Walk the wait chain starting at `root` and return the earliest
/// future timer deadline in ms, or 0 if none is pending.
fn earliest_deadline(root: i64) -> i64 {
    let mut cur = root;
    let mut best: i64 = 0;
    while cur != 0 {
        let t = unsafe { &*(cur as *const TalqorTask) };
        if t.kind == TASK_KIND_TIMER && t.status == TASK_PENDING && t.timer_deadline_ms != 0 {
            if best == 0 || t.timer_deadline_ms < best {
                best = t.timer_deadline_ms;
            }
        }
        cur = t.awaiting;
    }
    best
}

/// Blocking driver: repeatedly polls `root_task` until it reaches
/// READY or ERROR. Parks the host thread on the earliest timer deadline
/// when the top poll returns PENDING. Returns the final status code.
#[no_mangle]
pub extern "C" fn talqor_task_run(root_task: i64) -> i64 {
    if root_task == 0 {
        return TASK_ERROR;
    }
    loop {
        let rc = talqor_task_poll(root_task);
        if rc != TASK_PENDING {
            return rc;
        }
        let deadline = earliest_deadline(root_task);
        let now = now_ms();
        if deadline > now {
            let sleep_ms = (deadline - now).min(1000);
            std::thread::sleep(std::time::Duration::from_millis(sleep_ms as u64));
        } else if deadline == 0 {
            // No timer in the wait chain and still pending → nothing to wait
            // on. v1 has no external wakers, so treat this as progress-less
            // and yield the CPU briefly to avoid a hot spin.
            std::thread::yield_now();
        }
    }
}

// ---------------------------------------------------------------------------
// Python embedding bridge (ADR 0004)
// ---------------------------------------------------------------------------

#[cfg(feature = "python")]
use pyo3::IntoPyObjectExt;

/// Heap wrapper for a Python object managed by Talqor's ARC.
/// `inner` is a GIL-independent owned reference (`Py<PyAny>`).
/// Dropping the wrapper decrements the CPython reference count.
#[cfg(feature = "python")]
pub struct TalqorPyObject {
    pub ref_count: i64,
    pub inner: pyo3::Py<pyo3::PyAny>,
}

/// Helper: read a Talqor heap string (`TalqorString` ptr) as a Rust `&str`.
#[cfg(feature = "python")]
unsafe fn read_talqor_str<'a>(ptr: i64) -> &'a str {
    if ptr == 0 {
        ""
    } else {
        string_ref(ptr).as_str()
    }
}

/// Helper: allocate a TalqorPyObject on the heap with ref_count = 1.
#[cfg(feature = "python")]
fn wrap_py_object(obj: pyo3::Py<pyo3::PyAny>) -> i64 {
    let wrapper = Box::new(TalqorPyObject {
        ref_count: 1,
        inner: obj,
    });
    Box::into_raw(wrapper) as i64
}

/// Helper: raise a Talqor exception from a Python error.
#[cfg(feature = "python")]
fn raise_from_py_err(e: pyo3::PyErr) {
    raise_runtime_error(format!("Python error: {}", e));
}

// -- Import / Call / Attribute access --

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_import(name_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| {
        let name = unsafe { read_talqor_str(name_ptr) };
        match py.import(name) {
            Ok(module) => wrap_py_object(module.into_any().unbind()),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_call(obj_ptr: i64, method_ptr: i64, args_list: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let method = unsafe { read_talqor_str(method_ptr) };
        let py_args = list_to_py_tuple(py, args_list);
        match wrapper.inner.call_method1(py, method, py_args) {
            Ok(result) => wrap_py_object(result),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_call_func(func_ptr: i64, args_list: i64) -> i64 {
    use pyo3::prelude::*;
    if func_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(func_ptr as *const TalqorPyObject) };
        let py_args = list_to_py_tuple(py, args_list);
        match wrapper.inner.call1(py, py_args) {
            Ok(result) => wrap_py_object(result),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_getattr(obj_ptr: i64, name_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let name = unsafe { read_talqor_str(name_ptr) };
        match wrapper.inner.getattr(py, name) {
            Ok(attr) => wrap_py_object(attr),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_setattr(obj_ptr: i64, name_ptr: i64, val_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 || val_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let name = unsafe { read_talqor_str(name_ptr) };
        let val_wrapper = unsafe { &*(val_ptr as *const TalqorPyObject) };
        match wrapper.inner.setattr(py, name, &val_wrapper.inner) {
            Ok(_) => 0,
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

// -- Python → Talqor type conversion --

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_int(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.extract::<i64>(py) {
            Ok(v) => v,
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_float(obj_ptr: i64) -> f64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0.0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.extract::<f64>(py) {
            Ok(v) => v,
            Err(e) => {
                raise_from_py_err(e);
                0.0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_str(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return string_ptr("");
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.bind(py).str() {
            Ok(s) => {
                let rs = s.to_str().unwrap_or("<py str error>").to_string();
                string_ptr(rs)
            }
            Err(e) => {
                raise_from_py_err(e);
                string_ptr("")
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_bool(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        match wrapper.inner.extract::<bool>(py) {
            Ok(v) => {
                if v {
                    1
                } else {
                    0
                }
            }
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_list(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyList;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let bound = wrapper.inner.bind(py);
        let Ok(py_list) = bound.downcast::<PyList>() else {
            raise_from_py_err(pyo3::exceptions::PyTypeError::new_err("expected a list").into());
            return 0;
        };
        let tq_list = talqor_list_new();
        for item in py_list.iter() {
            // Wrap each item as a PyObject and add it to the Talqor list.
            let py_obj: pyo3::Py<pyo3::PyAny> = item.unbind();
            let wrapped = wrap_py_object(py_obj);
            talqor_list_push(tq_list, TAG_PYOBJECT, wrapped);
            talqor_arc_release(TAG_PYOBJECT, wrapped);
        }
        tq_list
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_to_dict(obj_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyDict;
    if obj_ptr == 0 {
        raise_runtime_error("Python error: null PyObject pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let wrapper = unsafe { &*(obj_ptr as *const TalqorPyObject) };
        let bound = wrapper.inner.bind(py);
        let Ok(py_dict) = bound.downcast::<PyDict>() else {
            raise_from_py_err(pyo3::exceptions::PyTypeError::new_err("expected a dict").into());
            return 0;
        };
        let tq_dict = talqor_dict_new();
        for (key, val) in py_dict.iter() {
            // Convert key to string (v1 dicts have string keys).
            let key_str = key.str().map(|s| s.to_string()).unwrap_or_default();
            let key_ptr = string_ptr(key_str);
            let val_py: pyo3::Py<pyo3::PyAny> = val.unbind();
            let val_wrapped = wrap_py_object(val_py);
            talqor_dict_set(tq_dict, key_ptr, TAG_PYOBJECT, val_wrapped);
            talqor_arc_release(TAG_STRING, key_ptr);
            talqor_arc_release(TAG_PYOBJECT, val_wrapped);
        }
        tq_dict
    })
}

// -- Talqor → Python type conversion --

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_int(val: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| match val.into_py_any(py) {
        Ok(obj) => wrap_py_object(obj),
        Err(e) => {
            raise_from_py_err(e);
            0
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_float(val: f64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| match val.into_py_any(py) {
        Ok(obj) => wrap_py_object(obj),
        Err(e) => {
            raise_from_py_err(e);
            0
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_str(str_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| {
        let s = unsafe { read_talqor_str(str_ptr) };
        match s.into_py_any(py) {
            Ok(obj) => wrap_py_object(obj),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_bool(val: i64) -> i64 {
    use pyo3::prelude::*;
    Python::with_gil(|py| {
        let b = val != 0;
        match b.into_py_any(py) {
            Ok(obj) => wrap_py_object(obj),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_list(list_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyList;
    if list_ptr == 0 {
        raise_runtime_error("Python error: null list pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let tq_list = unsafe { &*(list_ptr as *const TalqorList) };
        let items: Vec<pyo3::Py<pyo3::PyAny>> = tq_list
            .tags
            .iter()
            .zip(tq_list.data.iter())
            .map(|(&tag, &val)| tagged_to_py(py, tag, val))
            .collect();
        match PyList::new(py, items) {
            Ok(py_list) => wrap_py_object(py_list.into_any().unbind()),
            Err(e) => {
                raise_from_py_err(e);
                0
            }
        }
    })
}

#[cfg(feature = "python")]
#[no_mangle]
pub extern "C" fn talqor_py_from_dict(dict_ptr: i64) -> i64 {
    use pyo3::prelude::*;
    use pyo3::types::PyDict;
    if dict_ptr == 0 {
        raise_runtime_error("Python error: null dict pointer");
        return 0;
    }
    Python::with_gil(|py| {
        let tq_dict = unsafe { &*(dict_ptr as *const TalqorDict) };
        let py_dict = PyDict::new(py);
        let len = tq_dict
            .keys
            .len()
            .min(tq_dict.value_tags.len())
            .min(tq_dict.value_data.len());
        for i in 0..len {
            let key = &tq_dict.keys[i];
            let tag = tq_dict.value_tags[i];
            let val = tq_dict.value_data[i];
            let py_val = tagged_to_py(py, tag, val);
            if let Err(e) = py_dict.set_item(key.as_str(), py_val) {
                raise_from_py_err(e);
                return 0;
            }
        }
        wrap_py_object(py_dict.into_any().unbind())
    })
}

// -- Helpers --

/// Convert a tagged Talqor value to a Python object.
#[cfg(feature = "python")]
fn tagged_to_py(py: pyo3::Python<'_>, tag: i64, val: i64) -> pyo3::Py<pyo3::PyAny> {
    let result = match tag {
        TAG_INT => val.into_py_any(py),
        TAG_FLOAT => {
            let f = f64::from_bits(val as u64);
            f.into_py_any(py)
        }
        TAG_BOOL => {
            let b = val != 0;
            b.into_py_any(py)
        }
        TAG_STRING => {
            let s = unsafe { read_talqor_str(val) };
            s.into_py_any(py)
        }
        TAG_PYOBJECT => {
            return if val == 0 {
                py.None()
            } else {
                let wrapper = unsafe { &*(val as *const TalqorPyObject) };
                wrapper.inner.clone_ref(py)
            };
        }
        TAG_NONE => return py.None(),
        _ => return py.None(),
    };
    match result {
        Ok(obj) => obj,
        Err(e) => {
            raise_from_py_err(e);
            py.None()
        }
    }
}

/// Convert a TalqorList into a Python tuple (for function call arguments).
#[cfg(feature = "python")]
fn list_to_py_tuple<'py>(
    py: pyo3::Python<'py>,
    list_ptr: i64,
) -> pyo3::Bound<'py, pyo3::types::PyTuple> {
    use pyo3::types::PyTuple;
    if list_ptr == 0 {
        return PyTuple::empty(py);
    }
    let tq_list = unsafe { &*(list_ptr as *const TalqorList) };
    let items: Vec<pyo3::Py<pyo3::PyAny>> = tq_list
        .tags
        .iter()
        .zip(tq_list.data.iter())
        .map(|(&tag, &val)| tagged_to_py(py, tag, val))
        .collect();
    match PyTuple::new(py, items) {
        Ok(tuple) => tuple,
        Err(e) => {
            raise_from_py_err(e);
            PyTuple::empty(py)
        }
    }
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use std::sync::{Mutex, MutexGuard};

    use super::*;

    static RUNTIME_COUNTER_TEST_LOCK: Mutex<()> = Mutex::new(());

    fn runtime_counter_test_lock() -> MutexGuard<'static, ()> {
        RUNTIME_COUNTER_TEST_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// A no-op resume function for testing: immediately returns TASK_READY.
    extern "C" fn dummy_resume(task_ptr: i64) -> i64 {
        talqor_task_set_result_i64(task_ptr, TAG_INT, 99);
        TASK_READY
    }

    #[test]
    fn container_headers_have_backend_stable_offsets() {
        assert_eq!(std::mem::offset_of!(TalqorString, value), 0);
        assert_eq!(std::mem::offset_of!(TalqorList, len), 8);
        assert_eq!(std::mem::offset_of!(TalqorList, data_ptr), 16);
        assert_eq!(std::mem::offset_of!(TalqorVector, len), 8);
        assert_eq!(std::mem::offset_of!(TalqorVector, data_ptr), 16);
    }

    #[test]
    fn test_io_read_line_task_pending_to_ready() {
        use std::sync::{Arc, Mutex};

        let shared = Arc::new(Mutex::new(TalqorIoReadLineState {
            line: None,
            error: None,
        }));
        let ptr = Box::into_raw(Box::new(talqor_task_object(
            TASK_KIND_IO_READ_LINE,
            TASK_PENDING,
            TAG_NONE,
            0,
            0,
            0,
            0,
            0,
            Box::into_raw(Box::new(Arc::clone(&shared))) as i64,
        ))) as i64;

        assert_eq!(talqor_task_poll(ptr), TASK_PENDING);

        {
            let mut state = shared.lock().unwrap_or_else(|e| e.into_inner());
            state.line = Some("phase4".to_string());
        }

        assert_eq!(talqor_task_poll(ptr), TASK_READY);
        assert_eq!(
            unsafe { &*(talqor_task_get_result_i64(ptr) as *const String) },
            "phase4"
        );

        talqor_arc_release(TAG_TASK, ptr);
    }

    #[test]
    fn test_task_new_and_poll() {
        let ptr = talqor_task_new(dummy_resume as *const () as i64, 2, 1);
        assert_ne!(ptr, 0);
        let task = unsafe { &*(ptr as *const TalqorTask) };
        assert_eq!(task.ref_count, 1);
        assert_eq!(task.state, 0);
        assert_eq!(task.status, TASK_PENDING);
        assert_eq!(task.i64_slot_count(), 2);
        assert_eq!(task.f64_slot_count(), 1);
        assert!(task.locals_i64.is_empty());
        assert!(task.locals_f64.is_empty());

        // Poll drives the dummy resume → READY with result 99.
        let status = talqor_task_poll(ptr);
        assert_eq!(status, TASK_READY);
        assert_eq!(talqor_task_get_result_i64(ptr), 99);

        // Cleanup.
        talqor_arc_release(TAG_TASK, ptr);
    }

    #[test]
    fn test_zero_timer_is_ready_without_poll_delay() {
        let ptr = talqor_timer_new(0);
        assert_ne!(ptr, 0);
        let task = unsafe { &*(ptr as *const TalqorTask) };
        assert_eq!(task.kind, TASK_KIND_READY);
        assert_eq!(task.status, TASK_READY);
        assert_eq!(talqor_task_poll(ptr), TASK_READY);
        talqor_arc_release(TAG_TASK, ptr);
    }

    #[test]
    fn test_task_set_get_locals() {
        let ptr = talqor_task_new(dummy_resume as *const () as i64, 4, 2);

        talqor_task_set_local_i64(ptr, 0, 42);
        talqor_task_set_local_i64(ptr, 3, -7);
        assert_eq!(talqor_task_get_local_i64(ptr, 0), 42);
        assert_eq!(talqor_task_get_local_i64(ptr, 3), -7);
        // Unset slots remain zero.
        assert_eq!(talqor_task_get_local_i64(ptr, 1), 0);

        talqor_task_set_local_f64(ptr, 0, 3.14);
        talqor_task_set_local_f64(ptr, 1, -2.718);
        assert!((talqor_task_get_local_f64(ptr, 0) - 3.14).abs() < 1e-10);
        assert!((talqor_task_get_local_f64(ptr, 1) - (-2.718)).abs() < 1e-10);

        talqor_arc_release(TAG_TASK, ptr);

        let overflow_ptr = talqor_task_new(dummy_resume as *const () as i64, 6, 3);
        talqor_task_set_local_i64(overflow_ptr, 5, 1234);
        talqor_task_set_local_f64(overflow_ptr, 2, 6.25);
        assert_eq!(talqor_task_get_local_i64(overflow_ptr, 5), 1234);
        assert!((talqor_task_get_local_f64(overflow_ptr, 2) - 6.25).abs() < 1e-10);
        assert_eq!(talqor_task_get_local_i64(overflow_ptr, 6), 0);
        assert_eq!(talqor_task_get_local_f64(overflow_ptr, 3), 0.0);

        let overflow_task = unsafe { &*(overflow_ptr as *const TalqorTask) };
        assert_eq!(overflow_task.i64_slot_count(), 6);
        assert_eq!(overflow_task.f64_slot_count(), 3);
        assert_eq!(overflow_task.locals_i64.len(), 2);
        assert_eq!(overflow_task.locals_f64.len(), 1);
        talqor_arc_release(TAG_TASK, overflow_ptr);
    }

    #[test]
    fn test_task_set_awaiting_releases_prev() {
        let parent = talqor_task_new(dummy_resume as *const () as i64, 0, 0);
        let child1 = talqor_task_new(dummy_resume as *const () as i64, 0, 0);
        let child2 = talqor_task_new(dummy_resume as *const () as i64, 0, 0);

        // Bump child1 so it survives the first set_awaiting swap.
        talqor_arc_retain(TAG_TASK, child1);
        assert_eq!(unsafe { (*(child1 as *const TalqorTask)).ref_count }, 2);

        talqor_task_set_awaiting(parent, child1);
        assert_eq!(unsafe { (*(parent as *const TalqorTask)).awaiting }, child1);

        // Replace with child2 — should release child1 once (rc 2→1).
        talqor_task_set_awaiting(parent, child2);
        assert_eq!(unsafe { (*(parent as *const TalqorTask)).awaiting }, child2);
        assert_eq!(unsafe { (*(child1 as *const TalqorTask)).ref_count }, 1);

        // Cleanup: release child1 manually, parent release chain frees child2.
        talqor_arc_release(TAG_TASK, child1);
        talqor_arc_release(TAG_TASK, parent);
    }

    #[test]
    fn test_vec_with_capacity_and_bulk_kernels_preserve_semantics() {
        let vec = talqor_vec_with_capacity(4);
        talqor_vec_push(vec, 1.0);
        talqor_vec_push(vec, 2.0);
        talqor_vec_push(vec, 3.0);
        talqor_vec_push(vec, 4.0);

        assert_eq!(talqor_vec_len(vec), 4);
        {
            let raw = unsafe { &*(vec as *const TalqorVector) };
            assert_eq!(raw.len, 4);
            assert_eq!(raw.data_ptr, raw.elements.as_ptr());
        }
        assert!((talqor_vec_sum(vec) - 10.0).abs() < 1e-10);
        assert!((talqor_vec_mean(vec) - 2.5).abs() < 1e-10);
        assert!((talqor_vec_std(vec) - 1.118033988749895).abs() < 1e-10);

        let scaled = talqor_vec_scale(vec, 2.0);
        assert_eq!(talqor_vec_len(scaled), 4);
        assert!((talqor_vec_get(scaled, 0) - 2.0).abs() < 1e-10);
        assert!((talqor_vec_get(scaled, 3) - 8.0).abs() < 1e-10);

        let added = talqor_vec_add(vec, scaled);
        assert_eq!(talqor_vec_len(added), 4);
        assert!((talqor_vec_get(added, 2) - 9.0).abs() < 1e-10);
        assert!((talqor_vec_dot(vec, scaled) - 60.0).abs() < 1e-10);

        talqor_arc_release(TAG_VECTOR, added);
        talqor_arc_release(TAG_VECTOR, scaled);
        talqor_arc_release(TAG_VECTOR, vec);
    }

    #[test]
    fn unchecked_vector_intrinsic_loads_without_counting_a_bounds_check() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let vec = talqor_vec_with_capacity(2);
        talqor_vec_push(vec, 4.0);
        talqor_vec_push(vec, 9.0);

        assert_eq!(talqor_intrinsic_vector_load_unchecked(vec, 1), 9.0);
        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.bounds_checks, 0);
        assert_eq!(counters.fused_element_loads, 1);
        assert_eq!(counters.typed_container_hits, 1);
        talqor_arc_release(TAG_VECTOR, vec);
    }

    #[test]
    fn test_list_with_capacity_preserves_push_semantics() {
        let list = talqor_list_with_capacity(4);
        {
            let raw = unsafe { &*(list as *const TalqorList) };
            assert!(raw.data.capacity() >= 4);
            assert!(raw.tags.capacity() >= 4);
        }

        talqor_list_push(list, TAG_INT, 7);
        talqor_list_push_f64(list, 2.5);
        assert_eq!(talqor_list_len(list), 2);
        {
            let raw = unsafe { &*(list as *const TalqorList) };
            assert_eq!(raw.len, 2);
        }
        assert_eq!(talqor_list_get_tag(list, 0), TAG_INT);
        assert_eq!(talqor_list_get_data(list, 0), 7);
        assert_eq!(talqor_list_get_tag(list, 1), TAG_FLOAT);
        assert!((talqor_list_get_data_f64(list, 1) - 2.5).abs() < 1e-10);

        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn runtime_counters_are_disabled_by_default() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_set_enabled(false);
        runtime_counters_reset();

        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 1);
        talqor_arc_release(TAG_LIST, list);

        assert_eq!(runtime_counters_snapshot(), RuntimeCounters::default());
    }

    #[test]
    fn runtime_counters_increment_on_representative_paths() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 1);
        assert_eq!(talqor_list_get_data(list, 0), 1);
        assert_eq!(talqor_intrinsic_list_len_known(list), 1);

        let hello = talqor_str_lit(b"hello".as_ptr(), 5);
        let world = talqor_str_lit(b"world".as_ptr(), 5);
        let joined = talqor_str_concat(hello, world);
        assert_eq!(talqor_str_len(joined), 10);

        let task = talqor_timer_new(0);
        assert_eq!(talqor_task_poll(task), TASK_READY);

        talqor_arc_retain(TAG_LIST, list);
        talqor_arc_release(TAG_LIST, list);
        talqor_arc_release(TAG_LIST, list);
        talqor_arc_release(TAG_TASK, task);

        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert!(counters.allocation_count >= 4, "{counters:?}");
        assert!(counters.allocation_bytes > 0, "{counters:?}");
        assert!(counters.bounds_checks >= 1, "{counters:?}");
        assert!(counters.arc_retain_calls >= 1, "{counters:?}");
        assert!(counters.arc_release_calls >= 3, "{counters:?}");
        assert!(counters.string_allocations >= 3, "{counters:?}");
        assert!(counters.string_bytes_copied >= 20, "{counters:?}");
        assert!(counters.task_allocations >= 1, "{counters:?}");
        assert!(counters.task_polls >= 1, "{counters:?}");
        assert!(counters.runtime_intrinsic_calls >= 1, "{counters:?}");
    }

    #[test]
    fn typed_i64_buffer_runtime_fallback_has_one_data_plane() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let buffer = talqor_intrinsic_buffer_i64_new(4);
        talqor_intrinsic_buffer_i64_push_unchecked(buffer, 11);
        talqor_intrinsic_buffer_i64_push_unchecked(buffer, 17);
        assert_eq!(talqor_intrinsic_buffer_i64_load_unchecked(buffer, 0), 11);
        assert_eq!(talqor_intrinsic_buffer_i64_load_unchecked(buffer, 1), 17);
        let raw = unsafe { &*(buffer as *const TalqorList) };
        assert_eq!(raw.len, 2);
        assert!(raw.tags.capacity() == 0);
        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.allocation_count, 1, "{counters:?}");
        assert_eq!(counters.typed_container_hits, 1, "{counters:?}");
        assert_eq!(counters.list_capacity_grows, 0, "{counters:?}");
        assert_eq!(counters.bounds_checks, 0, "{counters:?}");
        unsafe { drop(Box::from_raw(buffer as *mut TalqorList)) };
    }

    #[test]
    fn typed_f64_and_bool_buffers_preserve_edge_bits_and_canonicalize_bool() {
        let f64_buffer = talqor_intrinsic_buffer_f64_new(4);
        for value in [f64::NAN, -0.0, f64::INFINITY, f64::NEG_INFINITY] {
            talqor_intrinsic_buffer_f64_push_unchecked(f64_buffer, value);
        }
        assert!(talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 0).is_nan());
        assert_eq!(
            talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 1).to_bits(),
            (-0.0f64).to_bits()
        );
        assert_eq!(
            talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 2),
            f64::INFINITY
        );
        assert_eq!(
            talqor_intrinsic_buffer_f64_load_unchecked(f64_buffer, 3),
            f64::NEG_INFINITY
        );

        let bool_buffer = talqor_intrinsic_buffer_bool_new(3);
        for value in [0, -9, 42] {
            talqor_intrinsic_buffer_bool_push_unchecked(bool_buffer, value);
        }
        assert_eq!(
            talqor_intrinsic_buffer_bool_load_unchecked(bool_buffer, 0),
            0
        );
        assert_eq!(
            talqor_intrinsic_buffer_bool_load_unchecked(bool_buffer, 1),
            1
        );
        assert_eq!(
            talqor_intrinsic_buffer_bool_load_unchecked(bool_buffer, 2),
            1
        );
        unsafe {
            drop(Box::from_raw(f64_buffer as *mut TalqorList));
            drop(Box::from_raw(bool_buffer as *mut TalqorList));
        }
    }

    #[test]
    fn v15_runtime_counter_families_smoke() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);

        let builder = talqor_intrinsic_string_builder_new(1);
        let builder =
            talqor_intrinsic_string_builder_append_literal(builder, b"talqor".as_ptr(), 6);
        let builder = talqor_intrinsic_string_builder_append_int(builder, 42);
        let builder = talqor_intrinsic_string_builder_append_float(builder, 3.0);
        let builder = talqor_intrinsic_string_builder_append_bool(builder, 1);
        let finished = talqor_intrinsic_string_builder_finish(builder);
        assert_eq!(talqor_str_len(finished), 15);

        let list = talqor_list_with_capacity(1);
        talqor_intrinsic_list_push_reserved(list, TAG_INT, 7);
        assert_eq!(talqor_intrinsic_list_get_data_fused_i64(list, 0), 7);
        let buffer = talqor_intrinsic_buffer_i64_new(1);
        talqor_intrinsic_buffer_i64_push_unchecked(buffer, 9);
        assert_eq!(talqor_intrinsic_buffer_i64_load_unchecked(buffer, 0), 9);
        unsafe { drop(Box::from_raw(buffer as *mut TalqorList)) };
        counter_inc(&BORROWED_SLICE_INVALIDATIONS);
        counter_inc(&TYPED_CONTAINER_MATERIALIZATIONS);
        counter_inc(&REGION_ALLOCATIONS);
        counter_add(&REGION_ALLOCATION_BYTES, 64);
        counter_inc(&JSON_LITERAL_SPECIALIZATION_HITS);
        counter_inc(&SYNC_SHADOW_CLONE_HITS);
        counter_inc(&TASK_ELISIONS);

        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert!(counters.string_builder_grows >= 1, "{counters:?}");
        assert_eq!(counters.text_sink_appends, 4, "{counters:?}");
        assert_eq!(counters.text_materializations, 1, "{counters:?}");
        assert_eq!(counters.direct_numeric_appends, 3, "{counters:?}");
        assert_eq!(counters.static_string_view_hits, 1, "{counters:?}");
        assert_eq!(counters.borrowed_slice_hits, 1, "{counters:?}");
        assert_eq!(counters.borrowed_slice_invalidations, 1, "{counters:?}");
        assert_eq!(counters.typed_container_hits, 2, "{counters:?}");
        assert_eq!(counters.typed_container_materializations, 1, "{counters:?}");
        assert_eq!(counters.fused_element_loads, 1, "{counters:?}");
        assert_eq!(counters.reserved_list_pushes, 2, "{counters:?}");
        assert_eq!(counters.region_allocations, 1, "{counters:?}");
        assert_eq!(counters.region_allocation_bytes, 64, "{counters:?}");
        assert_eq!(counters.json_literal_specialization_hits, 1, "{counters:?}");
        assert_eq!(counters.sync_shadow_clone_hits, 1, "{counters:?}");
        assert_eq!(counters.task_elisions, 1, "{counters:?}");
    }

    #[test]
    fn string_builder_len_and_clear_reuse_the_allocation() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let builder = talqor_intrinsic_string_builder_new(64);
        let builder = talqor_intrinsic_string_builder_append_int(builder, -42);
        assert_eq!(talqor_intrinsic_string_builder_len(builder), 3);
        let capacity = unsafe { (&*(builder as *const String)).capacity() };

        let builder = talqor_intrinsic_string_builder_clear(builder);
        assert_eq!(talqor_intrinsic_string_builder_len(builder), 0);
        assert_eq!(
            unsafe { (&*(builder as *const String)).capacity() },
            capacity
        );

        let builder = talqor_intrinsic_string_builder_append_bool(builder, 1);
        assert_eq!(unsafe { &*(builder as *const String) }, "true");
        runtime_counters_set_enabled(false);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.text_sink_len_reads, 2);
        assert_eq!(counters.text_sink_clears, 1);
    }

    #[test]
    fn string_builder_decimal_conversion_covers_i64_edges_and_templates() {
        for (value, expected) in [
            (i64::MIN, "-9223372036854775808"),
            (-1, "-1"),
            (0, "0"),
            (7, "7"),
            (i64::MAX, "9223372036854775807"),
        ] {
            let builder = talqor_intrinsic_string_builder_new(32);
            let builder = talqor_intrinsic_string_builder_append_int(builder, value);
            assert_eq!(unsafe { &*(builder as *const String) }, expected);
        }

        let builder = talqor_intrinsic_string_builder_new(32);
        let builder = talqor_intrinsic_string_builder_append_decorated_int(
            builder,
            b"value=".as_ptr(),
            6,
            i64::MIN,
            b";".as_ptr(),
            1,
        );
        assert_eq!(
            unsafe { &*(builder as *const String) },
            "value=-9223372036854775808;"
        );
    }

    #[test]
    fn test_vec_from_list_converts_numeric_tags() {
        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 3);
        talqor_list_push(list, TAG_FLOAT, 2.5f64.to_bits() as i64);
        talqor_list_push(list, TAG_BOOL, 1);

        let vec = talqor_vec_from_list(list);
        assert_eq!(talqor_vec_len(vec), 3);
        assert!((talqor_vec_get(vec, 0) - 3.0).abs() < 1e-10);
        assert!((talqor_vec_get(vec, 1) - 2.5).abs() < 1e-10);
        assert!((talqor_vec_get(vec, 2) - 1.0).abs() < 1e-10);

        talqor_arc_release(TAG_VECTOR, vec);
        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn arc_strings_survive_aliases_and_recursive_list_overwrite() {
        let first = string_ptr("first");
        let second = string_ptr("second");
        let list = talqor_list_new();

        talqor_list_push(list, TAG_STRING, first);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);

        talqor_list_set(list, 0, TAG_STRING, second);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 2);
        let borrowed_copy = talqor_list_get_data(list, 0);
        assert_eq!(clone_string(borrowed_copy), "second");
        talqor_arc_release(TAG_STRING, borrowed_copy);

        talqor_arc_release(TAG_STRING, first);
        talqor_arc_release(TAG_STRING, second);
        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn arc_closure_capture_overwrite_retains_new_and_releases_old() {
        let first = string_ptr("captured-a");
        let second = string_ptr("captured-b");
        let closure = talqor_closure_new(0, 1);

        talqor_closure_set_env(closure, 0, first);
        talqor_closure_set_env_tag(closure, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);

        talqor_closure_set_env(closure, 0, second);
        talqor_closure_set_env_tag(closure, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 2);

        talqor_arc_release(TAG_STRING, first);
        talqor_arc_release(TAG_STRING, second);
        talqor_arc_release(TAG_CLOSURE, closure);
    }

    #[test]
    fn arc_object_field_and_task_pointer_slot_own_overwrites() {
        let first = string_ptr("owned-a");
        let second = string_ptr("owned-b");
        let object = talqor_obj_new(1, 1);

        talqor_obj_set(object, 0, first);
        talqor_obj_set_tag(object, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);
        talqor_obj_set(object, 0, second);
        talqor_obj_set_tag(object, 0, TAG_STRING);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 2);

        let task = talqor_task_new_with_ptrs(0, 0, 0, 1);
        talqor_task_set_local_ptr(task, 0, TAG_STRING, first);
        assert_eq!(talqor_task_get_local_ptr(task, 0), first);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 2);
        talqor_task_set_local_ptr(task, 0, TAG_STRING, second);
        assert_eq!(unsafe { (*(first as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(second as *const TalqorString)).ref_count }, 3);

        talqor_arc_release(TAG_STRING, first);
        talqor_arc_release(TAG_STRING, second);
        talqor_arc_release(TAG_OBJECT, object);
        talqor_arc_release(TAG_TASK, task);
    }

    #[test]
    fn task_cancellation_releases_await_chain_and_pointer_spills_once() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let captured = string_ptr("cancelled-frame");
        let parent = talqor_task_new_with_ptrs(dummy_resume as *const () as i64, 0, 0, 1);
        let child = talqor_timer_new(60_000);
        talqor_arc_retain(TAG_TASK, child);
        talqor_task_set_local_ptr(parent, 0, TAG_STRING, captured);
        talqor_task_set_awaiting(parent, child);
        assert_eq!(unsafe { (*(captured as *const TalqorString)).ref_count }, 2);
        assert_eq!(unsafe { (*(child as *const TalqorTask)).ref_count }, 2);

        assert_eq!(talqor_task_cancel(parent), TASK_ERROR);
        assert_eq!(talqor_task_cancel(parent), TASK_ERROR);
        assert_eq!(talqor_task_get_status(parent), TASK_ERROR);
        assert_eq!(talqor_task_get_status(child), TASK_ERROR);
        assert_eq!(unsafe { (*(captured as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(child as *const TalqorTask)).ref_count }, 1);
        let counters = runtime_counters_snapshot();
        assert_eq!(counters.task_allocations, 2);
        assert!(counters.task_allocation_bytes >= 2 * size_of::<TalqorTask>() as u64);
        assert_eq!(counters.task_cancellations, 2);

        talqor_arc_release(TAG_STRING, captured);
        talqor_arc_release(TAG_TASK, child);
        talqor_arc_release(TAG_TASK, parent);
        runtime_counters_set_enabled(false);
    }

    #[test]
    fn ownership_stress_balances_nested_container_and_cancelled_frame_allocations() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        for index in 0..2_000 {
            let value = string_ptr(format!("owned-{index}"));
            let list = talqor_list_new();
            talqor_list_push(list, TAG_STRING, value);
            let task = talqor_task_new_with_ptrs(dummy_resume as *const () as i64, 0, 0, 1);
            talqor_task_set_local_ptr(task, 0, TAG_LIST, list);

            talqor_arc_release(TAG_STRING, value);
            talqor_arc_release(TAG_LIST, list);
            assert_eq!(talqor_task_cancel(task), TASK_ERROR);
            talqor_arc_release(TAG_TASK, task);
        }
        let counters = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(counters.allocation_count, 6_000);
        assert_eq!(counters.arc_deallocations, 6_000);
        assert_eq!(counters.task_allocations, 2_000);
        assert_eq!(counters.task_cancellations, 2_000);
    }

    #[test]
    fn immortal_literal_arc_and_builder_copy_on_write() {
        let _guard = runtime_counter_test_lock();
        runtime_counters_reset();
        runtime_counters_set_enabled(true);
        let literal = talqor_str_lit_immortal(b"literal".as_ptr(), 7);
        assert_eq!(
            unsafe { (*(literal as *const TalqorString)).ref_count },
            IMMORTAL_STRING_REFCOUNT
        );
        talqor_arc_retain(TAG_STRING, literal);
        talqor_arc_release(TAG_STRING, literal);
        assert_eq!(
            unsafe { (*(literal as *const TalqorString)).ref_count },
            IMMORTAL_STRING_REFCOUNT
        );

        let list = talqor_list_new();
        talqor_list_push(list, TAG_STRING, literal);
        talqor_arc_release(TAG_LIST, list);
        assert_eq!(clone_string(literal), "literal");

        let mutable = talqor_intrinsic_string_builder_append_literal(literal, b"!".as_ptr(), 1);
        assert_ne!(mutable, literal);
        assert_eq!(clone_string(literal), "literal");
        assert_eq!(clone_string(mutable), "literal!");
        talqor_arc_release(TAG_STRING, mutable);
        let counters = runtime_counters_snapshot();
        runtime_counters_set_enabled(false);
        assert_eq!(counters.string_allocations, 2); // one immortal header + one COW builder
    }

    #[test]
    fn type_of_and_io_read_file_return_arc_managed_talqor_strings() {
        for (tag, expected) in [
            (TAG_INT, "Number.int32"),
            (TAG_STRING, "Character.string"),
            (TAG_TENSOR, "Dataset.tensor"),
        ] {
            let ptr = talqor_type_of(tag);
            assert_ne!(ptr, 0);
            assert_eq!(unsafe { (*(ptr as *const TalqorString)).ref_count }, 1);
            assert_eq!(unsafe { string_ref(ptr) }, expected);

            talqor_arc_retain(TAG_STRING, ptr);
            assert_eq!(unsafe { (*(ptr as *const TalqorString)).ref_count }, 2);
            assert_eq!(unsafe { string_ref(ptr) }, expected);

            talqor_arc_release(TAG_STRING, ptr);
            assert_eq!(unsafe { (*(ptr as *const TalqorString)).ref_count }, 1);
            assert_eq!(unsafe { string_ref(ptr) }, expected);

            talqor_arc_release(TAG_STRING, ptr);
        }

        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let temp_path = std::env::temp_dir().join(format!(
            "talqor_runtime_io_read_file_{}_{}.txt",
            std::process::id(),
            unique
        ));
        let expected_content = "talqor arc string payload\nline two";
        std::fs::write(&temp_path, expected_content).expect("write temp file");

        let path_ptr = string_ptr(temp_path.to_string_lossy().to_string());
        let file_str_ptr = talqor_io_read_file(path_ptr);
        let _ = std::fs::remove_file(&temp_path);

        assert_ne!(file_str_ptr, 0);
        assert_eq!(
            unsafe { (*(file_str_ptr as *const TalqorString)).ref_count },
            1
        );
        assert_eq!(unsafe { string_ref(file_str_ptr) }, expected_content);

        talqor_arc_retain(TAG_STRING, file_str_ptr);
        assert_eq!(
            unsafe { (*(file_str_ptr as *const TalqorString)).ref_count },
            2
        );
        assert_eq!(unsafe { string_ref(file_str_ptr) }, expected_content);

        talqor_arc_release(TAG_STRING, file_str_ptr);
        assert_eq!(
            unsafe { (*(file_str_ptr as *const TalqorString)).ref_count },
            1
        );
        assert_eq!(unsafe { string_ref(file_str_ptr) }, expected_content);

        talqor_arc_release(TAG_STRING, file_str_ptr);
        talqor_arc_release(TAG_STRING, path_ptr);
    }

    #[test]
    fn list_slice_handles_inverted_negative_and_extreme_bounds_without_panic() {
        let list = talqor_list_new();
        talqor_list_push(list, TAG_INT, 10);
        talqor_list_push(list, TAG_INT, 20);
        talqor_list_push(list, TAG_INT, 30);

        for (start, end) in [
            (2, 1),
            (3, 0),
            (-1, -3),
            (-100, -50),
            (i64::MIN, -10),
            (i64::MIN, i64::MIN),
            (i64::MAX, i64::MAX),
            (10, i64::MAX),
            (i64::MAX, 0),
        ] {
            let empty_slice = talqor_list_slice(list, start, end);
            assert_ne!(empty_slice, 0);
            assert_eq!(talqor_list_len(empty_slice), 0);
            talqor_arc_release(TAG_LIST, empty_slice);
        }

        let full_slice = talqor_list_slice(list, i64::MIN, i64::MAX);
        assert_eq!(talqor_list_len(full_slice), 3);
        assert_eq!(talqor_list_get_data(full_slice, 0), 10);
        assert_eq!(talqor_list_get_data(full_slice, 2), 30);
        talqor_arc_release(TAG_LIST, full_slice);

        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn str_lit_null_and_range_extremes_do_not_panic() {
        let null_zero = talqor_str_lit(std::ptr::null(), 0);
        assert_ne!(null_zero, 0);
        assert_eq!(unsafe { string_ref(null_zero) }, "");
        talqor_arc_release(TAG_STRING, null_zero);

        let null_neg = talqor_str_lit(std::ptr::null(), -8);
        assert_ne!(null_neg, 0);
        assert_eq!(unsafe { string_ref(null_neg) }, "");
        talqor_arc_release(TAG_STRING, null_neg);

        let hi_iter = talqor_iter_from_range(i64::MAX - 2, i64::MAX, 5);
        assert_eq!(talqor_iter_has_next(hi_iter), 1);
        assert_eq!(talqor_iter_next_data(hi_iter), i64::MAX - 2);
        assert_eq!(talqor_iter_has_next(hi_iter), 0);
        talqor_arc_release(TAG_ITERATOR, hi_iter);

        let lo_iter = talqor_iter_from_range(i64::MIN + 2, i64::MIN, -5);
        assert_eq!(talqor_iter_has_next(lo_iter), 1);
        assert_eq!(talqor_iter_next_data(lo_iter), i64::MIN + 2);
        assert_eq!(talqor_iter_has_next(lo_iter), 0);
        talqor_arc_release(TAG_ITERATOR, lo_iter);
    }

    #[test]
    fn vec_set_normalizes_negative_indices_and_ignores_out_of_bounds() {
        let vec = talqor_vec_with_capacity(3);
        talqor_vec_push(vec, 1.0);
        talqor_vec_push(vec, 2.0);
        talqor_vec_push(vec, 3.0);

        talqor_vec_set(vec, -1, 9.0);
        talqor_vec_set(vec, -3, 7.0);
        talqor_vec_set(vec, -4, 99.0);
        talqor_vec_set(vec, i64::MIN, 99.0);
        talqor_vec_set(vec, 3, 99.0);
        talqor_vec_set(vec, i64::MAX, 99.0);

        assert_eq!(talqor_vec_get(vec, 0), 7.0);
        assert_eq!(talqor_vec_get(vec, 1), 2.0);
        assert_eq!(talqor_vec_get(vec, -1), 9.0);

        talqor_arc_release(TAG_VECTOR, vec);
    }

    #[test]
    fn list_set_f64_releases_overwritten_arc_slots_and_preserves_exact_f64() {
        let str_slot = string_ptr("overwritten-string");
        let obj_slot = talqor_obj_new(1, 1);
        let list = talqor_list_new();

        talqor_list_push(list, TAG_STRING, str_slot);
        talqor_list_push(list, TAG_OBJECT, obj_slot);
        assert_eq!(unsafe { (*(str_slot as *const TalqorString)).ref_count }, 2);
        assert_eq!(unsafe { (*(obj_slot as *const TalqorObject)).ref_count }, 2);

        let exact_pi = std::f64::consts::PI;
        let neg_zero = -0.0_f64;
        talqor_list_set_f64(list, 0, exact_pi);
        talqor_list_set_f64(list, -1, neg_zero);

        assert_eq!(unsafe { (*(str_slot as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(obj_slot as *const TalqorObject)).ref_count }, 1);
        assert_eq!(talqor_list_get_tag(list, 0), TAG_FLOAT);
        assert_eq!(talqor_list_get_tag(list, 1), TAG_FLOAT);
        assert_eq!(
            talqor_list_get_data_f64(list, 0).to_bits(),
            exact_pi.to_bits()
        );
        assert_eq!(
            talqor_list_get_data_f64(list, 1).to_bits(),
            neg_zero.to_bits()
        );

        talqor_arc_release(TAG_STRING, str_slot);
        talqor_arc_release(TAG_OBJECT, obj_slot);
        talqor_arc_release(TAG_LIST, list);
    }

    #[test]
    fn null_object_pointer_operations_raise_exception_without_ub() {
        talqor_clear_exception();

        assert_eq!(talqor_obj_get(0, 0), 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        assert_eq!(talqor_obj_get_f64(0, 0).to_bits(), 0.0_f64.to_bits());
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        assert_eq!(talqor_obj_get_tag(0, 0), TAG_NONE);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_obj_set(0, 0, 42);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_obj_set_f64(0, 0, 3.5);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_obj_set_tag(0, 0, TAG_INT);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
    }

    #[test]
    fn fixed_object_layout_header_offsets_and_arc_drop_work() {
        assert_eq!(TALQOR_OBJ_HEADER_BYTES, 24);
        assert_eq!(TALQOR_TYPE_META_HEADER_BYTES, 32);
        assert_eq!(std::mem::offset_of!(TalqorObjectHeader, ref_count), 0);
        assert_eq!(std::mem::offset_of!(TalqorObjectHeader, type_id), 8);
        assert_eq!(std::mem::offset_of!(TalqorObjectHeader, vtable_ptr), 16);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, type_id), 0);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, num_slots), 8);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, flags), 16);
        assert_eq!(std::mem::offset_of!(TalqorTypeMeta, vtable_len), 24);

        // Build a 5-slot static TalqorTypeMeta:
        // slot 0: int, slot 1: float, slot 2: str (ARC), slots 3..4: DynamicAny (payload + tag)
        let meta_words: [i64; 9] = [
            77, // type_id
            5,  // num_slots
            0,  // flags (has ARC slots)
            0,  // vtable_len
            TAG_INT,
            TAG_FLOAT,
            TAG_STRING,
            SLOT_TAG_DYNAMIC_PAYLOAD,
            SLOT_TAG_DYNAMIC_TAG,
        ];
        let meta_ptr = meta_words.as_ptr() as i64;
        let obj = talqor_obj_alloc_meta(meta_ptr);
        assert_ne!(obj, 0);

        let header = unsafe { &*(obj as *const TalqorObjectHeader) };
        assert_eq!(header.ref_count, 1);
        assert_eq!(header.type_id, 77);
        assert_eq!(header.vtable_ptr, meta_ptr);

        let s1 = string_ptr("hello-fixed");
        let s2 = string_ptr("any-payload");
        talqor_intrinsic_mem_store_i64(obj, 24, 12345, 1);
        talqor_intrinsic_mem_store_f64(obj, 32, -6.25, 1);
        talqor_intrinsic_obj_store_ptr(obj, 40, TAG_STRING, s1, 1, 1);
        // DynamicAny at slots 3..4 (+48 payload, +56 runtime tag)
        talqor_arc_retain(TAG_STRING, s2);
        talqor_intrinsic_mem_store_i64(obj, 48, s2, 1);
        talqor_intrinsic_mem_store_i64(obj, 56, TAG_STRING, 1);

        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 2);
        assert_eq!(unsafe { (*(s2 as *const TalqorString)).ref_count }, 2);
        assert_eq!(talqor_intrinsic_mem_load_i64(obj, 24, 1), 12345);
        assert_eq!(talqor_intrinsic_mem_load_f64(obj, 32, 1), -6.25);

        let loaded_s1 = talqor_intrinsic_obj_load_ptr(obj, 40, TAG_STRING, 1);
        assert_eq!(loaded_s1, s1);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 3);
        talqor_arc_release(TAG_STRING, loaded_s1);

        // Releasing obj drops both static TAG_STRING slot 2 and dynamic TAG_STRING slot 3..4
        talqor_arc_release(TAG_OBJECT, obj);
        assert_eq!(unsafe { (*(s1 as *const TalqorString)).ref_count }, 1);
        assert_eq!(unsafe { (*(s2 as *const TalqorString)).ref_count }, 1);

        talqor_arc_release(TAG_STRING, s1);
        talqor_arc_release(TAG_STRING, s2);
    }

    #[test]
    fn struct_box_and_unbox_meta_preserve_independent_copies_and_arc_counts() {
        let meta_words: [i64; 6] = [88, 2, META_IS_STRUCTURE, 0, TAG_INT, TAG_STRING];
        let meta_ptr = meta_words.as_ptr() as i64;

        let s_orig = string_ptr("boxed-struct-str");
        let s_prev = string_ptr("prev-stack-str");
        let mut src_stack: [i64; 2] = [42, s_orig];
        let mut dst_stack: [i64; 2] = [99, s_prev];

        let boxed = talqor_struct_box_meta(src_stack.as_ptr() as i64, meta_ptr);
        assert_ne!(boxed, 0);
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 2);

        // Mutating src_stack does not mutate boxed copy
        src_stack[0] = 777;
        talqor_struct_unbox_meta(dst_stack.as_mut_ptr() as i64, boxed, meta_ptr);
        assert_eq!(dst_stack[0], 42);
        assert_eq!(dst_stack[1], s_orig);
        // s_orig now owned by src_stack + boxed + dst_stack = 3; s_prev was released on overwrite (drop -> 0)
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 3);

        // Self-unbox / overwrite with same pointer stays balanced
        talqor_struct_unbox_meta(dst_stack.as_mut_ptr() as i64, boxed, meta_ptr);
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 3);

        talqor_arc_release(TAG_OBJECT, boxed);
        assert_eq!(unsafe { (*(s_orig as *const TalqorString)).ref_count }, 2);

        // Clean up stack slots' references
        talqor_arc_release(TAG_STRING, dst_stack[1]);
        talqor_arc_release(TAG_STRING, src_stack[1]);
    }

    #[test]
    fn ptr_offset_and_unlowered_struct_box_unbox_fallbacks_behave_safely() {
        assert_eq!(talqor_intrinsic_ptr_offset(1000, 24), 1024);
        assert_eq!(talqor_intrinsic_ptr_offset(1000, -16), 984);
        assert_eq!(talqor_intrinsic_ptr_offset(i64::MAX, 1), i64::MIN);

        talqor_clear_exception();
        assert_eq!(talqor_intrinsic_struct_box(0, 1), 0);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();

        talqor_intrinsic_struct_unbox(0, 0, 1);
        assert_eq!(talqor_has_exception(), 1);
        talqor_clear_exception();
    }

    #[cfg(feature = "python")]
    #[test]
    fn test_python_import_and_call_runtime() {
        let module_name = string_ptr("math");
        let method_name = string_ptr("sqrt");
        let args = talqor_list_new();
        talqor_list_push_f64(args, 81.0);

        let math = talqor_py_import(module_name);
        assert_ne!(math, 0);
        let result = talqor_py_call(math, method_name, args);
        assert_ne!(result, 0);
        let value = talqor_py_to_float(result);
        assert!((value - 9.0).abs() < 1e-10);

        talqor_arc_release(TAG_PYOBJECT, result);
        talqor_arc_release(TAG_PYOBJECT, math);
        talqor_arc_release(TAG_LIST, args);
        talqor_arc_release(TAG_STRING, method_name);
        talqor_arc_release(TAG_STRING, module_name);
    }

    #[cfg(feature = "python")]
    #[test]
    fn test_python_bridge_end_to_end() {
        let src = r#"
let math = py_import("math");
let root = py_call(math, "sqrt", [81.0]);
let value = py_to_float(root);
print("python sqrt:", value);
"#;

        assert!(crate::run_source(src).is_ok());
    }
}
