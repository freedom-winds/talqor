#!/usr/bin/env python3
"""Pure-stdlib Windows CPU topology, sibling-HT idle verification, affinity
pinning, and Job Object peak-RSS measurement helper for Talqor benchmarks.

Uses documented Win32 APIs via `ctypes`:
  - `GetLogicalProcessorInformationEx(RelationProcessorCore)` for P/E topology
  - `NtQuerySystemInformation(SystemProcessorPerformanceInformation)` for per-CPU util
  - `CREATE_SUSPENDED` + `SetProcessAffinityMask` + `GetProcessAffinityMask`
    + `CreateToolhelp32Snapshot`/`ResumeThread` for race-free affinity verification
  - `CreateJobObjectW` + `AssignProcessToJobObject` + `QueryInformationJobObject`
    for compiler process-tree peak memory (`PeakProcessMemoryUsed`, `PeakJobMemoryUsed`)
  - `K32GetProcessMemoryInfo` for direct child `PeakWorkingSetSize`

Gracefully degrades on non-Windows platforms.
"""
from __future__ import annotations

import ctypes
import os
import subprocess
import sys
import time
from ctypes import wintypes
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple


CREATE_SUSPENDED = 0x00000004
TH32CS_SNAPTHREAD = 0x00000004
THREAD_SUSPEND_RESUME = 0x0002
JOB_OBJECT_EXTENDED_LIMIT_INFORMATION = 9
SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION = 8
RELATION_PROCESSOR_CORE = 0
INVALID_HANDLE_VALUE = ctypes.c_void_p(-1).value


@dataclass(frozen=True)
class PhysicalCore:
    core_index: int
    efficiency_class: int
    smt: bool
    logical_cpus: Tuple[int, ...]
    mask: int


@dataclass(frozen=True)
class CpuSelection:
    profile: str  # "p_core" | "e_core" | "explicit" | "none"
    cpu_index: Optional[int]
    mask: Optional[int]
    mask_hex: Optional[str]
    efficiency_class: Optional[int]
    sibling_cpus: Tuple[int, ...]
    cpu_util_pct: Optional[float]
    sibling_util_pct: Optional[float]
    sibling_idle_ok: Optional[bool]
    max_sibling_util_threshold_pct: float = 5.0

    def to_dict(self) -> Dict[str, object]:
        return {
            "profile": self.profile,
            "cpu_index": self.cpu_index,
            "mask_hex": self.mask_hex,
            "efficiency_class": self.efficiency_class,
            "sibling_cpus": list(self.sibling_cpus),
            "cpu_util_pct": round(self.cpu_util_pct, 2) if self.cpu_util_pct is not None else None,
            "sibling_util_pct": (
                round(self.sibling_util_pct, 2) if self.sibling_util_pct is not None else None
            ),
            "sibling_idle_ok": self.sibling_idle_ok,
            "max_sibling_util_threshold_pct": self.max_sibling_util_threshold_pct,
        }


@dataclass(frozen=True)
class ProcRunResult:
    stdout: str
    stderr: str
    elapsed_sec: float
    returncode: int
    peak_rss_bytes: Optional[int]
    peak_process_mem_bytes: Optional[int]
    peak_job_mem_bytes: Optional[int]
    verified_affinity_mask_hex: Optional[str]
    affinity_verified: bool
    job_object_ok: bool


class _ProcessMemoryCounters(ctypes.Structure):
    _fields_ = [
        ("cb", ctypes.c_uint32),
        ("PageFaultCount", ctypes.c_uint32),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


class _IoCounters(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_uint64),
        ("WriteOperationCount", ctypes.c_uint64),
        ("OtherOperationCount", ctypes.c_uint64),
        ("ReadTransferCount", ctypes.c_uint64),
        ("WriteTransferCount", ctypes.c_uint64),
        ("OtherTransferCount", ctypes.c_uint64),
    ]


class _JobObjectBasicLimitInformation(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_int64),
        ("PerJobUserTimeLimit", ctypes.c_int64),
        ("LimitFlags", wintypes.DWORD),
        ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t),
        ("ActiveProcessLimit", wintypes.DWORD),
        ("Affinity", ctypes.c_size_t),
        ("PriorityClass", wintypes.DWORD),
        ("SchedulingClass", wintypes.DWORD),
    ]


class _JobObjectExtendedLimitInformation(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", _JobObjectBasicLimitInformation),
        ("IoInfo", _IoCounters),
        ("ProcessMemoryLimit", ctypes.c_size_t),
        ("JobMemoryLimit", ctypes.c_size_t),
        ("PeakProcessMemoryUsed", ctypes.c_size_t),
        ("PeakJobMemoryUsed", ctypes.c_size_t),
    ]


class _SystemProcessorPerformanceInfo(ctypes.Structure):
    _fields_ = [
        ("IdleTime", ctypes.c_int64),
        ("KernelTime", ctypes.c_int64),
        ("UserTime", ctypes.c_int64),
        ("DpcTime", ctypes.c_int64),
        ("InterruptTime", ctypes.c_int64),
        ("InterruptCount", ctypes.c_uint32),
        ("_pad", ctypes.c_uint32),
    ]


class _ThreadEntry32(ctypes.Structure):
    _fields_ = [
        ("dwSize", wintypes.DWORD),
        ("cntUsage", wintypes.DWORD),
        ("th32ThreadID", wintypes.DWORD),
        ("th32OwnerProcessID", wintypes.DWORD),
        ("tpBasePri", ctypes.c_long),
        ("tpDeltaPri", ctypes.c_long),
        ("dwFlags", wintypes.DWORD),
    ]


def _k32():
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.GetCurrentProcess.restype = ctypes.c_void_p
    k32.GetProcessAffinityMask.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.POINTER(ctypes.c_size_t),
    ]
    k32.GetProcessAffinityMask.restype = wintypes.BOOL
    k32.SetProcessAffinityMask.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
    k32.SetProcessAffinityMask.restype = wintypes.BOOL
    k32.GetLogicalProcessorInformationEx.argtypes = [
        ctypes.c_int,
        ctypes.c_void_p,
        ctypes.POINTER(wintypes.DWORD),
    ]
    k32.GetLogicalProcessorInformationEx.restype = wintypes.BOOL
    k32.K32GetProcessMemoryInfo.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(_ProcessMemoryCounters),
        ctypes.c_uint32,
    ]
    k32.K32GetProcessMemoryInfo.restype = wintypes.BOOL
    k32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
    k32.CreateJobObjectW.restype = ctypes.c_void_p
    k32.AssignProcessToJobObject.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    k32.AssignProcessToJobObject.restype = wintypes.BOOL
    k32.QueryInformationJobObject.argtypes = [
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_void_p,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.DWORD),
    ]
    k32.QueryInformationJobObject.restype = wintypes.BOOL
    k32.CloseHandle.argtypes = [ctypes.c_void_p]
    k32.CloseHandle.restype = wintypes.BOOL
    k32.CreateToolhelp32Snapshot.argtypes = [wintypes.DWORD, wintypes.DWORD]
    k32.CreateToolhelp32Snapshot.restype = ctypes.c_void_p
    k32.Thread32First.argtypes = [ctypes.c_void_p, ctypes.POINTER(_ThreadEntry32)]
    k32.Thread32First.restype = wintypes.BOOL
    k32.Thread32Next.argtypes = [ctypes.c_void_p, ctypes.POINTER(_ThreadEntry32)]
    k32.Thread32Next.restype = wintypes.BOOL
    k32.OpenThread.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    k32.OpenThread.restype = ctypes.c_void_p
    k32.ResumeThread.argtypes = [ctypes.c_void_p]
    k32.ResumeThread.restype = wintypes.DWORD
    return k32


def get_process_affinity_masks(proc_handle: Optional[int] = None) -> Optional[Tuple[int, int]]:
    if sys.platform != "win32":
        return None
    try:
        k32 = _k32()
        handle = ctypes.c_void_p(proc_handle) if proc_handle is not None else k32.GetCurrentProcess()
        proc_mask = ctypes.c_size_t()
        sys_mask = ctypes.c_size_t()
        if k32.GetProcessAffinityMask(handle, ctypes.byref(proc_mask), ctypes.byref(sys_mask)):
            return int(proc_mask.value), int(sys_mask.value)
    except Exception:
        return None
    return None


def query_cpu_topology() -> List[PhysicalCore]:
    """Return physical CPU cores with efficiency class, SMT flag, and logical CPUs."""
    if sys.platform != "win32":
        return []
    k32 = _k32()
    buf_len = wintypes.DWORD(0)
    k32.GetLogicalProcessorInformationEx(RELATION_PROCESSOR_CORE, None, ctypes.byref(buf_len))
    if buf_len.value == 0:
        return []
    buf = ctypes.create_string_buffer(buf_len.value)
    if not k32.GetLogicalProcessorInformationEx(RELATION_PROCESSOR_CORE, buf, ctypes.byref(buf_len)):
        return []

    cores: List[PhysicalCore] = []
    offset = 0
    core_idx = 0
    while offset < buf_len.value:
        rel = ctypes.c_int.from_buffer(buf, offset).value
        size = wintypes.DWORD.from_buffer(buf, offset + 4).value
        if size == 0:
            break
        if rel == RELATION_PROCESSOR_CORE:
            flags = ctypes.c_ubyte.from_buffer(buf, offset + 8).value
            eff = ctypes.c_ubyte.from_buffer(buf, offset + 9).value
            group_count = wintypes.WORD.from_buffer(buf, offset + 30).value
            if group_count >= 1:
                # Single-group x64 assumption (group 0 covers <= 64 logical CPUs).
                mask = int(ctypes.c_size_t.from_buffer(buf, offset + 32).value)
                cpus = tuple(i for i in range(64) if (mask >> i) & 1)
                cores.append(
                    PhysicalCore(
                        core_index=core_idx,
                        efficiency_class=int(eff),
                        smt=bool(flags & 1),
                        logical_cpus=cpus,
                        mask=mask,
                    )
                )
                core_idx += 1
        offset += size
    return cores


def _read_perf_info(num_cpus: int) -> Optional[List[Tuple[int, int, int]]]:
    if sys.platform != "win32" or num_cpus <= 0:
        return None
    try:
        ntdll = ctypes.WinDLL("ntdll", use_last_error=True)
        ntdll.NtQuerySystemInformation.argtypes = [
            ctypes.c_int,
            ctypes.c_void_p,
            wintypes.ULONG,
            ctypes.POINTER(wintypes.ULONG),
        ]
        ntdll.NtQuerySystemInformation.restype = ctypes.c_long
        arr_type = _SystemProcessorPerformanceInfo * num_cpus
        buf = arr_type()
        ret_len = wintypes.ULONG(0)
        status = ntdll.NtQuerySystemInformation(
            SYSTEM_PROCESSOR_PERFORMANCE_INFORMATION,
            ctypes.byref(buf),
            ctypes.sizeof(buf),
            ctypes.byref(ret_len),
        )
        if status != 0:
            return None
        return [(int(item.IdleTime), int(item.KernelTime), int(item.UserTime)) for item in buf]
    except Exception:
        return None


def sample_cpu_utilization(window_ms: int = 200) -> Dict[int, float]:
    """Return per-logical-CPU utilization in [0.0, 100.0] over `window_ms`."""
    if sys.platform != "win32":
        return {}
    num_cpus = os.cpu_count() or 0
    if num_cpus <= 0:
        return {}
    s0 = _read_perf_info(num_cpus)
    if s0 is None:
        return {}
    time.sleep(max(0.05, window_ms / 1000.0))
    s1 = _read_perf_info(num_cpus)
    if s1 is None:
        return {}
    out: Dict[int, float] = {}
    for cpu, (p0, p1) in enumerate(zip(s0, s1)):
        d_idle = p1[0] - p0[0]
        d_total = (p1[1] - p0[1]) + (p1[2] - p0[2])
        if d_total <= 0:
            out[cpu] = 0.0
        else:
            busy = max(0, d_total - d_idle)
            out[cpu] = min(100.0, max(0.0, (100.0 * busy) / float(d_total)))
    return out


def _core_lookup(cores: Sequence[PhysicalCore]) -> Dict[int, PhysicalCore]:
    m: Dict[int, PhysicalCore] = {}
    for c in cores:
        for cpu in c.logical_cpus:
            m[cpu] = c
    return m


def _sibling_util(siblings: Sequence[int], util_map: Mapping[int, float]) -> Optional[float]:
    if not siblings:
        return None
    vals = [util_map[s] for s in siblings if s in util_map]
    return max(vals) if vals else None


def select_core_for_profile(
    profile: str,
    *,
    explicit_cpu: Optional[int] = None,
    window_ms: int = 250,
    max_sibling_util_pct: float = 5.0,
) -> CpuSelection:
    """Select and characterize a pinned CPU for `p_core`, `e_core`, or `none`."""
    prof = profile.strip().lower()
    if prof in ("", "none", "off") or sys.platform != "win32":
        return CpuSelection(
            profile="none",
            cpu_index=None,
            mask=None,
            mask_hex=None,
            efficiency_class=None,
            sibling_cpus=(),
            cpu_util_pct=None,
            sibling_util_pct=None,
            sibling_idle_ok=None,
            max_sibling_util_threshold_pct=max_sibling_util_pct,
        )

    masks = get_process_affinity_masks()
    if masks is None:
        return CpuSelection(
            profile="none",
            cpu_index=None,
            mask=None,
            mask_hex=None,
            efficiency_class=None,
            sibling_cpus=(),
            cpu_util_pct=None,
            sibling_util_pct=None,
            sibling_idle_ok=None,
            max_sibling_util_threshold_pct=max_sibling_util_pct,
        )
    proc_mask, _ = masks
    cores = query_cpu_topology()
    by_cpu = _core_lookup(cores)
    util_map = sample_cpu_utilization(window_ms=window_ms)

    if explicit_cpu is not None:
        bit = 1 << explicit_cpu
        if (proc_mask & bit) == 0:
            raise ValueError(
                f"Requested CPU {explicit_cpu} is outside process affinity mask {hex(proc_mask)}"
            )
        core = by_cpu.get(explicit_cpu)
        siblings = tuple(c for c in core.logical_cpus if c != explicit_cpu) if core else ()
        sib_u = _sibling_util(siblings, util_map)
        sib_ok = (sib_u <= max_sibling_util_pct) if sib_u is not None else True
        return CpuSelection(
            profile=prof,
            cpu_index=explicit_cpu,
            mask=bit,
            mask_hex=hex(bit),
            efficiency_class=core.efficiency_class if core else None,
            sibling_cpus=siblings,
            cpu_util_pct=util_map.get(explicit_cpu),
            sibling_util_pct=sib_u,
            sibling_idle_ok=sib_ok,
            max_sibling_util_threshold_pct=max_sibling_util_pct,
        )

    if not cores:
        # Fallback if topology API unavailable
        lsb = proc_mask & -proc_mask
        cpu = lsb.bit_length() - 1
        return CpuSelection(
            profile=prof,
            cpu_index=cpu,
            mask=lsb,
            mask_hex=hex(lsb),
            efficiency_class=None,
            sibling_cpus=(),
            cpu_util_pct=util_map.get(cpu),
            sibling_util_pct=None,
            sibling_idle_ok=True,
            max_sibling_util_threshold_pct=max_sibling_util_pct,
        )

    eff_classes = sorted({c.efficiency_class for c in cores})
    if prof == "p_core":
        target_eff = eff_classes[-1]
        candidates = [
            c for c in cores
            if c.efficiency_class == target_eff and any((proc_mask & (1 << x)) != 0 for x in c.logical_cpus)
        ]
        # Score by (max util across ALL threads on the physical core, primary util) so sibling HT is idle!
        if not candidates:
            candidates = list(cores)
        best_core = min(
            candidates,
            key=lambda c: (
                max(util_map.get(x, 0.0) for x in c.logical_cpus),
                min(util_map.get(x, 0.0) for x in c.logical_cpus),
                c.logical_cpus[0],
            ),
        )
        allowed = [x for x in best_core.logical_cpus if (proc_mask & (1 << x)) != 0]
        chosen_cpu = min(allowed, key=lambda x: (util_map.get(x, 0.0), x))
        siblings = tuple(x for x in best_core.logical_cpus if x != chosen_cpu)
        sib_u = _sibling_util(siblings, util_map)
        sib_ok = (sib_u <= max_sibling_util_pct) if sib_u is not None else True
        bit = 1 << chosen_cpu
        return CpuSelection(
            profile="p_core",
            cpu_index=chosen_cpu,
            mask=bit,
            mask_hex=hex(bit),
            efficiency_class=best_core.efficiency_class,
            sibling_cpus=siblings,
            cpu_util_pct=util_map.get(chosen_cpu),
            sibling_util_pct=sib_u,
            sibling_idle_ok=sib_ok,
            max_sibling_util_threshold_pct=max_sibling_util_pct,
        )

    if prof == "e_core":
        target_eff = eff_classes[0]
        candidates = [
            c for c in cores
            if c.efficiency_class == target_eff
            and not c.smt
            and any((proc_mask & (1 << x)) != 0 for x in c.logical_cpus)
        ]
        if not candidates:
            candidates = [
                c for c in cores
                if c.efficiency_class == target_eff
                and any((proc_mask & (1 << x)) != 0 for x in c.logical_cpus)
            ]
        # Prefer CPU 18 if available and idle on i7-13700H; otherwise pick lowest-util E-core.
        best_core = min(
            candidates,
            key=lambda c: (
                0 if (18 in c.logical_cpus and util_map.get(18, 0.0) <= max_sibling_util_pct) else 1,
                util_map.get(c.logical_cpus[0], 0.0),
                c.logical_cpus[0],
            ),
        )
        allowed = [x for x in best_core.logical_cpus if (proc_mask & (1 << x)) != 0]
        chosen_cpu = min(allowed, key=lambda x: (util_map.get(x, 0.0), x))
        siblings = tuple(x for x in best_core.logical_cpus if x != chosen_cpu)
        sib_u = _sibling_util(siblings, util_map)
        sib_ok = (sib_u <= max_sibling_util_pct) if sib_u is not None else True
        bit = 1 << chosen_cpu
        return CpuSelection(
            profile="e_core",
            cpu_index=chosen_cpu,
            mask=bit,
            mask_hex=hex(bit),
            efficiency_class=best_core.efficiency_class,
            sibling_cpus=siblings,
            cpu_util_pct=util_map.get(chosen_cpu),
            sibling_util_pct=sib_u,
            sibling_idle_ok=sib_ok,
            max_sibling_util_threshold_pct=max_sibling_util_pct,
        )

    raise ValueError(f"Unknown core profile: {profile!r}")


def _resume_process_threads(pid: int) -> bool:
    """Resume all suspended threads belonging to `pid` using documented Toolhelp32 APIs."""
    k32 = _k32()
    snap = k32.CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0)
    if snap is None or snap == INVALID_HANDLE_VALUE:
        return False
    resumed = False
    try:
        entry = _ThreadEntry32()
        entry.dwSize = ctypes.sizeof(entry)
        ok = k32.Thread32First(snap, ctypes.byref(entry))
        while ok:
            if entry.th32OwnerProcessID == pid:
                ht = k32.OpenThread(THREAD_SUSPEND_RESUME, False, entry.th32ThreadID)
                if ht:
                    try:
                        k32.ResumeThread(ht)
                        resumed = True
                    finally:
                        k32.CloseHandle(ht)
            ok = k32.Thread32Next(snap, ctypes.byref(entry))
    finally:
        k32.CloseHandle(snap)
    return resumed


def _query_direct_peak_rss(proc_handle: int) -> Optional[int]:
    if sys.platform != "win32":
        return None
    try:
        pmc = _ProcessMemoryCounters()
        pmc.cb = ctypes.sizeof(pmc)
        k32 = _k32()
        if k32.K32GetProcessMemoryInfo(ctypes.c_void_p(proc_handle), ctypes.byref(pmc), pmc.cb):
            return int(pmc.PeakWorkingSetSize)
    except Exception:
        return None
    return None


def _query_job_peak_memory(job_handle: int) -> Tuple[Optional[int], Optional[int]]:
    if sys.platform != "win32":
        return None, None
    try:
        info = _JobObjectExtendedLimitInformation()
        ret_len = wintypes.DWORD(0)
        k32 = _k32()
        ok = k32.QueryInformationJobObject(
            ctypes.c_void_p(job_handle),
            JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
            ctypes.byref(info),
            ctypes.sizeof(info),
            ctypes.byref(ret_len),
        )
        if ok:
            return int(info.PeakProcessMemoryUsed), int(info.PeakJobMemoryUsed)
    except Exception:
        return None, None
    return None, None


def run_process(
    cmd: Sequence[str],
    *,
    cwd: Path,
    env: Optional[Mapping[str, str]],
    timeout_sec: float,
    label: str,
    cpu_affinity_mask: Optional[int] = None,
    measure_job_rss: bool = False,
) -> ProcRunResult:
    """Run a subprocess with optional verified CPU affinity and direct + Job Object peak RSS."""
    env_dict = dict(env) if env is not None else None
    use_suspended = (
        sys.platform == "win32" and (cpu_affinity_mask is not None or measure_job_rss)
    )

    t0 = time.perf_counter()
    if use_suspended:
        k32 = _k32()
        job_handle: Optional[int] = None
        job_ok = False
        verified_mask_hex: Optional[str] = None
        aff_verified = cpu_affinity_mask is None
        resumed = False

        try:
            proc_obj = subprocess.Popen(
                list(cmd),
                cwd=str(cwd),
                env=env_dict,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                creationflags=CREATE_SUSPENDED,
            )
            with proc_obj:
                try:
                    child_handle = int(proc_obj._handle)
                    if measure_job_rss:
                        jh = k32.CreateJobObjectW(None, None)
                        if jh:
                            job_handle = int(jh)
                            if k32.AssignProcessToJobObject(
                                ctypes.c_void_p(job_handle), ctypes.c_void_p(child_handle)
                            ):
                                job_ok = True

                    if cpu_affinity_mask is not None:
                        k32.SetProcessAffinityMask(
                            ctypes.c_void_p(child_handle), ctypes.c_size_t(cpu_affinity_mask)
                        )
                        masks = get_process_affinity_masks(child_handle)
                        if masks is not None:
                            verified_mask_hex = hex(masks[0])
                            aff_verified = masks[0] == cpu_affinity_mask
                        else:
                            aff_verified = False

                    resumed = _resume_process_threads(proc_obj.pid)
                    if not resumed:
                        raise RuntimeError(
                            f"{label}: failed to resume suspended process (pid={proc_obj.pid})"
                        )
                except BaseException:
                    if not resumed:
                        proc_obj.kill()
                        proc_obj.wait()
                    raise

                try:
                    stdout, stderr = proc_obj.communicate(timeout=timeout_sec)
                except subprocess.TimeoutExpired:
                    proc_obj.kill()
                    proc_obj.communicate()
                    raise RuntimeError(f"{label} timed out after {timeout_sec}s")

                peak_rss = _query_direct_peak_rss(child_handle)
                peak_proc_mem: Optional[int] = None
                peak_job_mem: Optional[int] = None
                if job_handle is not None and job_ok:
                    peak_proc_mem, peak_job_mem = _query_job_peak_memory(job_handle)
                rc = proc_obj.returncode
        finally:
            if job_handle is not None:
                k32.CloseHandle(ctypes.c_void_p(job_handle))

        elapsed = time.perf_counter() - t0
        if rc != 0:
            raise RuntimeError(
                f"{label} failed with exit code {rc}:\n"
                f"  cmd: {' '.join(cmd)}\n"
                f"  stdout:\n{stdout}\n"
                f"  stderr:\n{stderr}"
            )
        return ProcRunResult(
            stdout=stdout,
            stderr=stderr,
            elapsed_sec=elapsed,
            returncode=rc,
            peak_rss_bytes=peak_rss,
            peak_process_mem_bytes=peak_proc_mem,
            peak_job_mem_bytes=peak_job_mem,
            verified_affinity_mask_hex=verified_mask_hex,
            affinity_verified=aff_verified,
            job_object_ok=job_ok,
        )

    proc = subprocess.Popen(
        list(cmd),
        cwd=str(cwd),
        env=env_dict,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    with proc:
        try:
            stdout, stderr = proc.communicate(timeout=timeout_sec)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            raise RuntimeError(f"{label} timed out after {timeout_sec}s")
        peak_rss = _query_direct_peak_rss(int(proc._handle)) if sys.platform == "win32" else None
        rc = proc.returncode

    elapsed = time.perf_counter() - t0
    if rc != 0:
        raise RuntimeError(
            f"{label} failed with exit code {rc}:\n"
            f"  cmd: {' '.join(cmd)}\n"
            f"  stdout:\n{stdout}\n"
            f"  stderr:\n{stderr}"
        )
    return ProcRunResult(
        stdout=stdout,
        stderr=stderr,
        elapsed_sec=elapsed,
        returncode=rc,
        peak_rss_bytes=peak_rss,
        peak_process_mem_bytes=None,
        peak_job_mem_bytes=None,
        verified_affinity_mask_hex=None,
        affinity_verified=True,
        job_object_ok=False,
    )
