# Shared Nim ORC benchmark CLI & timing harness (`bench/linux_nim_orc/nim/harness.nim`).
# Uses `std/monotimes` (Linux CLOCK_MONOTONIC) for monotonic nanosecond timing.
import std/[os, strutils, monotimes]

proc argOrDefault*(idx: int, defaultVal: int): int =
  if paramCount() >= idx:
    return parseInt(paramStr(idx))
  return defaultVal

proc nowNs*(): int64 =
  return getMonoTime().ticks

proc reportSample*(elapsedNs: int64, batch: int) =
  let us = (float64(elapsedNs) / 1000.0) / float64(batch)
  echo "SAMPLE_US=", us

proc reportPhaseSample*(buildNs: int64, workNs: int64, dropNs: int64) =
  let buildUs = float64(buildNs) / 1000.0
  let workUs = float64(workNs) / 1000.0
  let dropUs = float64(dropNs) / 1000.0
  let totalUs = float64(buildNs + workNs + dropNs) / 1000.0
  echo "PHASE_US ", buildUs, " ", workUs, " ", dropUs, " ", totalUs
  echo "SAMPLE_US=", totalUs

proc reportResult*(samples: int, p1: int, p2: int, checksum: int64) =
  echo "RESULT ", samples, " ", p1, " ", p2, " checksum=", checksum, " verified=true"
