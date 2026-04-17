$talqor = "F:\projects\talqor\target\release\talqor.exe"
$fib_cpp = "F:\projects\talqor\bench\fib.exe"
$io_cpp = "F:\projects\talqor\bench\io.exe"

Write-Host "============================================"
Write-Host "  TALQOR PERFORMANCE BENCHMARK"
Write-Host "============================================"
Write-Host ""

# ---- COMPUTE: fib(30) ----
Write-Host "=== COMPUTE: recursive fib(30) ==="
Write-Host ""

Write-Host "--- C++ (MSVC 19.41, /O2) ---"
$cpp_times = @()
for ($i = 1; $i -le 3; $i++) {
    $m = Measure-Command { $script:out = & $fib_cpp }
    $ms = $m.TotalMilliseconds
    $cpp_times += $ms
    Write-Host ("  Run {0}: {1,10:N1} ms  (result: {2})" -f $i, $ms, $script:out)
}
$cpp_avg = ($cpp_times | Measure-Object -Average).Average
Write-Host ("  AVG:    {0,10:N1} ms" -f $cpp_avg)
Write-Host ""

Write-Host "--- Python 3.11.5 ---"
$py_times = @()
for ($i = 1; $i -le 3; $i++) {
    $m = Measure-Command { $script:out = & python F:\projects\talqor\bench\fib.py }
    $ms = $m.TotalMilliseconds
    $py_times += $ms
    Write-Host ("  Run {0}: {1,10:N1} ms  (result: {2})" -f $i, $ms, $script:out)
}
$py_avg = ($py_times | Measure-Object -Average).Average
Write-Host ("  AVG:    {0,10:N1} ms" -f $py_avg)
Write-Host ""

Write-Host "--- Talqor v0.1 (tree-walking interpreter) ---"
$tq_times = @()
for ($i = 1; $i -le 3; $i++) {
    $m = Measure-Command { $script:out = & $talqor run F:\projects\talqor\bench\fib.tq }
    $ms = $m.TotalMilliseconds
    $tq_times += $ms
    Write-Host ("  Run {0}: {1,10:N1} ms  (result: {2})" -f $i, $ms, $script:out)
}
$tq_avg = ($tq_times | Measure-Object -Average).Average
Write-Host ("  AVG:    {0,10:N1} ms" -f $tq_avg)
Write-Host ""

# ---- I/O: print 10k lines ----
Write-Host "=== I/O: print 10,000 lines (stdout > null) ==="
Write-Host ""

Write-Host "--- C++ (MSVC 19.41, /O2) ---"
$cpp_times = @()
for ($i = 1; $i -le 3; $i++) {
    $m = Measure-Command { & $io_cpp > $null }
    $ms = $m.TotalMilliseconds
    $cpp_times += $ms
    Write-Host ("  Run {0}: {1,10:N1} ms" -f $i, $ms)
}
$io_cpp_avg = ($cpp_times | Measure-Object -Average).Average
Write-Host ("  AVG:    {0,10:N1} ms" -f $io_cpp_avg)
Write-Host ""

Write-Host "--- Python 3.11.5 ---"
$py_times = @()
for ($i = 1; $i -le 3; $i++) {
    $m = Measure-Command { & python F:\projects\talqor\bench\io.py > $null }
    $ms = $m.TotalMilliseconds
    $py_times += $ms
    Write-Host ("  Run {0}: {1,10:N1} ms" -f $i, $ms)
}
$io_py_avg = ($py_times | Measure-Object -Average).Average
Write-Host ("  AVG:    {0,10:N1} ms" -f $io_py_avg)
Write-Host ""

Write-Host "--- Talqor v0.1 (tree-walking interpreter) ---"
$tq_times = @()
for ($i = 1; $i -le 3; $i++) {
    $m = Measure-Command { & $talqor run F:\projects\talqor\bench\io.tq > $null }
    $ms = $m.TotalMilliseconds
    $tq_times += $ms
    Write-Host ("  Run {0}: {1,10:N1} ms" -f $i, $ms)
}
$io_tq_avg = ($tq_times | Measure-Object -Average).Average
Write-Host ("  AVG:    {0,10:N1} ms" -f $io_tq_avg)
Write-Host ""

# ---- FINAL TABLE ----
Write-Host "============================================"
Write-Host "  FINAL COMPARISON TABLE"
Write-Host "============================================"
Write-Host ""
Write-Host ("  {0,-14} {1,12} {2,12} {3,12}" -f "Benchmark", "C++ (ms)", "Python (ms)", "Talqor (ms)")
Write-Host ("  {0,-14} {1,12} {2,12} {3,12}" -f "--------------", "--------", "-----------", "-----------")
Write-Host ("  {0,-14} {1,12:N1} {2,12:N1} {3,12:N1}" -f "fib(30)", $cpp_avg, $py_avg, $tq_avg)
Write-Host ("  {0,-14} {1,12:N1} {2,12:N1} {3,12:N1}" -f "10k prints", $io_cpp_avg, $io_py_avg, $io_tq_avg)
Write-Host ""
Write-Host "  Slowdown vs C++:"
Write-Host ("    Python:  fib {0,7:N1}x  |  I/O {1,7:N1}x" -f ($py_avg/$cpp_avg), ($io_py_avg/$io_cpp_avg))
Write-Host ("    Talqor:  fib {0,7:N1}x  |  I/O {1,7:N1}x" -f ($tq_avg/$cpp_avg), ($io_tq_avg/$io_cpp_avg))
Write-Host ""
Write-Host "  Talqor vs Python:"
Write-Host ("    fib(30):    {0,7:N1}x slower" -f ($tq_avg/$py_avg))
Write-Host ("    10k prints: {0,7:N1}x slower" -f ($io_tq_avg/$io_py_avg))
Write-Host ""
Write-Host "  Note: Talqor v0.1 is a tree-walking AST interpreter."
Write-Host "  An LLVM-compiled backend (planned) would be much closer to C++."
