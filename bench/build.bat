@echo off
call "C:\Program Files\Microsoft Visual Studio\2022\Enterprise\VC\Auxiliary\Build\vcvarsall.bat" x64
cl /O2 /EHsc F:\projects\talqor\bench\fib.cpp /Fe:F:\projects\talqor\bench\fib.exe
cl /O2 /EHsc F:\projects\talqor\bench\io.cpp /Fe:F:\projects\talqor\bench\io.exe
