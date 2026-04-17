typedef int LLVMBool;

#if defined(_MSC_VER)
#define TALQOR_LLVM_IMPORT __declspec(dllimport)
#else
#define TALQOR_LLVM_IMPORT
#endif

#if defined(_M_X64) || defined(__x86_64__) || defined(_M_IX86) || defined(__i386__)
TALQOR_LLVM_IMPORT void LLVMInitializeX86TargetInfo(void);
TALQOR_LLVM_IMPORT void LLVMInitializeX86Target(void);
TALQOR_LLVM_IMPORT void LLVMInitializeX86TargetMC(void);
TALQOR_LLVM_IMPORT void LLVMInitializeX86AsmPrinter(void);
TALQOR_LLVM_IMPORT void LLVMInitializeX86AsmParser(void);
TALQOR_LLVM_IMPORT void LLVMInitializeX86Disassembler(void);

void LLVM_InitializeAllTargetInfos(void) {
    LLVMInitializeX86TargetInfo();
}

void LLVM_InitializeAllTargets(void) {
    LLVMInitializeX86Target();
}

void LLVM_InitializeAllTargetMCs(void) {
    LLVMInitializeX86TargetMC();
}

void LLVM_InitializeAllAsmPrinters(void) {
    LLVMInitializeX86AsmPrinter();
}

void LLVM_InitializeAllAsmParsers(void) {
    LLVMInitializeX86AsmParser();
}

void LLVM_InitializeAllDisassemblers(void) {
    LLVMInitializeX86Disassembler();
}

LLVMBool LLVM_InitializeNativeTarget(void) {
    LLVMInitializeX86TargetInfo();
    LLVMInitializeX86Target();
    LLVMInitializeX86TargetMC();
    return 0;
}

LLVMBool LLVM_InitializeNativeAsmParser(void) {
    LLVMInitializeX86AsmParser();
    return 0;
}

LLVMBool LLVM_InitializeNativeAsmPrinter(void) {
    LLVMInitializeX86AsmPrinter();
    return 0;
}

LLVMBool LLVM_InitializeNativeDisassembler(void) {
    LLVMInitializeX86Disassembler();
    return 0;
}
#else
#error "Talqor LLVM wrapper currently supports only x86/x86_64 hosts"
#endif
