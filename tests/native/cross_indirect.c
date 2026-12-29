// The two addresses come from this fixture's import library. No input
// value can name a target or select a DLL.
#include <stdint.h>
#include <stdio.h>
#include <windows.h>

typedef uint64_t u64;
typedef struct {
    u64 before, path, target[16], after;
} Trace;
typedef u64 Step(u64, u64, u64 *, const void *);

#ifdef MIXED
#define ENTRY mixed_a
#define PEER mixed_b
#else
#define ENTRY cross_a
#define PEER cross_b
#endif
__declspec(dllimport) Step ENTRY, PEER;

int main(void) {
    Step *const pair[] = {ENTRY, PEER};
    const uintptr_t base = (uintptr_t)GetModuleHandleW(L"pair.dll");
    FILE *in = fopen("inputs.bin", "rb"), *out = fopen("observed.bin", "wb");
    if (!base || !in || !out) return 1;
    const u64 entries[] = {(uintptr_t)ENTRY - base, (uintptr_t)PEER - base};
    if (fwrite(entries, sizeof entries, 1, out) != 1) return 2;
    u64 args[2];
    while (fread(args, sizeof args, 1, in) == 1) {
        if (args[0] > 16) return 3;
        Trace trace = {.before = 0x12345678, .after = 0xabcdef01};
        u64 result = ENTRY(args[0], args[1], &trace.path, pair);
        if (trace.before != 0x12345678 || trace.after != 0xabcdef01) return 4;
        for (unsigned j = 0; j < 16; j++) {
            if (j < args[0]) trace.target[j] -= base;
            else if (trace.target[j] != 0) return 5;
        }
        if (fwrite(&result, sizeof result, 1, out) != 1 ||
            fwrite(&trace.path, sizeof trace.path, 1, out) != 1 ||
            fwrite(trace.target, sizeof trace.target, 1, out) != 1) return 6;
    }
    return ferror(in) || fclose(in) || fclose(out);
}
