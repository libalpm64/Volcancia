#include <stdint.h>
#include <windows.h>
#include <stdio.h>

__declspec(dllimport) uint64_t lanes(const unsigned char *, const unsigned char *, unsigned char *, unsigned);

__declspec(dllimport) unsigned divide_slot(unsigned, unsigned);

static LONG WINAPI on_fault(EXCEPTION_POINTERS *info) {
    ExitProcess(info->ExceptionRecord->ExceptionCode == EXCEPTION_INT_DIVIDE_BY_ZERO ? 0 : 4);
}

int main(int argc, char **argv) {
    (void)argv;
    if (argc == 2) {
        SetUnhandledExceptionFilter(on_fault);
        divide_slot(23, 0);
        return 5;
    }
    unsigned char a[17], out[OUTPUT_BYTES + 2];
    _Alignas(16) unsigned char b[16];
    FILE *trace = fopen("simd.bin", "wb");
    if (!trace) return 1;
    for (unsigned mask = 0; mask < 65536; ++mask) {
        unsigned numerator = mask * 0x9e3779b9u;
        if (divide_slot(numerator, mask + 1) != numerator / (mask + 1)) return 6;
        unsigned char needle = (mask ^ (mask >> 8)) & 255;
        for (unsigned j = 0; j < 16; ++j) {
            a[j+1] = (unsigned char)(needle + ((mask >> j) & 1 ? 0 : j + 1));
            b[j] = (unsigned char)(mask + 37*j + (mask >> 8));
        }
        out[0] = 91;
        out[OUTPUT_BYTES+1] = 19;
        uint64_t result = lanes(a+1, b, out+1, needle);
        if (result != mask + (needle < 128) || out[0] != 91 || out[OUTPUT_BYTES+1] != 19) return 2;
        if (fwrite(out+1, 1, OUTPUT_BYTES, trace) != OUTPUT_BYTES) return 3;
    }
    return fclose(trace);
}
