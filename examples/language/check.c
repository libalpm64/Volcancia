// Standalone harness for the two locally compiled COFF objects.
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t clear(uint64_t mask, uint64_t flags);
extern uint64_t copy_and_hash(uint8_t *dst, const uint8_t *src, uint64_t n);

int main(void) {
    uint8_t src[4096], dst[4098];
    for (unsigned i = 0; i < sizeof src; ++i) src[i] = (uint8_t)(i * 37 + 1);
    for (unsigned n = 1; n <= sizeof src; n *= 2) {
        memset(dst, 0xa5, sizeof dst);
        if (copy_and_hash(dst + 1, src, n) != n || memcmp(dst + 1, src, n) ||
            dst[0] != 0xa5 || dst[n + 1] != 0xa5) return 1;
    }
    for (uint64_t i = 0; i < 65536; ++i) {
        uint64_t a = i * UINT64_C(0x9e3779b97f4a7c15);
        uint64_t b = (i << 48) | (i * 7);
        if (clear(a, b) != (b & ~a)) return 2;
    }
    puts("13 byte-copy checks and 65536 mask checks passed");
    return 0;
}
