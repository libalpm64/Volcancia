/* Pinned Win64 Zstd 1.5.7. Read-only buffer, no decompression or I/O. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define DECLARE(T, F) extern T F(const void *, size_t), vc_##F(const void *, size_t)
DECLARE(size_t, ZSTD_estimateDStreamSize_fromFrame);
DECLARE(unsigned long long, ZSTD_getDecompressedSize);
DECLARE(unsigned long long, ZSTD_getFrameContentSize);
DECLARE(unsigned long long, ZSTD_findDecompressedSize);

static unsigned cases;

static void check(const unsigned char *p, size_t len) {
#define CHECK(F) do { \
    if (F(p, len) != vc_##F(p, len)) { \
        fprintf(stderr, #F " failed at case %u, length %zu\n", cases, len); \
        exit(1); \
    } \
} while (0)
    CHECK(ZSTD_getFrameContentSize);
    CHECK(ZSTD_getDecompressedSize);
    CHECK(ZSTD_findDecompressedSize);
    CHECK(ZSTD_estimateDStreamSize_fromFrame);
    ++cases;
}

int main(void) {
    unsigned char buf[512] = {0x28, 0xb5, 0x2f, 0xfd, 0x20};
    for (unsigned n = 0; n < 128; ++n) {
        /* Single-segment frame with a final raw block. */
        buf[5] = (unsigned char)n;
        buf[6] = (unsigned char)((n << 3) | 1);
        buf[7] = (unsigned char)(n >> 5);
        buf[8] = 0;
        memset(buf + 9, 0x41, n);
        size_t size = 9 + n;
        for (size_t i = 0; i <= size; ++i) check(buf, i);
        memcpy(buf + size, buf, size);
        check(buf, 2 * size);
        for (unsigned bit = 0; bit < 48; ++bit) {
            buf[bit / 8] ^= 1u << (bit % 8);
            check(buf, size);
            buf[bit / 8] ^= 1u << (bit % 8);
        }
    }
    return cases != 15680;
}
