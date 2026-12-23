/* The DLL is built once from C. The same caller is then run against both
   the original DLL and the replacement linked entirely from generated code. */
#include <stdint.h>
#include <stdio.h>

typedef uint64_t word;
#define ARGS word a, word b, word c, word d
#ifdef CALLER
#define LEAF(name, expr) __declspec(dllimport) word name(ARGS);
#else
#define LEAF(name, expr) __declspec(dllexport) word name(ARGS) { return (expr); }
#endif

LEAF(price, a * b + c - d)
LEAF(distance, (a - b) * (c - d))
LEAF(scaled, a + 8 * b + 37)
LEAF(blend, (a & c) | (b & ~c))
LEAF(shifted, ((a + b) >> 17) ^ (c << 11))
LEAF(reverse_bytes, __builtin_bswap64(a ^ d))
LEAF(low_word, (uint32_t)(a * 37 + b))
LEAF(constant_value, UINT64_C(0x8765432187654321))
LEAF(invert, ~a)
LEAF(discount, a - (b + c * 5) + d)
LEAF(scale_word, (uint32_t)(a - b) * c)
LEAF(combine, ((a ^ b) * UINT64_C(0xd1b54a32d192ed03)) + (c ^ d))

LEAF(choose, a < b ? (a + c) * d : (b - d) ^ c)
LEAF(equal_price, a == 37 ? b + c : b * d)
LEAF(signed_choice, (int64_t)a > (int64_t)b ? d * b : c - a)
LEAF(nested, a == b ? d - c : (c <= d ? a * d : a + b))
LEAF(narrow_choice, (uint32_t)a < (uint32_t)b ? a - c : b + d)
LEAF(mask_choice, (a & 0x1000) ? c ^ b : d + b)
LEAF(joined, (a < b ? c : d) * 37 + b)
LEAF(greater, a > b)
LEAF(in_range, a <= 4095)
LEAF(issame, (uint32_t)a == (uint32_t)b)
LEAF(has_mask, (a & 4096) != 0)
LEAF(absolute_gap, (a < b) ? b - a : a - b)

#ifdef CALLER
static word next(word *state) {
    *state = *state * UINT64_C(6364136223846793005) + 1;
    return *state;
}
int main(void) {
    word (*const functions[])(ARGS) = {
        price, distance, scaled, blend, shifted, reverse_bytes, low_word,
        constant_value, invert, discount, scale_word, combine,
        choose, equal_price, signed_choice, nested, narrow_choice, mask_choice,
        joined, absolute_gap, greater, in_range, issame, has_mask
    };
    const word edge[] = {0, 1, UINT64_MAX, UINT64_MAX - 1, UINT32_MAX,
                        UINT64_C(1) << 32, UINT64_C(1) << 63, INT64_MAX};
    word seed = 173;
    FILE *out = fopen("returns.bin", "wb");
    if (!out) return 2;
    for (unsigned i = 0; i < 65536; ++i) {
        word args[4];
        for (unsigned k = 0; k < 4; ++k)
            args[k] = i < 4096 ? edge[(i >> (3*k)) & 7] : next(&seed);
        if (i == 4096) args[0] = 37;
        for (unsigned j = 0; j < sizeof functions / sizeof *functions; ++j) {
            word result = functions[j](args[0], args[1], args[2], args[3]);
            if (fwrite(&result, sizeof result, 1, out) != 1) return 3;
        }
    }
    return fclose(out) != 0;
}
#endif
