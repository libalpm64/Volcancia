/* Paired Windows x64 leaf oracle. Only freshly generated fixture symbols. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

typedef uint64_t u64;
typedef u64 (*leaf)(u64, u64, u64);
extern leaf originals[], reduced[];
extern u64 observe(leaf, u64, u64, u64, u64 *);

static u64 next(u64 *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

/* Closed-form source specification, independent of the SSA and encoder.
   Arithmetic is unsigned so overflow is well defined. DF is zero at ABI entry. */
static u64 expected(unsigned i, u64 a, u64 b, u64 c, u64 *flags) {
    const unsigned family = (i / 4) % 4, op = i % 7;
    const u64 v = i % 2 ? b : a;
    const u64 w = i % 2 ? a : b;
    const u64 extra = family == 2 ? 0 : family == 1 ? v : w;
    const u64 lhs = (v << (i % 4)) + extra + 17 * (u64)i - 201;
    const int add = op == 0, sub = op == 1 || op == 5;
    const u64 r = add ? lhs+c : sub ? lhs-c : op == 2 ? lhs^c : op == 4 ? lhs|c : lhs&c;
    unsigned parity = 1;
    for (unsigned k = 0; k < 8; ++k) parity ^= (r >> k) & 1;
    *flags = (parity << 2) | ((r == 0) << 6) | ((r >> 63) << 7);
    if (add || sub) {
        const u64 sign_changes = (lhs ^ r) & (sub ? lhs ^ c : ~(lhs ^ c));
        *flags |= (add ? r < lhs : lhs < c) | ((lhs ^ c ^ r) & 16)
                | ((sign_changes >> 63) << 11);
    }
    return op >= 5 ? lhs : r; /* CMP and TEST leave RAX unchanged. */
}

int main(void) {
    static const u64 cases[] = {0, 1, UINT64_MAX, 2, UINT64_MAX-1,
        INT64_MAX, UINT64_C(1)<<63, 0x7f, 0x80, 0xff, 0x100, 0xffff, 0xffffffff};
    const unsigned n = sizeof cases / sizeof *cases;
    u64 seed = UINT64_C(0xb20db346c1af7959);
    for (unsigned i = 0; i < COUNT; ++i) {
        for (unsigned t = 0; t < TRIALS; ++t) {
            const u64 a = t<n*n ? cases[t%n] : next(&seed);
            const u64 b = t<n*n ? cases[t/n] : next(&seed);
            const u64 c = t<n*n ? cases[(t+t/n)%n] : next(&seed);
            u64 original_flags = 0, new_flags = 0;
            u64 x = observe(originals[i], a, b, c, &original_flags);
            u64 y = observe(reduced[i], a, b, c, &new_flags);
            /* CF PF AF ZF SF DF OF. AF is undefined for logical instructions. */
            const unsigned mask = i%7 == 0 || i%7 == 1 || i%7 == 5 ? 0xcd5 : 0xcc5;
            u64 flags;
            const u64 z = expected(i, a, b, c, &flags);
            if (x != z || y != z || (((original_flags ^ flags) | (new_flags ^ flags)) & mask)) {
                fprintf(stderr, "mismatch at leaf %u trial %u, RAX %" PRIx64
                        "/%" PRIx64 " expected %" PRIx64 ", flags %" PRIx64 "/%" PRIx64
                        " expected %" PRIx64 "\n", i, t, x, y, z, original_flags, new_flags, flags);
                return 1;
            }
        }
    }
    printf("%" PRIu64 "\n", (u64)COUNT * TRIALS);
    return 0;
}
