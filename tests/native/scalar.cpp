// Fixed, unsigned reference computations for the standalone scalar compiler.
#include <cstdint>
#include <cstdio>

using U = std::uint64_t;
using W = std::uint32_t;
extern "C" U bill(U, U, U);
extern "C" U half_bill(U, U, U);
extern "C" U word_sum(U, U);
extern "C" U scale(U, U, U, U);

int main() {
    U seed = 0x927234a1f027cc11ULL;
    auto next = [&] {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        return seed;
    };
    for (unsigned i = 0; i < 16384; ++i) {
        const U a = i == 0 ? 0 : i == 1 ? ~U{} : next();
        const U b = i < 2 ? a : next();
        const U c = next(), d = next();
        const U total = U(W(a)) * W(b) + c;
        const U scaled = (a - b) * 0xffffffff80000000ULL + ((c + d) >> 17);
        if (bill(a, b, c) != total || half_bill(a, b, c) != (total >> 1) ||
            word_sum(a, b) != W(a + b) || scale(a, b, c, d) != scaled) {
            std::fprintf(stderr, "arithmetic mismatch in trial %u\n", i);
            return 1;
        }
    }
}
