// Independent unsigned oracle for the fixed nested-call fixture.
#include <cstdint>
#include <cstdio>

using U = std::uint64_t;
extern "C" U fixture(U, U, U);
extern "C" U optimized(U, U, U);
extern "C" U reused(U, U, U);

int main() {
    U seed = 0x4cab7a11b95d4fa2ULL;
    auto next = [&] {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        return seed;
    };
    for (unsigned k = 0; k < 16384; ++k) {
        const U n = (next() & ~U(15)) | (k % 16);
        const U p = k < 16 ? ~U{} : next();
        const U fee = k < 32 ? 0 : next();
        const U count = n & 15, even = (count + 1) / 2;
        // Even indices 0,2,... sum to even * (even - 1).
        const U expected = fee + (count + even) * p
                         + even * (fee / 4 - 3) + even * (even - 1);
        const U repeated = (count + 1) * (p + fee) * 3 + p * 5;
        if (fixture(n, p, fee) != expected || optimized(n, p, fee) != expected ||
            reused(n, p, fee) != repeated) {
            std::fprintf(stderr, "procedure mismatch in trial %u\n", k);
            return 1;
        }
    }
}
