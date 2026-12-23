// Reference reductions for the two fixed spill fixtures.
#include <cstdint>
#include <cstdio>
using U = std::uint64_t;
extern "C" U leaf_check(U);
extern "C" U frame_check(U);

static U fold(U x, unsigned count) {
    U y = 0;
    for (unsigned k = 1; k <= count; ++k) y ^= x + k;
    return y;
}

int main() {
    U seed = 0xa53a12e776db9901ULL;
    for (unsigned i = 0; i < 16384; ++i) {
        seed = seed * 6364136223846793005ULL + 1;
        const U x = i == 0 ? 0 : i == 1 ? ~U{} : seed;
        const U narrow = std::uint32_t(fold(x, 256));
        const U t = fold(x, 128);
        U acc = x;
        for (int n = 0; n < 2; ++n) acc += fold(acc, 256) + t;
        if (leaf_check(x) != narrow || frame_check(x) != acc + t) {
            std::fprintf(stderr, "mismatch at trial %u\n", i);
            return 1;
        }
    }
}
