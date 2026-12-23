#include <cstdio>
#include <cstdint>

using Word = unsigned long long;
extern "C" Word carry_sum(Word, Word);
extern "C" Word stack_sum(Word, Word);
extern "C" Word scaled_sum(Word, Word);
extern "C" Word chain_sum(Word, Word);
extern "C" Word chain_cancel(Word, Word);
extern "C" Word chain_changed(Word, Word);
extern "C" Word visit_program();
extern "C" Word disjoint_bits(Word);
extern "C" Word shared_bit(Word);
extern "C" Word nested_disjoint(Word);
extern "C" Word nested_shared(Word);
extern "C" Word nested_countdown();
extern "C" Word nested_sparse(Word);
extern "C" Word nested_gaps(Word);
extern "C" Word nested_fixed(Word);

static void check(Word x, Word y) {
    std::printf("%llu %llu %llu %llu %llu %llu\n", x, y, carry_sum(x,y), stack_sum(x,y), scaled_sum(x,y), chain_sum(x,y));
}

int main(int argc, char**) {
    if (argc == 5) {
        for (Word i = 0; i < 256; ++i) {
            Word x = (i * 0x9e3779b97f4a7c15ULL & ~0xff00ULL) | (i << 8);
            Word y = (i & 3) ? ~x : 0;
            std::printf("%llu %llu %llu %llu\n", x, y, chain_cancel(x, y), chain_changed(x, y));
        }
        return 0;
    }
    if (argc == 4) {
        for (Word i = 0; i < 256; ++i)
            std::printf("%llu %llu %llu %llu %llu %llu %llu\n", i, nested_disjoint(i),
                        nested_shared(i), nested_countdown(), nested_sparse(i),
                        nested_gaps(i), nested_fixed(i));
        return 0;
    }
    if (argc == 3) {
        for (Word i = 0; i < 256; ++i)
            std::printf("%llu %llu %llu\n", i, disjoint_bits(i), shared_bit(i));
        return 0;
    }
    if (argc > 1) {
        std::printf("%llu\n", visit_program());
        return 0;
    }
    check(0,0);
    check(1,0);
    check(~0ULL,1);
    check(~0ULL,~0ULL);
    Word state = 0xe94860b53adc4ba7ULL;
    auto next = [&]() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    for (unsigned i=0; i<256; ++i) {
        Word x = next();
        check(x,next());
    }
}
