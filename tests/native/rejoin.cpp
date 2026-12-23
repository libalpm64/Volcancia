#include <cstdio>
using Word = unsigned long long;
using Trial = Word(Word, Word, Word);
extern "C" {
Trial paired, changed, guarded, guard_changed, partial_store, external_arm;
Trial fence_arm, independent, three_arms, two_joins, kept_word;
Trial possible_alias;
}
int main() {
    Trial* functions[] = {paired, changed, guarded, guard_changed, partial_store,
        external_arm, fence_arm, independent, three_arms, two_joins, kept_word, possible_alias};
    Word seed = 0x1bf4568712345678ULL;
    for (Word i = 0; i < 512; ++i) {
        seed = seed * 6364136223846793005ULL + 1;
        Word x = i < 128 ? ~(i >> 2) : seed;
        Word y = (seed & ~3ULL) | (i & 3);
        Word count = (i >> 2) % 32;
        std::printf("%llu %llu %llu", x, y, count);
        for (auto f : functions) std::printf(" %llu", f(x, y, count));
        std::putchar('\n');
    }
}
