#include <cstdio>
using Word = unsigned long long;
using Trial = Word(Word, Word, Word);
extern "C" {
Trial cascade, near_miss, byte_changed, through_register;
Trial reassociated, other_input, narrow_result;
}
int main() {
    Trial* functions[] = {cascade, near_miss, byte_changed, through_register,
        reassociated, other_input, narrow_result};
    Word state = 0x8ca4ab73780511ffULL;
    auto next = [&]() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    for (Word i = 0; i < 512; ++i) {
        Word x = i < 32 ? i / 2 : next();
        Word y = i < 32 ? ~i : next();
        Word z = (next() & ~1ULL) | (i & 1);
        std::printf("%llu %llu %llu", x,y,z);
        for(auto fn : functions) std::printf(" %llu", fn(x,y,z));
        std::putchar('\n');
    }
}
