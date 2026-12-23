#include <cstdio>
using Word = unsigned long long;
using Trial = Word(Word, Word, Word);
extern "C" {
Trial split_word, split_changed, two_writers, arm_differs;
Trial stable_word, changing_word, stable_register, moving_register;
Trial masked_choice, byte_order, fenced_word, wide_sum;
}
int main() {
    Trial* trials[] = {split_word, split_changed, two_writers, arm_differs,
        stable_word, changing_word, stable_register, moving_register,
        masked_choice, byte_order, fenced_word, wide_sum};
    Word state = 0x26afcb3a65e92341ULL;
    auto next = [&]() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    for (Word i = 0; i < 512; ++i) {
        Word x = i < 64 ? ~i : next();
        Word y = i < 64 ? i + 1 : next();
        Word visits = i % 8;
        std::printf("%llu %llu %llu", x, y, visits);
        for (auto fn : trials) std::printf(" %llu", fn(x, y, visits));
        std::putchar('\n');
    }
}
