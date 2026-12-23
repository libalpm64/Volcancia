#include <cstdio>
using Word = unsigned long long;
using Trial = Word(Word, Word, Word);
extern "C" {
Trial product_join, product_changed, mask_merge, mask_gap;
Trial swap_product, square, low_product, carry_overlap;
}
int main() {
    Trial* functions[] = {product_join, product_changed, mask_merge, mask_gap,
        swap_product, square, low_product, carry_overlap};
    Word state = 0xe6b7c826bc3577f1ULL;
    auto next = [&]() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    for (Word i = 0; i < 1024; ++i) {
        Word x = i < 64 ? Word(1) << i : next();
        Word y = i < 64 ? ~x : next();
        Word z = i < 64 ? i : next();
        std::printf("%llu %llu %llu", x,y,z);
        for(auto fn : functions) std::printf(" %llu", fn(x,y,z));
        std::putchar('\n');
    }
}
