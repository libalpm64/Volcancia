#include <cstdio>
using Word = unsigned long long;
using Trial = Word(Word, Word, Word);
extern "C" {
Trial weighted, disagree, stride, drift, mixed, negated, wrapped, widened;
Trial borrow, carry_mask, masked, through_bytes, known_scale;
Trial folded_xor, inclusion;
Trial compose_chain, compose_branch, compose_carry;
Trial compose_lane, compose_overwrite, compose_loop;
Trial compose_ones, compose_carry_lane;
}

int main() {
    Trial* trials[] = {weighted, disagree, stride, drift, mixed, negated,
        wrapped, widened, borrow, carry_mask, masked, through_bytes, known_scale,
        folded_xor, inclusion, compose_chain, compose_branch, compose_carry,
        compose_lane, compose_overwrite, compose_loop, compose_ones, compose_carry_lane};
    Word state = 0x55a01fa5ebc7e6dfULL;
    for (Word i = 0; i < 512; ++i) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        Word x = i < 32 ? ~i : (i < 64 ? i - 32 : state);
        if (i == 64) x = 0x3333333333333333ULL; // 5*x wraps at the next addition.
        Word y = i % 17, arm = i & 1;
        std::printf("%llu %llu %llu", x, y, arm);
        for (auto fn : trials) std::printf(" %llu", fn(x, y, arm));
        std::putchar('\n');
    }
}
