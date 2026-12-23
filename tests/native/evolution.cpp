#include <cstdio>
using Word = unsigned long long;
using Trial = Word(Word, Word, Word);
extern "C" {
Trial sum_old, sum_new, cancel_trips, count_by_two, narrow_trip;
Trial one_changed_byte, different_updates, fixed_trips, linear_tail, drifting_tail;
Trial fixed_guard, varying_guard, bypass_guard;
}
int main() {
    Trial* trials[] = {sum_old, sum_new, cancel_trips, count_by_two, narrow_trip,
        one_changed_byte, different_updates, fixed_trips, linear_tail, drifting_tail,
        fixed_guard, varying_guard, bypass_guard};
    Word state = 0x811c9dc5e7123456ULL;
    auto next = [&]() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        return state;
    };
    for (Word i=0; i<512; ++i) {
        Word x = i < 64 ? ~i : next();
        Word y = i < 64 ? i * 3 : next();
        Word n = i % 32;
        std::printf("%llu %llu %llu", x, y, n);
        for (auto fn : trials) std::printf(" %llu", fn(x, y, n));
        std::putchar('\n');
    }
}
