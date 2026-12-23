#include <cstdio>

extern "C" {
using Trial = unsigned(unsigned);
unsigned long long linear_state(unsigned);
Trial stack_case;
Trial both_positive, test_zero, test_flags, test_shared, test_varies, choose_code, test_rule;
}

int main() {
    for (unsigned i = 0; i < 256; ++i) {
        std::printf("%u %u %u %u %u %u %u %llu %u\n", both_positive(i), test_zero(i),
                    test_flags(i), test_shared(i), test_varies(i), choose_code(i), test_rule(i),
                    linear_state(2*i), stack_case(i));
    }
}
