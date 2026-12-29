// Original observation and throw helpers stay mapped. Each marker records
// the return PC of its actual caller, independently of the driver's choice.
#include <cstdio>
#include <cstdint>

#define FRAME extern "C" __declspec(dllexport) __attribute__((noinline, aligned(16)))
static std::intptr_t outer_pc, inner_pc;
static int inner_drops, outer_drops, order;
FRAME void mark_outer() noexcept {
    outer_pc = reinterpret_cast<std::intptr_t>(__builtin_return_address(0));
}
FRAME void mark_inner() noexcept {
    inner_pc = reinterpret_cast<std::intptr_t>(__builtin_return_address(0));
}
struct Inner { ~Inner() { ++inner_drops; order = order * 10 + 1; } };
struct Outer { ~Outer() { ++outer_drops; order = order * 10 + 2; } };

__attribute__((noinline)) int produce(int mode) {
    const int payload = 10 + mode;
    switch (mode % 4) {
    case 1: throw payload;
    case 2: throw static_cast<long>(payload);
    case 3: throw static_cast<unsigned>(payload);
    default: return payload;
    }
}

FRAME int inner_frame(int mode) {
    mark_inner();
    Inner guard;
    try { return produce(mode); }
    catch (int n) { return n + 100; }
}
FRAME int outer_frame(int mode) {
    mark_outer();
    Outer guard;
    try { return inner_frame(mode); }
    catch (long n) { return static_cast<int>(n) + 200; }
}

extern "C" int copied_outer(int);
int main(int argc, char**) {
    auto frame = argc == 1 ? outer_frame : copied_outer;
    const auto base = reinterpret_cast<std::intptr_t>(&outer_frame);
    int mode;
    while (std::scanf("%d", &mode) == 1) {
        inner_drops = outer_drops = order = 0;
        outer_pc = inner_pc = 0;
        int escaped = 0, value;
        try { value = frame(mode); }
        catch (unsigned n) { escaped = 1; value = static_cast<int>(n) + 300; }
        std::printf("%d %d %d %d %d %d %lld %lld\n", mode, value, escaped,
                    inner_drops, outer_drops, order,
                    static_cast<long long>(outer_pc - base),
                    static_cast<long long>(inner_pc - base));
    }
}
