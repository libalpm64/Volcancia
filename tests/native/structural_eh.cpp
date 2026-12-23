// Linked twice. The second link places the compiler's fragment in .verify.
#include <cstdio>
static volatile int cleanups;
struct Guard { ~Guard() { cleanups += 1; } };
__attribute__((noinline)) int raise_or_return(int mode) {
    if (mode == 1) throw 17;
    if (mode == 2) throw 23L;
    return 11;
}
extern "C" __declspec(dllexport) __attribute__((noinline, aligned(16)))
int protected_frame(int mode) {
    Guard guard;
    try { return raise_or_return(mode); }
    catch (int n) { return n; }
}
extern "C" int copied_frame(int);
int main(int argc, char**) {
    auto frame = argc == 1 ? protected_frame : copied_frame;
    for (int i = 0; i < 3; ++i) {
        cleanups = 0;
        int value;
        try { value = frame(i); }
        catch (long n) { value = static_cast<int>(n); }
        std::printf("%d %d\n", value, int(cleanups));
    }
}
