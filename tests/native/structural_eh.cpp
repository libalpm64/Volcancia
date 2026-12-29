// Each rebuilt executable places its own fragment in .verify.
#include <cstdio>
#include <cstring>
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
int main(int argc, char** argv) {
    const bool copy = argc > 1 && std::strcmp(argv[1], "copy") == 0;
    auto frame = copy ? copied_frame : protected_frame;
    std::fprintf(stderr, "%llu\n", reinterpret_cast<unsigned long long>(frame)
        - reinterpret_cast<unsigned long long>(&protected_frame));
    // Only -7 and INT_MAX are held out. Revisit both exception paths.
    const int sequence[] = {-7, 2, 1, 2147483647, 2};
    for (int k = 0; k < (argc == 3 ? 5 : 3); ++k) {
        const int i = argc == 3 ? sequence[k] : k;
        cleanups = 0;
        int escaped = 0;
        int value;
        try { value = frame(i); }
        catch (long n) { escaped = 1; value = static_cast<int>(n); }
        std::fprintf(stderr, "%d\n", escaped);
        std::printf("%d %d\n", value, int(cleanups));
    }
}
