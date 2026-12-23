// The stack capture for the frozen exception fixture runs inside this DLL.
#include <windows.h>
#include <cstdint>

extern "C" IMAGE_DOS_HEADER __ImageBase;
#define PROBE extern "C" __declspec(dllexport) __attribute__((noinline)) int

struct Cleanup {
    int* count;
    ~Cleanup() { ++*count; }
};

PROBE capture_leaf(int fail, unsigned* frames, int* count) {
    Cleanup cleanup{count};
    void* pcs[3] = {};
    if (CaptureStackBackTrace(0, 3, pcs, nullptr) != 3) return -1;
    auto base = reinterpret_cast<std::uintptr_t>(&__ImageBase);
    for (int i = 0; i < 3; ++i) {
        auto pc = reinterpret_cast<std::uintptr_t>(pcs[i]);
        if (pc < base || pc - base > UINT32_MAX) return -2;
        frames[i] = static_cast<unsigned>(pc - base);
    }
    if (fail) throw 17;
    return 20;
}

PROBE middle(int fail, unsigned* frames, int* count) {
    Cleanup cleanup{count};
    return 2 * capture_leaf(fail, frames, count);
}

PROBE outer(int fail, unsigned* frames, int* count) {
    try {
        return middle(fail, frames, count) + 2;
    } catch (int value) {
#ifdef TEST_WRONG_RESULT
        return value;
#else
        return -value;
#endif
    }
}
