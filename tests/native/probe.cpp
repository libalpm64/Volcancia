#include <cstdio>

extern "C" __declspec(dllimport) int outer(int, unsigned*, int*);

int main() {
    for (int fail = 0; fail <= 1; ++fail) {
        unsigned frames[3] = {};
        int count = 0;
        int result = outer(fail, frames, &count);
        std::printf("throw=%d result=%d cleanup=%d\n", fail, result, count);
        if (count != 2 || result != (fail ? -17 : 42)) return 1;
        auto out = std::fopen(fail ? "throw.txt" : "frames.txt", "w");
        if (!out) return 2;
        std::fprintf(out, "%x %x %x\n", frames[0], frames[1], frames[2]);
        if (std::fclose(out) != 0) return 3;
    }
    return 0;
}
