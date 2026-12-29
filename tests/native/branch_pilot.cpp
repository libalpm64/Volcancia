// A record occupies eight bytes. The first five are word, OF, LAHF and
// branch direction. Leave the remaining bytes and both guards observable.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <io.h>
#include <windows.h>

#ifdef RELOCATED
extern "C" void relocated_loop(unsigned, unsigned, unsigned char*);
#else
extern "C" void word_loop(unsigned, unsigned, unsigned char*);
#endif

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    const auto limit = std::strtoul(argv[1], nullptr, 10);
    const auto start = std::strtoul(argv[2], nullptr, 10);
    if (limit > 8 || _setmode(_fileno(stdout), _O_BINARY) == -1) return 2;
    alignas(8) unsigned char bytes[80];
    std::memset(bytes, 0xa5, sizeof bytes);
#ifdef RELOCATED
    auto run = &relocated_loop;
#else
    auto run = &word_loop;
#endif
    run(limit, start, bytes + 8);
    const DWORD entry = reinterpret_cast<uintptr_t>(run) -
                        reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr));
    if (std::fwrite(&entry, sizeof entry, 1, stdout) != 1) return 3;
    return std::fwrite(bytes, 1, sizeof bytes, stdout) == sizeof bytes ? 0 : 3;
}
