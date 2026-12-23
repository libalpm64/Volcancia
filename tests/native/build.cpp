// Link only the two bundled checked examples in tests/build.rs.
#include <windows.h>
#include <cstdint>
#include <cstring>
using U = std::uint64_t;
extern "C" U checkout(U, U, U);
extern "C" U scan(U, U);

static bool unwind(U pc, bool large) {
    DWORD64 base = 0;
    auto fn = RtlLookupFunctionEntry(pc, &base, nullptr);
    if (!fn || base + fn->BeginAddress != pc) return false;
    auto code = reinterpret_cast<const unsigned char*>(pc);
    if (code[0] != 0x48 || code[1] != (large ? 0x81 : 0x83) || code[2] != 0xec) return false;
    unsigned size = 0;
    std::memcpy(&size, code + 3, large ? 4 : 1);
    if (size > 2048 || size % 16 != 8) return false;
    alignas(16) U stack[512] = {};
    stack[size / 8] = 0x12345678;
    CONTEXT ctx = {};
    ctx.Rsp = reinterpret_cast<U>(stack);
    ctx.Rip = pc + (large ? 7 : 4);
    PVOID handler = nullptr;
    DWORD64 frame = 0;
    RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, ctx.Rip, fn, &ctx, &handler, &frame, nullptr);
    return ctx.Rip == 0x12345678 && ctx.Rsp == reinterpret_cast<U>(stack) + size + 8;
}
int main() {
    if (checkout(5,100,6) != 456 || scan(2,7) != 112) return 1;
    if (!unwind(reinterpret_cast<U>(&checkout),false)) return 2;
    if (!unwind(reinterpret_cast<U>(&scan),true)) return 3;
    return 0;
}
