#include "cart.h"
#include <windows.h>
#include <cstdio>
#include <new>

extern "C" __declspec(dllimport) void price_cart(Cart*, unsigned, Sample*);

static unsigned long long address(const void* p) {
    return reinterpret_cast<std::uintptr_t>(p);
}

CART_EXPORT CART_NOINLINE bool run_cart(unsigned subtotal, unsigned discount) {
    auto heap = GetProcessHeap();
    auto storage = HeapAlloc(heap, 0, sizeof(Cart));
    if (!storage) return false;
    auto ptr = address(storage);
    auto cart = new (storage) Cart{subtotal, 0, 0};
    std::printf("{\"event\":\"alloc\",\"ptr\":%llu,\"size\":%zu}\n", ptr, sizeof(Cart));

    Sample samples[3]{};
    price_cart(cart, discount, samples);
    for (const auto& sample : samples) {
        std::printf("{\"event\":\"sample\",\"ptr\":%llu,\"bytes\":[", ptr);
        for (unsigned i = 0; i < sizeof(sample.bytes); ++i)
            std::printf("%s%u", i ? "," : "", unsigned(sample.bytes[i]));
        std::printf("],\"result\":%u,\"pcs\":[", sample.result);
        for (unsigned i = 0; i < sample.depth; ++i)
            std::printf("%s%llu", i ? "," : "", address(sample.pcs[i]));
        std::puts("]}");
    }
    cart->~Cart();
    if (!HeapFree(heap, 0, storage)) return false;
    std::printf("{\"event\":\"free\",\"ptr\":%llu}\n", ptr);
    return true;
}

int main() {
    auto exe = GetModuleHandleW(nullptr);
    auto dll = GetModuleHandleW(L"pricing.dll");
    if (!exe || !dll) return 1;
    std::printf("{\"event\":\"modules\",\"exe\":%llu,\"dll\":%llu}\n", address(exe), address(dll));
    return run_cart(36, 5) && run_cart(84, 8) ? 0 : 2;
}
