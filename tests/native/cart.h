#pragma once
#include <cstdint>

struct Cart {
    std::uint32_t subtotal;
    std::uint32_t fee;
    std::uint32_t discount;
};
static_assert(sizeof(Cart) == 12);

struct Sample {
    unsigned char bytes[sizeof(Cart)];
    std::uint32_t result;
    void* pcs[6];
    unsigned depth;
};

#define CART_EXPORT extern "C" __declspec(dllexport)
#define CART_NOINLINE __attribute__((noinline))
