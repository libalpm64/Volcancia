// The only probes here are ordinary source-level calls within this DLL.
#include "cart.h"
#include <windows.h>
#include <cstring>

CART_EXPORT CART_NOINLINE unsigned total(const Cart* cart) {
    // Keep the loads observable under both compiler optimization levels.
    // The subtotal dominates the join. Only one arm writes adjusted fees.
    volatile unsigned parts[3];
    parts[0] = cart->subtotal;
    parts[1] = cart->fee;
    if (cart->discount) {
        parts[2] = parts[1] - cart->discount;
        parts[1] = parts[2];
    }
    return parts[0] + parts[1];
}

CART_EXPORT CART_NOINLINE void checkpoint(const Cart* cart, Sample* sample) {
    std::memcpy(sample->bytes, cart, sizeof(Cart));
    sample->result = total(cart);
    sample->depth = CaptureStackBackTrace(0, 6, sample->pcs, nullptr);
}

// The compiler is free to inline this intermediate frame.
CART_EXPORT inline void apply_discount(Cart* cart, unsigned amount, Sample* sample) {
    cart->discount = amount;
    checkpoint(cart, sample);
}

CART_EXPORT CART_NOINLINE void price_cart(Cart* cart, unsigned discount, Sample* samples) {
    checkpoint(cart, samples);
    cart->fee = 6;
    checkpoint(cart, samples + 1);
    apply_discount(cart, discount, samples + 2);
}
