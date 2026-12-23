/* Owned Win64 fixture. Force real frame slots and actual direct calls. */
#include <stdint.h>
#include <string.h>
typedef uint64_t word;
#define API __declspec(dllexport) __attribute__((noinline,noclone))
#define ARGS word a, word b, word c, word d, word e, word f

API word sum6(ARGS) {
    return (a + b) * (c ^ d) + e - f;
}

API word scratch(ARGS) {
    volatile word pair[2];
    pair[0] = a ^ e;
    pair[1] = b + f;
    return (pair[0] + c) * (pair[1] - d);
}

API word large_frame(ARGS) {
    volatile word data[32];
    data[0] = a + d;
    data[31] = c - e;
    return (data[0] ^ data[31]) + f + b;
}

API word accumulate(ARGS) {
    word n = a & 15;
    volatile word value = b;
    while (n != 0) {
        value = (value + c) * d + n;
        --n;
    }
    return value + e + f;
}

API word invoice(ARGS) {
    volatile word fee = a + b;
    word total = sum6(a,b,c,d,e,f);
    return total ^ (fee + scratch(d,c,b,a,f,e));
}

API word batch(ARGS) {
    word n = (a & 7) + 1;
    word total = 0;
    do {
        total += invoice(a, b, c, d, n, f);
        b += e;
    } while (--n);
    return total;
}

API __attribute__((optimize("no-omit-frame-pointer"))) word frame_base(ARGS) {
    volatile word stored = c + d;
    return (stored ^ a) - b + f + e;
}

/* The caller passes either distinct arrays or the same array twice. */
API word update_words(ARGS) {
    word *dst = (word *)(uintptr_t)a;
    const word *src = (const word *)(uintptr_t)b;
    dst[1] = src[0] + c;
    dst[2] ^= src[1] + d;
    return dst[2] + e + f;
}

API word forward_words(ARGS) {
    word volatile saved = a;
    word result = update_words(b + sizeof(word), saved, c, d, e, f);
    return result ^ ((word *)(uintptr_t)saved)[0];
}

/* Real CRT calls, including the odd tail and the returned destination. */
API word fill_words(ARGS) {
    unsigned char *p = memset((void *)(uintptr_t)a, (int)c, 17);
    return p[16];
}

API word copy_words(ARGS) {
    unsigned char *p = memcpy((void *)(uintptr_t)a, (const void *)(uintptr_t)b, 19);
    return p[18];
}

API word relay_words(ARGS) {
    return copy_words(a + 8,b,c,d,e,f) + c;
}

/* The size reaches the call unchanged. */
API word variable_words(ARGS) {
    return (word)(uintptr_t)memset((void *)(uintptr_t)a, (int)b, c);
}

API word dynamic_words(ARGS) {
    return (word)(uintptr_t)memcpy((void *)(uintptr_t)a, (const void *)(uintptr_t)b, c);
}

/* Negative compile-only examples. Never invoked. */
API word computed_words(ARGS) {
    return (word)(uintptr_t)memset((void *)(uintptr_t)a, (int)b, c * 3);
}

API word overlap_words(ARGS) {
    return (word)(uintptr_t)memcpy((void *)(uintptr_t)a, (const void *)(uintptr_t)(a+1), 16);
}

/* Put a known alignment gap between a return and a reached branch arm. */
__asm__(".text\n.p2align 4\n.globl padded_arm\n.seh_proc padded_arm\n"
        "padded_arm:\n.seh_endprologue\ntest %rcx,%rcx\njz 1f\n"
        "mov %rdx,%rax\nret\n.p2align 4\n1: mov %r8,%rax\nret\n"
        ".seh_endproc\n.section .drectve\n.ascii \" -export:padded_arm\"\n.text\n");
