// Import the same fixture interface as probe.cpp. Do not resolve any symbol at run time.
#include <array>
#include <cstdio>
#include <cstdint>

extern "C" int checked_outer(int, unsigned*, int*);

// Observe ABI-required state at the call boundary in addition to EAX.
// The linked test host uses the same static import as the original host.
// Preserve the nonvolatile register file across this wrapper as well.
asm(R"(
.intel_syntax noprefix
.text
.globl checked_outer
.seh_proc checked_outer
checked_outer:
    sub rsp,264
    .seh_stackalloc 264
    .seh_endprologue
    mov [rsp+32],rbx
    mov [rsp+40],rbp
    mov [rsp+48],rsi
    mov [rsp+56],rdi
    mov [rsp+64],r12
    mov [rsp+72],r13
    mov [rsp+80],r14
    mov [rsp+88],r15
    mov [rsp+256],rsp
    .irp x,6,7,8,9,10,11,12,13,14,15
        movdqu [rsp+96+16*(\x-6)],xmm\x
    .endr
    call outer
    cmp rsp,[rsp+256]
    jne bad_state
    cmp rbx,[rsp+32]
    jne bad_state
    cmp rbp,[rsp+40]
    jne bad_state
    cmp rsi,[rsp+48]
    jne bad_state
    cmp rdi,[rsp+56]
    jne bad_state
    cmp r12,[rsp+64]
    jne bad_state
    cmp r13,[rsp+72]
    jne bad_state
    cmp r14,[rsp+80]
    jne bad_state
    cmp r15,[rsp+88]
    jne bad_state
    .irp x,6,7,8,9,10,11,12,13,14,15
        movdqu xmm0,[rsp+96+16*(\x-6)]
        pcmpeqb xmm0,xmm\x
        pmovmskb r10d,xmm0
        cmp r10d,65535
        jne bad_state
    .endr
    add rsp,264
    ret
bad_state:
    xor eax,eax
    mov rbx,[rsp+32]
    mov rbp,[rsp+40]
    mov rsi,[rsp+48]
    mov rdi,[rsp+56]
    mov r12,[rsp+64]
    mov r13,[rsp+72]
    mov r14,[rsp+80]
    mov r15,[rsp+88]
    .irp x,6,7,8,9,10,11,12,13,14,15
        movdqu xmm\x,[rsp+96+16*(\x-6)]
    .endr
    add rsp,264
    ret
.seh_endproc
.att_syntax prefix
)");

int main() {
    unsigned seed = 0x3157abc1u;
    for (int n = 0; n < 96; ++n) {
        seed = seed * 1664525u + 1013904223u;
        const int fail = n % 3 ? (n % 2 ? 1 : -1) * int((seed & 0x3fffffff) + 1) : 0;
        std::array<unsigned, 12> trace, expected;
        std::array<int, 8> count, control;
        trace.fill(seed);
        count.fill(int(seed & 0x7fffffu));
        expected = trace;
        control = count;
        const unsigned p = (seed >> 16) % 10, q = n % count.size();
        expected[p] = 0x157a;
        expected[p+1] = 0x15fd;
        expected[p+2] = 0x1619;
        control[q] += 2;
        const int result = checked_outer(fail,trace.data()+p,count.data()+q);
        if (result != (fail ? -17 : 42) || trace != expected || count != control) return 1;
    }
    std::puts("normal=32 caught=64 cleanup=192 complete_buffers=96");
}
