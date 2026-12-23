.intel_syntax noprefix
.section .drectve
.ascii " -export:product_join -export:product_changed -export:mask_merge -export:mask_gap"
.ascii " -export:swap_product -export:square -export:low_product -export:carry_overlap"
.text

.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm

# A join that requires a distributive identity before a reload can
# have one value. One added unit on either path must break the proof.
.macro join name,delta
    start \name
    mov rax,rcx
    add rax,rdx
    imul rax,r8
    test r8b,1
    jz .Lcopy_\name
    mov r10,rcx
    imul r10,r8
    mov r9,rdx
    imul r9,r8
    add r10,r9
    .if \delta
        inc r10
    .endif
    mov [rsp+8],r10
    jmp .Lend_\name
.Lcopy_\name:
    mov [rsp+8],rax
.Lend_\name:
    cmp rax,[rsp+8]
    jne .Lmiss_\name
    mov eax,71
    ret
.Lmiss_\name:
    mov eax,19
    ret
    .seh_endproc
.endm
join product_join,0
join product_changed,1

# Split an unknown product across complementary lanes. For mask_gap
# one low bit is omitted. The other 63 lanes still have to cancel.
.macro lanes name,delta
    start \name
    imul rcx,rdx
    mov rax,rcx
    mov r9,rcx
    and rax,0x15555555-\delta
    and r9,-0x15555556
    or rax,r9
    xor rax,rcx
    ret
    .seh_endproc
.endm
lanes mask_merge,0
lanes mask_gap,1

# Equality must flow through a nonlinear parent. It is unsafe to
# cancel a 32-bit product against a 64-bit product on an arbitrary input.
.macro swap name,narrow
    start \name
    lea rax,[rcx+rdx]
    imul rax,r8
    bswap rax
    .if \narrow
        imul ecx,r8d
        imul edx,r8d
        add ecx,edx
    .else
        imul rcx,r8
        imul rdx,r8
        add rcx,rdx
    .endif
    bswap rcx
    xor rax,rcx
    ret
    .seh_endproc
.endm
swap swap_product,0
swap low_product,1

start square
    mov rax,rcx
    imul rax,rcx
    sub rax,rcx
    ret
    .seh_endproc

start carry_overlap
    lea rax,[rcx+rdx]
    xor rcx,rdx
    sub rax,rcx
    ret
    .seh_endproc
