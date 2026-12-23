.intel_syntax noprefix
.section .drectve
.ascii " -export:split_word -export:split_changed -export:two_writers -export:arm_differs"
.ascii " -export:stable_word -export:changing_word -export:stable_register -export:moving_register"
.ascii " -export:masked_choice -export:byte_order -export:fenced_word -export:wide_sum"
.text
.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm
.macro seed a,b
    mov rax,\a
    or rax,\b
    mov r10,\a
    and r10,\b
    sub rax,r10
.endm
.macro halves
    mov [rsp+8],eax
    shr rax,32
    mov [rsp+12],eax
.endm
.macro finish
    xor rax,rdx
    sub rax,rcx
    ret
    .seh_endproc
.endm
.macro split name,change
    start \name
    seed rcx,rdx
    halves
    .if \change
        mov [rsp+13],r8b
    .endif
    jmp .Lread\@
.Lread\@:
    mov rax,[rsp+8]
    finish
.endm
split split_word,0
split split_changed,1

# Distinct calculations produce the same word on the two arms.
.macro join name,change
    start \name
    test r8d,r8d
    jz .Lother\@
    seed rcx,rdx
    halves
    jmp .Ljoined\@
.Lother\@:
    seed rdx,rcx
    .if \change
        not rax
    .endif
    mov [rsp+8],rax
.Ljoined\@:
    mov rax,[rsp+8]
    finish
.endm
join two_writers,0
join arm_differs,1

# Re-store the previous value in halves. One changed byte invalidates
# only that lane, including on the exit after arbitrarily many visits.
.macro carried name,change
    start \name
    seed rcx,rdx
    mov [rsp+8],rax
.Ltest\@:
    mov rax,[rsp+8]
    test r8d,r8d
    jz .Ldone\@
    halves
    .if \change
        inc byte ptr [rsp+11]
    .endif
    dec r8d
    jmp .Ltest\@
.Ldone\@:
    finish
.endm
carried stable_word,0
carried changing_word,1

.macro register_pair name,change
    start \name
    seed rcx,rdx
.Lhead\@:
    test r8d,r8d
    jz .Lexit\@
    bswap rax
    mov [rsp+8],rax
    mov rax,[rsp+8]
    .if !\change
        bswap rax
    .endif
    dec r8d
    jmp .Lhead\@
.Lexit\@:
    finish
.endm
register_pair stable_register,0
register_pair moving_register,1

start masked_choice
    seed rcx,rdx
    mov r9,rax
    seed rdx,rcx
    test r8d,r8d
    cmovz rax,r9
    finish

start byte_order
    seed rcx,rdx
    bswap rax
    halves
    mov rax,[rsp+8]
    finish

start fenced_word
    seed rcx,rdx
    halves
    lfence
    mov rax,[rsp+8]
    finish

# Reassembly preserves the entire modular sum, carries included.
start wide_sum
    mov rax,rcx
    or rax,rdx
    mov r10,rcx
    and r10,rdx
    add rax,r10
    halves
    mov rax,[rsp+8]
    sub rax,rdx
    sub rax,rcx
    ret
    .seh_endproc
