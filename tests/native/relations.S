.intel_syntax noprefix
.section .drectve
.ascii " -export:rel_join -export:rel_split -export:rel_loop -export:rel_drift"
.ascii " -export:rel_xor -export:rel_partial -export:rel_barrier -export:rel_other -export:rel_low"
.ascii " -export:rel_slot -export:rel_equal -export:rel_borrow -export:rel_alias -export:rel_capture"
.ascii " -export:rel_call -export:rel_clobber"
.text

.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm

# Neither word has a single source at the join. Each incoming pair must
# be compared on its own edge, including the path that uses RDX.
.macro paired name,addend
    start \name
    test r8d,r8d
    jz .Lsecond\@
    lea rax,[rcx+42]
    add rcx,5
    mov [rsp+8],rcx
    jmp .Lmerge\@
.Lsecond\@:
    lea rax,[rdx+\addend]
    add rdx,18
    mov [rsp+8],rdx
.Lmerge\@:
    sub rax,[rsp+8]
    cmp rax,37
    jne .Ldifferent\@
    ret
.Ldifferent\@:
    mov eax,99
    ret
    .seh_endproc
.endm
paired rel_join,55
paired rel_split,56

# One invariant difference, and a near miss that changes on each trip.
.macro counter name,step
    start \name
    lea rax,[rcx+37]
    mov [rsp+8],rcx
.Lhead\@:
    test rdx,rdx
    jz .Lexit\@
    add rax,3
    add qword ptr [rsp+8],\step
    dec rdx
    jmp .Lhead\@
.Lexit\@:
    sub rax,[rsp+8]
    ret
    .seh_endproc
.endm
counter rel_loop,3
counter rel_drift,4

# The masks are applied before and after separate block boundaries.
.macro saved name,change
    start \name
    mov rax,rcx
    xor rcx,0x12345678
    mov [rsp+8],rcx
    jmp .Lnext\@
.Lnext\@:
    xor rax,0x10203040
    .if \change == 1
    mov [rsp+11],dl
    .elseif \change == 2
    lfence
    .endif
    jmp .Luse\@
.Luse\@:
    xor rax,[rsp+8]
    ret
    .seh_endproc
.endm
saved rel_xor,0
saved rel_partial,1
saved rel_barrier,2

start rel_other
    mov rax,rcx
    mov [rsp+8],rdx
    jmp .Lother
.Lother:
    sub rax,[rsp+8]
    ret
    .seh_endproc

start rel_low
    mov eax,ecx
    add eax,6
    sub ecx,9
    mov [rsp+8],ecx
    jmp .Llow
.Llow:
    sub eax,[rsp+8]
    ret
    .seh_endproc

# A stable XOR at the join even though the consumer adds the words.
start rel_slot
    test r8d,r8d
    jz .Lelse
    mov rax,rcx
    xor rcx,0x7c
    mov [rsp+8],rcx
    jmp .Lsum
.Lelse:
    mov rax,rdx
    xor rax,0x7c
    mov [rsp+8],rdx
.Lsum:
    add rax,[rsp+8]
    ret
    .seh_endproc

start rel_equal
    mov rax,rcx
    bswap rax
    mov r10,rcx
    bswap r10
    jmp .Lcompare
.Lcompare:
    cmp rax,r10
    sete al
    movzx eax,al
    ret
    .seh_endproc

# The modular difference is one but the borrow depends on wraparound.
start rel_borrow
    lea rax,[rcx+1]
    mov [rsp+8],rcx
    jmp .Lcmp
.Lcmp:
    cmp rax,[rsp+8]
    setb al
    movzx eax,al
    ret
    .seh_endproc

start rel_alias
    mov rax,rcx
    mov [rsp+8],rcx
    lea r10,[rsp+8]
    lea r11,[rsp+16]
    test rdx,rdx
    cmovz r10,r11
    mov [r10],rdx
    jmp .Lread
.Lread:
    sub rax,[rsp+8]
    ret
    .seh_endproc

# The entry RCX is dead in the register file by the time we join.
start rel_capture
    test rdx,rdx
    jz .Lcapture
    add rcx,17
    mov [rsp+8],rcx
    jmp .Ljoined
.Lcapture:
    lea r10,[rcx+17]
    mov [rsp+8],r10
.Ljoined:
    mov rax,[rsp+8]
    ret
    .seh_endproc

# The callee may write to the caller's fifth-argument slot. Only one
# version preserves it. Both return the input in RAX.
.macro through name,callee
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    mov [rsp+32],rcx
    add rcx,23
    call \callee
    sub rax,[rsp+32]
    add rsp,40
    ret
    .seh_endproc
.endm
through rel_call,copy_word
through rel_clobber,write_word
start copy_word
    mov rax,rcx
    ret
    .seh_endproc
start write_word
    mov [rsp+40],rdx
    mov rax,rcx
    ret
    .seh_endproc
