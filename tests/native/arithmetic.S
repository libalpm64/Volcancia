.intel_syntax noprefix
.section .drectve
.ascii " -export:weighted -export:disagree -export:stride -export:drift"
.ascii " -export:mixed -export:negated -export:wrapped -export:widened"
.ascii " -export:borrow -export:carry_mask -export:masked -export:through_bytes"
.ascii " -export:known_scale -export:folded_xor -export:inclusion"
.ascii " -export:compose_chain -export:compose_branch -export:compose_carry"
.ascii " -export:compose_lane -export:compose_overwrite -export:compose_loop"
.ascii " -export:compose_ones -export:compose_carry_lane"
.text

.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm

# On one arm compare 5*x + y + 37 with 5*x + y. The other uses x - 3*y.
.macro join name,bias
    start \name
    test r8d,r8d
    jz .Lnegative\@
    lea rax,[rcx+rcx*4+37]
    add rax,rdx
    imul r10,rcx,5
    add r10,rdx
    mov [rsp+8],r10
    jmp .Ljoined\@
.Lnegative\@:
    imul rax,rdx,-3
    lea rax,[rax+rcx+\bias]
    lea r10,[rdx+rdx*2]
    sub rcx,r10
    mov [rsp+8],rcx
.Ljoined\@:
    sub rax,[rsp+8]
    ret
    .seh_endproc
.endm
join weighted,37
join disagree,38

# RAX - 5*slot = 13. The second version breaks the invariant by one.
.macro loop_pair name,increment
    start \name
    lea rax,[rcx+rcx*4+13]
    mov [rsp+8],rcx
.Ltest\@:
    test rdx,rdx
    jz .Lexit\@
    add rax,\increment
    add qword ptr [rsp+8],3
    dec rdx
    jmp .Ltest\@
.Lexit\@:
    imul r10,qword ptr [rsp+8],5
    sub rax,r10
    ret
    .seh_endproc
.endm
loop_pair stride,15
loop_pair drift,16

# Mixing bitwise and arithmetic identities. The right operand comes
# from the preceding block so all factors must move across together.
start mixed
    lea rax,[rcx+rdx]
    mov [rsp+8],rax
    jmp .Lmixed
.Lmixed:
    mov rax,rcx
    xor rax,rdx
    and rcx,rdx
    shl rcx,1
    add rax,rcx
    xor rax,[rsp+8]
    ret
    .seh_endproc

start negated
    imul rax,rcx,9
    add rax,rdx
    not rax
    lea r10,[rcx+rcx*8]
    add r10,rdx
    add rax,r10
    ret
    .seh_endproc

.macro width_test name,out
    start \name
    lea eax,[rcx+rcx*4+9]
    imul r10,rcx,5
    mov [rsp+8],r10
    jmp .Lwidth\@
.Lwidth\@:
    sub \out,[rsp+8]
    ret
    .seh_endproc
.endm
width_test wrapped,eax
width_test widened,rax

# The modular difference is one even when the carry-in to SETB varies.
start borrow
    lea rax,[rcx+rcx*4+1]
    imul r10,rcx,5
    cmp rax,r10
    setb al
    movzx eax,al
    ret
    .seh_endproc

# Distributing the mask through addition would erase a real carry.
start carry_mask
    lea rax,[rcx+rdx]
    and eax,255
    and ecx,255
    and edx,255
    add ecx,edx
    sub eax,ecx
    ret
    .seh_endproc

start masked
    mov rax,rcx
    and rax,rdx
    mov r10,rdx
    or r10,rcx
    add rax,r10
    add rdx,rcx
    cmp rax,rdx
    setb al
    movzx eax,al
    ret
    .seh_endproc

start through_bytes
    mov rax,rcx
    shl rax,2
    lea rax,[rax+rcx+23]
    imul r10,rcx,5
    mov [rsp+8],r10
    mov [rsp+11],dl
    jmp .Lpartial
.Lpartial:
    sub rax,[rsp+8]
    ret
    .seh_endproc

start known_scale
    mov r10d,7
    lea rax,[rcx*8+41]
    sub rax,rcx
    jmp .Lscale
.Lscale:
    imul rcx,r10
    sub rax,rcx
    ret
    .seh_endproc

# The difference is an input-dependent XOR. Only the borrow is fixed.
start folded_xor
    mov rax,rcx
    or rax,rdx
    and rcx,rdx
    mov [rsp+8],rcx
    jmp .Lpair
.Lpair:
    sub rax,[rsp+8]
    ret
    .seh_endproc

start inclusion
    mov rax,rcx
    or rax,rdx
    and rcx,rdx
    cmp rax,rcx
    setb al
    movzx eax,al
    ret
    .seh_endproc

.macro save_pair
    mov rax,rcx
    or rax,rdx
    mov r10,rcx
    and r10,rdx
    sub rax,r10
    mov [rsp+8],rax
    jmp .Lnext\@
.Lnext\@:
.endm

# First recover x ^ y. Applying the same calculation to (x ^ y, y)
# recovers x. The last mask consumes the second proof independently.
start compose_chain
    save_pair
    mov rax,[rsp+8]
    mov r10,rax
    or rax,rdx
    and r10,rdx
    sub rax,r10
    and rax,rdx
    and rcx,rdx
    sub rax,rcx
    ret
    .seh_endproc

start compose_branch
    save_pair
    test r8d,r8d
    jz .Lsame
    inc qword ptr [rsp+8]
.Lsame:
    mov rax,[rsp+8]
    xor rax,rdx
    sub rax,rcx
    ret
    .seh_endproc

# x + y is not a per-bit operation. An AND cannot distribute through it.
start compose_carry
    mov rax,rcx
    or rax,rdx
    mov r10,rcx
    and r10,rdx
    add rax,r10
    and rax,rdx
    and rcx,rdx
    add rcx,rdx
    sub rax,rcx
    ret
    .seh_endproc

start compose_lane
    save_pair
    mov al,[rsp+9]
    xor al,dh
    sub al,ch
    movzx eax,al
    ret
    .seh_endproc

start compose_overwrite
    save_pair
    mov [rsp+11],r8b
    mov rax,[rsp+8]
    xor rax,rdx
    sub rax,rcx
    ret
    .seh_endproc

start compose_loop
    save_pair
    inc r8d
.Lconsume:
    mov rax,[rsp+8]
    xor rax,rdx
    sub rax,rcx
    dec r8d
    jnz .Lconsume
    ret
    .seh_endproc

start compose_ones
    save_pair
    mov rax,rcx
    xor rax,rdx
    not rax
    or rax,[rsp+8]
    ret
    .seh_endproc

# The byte above the low one depends on the carry out of the low byte.
start compose_carry_lane
    mov rax,rcx
    or rax,rdx
    mov r10,rcx
    and r10,rdx
    add rax,r10
    sub ah,ch
    sub ah,dh
    movzx eax,ah
    ret
    .seh_endproc
