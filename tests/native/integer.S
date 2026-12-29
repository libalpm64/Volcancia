# Windows x64 integer fixtures. Each export has its own runtime range.
.intel_syntax noprefix
.section .drectve
.ascii " -export:sum64 -export:diff32 -export:diff16 -export:high8"
.ascii " -export:choose -export:diamond -export:countdown -export:negate -export:logical -export:parity8 -export:read16"
.ascii " -export:folded -export:frame_io -export:write16 -export:nested_sum"
.ascii " -export:shl64 -export:shr32 -export:sar16 -export:shl8 -export:shr8"
.ascii " -export:adc64 -export:sbb16 -export:borrow_mask"
.ascii " -export:rol8 -export:ror64 -export:rcl8 -export:rcr16 -export:rcl64 -export:rcr32"
.ascii " -export:adc_chain -export:sbb_chain"
.ascii " -export:bt_reg -export:bts_reg -export:btr_reg -export:btc_reg"
.ascii " -export:bt_imm -export:bts_imm -export:btr_imm -export:btc_imm -export:btc_mem"
.ascii " -export:bsf64 -export:bsr64 -export:tzcnt32 -export:lzcnt64 -export:popcnt16"
.ascii " -export:exchange_slot -export:packed_io -export:scalar_io -export:zero_xmm"
.ascii " -export:imul64 -export:imul16 -export:imul8 -export:mul_high -export:imul_high"
.ascii " -export:extend8 -export:extend16 -export:extend32 -export:sign16 -export:sign32 -export:sign64"
.ascii " -export:atomic_xadd -export:atomic_cmp"
.ascii " -export:div8 -export:idiv8 -export:div16 -export:idiv16 -export:div32 -export:idiv32 -export:div64 -export:idiv64"
.ascii " -export:shift_xmm"
.text

.macro leaf name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm

# Save the state immediately after the fixed leaf returns, before the
# C++ caller can overwrite flags. The third argument points to its flags slot.
.macro finish name
    ret
    .seh_endproc
    .globl observe_\name
    .seh_proc observe_\name
observe_\name:
    sub rsp, 40
    .seh_stackalloc 40
    .seh_endprologue
    mov [rsp+32], r8
    .ifdef pilot_home
    # In the batch pilot, seed all four home slots before each call.
    mov r10, 0xa5a5a5a5a5a5a5a5
    mov [rsp], r10
    mov [rsp+8], r10
    mov [rsp+16], r10
    mov [rsp+24], r10
    .endif
    .ifdef redirect_\name
    call copy_\name
    .else
    call \name
    .endif
    pushfq
    pop r10
    mov r8, [rsp+32]
    mov [r8], r10
    .ifdef pilot_home
    # The batch driver supplies 32 bytes after the flags word.
    movdqu xmm0, [rsp]
    movdqu xmm1, [rsp+16]
    movdqu [r8+8], xmm0
    movdqu [r8+24], xmm1
    .endif
    add rsp, 40
    ret
    .seh_endproc
.endm

leaf sum64
    mov rax, rcx
    add rax, rdx
finish sum64

leaf diff32
    mov eax, ecx
    sub eax, edx
finish diff32

leaf diff16
    mov rax, rcx
    sub ax, dx
finish diff16

leaf high8
    mov rax, rcx
    add ah, dl
finish high8

leaf choose
    mov rax, rcx
    cmp rcx, rdx
    cmovl eax, edx
finish choose

leaf diamond
    test ecx, ecx
    js .Lnegative
    lea eax, [rcx+rdx*2-9]
    jmp .Ljoin
.Lnegative:
    movsx eax, dx
.Ljoin:
    cmp eax, -2
    setbe ah
finish diamond

leaf countdown
    mov eax, ecx
    and edx, 7
    je .Ldone
.Lagain:
    add eax, edx
    dec edx
    jne .Lagain
.Ldone:
finish countdown

leaf negate
    mov rax, rcx
    sub rax, -1
    neg rax
finish negate

leaf logical
    mov rax, rcx
    not rax
    or rax, 0x40
    xor rax, rdx
finish logical

leaf parity8
    movsx rax, cl
    test dx, dx
    setp al
finish parity8

leaf read16
    and edx, 3
    movzx eax, word ptr [rcx+rdx*2]
    cmp word ptr [rcx], ax
    cmovb ax, word ptr [rcx+1]
finish read16

# Two paths agree at the join. The second branch can be decided statically.
leaf folded
    test rcx, rcx
    je .Lzero
    mov eax, 21
    jmp .Lmerge
.Lzero:
    mov eax, 21
.Lmerge:
    add eax, 21
    jne .Lanswer
    mov eax, 7
.Lanswer:
finish folded

# Save a frame pointer, combine overlapping stack writes, and restore the frame.
.p2align 4
.globl frame_io
.seh_proc frame_io
frame_io:
    push rbp
    .seh_pushreg rbp
    sub rsp, 16
    .seh_stackalloc 16
    lea rbp, [rsp+16]
    .seh_setframe rbp, 16
    .seh_endprologue
    mov [rbp-8], rcx
    mov [rbp-6], dx
    add byte ptr [rbp-5], dl
    mov rax, [rbp-8]
    lea rsp, [rbp]
    pop rbp
finish frame_io

# The harness supplies an eight-byte cell and independently reads it on return.
leaf write16
    cmp [rcx], rdx
    setb byte ptr [rcx+4]
    mov [rcx+1], dx
    mov rax, [rcx]
finish write16

# Caller's fifth argument and the callee's first home slot share the stack.
leaf add_fifth
    mov [rsp+8], rdx
    mov rax, [rsp+40]
    add rax, [rsp+8]
    ret
    .seh_endproc

.macro with_frame name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    push rbp
    .seh_pushreg rbp
    sub rsp, 48
    .seh_stackalloc 48
    lea rbp, [rsp+48]
    .seh_setframe rbp, 48
    .seh_endprologue
.endm

with_frame pass_fifth
    mov [rsp+32], rcx
    call add_fifth
    lea rsp, [rbp]
    pop rbp
    ret
    .seh_endproc

with_frame nested_sum
    call pass_fifth
    mov rcx, rax
    call pass_fifth
    lea rsp, [rbp]
    pop rbp
finish nested_sum

# Seed every arithmetic flag deterministically, including for effective
# counts of zero. Leave high bits of RAX nonzero for narrow operations.
.macro counted name, op, dst
    leaf \name
    mov rax, rcx
    mov rcx, rdx
    cmp rax, rcx
    \op \dst, cl
    finish \name
.endm
counted shl64, shl, rax
counted shr32, shr, eax
counted sar16, sar, ax
counted shl8, shl, al
counted shr8, shr, ah
counted rol8, rol, al
counted ror64, ror, rax
counted rcl8, rcl, al
counted rcr16, rcr, ax
counted rcl64, rcl, rax
counted rcr32, rcr, eax

leaf adc_chain
    mov rax, rcx
    cmp dl, cl
    adc al, dl
    adc ah, dh
finish adc_chain

leaf sbb_chain
    mov rax, rcx
    cmp cl, dl
    sbb al, dl
    sbb ah, dh
finish sbb_chain

leaf adc64
    mov rax, rcx
    cmp dl, cl
    adc rax, rdx
finish adc64

leaf sbb16
    mov rax, rcx
    cmp cl, dl
    sbb ax, dx
finish sbb16

leaf borrow_mask
    cmp rcx, rdx
    sbb eax, eax
finish borrow_mask

leaf imul64
    mov rax, rcx
    imul rax, rdx
finish imul64

leaf imul16
    mov rax, rdx
    imul ax, cx, -7
finish imul16

leaf imul8
    mov rax, rcx
    imul dl
finish imul8

leaf mul_high
    mov rax, rcx
    mul rdx
    mov rax, rdx
finish mul_high

leaf imul_high
    mov rax, rcx
    imul rdx
    mov rax, rdx
finish imul_high

.macro extend_input name, op, output
    leaf \name
    cmp rcx, rdx
    mov rax, rcx
    \op
    mov rax, \output
    finish \name
.endm
extend_input extend8, cbw, rax
extend_input extend16, cwde, rax
extend_input extend32, cdqe, rax
extend_input sign16, cwd, rdx
extend_input sign32, cdq, rdx
extend_input sign64, cqo, rdx

.macro bit_op name, op, index
    leaf \name
    cmp rcx, rdx
    mov rax, rcx
    \op rax, \index
    finish \name
.endm
bit_op bt_reg,  bt,  rdx
bit_op bts_reg, bts, rdx
bit_op btr_reg, btr, rdx
bit_op btc_reg, btc, rdx
bit_op bt_imm,  bt,  65
bit_op bts_imm, bts, 63
bit_op btr_imm, btr, 127
bit_op btc_imm, btc, 64

# Select a bit in the first or second home slot using a signed bit index.
leaf btc_mem
    mov [rsp+8], rcx
    mov [rsp+16], rcx
    and edx, 127
    sub rdx, 64
    btc qword ptr [rsp+16], rdx
    mov rax, [rsp+8]
    mov r10, [rsp+16]
    lea rax, [rax+r10*2]
finish btc_mem

leaf bsf64
    bsf rax, rcx
finish bsf64
leaf bsr64
    bsr rax, rcx
finish bsr64
leaf tzcnt32
    tzcnt eax, ecx
finish tzcnt32
leaf lzcnt64
    lzcnt rax, rcx
finish lzcnt64
leaf popcnt16
    mov rax, rdx
    popcnt ax, cx
finish popcnt16

leaf exchange_slot
    cmp rcx, rdx
    mov [rsp+8], rcx
    mov rax, rdx
    xchg [rsp+8], rax
    mov r10, [rsp+8]
    lea rax, [rax+r10*2]
finish exchange_slot

leaf packed_io
    cmp rcx, rdx
    mov [rsp+8], rcx
    mov [rsp+16], rdx
    movaps xmm0, [rsp+8]
    movapd xmm1, xmm0
    movdqa [rsp+8], xmm1
    movups xmm2, [rsp+8]
    movdqu [rsp+9], xmm2
    mov rax, [rsp+13]
finish packed_io

leaf scalar_io
    cmp rcx, rdx
    movq xmm0, rcx
    movd xmm1, edx
    movss xmm0, xmm1
    movsd [rsp+8], xmm0
    movsd xmm2, [rsp+8]
    movq rax, xmm2
finish scalar_io

leaf atomic_xadd
    mov [rsp+8], rcx
    mov rax, rdx
    lock xadd [rsp+8], rax
    mov r10, [rsp+8]
    lea rax, [rax+r10*2]
finish atomic_xadd

leaf atomic_cmp
    mov [rsp+8], rcx
    mov rax, rdx
    mov r10d, 7
    lock cmpxchg [rsp+8], r10d
    mov r10, [rsp+8]
    lea rax, [rax+r10*2]
finish atomic_cmp

leaf div8
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    movzx eax, cl
    div r10b
finish div8

leaf idiv8
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    neg r10
    cbw
    idiv r10b
finish idiv8

leaf div16
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    xor edx, edx
    div r10w
    lea rax, [rax+rdx*2]
finish div16

leaf idiv16
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    neg r10
    cwd
    idiv r10w
    lea rax, [rax+rdx*2]
finish idiv16

leaf div32
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    xor edx, edx
    div r10d
    lea rax, [rax+rdx*2]
finish div32

leaf idiv32
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    neg r10
    cdq
    idiv r10d
    lea rax, [rax+rdx*2]
finish idiv32

leaf div64
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    xor edx, edx
    div r10
    lea rax, [rax+rdx*2]
finish div64

leaf idiv64
    mov rax, rcx
    mov r10d, edx
    and r10d, 63
    or r10d, 3
    neg r10
    cqo
    idiv r10
    lea rax, [rax+rdx*2]
finish idiv64

leaf shift_xmm
    cmp rcx, rdx
    mov [rsp+8], rcx
    mov [rsp+16], rdx
    movaps xmm0, [rsp+8]
    psrldq xmm0, 3
    movq rax, xmm0
finish shift_xmm

leaf zero_xmm
    cmp rcx, rdx
    xorps xmm0, xmm0
    xorpd xmm1, xmm1
    pxor xmm2, xmm2
    movq rax, xmm0
    movq r10, xmm1
    movq r11, xmm2
    lea rax, [rax+r10]
    lea rax, [rax+r11]
finish zero_xmm
