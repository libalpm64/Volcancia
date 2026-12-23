# Independent local fixtures, no code from any inspected image.
.intel_syntax noprefix
.section .drectve
.ascii " -export:fg_one -export:fg_two -export:fg_mask -export:fg_dead -export:argument"
.ascii " -export:cf_bytes -export:cf_aux -export:cf_lane"
.ascii " -export:loop_slots -export:call_slots -export:skewed_slots"
.ascii " -export:rr_or_add"
.ascii " -export:rr_ones_swap"
.ascii " -export:rr_swap_pair"
.ascii " -export:rr_rotate_pair"
.ascii " -export:rr_inverse_pair"
.ascii " -export:rr_xor_self"
.ascii " -export:rr_or_self"
.ascii " -export:rr_and_self"
.ascii " -export:rr_add_zero"
.ascii " -export:rr_mul_one"
.ascii " -export:rr_xor_zero"
.ascii " -export:rr_or_zero"
.ascii " -export:rr_and_full"
.ascii " -export:rr_double_not"
.ascii " -export:rr_choices"
.ascii " -export:rr_overlap"
.ascii " -export:rr_capture"
.ascii " -export:rr_wide_choices"
.ascii " -export:rr_clobber_slot"
.text
.macro leaf name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm

.macro gadget name, cond, mask, rot, multi=0, dead=0
    leaf \name
    mov [rsp+8],dl
    mov [rsp+9],ah
    mov [rsp+10],cx
    mov ah,0x80
    mov cx,0
    \cond cx,ax
    lahf
    and ah,\mask
.if \multi
    ror ah,3
    or ah,[rsp+8]
    ror ah,1
.endif
    or ah,[rsp+8]
    ror ah,\rot
    and cx,0x8000
    dec cx
    sahf
    mov ah,[rsp+9]
    mov cx,[rsp+10]
.if \dead
    xor eax,eax
.endif
    ret
    .seh_endproc

    .globl observe_\name
    .seh_proc observe_\name
observe_\name:
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    mov eax,0x1234
    push rcx
    popfq
    call \name
    pushfq
    pop rax
    add rsp,40
    ret
    .seh_endproc
.endm
gadget fg_one,cmovo,0xfe,8
gadget fg_two,cmovb,0xbe,2,1
gadget fg_mask,cmovs,0x55,5
gadget fg_dead,cmovo,0xfe,8,0,1

# Independent single-property fixtures. Report the saved byte and the
# five low status flags, keeping the two observations separate.
.macro check_carry name
    ret
    .seh_endproc
    .globl observe_\name
    .seh_proc observe_\name
observe_\name:
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    push rcx
    popfq
    call \name
    pushfq
    pop rax
    movzx ecx,byte ptr [rsp]
    shl rcx,16
    or rax,rcx
    add rsp,40
    ret
    .seh_endproc
.endm

leaf cf_bytes
    setb byte ptr [rsp+8]
    test dl,dl
    lahf
    and ah,0xfe
    or ah,[rsp+8]
    sahf
check_carry cf_bytes

leaf cf_aux
    lahf
    bt ax,12
    setb byte ptr [rsp+8]
    sahf
check_carry cf_aux

leaf cf_lane
    setp byte ptr [rsp+8]
    lahf
    and ah,0xfb
    ror ah,2
    or ah,[rsp+8]
    ror ah,6
    sahf
check_carry cf_lane

leaf argument
    mov rax,[rsp+40]
    mov [rsp+16],rax
    ret
    .seh_endproc

leaf rr_or_add
    mov rax,rcx
    mov r8,rcx
    or rax,rdx
    and r8,rdx
    add rax,r8
    ret
    .seh_endproc

leaf rr_ones_swap
    mov rax,rcx
    bswap rax
    popcnt rax,rax
    ret
    .seh_endproc

leaf rr_swap_pair
    mov rax,rcx
    bswap rax
    bswap rax
    ret
    .seh_endproc

leaf rr_rotate_pair
    mov rax,rcx
    rol rax,13
    ror rax,13
    ret
    .seh_endproc

leaf rr_inverse_pair
    mov rax,rcx
    mov r8,0xaaaaaaaaaaaaaaab
    imul rax,rax,3
    imul rax,r8
    ret
    .seh_endproc

leaf rr_xor_self
    mov rax,rcx
    xor rax,rax
    ret
    .seh_endproc

leaf rr_or_self
    mov rax,rcx
    or rax,rax
    ret
    .seh_endproc

leaf rr_and_self
    mov rax,rcx
    and rax,rax
    ret
    .seh_endproc

leaf rr_add_zero
    mov rax,rcx
    add rax,0
    ret
    .seh_endproc

leaf rr_mul_one
    mov rax,rcx
    imul rax,rax,1
    ret
    .seh_endproc

leaf rr_xor_zero
    mov rax,rcx
    xor rax,0
    ret
    .seh_endproc

leaf rr_or_zero
    mov rax,rcx
    or rax,0
    ret
    .seh_endproc

leaf rr_and_full
    mov rax,rcx
    and rax,-1
    ret
    .seh_endproc

leaf rr_double_not
    mov rax,rcx
    not rax
    not rax
    ret
    .seh_endproc

leaf rr_choices
    mov rax,rcx
    mov rax,9
    test rcx,rcx
    cmove rax,rcx
    cmovne rax,rdx
    ret
    .seh_endproc

leaf rr_overlap
    mov rax,rcx
    mov rax,9
    test rcx,rcx
    cmove rax,rcx
    cmovbe rax,rdx
    ret
    .seh_endproc

leaf rr_capture
    mov rax,rcx
    mov [rsp+8],rcx
    jmp 1f
    1: mov rax,[rsp+8]
    mov [rsp+16],rax
    ret
    .seh_endproc

leaf rr_wide_choices
    mov rax,rcx
    mov eax,9
    test rcx,rcx
    cmove eax,ecx
    cmovne eax,edx
    ret
    .seh_endproc

leaf rr_clobber_slot
    mov rax,rcx
    mov [rsp+8],rcx
    mov [rsp+11],dl
    mov rax,[rsp+8]
    mov [rsp+16],rax
    ret
    .seh_endproc

# Static-only fixtures. No native caller.
leaf loop_slots
    mov [rsp+8],rcx
1:  mov [rsp+16],rdx
    mov eax,[rsp+18]
    dec ecx
    jne 1b
    ret
    .seh_endproc

leaf call_slots
    mov [rsp+8],rcx
    call r11
    mov rax,[rsp+8]
    ret
    .seh_endproc

leaf skewed_slots
    test rcx,rcx
    jne 1f
    sub rsp,8
1:  mov rax,[rsp+8]
    ret
    .seh_endproc
