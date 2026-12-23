# Carry propagation in three equivalent forms. The remaining exports are
# static counterexamples only. Each routine uses its own home space.
.intel_syntax noprefix
.section .drectve
.ascii " -export:carry_sum -export:stack_sum -export:bad_entry -export:bad_back -export:bad_sum -export:stuck -export:partial"
.ascii " -export:low_sum -export:other_return"
.ascii " -export:scaled_sum -export:scaled_error"
.text
.macro iteration name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
    mov [rsp+8],rcx
.ifc \name,bad_entry
    mov [rsp+16],rcx
.else
    mov [rsp+16],rdx
.endif
.Lhead\@:
.ifc \name,carry_sum
    test rdx,rdx
.else
    test [rsp+16],rdx
.endif
    jz .Ldone\@
    mov rax,[rsp+8]
    mov r8,rax
    and r8,rdx
.ifc \name,scaled_sum
    # The difference between two consecutive multiples of a word is
    # that word, including after unsigned overflow.
    imul r10,rax,1000003
    imul rax,rax,1000004
    sub rax,r10
.endif
.ifc \name,scaled_error
    imul r10,rax,1000003
    imul rax,rax,1000005
    sub rax,r10
.endif
.ifc \name,carry_sum
    xor rax,rdx
    add r8,r8
.else
    or rax,rdx
.ifc \name,low_sum
    # Change the high bits only, using a separate carry chain.
    lea r9,[rax+r8*2]
    shl r9,cl
    shl r9,4
.endif
.ifnc \name,bad_sum
    sub rax,r8
.endif
.ifc \name,low_sum
    xor rax,r9
.endif
.ifnc \name,stuck
    shl r8,1
.endif
.endif
    mov [rsp+8],rax
.ifc \name,partial
    mov byte ptr [rsp+9],0
.endif
    mov rdx,r8
.ifc \name,bad_back
    mov [rsp+16],rax
.else
    mov [rsp+16],rdx
.endif
    jmp .Lhead\@
.Ldone\@:
    mov rax,[rsp+8]
.ifc \name,other_return
    xor eax,eax
.endif
    ret
    .seh_endproc
.endm
iteration carry_sum
iteration stack_sum
iteration bad_entry
iteration bad_back
iteration bad_sum
iteration stuck
iteration partial
iteration low_sum
iteration other_return
iteration scaled_sum
iteration scaled_error

# The first and third additions share a stack word. The middle one
# computes a pointer to a different word in this function's home space.
.section .drectve
.ascii " -export:chain_sum -export:chain_clobber -export:chain_partial"
.ascii " -export:chain_cancel -export:chain_changed -export:chain_fence -export:chain_alias"
.text
.macro step offset,clobber=0
.Ltest\@:
    test rdx,rdx
    jz .Lexit\@
    mov rax,[rsp+\offset]
    mov r8,rax
    and r8,rdx
    xor rax,rdx
    shl r8,1
    mov [rsp+\offset],rax
.if \clobber
    mov byte ptr [rsp+9],1
.endif
    mov rdx,r8
    jmp .Ltest\@
.Lexit\@:
.endm
.macro chain name,cancel=0
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
    mov [rsp+8],rcx
    mov [rsp+24],rcx
.if \cancel
    mov r11,rdx
.endif
    step 8
    lea rax,[rsp-8]
    mov [rsp+16],rax
    mov edx,32
.ifc \name,chain_clobber
    step 16,1
.else
    step 16
.endif
.ifc \name,chain_partial
    mov byte ptr [rsp+10],2
.endif
    mov r9,[rsp+16]
.ifc \name,chain_changed
    mov byte ptr [rsp+25],1
.endif
.ifc \name,chain_fence
    lfence
.endif
.ifc \name,chain_alias
    mov byte ptr [r10],1
.endif
    mov rdx,[r9]
    step 8
    mov rax,[rsp+8]
.if \cancel
    add r11,rcx
    add r11,rcx
    sub rax,r11
.endif
    ret
    .seh_endproc
.endm
chain chain_sum
chain chain_clobber
chain chain_partial
chain chain_cancel,1
chain chain_changed,1
# Static near misses. Neither is called by the native driver.
chain chain_fence,1
chain chain_alias,1

# Structural tests only. The driver never calls an indirect transfer.
.section .drectve
.ascii " -export:stack_pass -export:stack_pass_partial -export:stack_pass_stop -export:stack_pass_source"
.text
.macro pass name,helper
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    sub rsp,56
    .seh_stackalloc 56
    .seh_endprologue
.ifc \name,stack_pass_source
    mov byte ptr [rsp+96],0
.endif
    call \helper
.ifc \name,stack_pass_stop
    mov byte ptr [rsp+34],0
.endif
    call r11
    cmp qword ptr [rax],0
    add rsp,56
    ret
    .seh_endproc
.endm
.macro passthrough name,partial
    .p2align 4
    .seh_proc \name
\name:
    .seh_endprologue
    mov r10,[rsp+104]
    mov [rsp+40],r10
    mov r10,[rsp+112]
    mov [rsp+48],r10
.if \partial
    mov byte ptr [rsp+41],1
.endif
    ret
    .seh_endproc
.endm
passthrough copy_two,0
passthrough overwrite_one,1
pass stack_pass,copy_two
pass stack_pass_partial,overwrite_one
pass stack_pass_stop,copy_two
pass stack_pass_source,copy_two

# Static fixtures only. No code in this group is invoked by the driver.
.section .drectve
.ascii " -export:address_call -export:address_load -export:address_cycle -export:address_flags -export:address_caller"
.bss
.p2align 3
address_data:
    .zero 8
.text
address_leaf:
    lea rax,[rip+address_data]
    ret
address_thunk:
    jmp address_leaf
address_read:
    mov rax,[rip+address_data]
    ret
address_self:
    jmp address_self

.macro address_wrapper name,target
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    sub rsp,56
    .seh_stackalloc 56
    .seh_endprologue
    lea rax,[rip+\target-1]
    mov [rsp+40],rax
    mov edx,1
    step 40
    call qword ptr [rsp+40]
    cmp qword ptr [rax],0
    mov rbx,rax
.ifc \name,address_flags
    test rax,rax
.endif
    lea rsp,[rsp+56]
    ret
    .seh_endproc
.endm
address_wrapper address_call,address_thunk
address_wrapper address_load,address_read
address_wrapper address_cycle,address_self
address_wrapper address_flags,address_thunk

.seh_proc address_check
address_check:
    push rbx
    .seh_pushreg rbx
    sub rsp,32
    .seh_stackalloc 32
    .seh_endprologue
    mov rcx,rax
    call r11
    test al,al
    lea rsp,[rsp+32]
    pop rbx
    ret
    .seh_endproc
address_arg:
    mov rcx,[rbx]
    jmp address_import
address_import:
    jmp qword ptr [rip+__imp_lstrlenA]
.globl address_caller
.seh_proc address_caller
address_caller:
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    call address_call
    je .Laddress_done
    call address_check
    je .Laddress_done
    call address_arg
.Laddress_done:
    add rsp,40
    ret
    .seh_endproc

# Analysis-only boundaries. None of these symbols are called by the driver.
.section .drectve
.ascii " -export:word_operand -export:word_overwrite -export:word_copy -export:word_register"
.ascii " -export:word_forced -export:word_forced_copy"
.text
.macro boundary name,forced=0,copy=0
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
    mov [rsp+8],rcx
.if \forced
    mov edx,1
.endif
    step 8
    movzx eax,word ptr [rsp+10]
.ifc \name,word_overwrite
    mov byte ptr [rsp+10],0
.endif
.if \copy
    mov rax,[rsp+8]
    mov [rsp+16],rax
    jmp qword ptr [rsp+16]
.else
.ifc \name,word_register
    mov rax,[rsp+8]
    jmp rax
.else
    jmp qword ptr [rsp+8]
.endif
.endif
    .seh_endproc
.endm
boundary word_operand
boundary word_overwrite
boundary word_copy 0,1
boundary word_register
boundary word_forced 1
boundary word_forced_copy 1,1

# Tiny reference interpreter. Read one byte of the packed program per
# trip. The handlers share the same increment and back edge.
.section .drectve
.ascii " -export:visit_program"
.text
.p2align 4
.globl visit_program
.seh_proc visit_program
visit_program:
    .seh_endprologue
    mov r8d,0x00010201
    mov eax,3
    mov word ptr [rsp+8],0x1200
.Ldispatch:
    movzx edx,r8b
    test dl,dl
    jz .Ldone_program
    shr r8d,8
    cmp dl,1
    je .Lplus
    add eax,eax
    jmp .Ladvance
.Lplus:
    add eax,5
.Ladvance:
    inc byte ptr [rsp+8]
    jmp .Ldispatch
.Ldone_program:
    movzx r10d,word ptr [rsp+8]
    add eax,r10d
    ret
.seh_endproc

# Record whether a carry addition needed a second trip. Each output is
# observable even though the sum itself is unused. The second export
# changes just one bit of the mask so a carry can actually occur.
.section .drectve
.ascii " -export:disjoint_bits -export:shared_bit"
.text
.macro check_trips name,mask
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
    movzx edx,cl
    mov eax,edx
    xor eax,\mask
    mov [rsp+8],rax
    xor r10d,r10d
    xor r11d,r11d
.Lcheck\@:
    test rdx,rdx
    jz .Lfinish\@
    mov r10d,r11d
    mov r11d,1
    mov rax,[rsp+8]
    mov r8,rax
    and r8,rdx
    xor rax,rdx
    shl r8,1
    mov [rsp+8],rax
    mov rdx,r8
    jmp .Lcheck\@
.Lfinish\@:
    mov eax,r10d
    ret
    .seh_endproc
.endm
check_trips disjoint_bits,255
check_trips shared_bit,254

# Successive invocations of the same carry loop. Each consumes a different bit
# of the input. The result counts all inner updates, including repeats.
.section .drectve
.ascii " -export:nested_disjoint -export:nested_shared -export:nested_countdown -export:nested_sparse"
.ascii " -export:nested_gaps -export:nested_fixed -export:nested_limit"
.text
.macro nested_add name,mask,rounds=2
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
    mov r9d,\rounds
    xor r10d,r10d
.Louter\@:
    test r9d,r9d
    jz .Lreturn\@
    mov edx,ecx
    and edx,2
    or edx,1
    jmp .Lword\@
.Lword\@:
    mov eax,edx
    xor eax,\mask
    mov [rsp+8],rax
.Linner\@:
    test rdx,rdx
    jz .Ladvance\@
    inc r10d
    mov rax,[rsp+8]
    mov r8,rax
    and r8,rdx
    xor rax,rdx
    shl r8,1
    mov [rsp+8],rax
    mov rdx,r8
    jmp .Linner\@
.Ladvance\@:
    shr ecx,1
    dec r9d
    jmp .Louter\@
.Lreturn\@:
    mov eax,r10d
    ret
    .seh_endproc
.endm
nested_add nested_disjoint,3
nested_add nested_shared,1
nested_add nested_sparse,12
# Without early pruning these exceed the state allowance. Only the first
# two fit after impossible exits are removed. The third is analysis-only.
nested_add nested_gaps,28,4
nested_add nested_fixed,30,4
nested_add nested_limit,28,32

# The inner counter starts at 2, 1 and 0 on successive entries.
.p2align 4
.globl nested_countdown
.seh_proc nested_countdown
nested_countdown:
    .seh_endprologue
    mov r9d,3
    xor eax,eax
.Louter_count:
    test r9d,r9d
    jz .Lexit_count
    mov edx,r9d
    dec edx
.Linner_count:
    test edx,edx
    jz .Lnext_count
    inc eax
    dec edx
    jmp .Linner_count
.Lnext_count:
    dec r9d
    jmp .Louter_count
.Lexit_count:
    ret
    .seh_endproc
