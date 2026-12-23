# Static, reviewed routines for the frozen EXE and DLL only. No byte streams
# or runtime addresses are supplied to this test. Check the linked instruction
# bytes against the two PE files before accepting any result.
.intel_syntax noprefix
.text
.macro run name
    .p2align 4
    .globl run_\name
    .seh_proc run_\name
run_\name:
    .irp reg,rbx,rbp,rsi,rdi,r12,r13,r14,r15
        push \reg
        .seh_pushreg \reg
    .endr
    sub rsp,216
    .seh_stackalloc 216
    .irp x,6,7,8,9,10,11,12,13,14,15
        movdqu [rsp+48+16*(\x-6)],xmm\x
        .seh_savexmm xmm\x,48+16*(\x-6)
    .endr
    .seh_endprologue
    .irp off,0,8,16,24,32
        mov rax,[rip+inputs+400+\off]
        mov [rsp+\off],rax
    .endr
    .irp x,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        movdqu xmm\x,[rip+inputs+144+16*\x]
    .endr
    mov rax,[rip+inputs+0]
    mov rcx,[rip+inputs+8]
    mov rdx,[rip+inputs+16]
    mov rbx,[rip+inputs+24]
    mov [rip+starting_sp],rsp
    mov rbp,[rip+inputs+40]
    mov rsi,[rip+inputs+48]
    mov rdi,[rip+inputs+56]
    mov r8,[rip+inputs+64]
    mov r9,[rip+inputs+72]
    mov r10,[rip+inputs+80]
    mov r11,[rip+inputs+88]
    mov r12,[rip+inputs+96]
    mov r13,[rip+inputs+104]
    mov r14,[rip+inputs+112]
    mov r15,[rip+inputs+120]
    cmp rax,rbx
    call \name
    mov [rip+outputs+0],rax
    mov [rip+outputs+8],rcx
    mov [rip+outputs+16],rdx
    mov [rip+outputs+24],rbx
    mov [rip+outputs+32],rsp
    mov [rip+outputs+40],rbp
    mov [rip+outputs+48],rsi
    mov [rip+outputs+56],rdi
    mov [rip+outputs+64],r8
    mov [rip+outputs+72],r9
    mov [rip+outputs+80],r10
    mov [rip+outputs+88],r11
    mov [rip+outputs+96],r12
    mov [rip+outputs+104],r13
    mov [rip+outputs+112],r14
    mov [rip+outputs+120],r15
    pushfq
    pop qword ptr [rip+outputs+128]
    stmxcsr [rip+outputs+136]
    .irp x,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        movdqu [rip+outputs+144+16*\x],xmm\x
    .endr
    .irp off,0,8,16,24,32
        mov rax,[rsp+\off]
        mov [rip+outputs+400+\off],rax
    .endr
    .irp x,6,7,8,9,10,11,12,13,14,15
        movdqu xmm\x,[rsp+48+16*(\x-6)]
    .endr
    add rsp,216
    .irp reg,r15,r14,r13,r12,rdi,rsi,rbp,rbx
        pop \reg
    .endr
    ret
    .seh_endproc
.endm

.macro begin name,frame=0,alloc=0
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .if \frame
        push rbp
        .seh_pushreg rbp
        mov rbp,rsp
        .seh_setframe rbp,0
    .endif
    .if \alloc
        sub rsp,\alloc
        .seh_stackalloc \alloc
    .endif
    .seh_endprologue
.endm
.macro finish name,frame=0,alloc=0
    .if \alloc
        add rsp,\alloc
    .endif
    .if \frame
        pop rbp
    .endif
    ret
    .seh_endproc
    .globl end_\name
end_\name:
.endm
.macro body mode
    begin zero_\mode
    {\mode} xor eax,eax
    finish zero_\mode
    begin lo_\mode,1,16
    mov [rbp+16],rcx
    mov rax,[rbp+16]
    mov eax,[rax]
    tzcnt eax,eax
    mov [rbp-4],eax
    mov rax,[rbp+16]
    mov edx,[rax]
    mov eax,[rbp-4]
    {\mode} mov ecx,eax
    shr edx,cl
    mov rax,[rbp+16]
    mov [rax],edx
    mov eax,[rbp-4]
    finish lo_\mode,1,16
    begin src_\mode
    {\mode} xor eax,eax
    cmp [rsp+40],r8
    sete al
    lea eax,[rax+rax*4+1]
    finish src_\mode
    begin protocol_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov rax,[rbp+16]
    mov eax,[rax]
    and eax,24
    {\mode} mov edx,eax
    mov rax,[rbp+24]
    mov [rax],edx
    mov eax,0
    finish protocol_\mode,1
    begin param_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov [rbp+32],r8
    mov [rbp+40],r9d
    nop
    finish param_\mode,1
    begin argv_\mode,1
    mov eax,0
    finish argv_\mode,1
    begin cfa_\mode
    mov rax,[rcx]
    finish cfa_\mode
    begin ip_\mode
    mov rax,[rcx+8]
    finish ip_\mode
    begin info_\mode
    mov rax,[rcx+8]
    mov dword ptr [rdx],0
    finish info_\mode
    begin setip_\mode
    mov [rcx+8],rdx
    finish setip_\mode
    begin init_\mode,1
    mov [rbp+16],rcx
    mov rax,[rbp+16]
    mov dword ptr [rax],0
    mov eax,0
    finish init_\mode,1
    begin equal_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov rax,[rbp+16]
    cmp rax,[rbp+24]
    sete al
    movzx eax,al
    finish equal_\mode,1
    begin state_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],edx
    mov rax,[rbp+16]
    mov eax,[rax]
    and eax,[rbp+24]
    finish state_\mode,1
    begin getaddr_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov rax,[rbp+16]
    mov rdx,[rax+8]
    mov rax,[rbp+24]
    mov [rax],rdx
    mov eax,0
    finish getaddr_\mode,1
    begin setaddr_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov rax,[rbp+16]
    mov rdx,[rbp+24]
    mov [rax+8],rdx
    mov eax,0
    finish setaddr_\mode,1
    begin getsize_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov rax,[rbp+16]
    mov rdx,[rax+16]
    mov rax,[rbp+24]
    mov [rax],rdx
    mov eax,0
    finish getsize_\mode,1
    begin setsize_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],rdx
    mov rax,[rbp+16]
    mov rdx,[rbp+24]
    mov [rax+16],rdx
    mov eax,0
    finish setsize_\mode,1
    begin spin_\mode,1
    mov [rbp+16],rcx
    mov eax,0
    finish spin_\mode,1
    begin dllmain_\mode,1
    mov [rbp+16],rcx
    mov [rbp+24],edx
    mov [rbp+32],r8
    mov eax,1
    finish dllmain_\mode,1
    begin destroy_\mode,1
    mov [rbp+16],rcx
    cmp qword ptr [rbp+16],0
    jne 1f
    mov eax,22
    jmp 2f
1:  mov eax,0
2:  finish destroy_\mode,1
    run getsize_\mode
    run setsize_\mode
    run spin_\mode
    run dllmain_\mode
    run destroy_\mode
    run zero_\mode
    run lo_\mode
    run src_\mode
    run protocol_\mode
    run param_\mode
    run argv_\mode
    run cfa_\mode
    run ip_\mode
    run info_\mode
    run setip_\mode
    run init_\mode
    run equal_\mode
    run state_\mode
    run getaddr_\mode
    run setaddr_\mode
.endm

# Re-link the only direct callee to a typed test callback at build time.
# Its signature, stack arguments, return PC offset and frame shape are fixed.
.macro throwing name,mask,mode
    begin \name,1,32
    mov [rbp+16],rcx
    mov [rbp+24],edx
    mov edx,[rbp+24]
    mov rax,[rbp+16]
    {\mode} mov r8d,edx
    mov edx,\mask
    {\mode} mov rcx,rax
    call throw_callback
    finish \name,1,32
.endm
body store
body load
throwing detach_store,4,store
throwing detach_load,4,load
throwing scope_store,16,store
throwing scope_load,16,load
