.intel_syntax noprefix
.text
.globl observe
.seh_proc observe
observe:
    sub rsp, 40
    .seh_stackalloc 40
    .seh_endprologue
    mov r11, rcx
    mov rcx, rdx
    mov rdx, r8
    mov r8, r9
    call r11
    pushfq
    pop r10
    mov r11, [rsp+80]
    mov [r11], r10
    add rsp, 40
    ret
.seh_endproc
