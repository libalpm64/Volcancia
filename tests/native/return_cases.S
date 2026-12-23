.intel_syntax noprefix
.section .drectve
.ascii " -export:both_positive -export:test_zero -export:test_flags -export:test_shared -export:test_varies"
.text

.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
.endm

start both_positive
    .seh_endprologue
    test cl,1
    jz .Leven
    mov eax,1
    ret
.Leven:
    mov eax,2
    ret
    .seh_endproc

start split_flags
    .seh_endprologue
    test cl,2
    jz .Lzero
    xor eax,eax
    cmp eax,1
    ret
.Lzero:
    xor eax,eax
    ret
    .seh_endproc

.macro shared name,other
    start \name
    .seh_endprologue
    test cl,4
    jz .Lsecond\@
    mov dword ptr [rsp+8],1
    jmp .Ljoin\@
.Lsecond\@:
    mov dword ptr [rsp+8],\other
.Ljoin\@:
    mov eax,[rsp+8]
    ret
    .seh_endproc
.endm
shared shared_positive,2
shared shared_mixed,0

# Each wrapper returns the actual branch direction without modifying its flags first.
.macro wrapper name,callee,jump,compare=1
    start \name
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    call \callee
    .if \compare
        test eax,eax
    .endif
    \jump .Ltaken\@
    mov eax,0
    jmp .Ldone\@
.Ltaken\@:
    mov eax,1
.Ldone\@:
    add rsp,40
    ret
    .seh_endproc
.endm
wrapper test_zero,both_positive,jz
wrapper test_flags,split_flags,jbe,0
wrapper test_shared,shared_positive,jnz
wrapper test_varies,shared_mixed,jz

.section .drectve
.ascii " -export:choose_code -export:test_rule -export:linear_state -export:stack_case -export:stack_word"
.text
start choose_code
    .seh_endprologue
    test cl,1
    jnz .Lodd
    test cl,2
    jnz .Leven_two
    xor eax,eax
    jmp .Lcommon
.Lodd:
    lea eax,[rcx+3]
    and eax,255
    jmp .Lcommon
.Leven_two:
    mov eax,0x80000000
.Lcommon:
    xor eax,0x55
    ret
    .seh_endproc

wrapper test_rule,choose_code,js

# Fifth argument with two middle bytes overwritten at an unaligned offset.
start stack_word
    .seh_endprologue
    mov eax,[rsp+40]
    test cl,1
    jz .Leven_word
    add eax,7
    ret
.Leven_word:
    add eax,9
    ret
    .seh_endproc

start stack_case
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    mov dword ptr [rsp+32],0x12345678
    mov word ptr [rsp+33],0xabcd
    call stack_word
    test eax,eax
    add rsp,40
    ret
    .seh_endproc

start linear_state
    .seh_endprologue
    mov rax,0x1234567800000017
.Lcounted:
    test ecx,ecx
    jz .Lexit
    add eax,5
    sub ecx,2
    jmp .Lcounted
.Lexit:
    ret
    .seh_endproc

# Each distinct call site supplies its own constant. The Rust test compares
# the projected result with an independent native call for that argument.
.macro known_argument index
    start case_\index
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    mov ecx,\index
    call choose_code
    test eax,eax
    mov ecx,2*\index
    call linear_state
    test rax,rax
    add rsp,40
    ret
    .seh_endproc
.endm
.altmacro
.set number,0
.rept 256
    known_argument %number
    .set number,number+1
.endr
