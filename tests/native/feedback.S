.intel_syntax noprefix
.section .drectve
.ascii " -export:cascade -export:near_miss -export:byte_changed -export:through_register"
.ascii " -export:reassociated -export:other_input -export:narrow_result"
.text

.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm

# Two arms express the same product through commutation and complements.
# Learning the comparison changes a later memory phi, then another guard.
.macro check name,delta=0,overwrite=0,reg=0
    start \name
    mov rax,rcx
    imul rax,rdx
    xor rax,0x1234
    test r8b,1
    jnz .Lodd_\name
    mov r9,rdx
    imul r9,rcx
    xor r9,-0x1235
    not r9
    mov [rsp+8],r9
    jmp .Ltest_\name
.Lodd_\name:
    mov r9,rcx
    imul r9,rdx
    xor r9,0x1234+\delta
    mov [rsp+8],r9
    .if \overwrite
        mov [rsp+11],cl
    .endif
.Ltest_\name:
    .if \reg
        cmp rax,r9
    .else
        cmp rax,[rsp+8]
    .endif
    jne .Lmiss_\name
    mov qword ptr [rsp+16],41
    jmp .Lend_\name
.Lmiss_\name:
    mov qword ptr [rsp+16],79
.Lend_\name:
    mov rax,[rsp+16]
    cmp rax,41
    jne .Lother_\name
    add rax,8
    ret
.Lother_\name:
    add rax,3
    ret
    .seh_endproc
.endm

check cascade
check near_miss,1
check byte_changed,0,1
check through_register,0,0,1

.macro regroup name,different=0,narrow=0
    start \name
    mov r9,rcx
    imul r9,rdx
    mov rax,r9
    xor rax,r8
    xor rax,0x123456
    mov r10,r8
    not r10
    xor r10,-0x123457
    .if \different
        xor r10,rcx
    .else
        xor r10,r9
    .endif
    .if \narrow
        mov r10d,r10d
    .endif
    sub rax,r10
    ret
    .seh_endproc
.endm
regroup reassociated
regroup other_input,1
regroup narrow_result,0,1
