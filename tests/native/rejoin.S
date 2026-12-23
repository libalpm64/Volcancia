.intel_syntax noprefix
.section .drectve
.ascii " -export:paired -export:changed -export:guarded -export:guard_changed"
.ascii " -export:partial_store -export:external_arm -export:fence_arm"
.ascii " -export:independent -export:three_arms -export:two_joins -export:kept_word"
.ascii " -export:possible_alias"
.text

# On the loop exit R10 is exactly 13 ahead of the running stack total.
# The branch both changes the register and stores a different stack word.
.macro begin name,external=0
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
    .if \external
        mov rax,rdx
        mov [rsp+16],rcx
        test dl,2
        jnz .Lmeet_\name
    .endif
    mov [rsp+8],rcx
    lea r10,[r8+r8*4+13]
    add r10,rcx
.Ltest_\name:
    test r8,r8
    jz .Ldone_\name
    add qword ptr [rsp+8],5
    dec r8
    jmp .Ltest_\name
.Ldone_\name:
    mov r9,[rsp+8]
    test dl,1
    jz .Leven_\name
.endm

.macro arm a,b
    lea rax,[r10+\a]
    add r9,\b
    mov [rsp+16],r9
.endm

.macro diamond name,extra=0,guard=0,partial=0,external=0,fence=0
    begin \name,\external
    arm 7,7
    jmp .Lmeet_\name
.Leven_\name:
    arm 11,11
    .if \extra
        inc rax
    .endif
    .if \partial
        mov [rsp+17],dl
    .endif
    .if \fence
        lfence
    .endif
.Lmeet_\name:
    sub rax,[rsp+16]
    .if \guard
        cmp rax,13
        jne .Lmiss_\name
        mov eax,41
        ret
.Lmiss_\name:
        mov eax,79
    .endif
    ret
    .seh_endproc
.endm

diamond paired
diamond changed,1
diamond guarded,0,1
diamond guard_changed,1,1
diamond partial_store,0,0,1
diamond external_arm,0,0,0,1
diamond fence_arm,0,0,0,0,1

begin possible_alias
    arm 7,7
    jmp .Lalias
.Leven_possible_alias:
    arm 11,11
    mov r11d,edx
    and r11d,3
    mov [rsp+r11+17],dl
.Lalias:
    sub rax,[rsp+16]
    ret
    .seh_endproc

# Unrelated predicates must not be paired by arm order.
begin independent
    lea rax,[r10+7]
    jmp .Lsecond
.Leven_independent:
    lea rax,[r10+11]
.Lsecond:
    test dl,2
    jz .Lsecond_even
    add r9,7
    mov [rsp+16],r9
    jmp .Llast
.Lsecond_even:
    add r9,11
    mov [rsp+16],r9
.Llast:
    sub rax,[rsp+16]
    ret
    .seh_endproc

begin three_arms
    test dl,2
    jz .Linner
    arm 123,123
    jmp .Lthree
.Linner:
    arm 7,7
    jmp .Lthree
.Leven_three_arms:
    arm 11,11
.Lthree:
    sub rax,[rsp+16]
    ret
    .seh_endproc

begin two_joins
    arm 7,7
    jmp .Ljoined
.Leven_two_joins:
    arm 11,11
.Ljoined:
    sub rax,[rsp+16]
    test dl,2
    jz .Lother
    add rax,rcx
    mov [rsp+24],rcx
    jmp .Lreturn
.Lother:
    add rax,rdx
    mov [rsp+24],rdx
.Lreturn:
    sub rax,[rsp+24]
    ret
    .seh_endproc

# The odd arm preserves the original loop-exit version of the stack word.
begin kept_word
    mov rax,r10
    jmp .Lkept
.Leven_kept_word:
    lea rax,[r10+9]
    add qword ptr [rsp+8],9
.Lkept:
    sub rax,[rsp+8]
    ret
    .seh_endproc
