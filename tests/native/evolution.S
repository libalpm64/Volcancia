.intel_syntax noprefix
.section .drectve
.ascii " -export:sum_old -export:sum_new -export:cancel_trips -export:count_by_two"
.ascii " -export:narrow_trip -export:one_changed_byte -export:different_updates"
.ascii " -export:fixed_trips -export:linear_tail -export:drifting_tail"
.ascii " -export:fixed_guard -export:varying_guard -export:bypass_guard"
.text
.macro start name
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    .seh_endprologue
.endm
.macro finish
    ret
    .seh_endproc
.endm

# Same stack update, but one loop consumes the driver after its increment.
.macro series name,new
    start \name
    mov [rsp+8],rcx
.Ltest\@:
    test r8,r8
    jz .Ldone\@
    .if \new
        add rdx,3
    .endif
    add [rsp+8],rdx
    .if !\new
        add rdx,3
    .endif
    dec r8
    jmp .Ltest\@
.Ldone\@:
    mov rax,[rsp+8]
    finish
.endm
series sum_old,0
series sum_new,1

# The two accumulators differ by 3*n. Subtract a separate copy of
# that term after leaving the loop, including a zero-trip bypass.
start cancel_trips
    mov [rsp+8],rcx
    lea r9,[rcx+37]
    imul r10,r8,3
.Ltest_cancel:
    test r8,r8
    jz .Ldone_cancel
    add [rsp+8],rdx
    add rdx,3
    add r9,rdx
    dec r8
    jmp .Ltest_cancel
.Ldone_cancel:
    mov rax,r9
    sub rax,[rsp+8]
    sub rax,r10
    finish

start count_by_two
    mov rax,rcx
    add r8,r8
.Ltest_two:
    test r8,r8
    jz .Ldone_two
    add rax,7
    sub r8,2
    jmp .Ltest_two
.Ldone_two:
    finish

start narrow_trip
    mov rax,rcx
.Ltest_narrow:
    test r8d,r8d
    jz .Ldone_narrow
    add eax,5
    dec r8d
    jmp .Ltest_narrow
.Ldone_narrow:
    finish

start one_changed_byte
    mov [rsp+8],rcx
.Ltest_byte:
    test r8,r8
    jz .Ldone_byte
    add qword ptr [rsp+8],5
    mov [rsp+10],dl
    dec r8
    jmp .Ltest_byte
.Ldone_byte:
    mov rax,[rsp+8]
    finish

start different_updates
    mov rax,rcx
.Ltest_split:
    test r8,r8
    jz .Ldone_split
    dec r8
    test dl,1
    jz .Leven
    add rax,5
    jmp .Ltest_split
.Leven:
    add rax,7
    jmp .Ltest_split
.Ldone_split:
    finish

start fixed_trips
    mov qword ptr [rsp+8],17
    mov r10d,5
    mov r8d,6
.Ltest_fixed:
    test r8,r8
    jz .Ldone_fixed
    add [rsp+8],r10
    sub r10,3
    dec r8
    jmp .Ltest_fixed
.Ldone_fixed:
    mov rax,[rsp+8]
    finish

.macro tail name,stride
    start \name
    mov [rsp+8],rcx
    lea r10,[r8+r8*4+13]
.Ltest\@:
    test r8,r8
    jz .Ldone\@
    add qword ptr [rsp+8],\stride
    dec r8
    jmp .Ltest\@
.Ldone\@:
    mov rax,[rsp+8]
    sub rax,rcx
    mov [rsp+16],rax
    jmp .Ltail\@
.Ltail\@:
    mov rax,r10
    sub rax,[rsp+16]
    finish
.endm
tail linear_tail,5
tail drifting_tail,6

# The branch is fixed only if the two strides agree and every path
# to the test passed through the loop (possibly with zero trips).
.macro guard name,stride,bypass
    start \name
    mov rax,rcx
    .if \bypass
        test dl,1
        jnz .Lcompare\@
    .endif
    mov [rsp+8],rcx
    lea r10,[r8+r8*4+13]
.Lguard\@:
    test r8,r8
    jz .Lend\@
    add qword ptr [rsp+8],\stride
    dec r8
    jmp .Lguard\@
.Lend\@:
    mov rax,r10
    add rax,rcx
    sub rax,[rsp+8]
.Lcompare\@:
    cmp rax,13
    jne .Lmiss\@
    mov eax,41
    ret
.Lmiss\@:
    mov eax,79
    finish
.endm
guard fixed_guard,5,0
guard varying_guard,6,0
guard bypass_guard,5,1
