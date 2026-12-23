# The exported relay supplies two stack words. The private wrapper replaces
# the fifth word, forwards the sixth and transfers through a short jump.
.text
.globl relay
.seh_proc relay
relay:
    subq $56,%rsp
    .seh_stackalloc 56
    .seh_endprologue
    movq %r8,32(%rsp)
    movq %r9,40(%rsp)
    call offset_tail
    addq $56,%rsp
    ret
.seh_endproc

.globl offset_tail
.seh_proc offset_tail
offset_tail:
    pushq %rbp
    .seh_pushreg rbp
    subq $80,%rsp
    .seh_stackalloc 80
    leaq 64(%rsp),%rbp
    .seh_setframe rbp,64
    .seh_endprologue
    xorq %rdx,64(%rbp)
    addq %r8,%rcx
    addq $80,%rsp
    popq %rbp
    jmp local_sum
.seh_endproc

.globl bare
.seh_proc bare
bare:
    .seh_endprologue
    jmp local_sum
.seh_endproc

.globl local_sum
.seh_proc local_sum
local_sum:
    .seh_endprologue
    movq 40(%rsp),%rax
    xorq 48(%rsp),%rax
    addq %rcx,%rax
    ret
.seh_endproc
