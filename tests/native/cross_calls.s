# Win64. The harness passes a shared buffer and three integer arguments.
# Each call reserves shadow space and an eight-byte fifth argument.
.section .drectve
.ascii " -export:cross_driver -export:cross_outer"
.text
.macro open name
.p2align 4
.globl \name
.seh_proc \name
\name:
    subq $40,%rsp
    .seh_stackalloc 40
    .seh_endprologue
.endm
.macro finish
    addq $40,%rsp
    ret
    .seh_endproc
.endm

open cross_driver
.ifdef rebuilt
    call copy_outer
.else
    call cross_outer
.endif
finish

open cross_outer
    movq %rdx,%rax
    addq %r8,%rax
    movq %rax,(%rcx)
    movq 24(%rcx),%rax
    movq %rax,32(%rsp)
    call cross_middle
    xorq $0x5a,%rax
finish

open cross_middle
    movq 80(%rsp),%rax
    xorq (%rcx),%rax
    movq %rax,8(%rcx)
    movq 80(%rsp),%rax
    addq %r9,%rax
    movq %rax,32(%rsp)
    call cross_leaf
    addq $0x35,%rax
finish

.p2align 4
.globl cross_leaf
.seh_proc cross_leaf
cross_leaf:
    .seh_endprologue
    movq 40(%rsp),%rax
    addq 8(%rcx),%rax
    movq %rax,16(%rcx)
    xorq %r8,%rax
    ret
.seh_endproc
