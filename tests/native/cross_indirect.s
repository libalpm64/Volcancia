# Owned Win64 pair. RCX is a bounded depth, RDX a seed, R8 the trace,
# R9 the immutable table [A, B]. A calls B and B calls A until depth zero.
.text
.macro step name, tag, slot, adjustment
.p2align 4
.globl \name
.seh_proc \name
\name:
    subq $40,%rsp
    .seh_stackalloc 40
    .seh_endprologue
    movq (%r8),%rax
    shlq $3,%rax
    orq $\tag,%rax
    movq %rax,(%r8)
    leaq \tag(%rdx,%rdx,2),%rdx
    testl %ecx,%ecx
    je .Lbase\@
    decl %ecx
    movq \slot(%r9),%r11
    movq %r11,8(%r8,%rcx,8)
    call *%r11
    addq $\adjustment,%rax
    jmp .Ldone\@
.Lbase\@:
    movq %rdx,%rax
.Ldone\@:
    addq $40,%rsp
    ret
.seh_endproc
.endm

step cross_a,3,8,17
step cross_b,5,0,29
