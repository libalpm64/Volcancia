# Owned Win64 fixtures. Access the same local via RSP and biased RBP.
.text
.globl offset_small
.seh_proc offset_small
offset_small:
    pushq %rbp
    .seh_pushreg rbp
    subq $80,%rsp
    .seh_stackalloc 80
    leaq 64(%rsp),%rbp
    .seh_setframe rbp,64
    .seh_endprologue
    movq %rcx,16(%rsp)
    movq -48(%rbp),%rax
    xorq %rdx,%rax
    addq 64(%rbp),%rax
    addq $80,%rsp
    popq %rbp
    ret
.seh_endproc

.globl offset_large
.seh_proc offset_large
offset_large:
    pushq %rbp
    .seh_pushreg rbp
    subq $256,%rsp
    .seh_stackalloc 256
    leaq 240(%rsp),%rbp
    .seh_setframe rbp,240
    .seh_endprologue
    movq %rcx,-160(%rbp)
    movq 64(%rbp),%rax
    movq %rax,32(%rsp)
    movq 72(%rbp),%rax
    movq %rax,40(%rsp)
    call sum6
    xorq 80(%rsp),%rax
    addq $256,%rsp
    popq %rbp
    ret
.seh_endproc

.globl signed128
.seh_proc signed128
signed128:
    pushq %rbp
    .seh_pushreg rbp
    movq %rsp,%rbp
    .seh_setframe rbp,0
    addq $-128,%rsp
    .seh_stackalloc 128
    .seh_endprologue
    movq %rcx,-8(%rbp)
    movq 120(%rsp),%rax
    addq 48(%rbp),%rax
    subq $-128,%rsp
    popq %rbp
    ret
.seh_endproc
.section .drectve
.ascii " -export:offset_small -export:offset_large -export:signed128"
