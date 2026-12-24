# Win64 unsigned long long clear_flags(mask, flags)
# Return the flag bits left after clearing the requested mask.
.text
.globl clear_flags
.seh_proc clear_flags
clear_flags:
    .seh_endprologue
    andn %rdx, %rcx, %rax
    ret
.seh_endproc

# Leave one example that cannot be fully lifted for the partial-query test.
.globl partial_example
.seh_proc partial_example
partial_example:
    .seh_endprologue
    mov %rcx, %rax
    bzhi %rdx, %rax, %rax
    ret
.seh_endproc
