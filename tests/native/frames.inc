# Shared Win64 fixture macros. An omitted stack size leaves the prologue
# open for custom unwind directives. Zero describes a leaf prologue.
.macro seh_func name:req, stack, local=0
.if !\local
.globl \name
.endif
.seh_proc \name
\name:
.ifnb \stack
.if \stack
subq $\stack,%rsp
.seh_stackalloc \stack
.endif
.seh_endprologue
.endif
.endm

.macro seh_return stack=0
.if \stack
addq $\stack,%rsp
.endif
ret
.seh_endproc
.endm

.macro seh_push reg:req
pushq %\reg
.seh_pushreg %\reg
.endm

.macro seh_alloc bytes:req
subq $\bytes,%rsp
.seh_stackalloc \bytes
.endm
