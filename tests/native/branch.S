# Owned Windows x64 fixture. ECX holds the iteration limit, EDX the first
# candidate word. R8 points at eight bytes of output per allowed iteration.
.intel_syntax noprefix
.section .drectve
.ascii " -export:word_loop -export:word_barrier"
.text
.macro word name, barrier=0
    .p2align 4
    .globl \name
    .seh_proc \name
\name:
    sub rsp,40
    .seh_stackalloc 40
    .seh_endprologue
    xor eax,eax
    test ecx,ecx
    je .Lreturn\@
.Lhead\@:
    mov [rsp+32],dx
    cmp dl,3
    jne .Lread\@
    mov byte ptr [rsp+33],1
.Lread\@:
.if \barrier
    # Static and IR-stop test only. Never called from the native harness.
    call r10
.endif
    .globl \name\()_load
\name\()_load:
    movzx r9d,word ptr [rsp+32]
    cmp r9w,0x100
    # Record the reloaded word and all six status flags without changing CF.
    seto al
    lahf
    mov [r8],r9w
    mov [r8+2],ax
    .globl \name\()_branch
\name\()_branch:
    jae .Laccepted\@
    mov byte ptr [r8+4],0
    add r8,8
    inc edx
    dec ecx
    jne .Lhead\@
    jmp .Lreturn\@
.Laccepted\@:
    mov byte ptr [r8+4],1
.Lreturn\@:
    add rsp,40
    ret
    .seh_endproc
.endm
word word_loop
word word_barrier,1
