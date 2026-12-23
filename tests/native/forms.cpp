// Independently assemble the register-only forms used by this fixture.
// No code or input data is loaded from the PE files. The PowerShell verifier
// joins the printed native byte pairs to the changed source instruction slots.
#include <array>
#include <cstdint>
#include <cstdio>

using U = std::uint64_t;
using State = std::array<U,9>; // RAX RCX RDX RBX RSI R8 R9 R11 flags

// These statically specified pairs cover exactly the frozen fixture forms.
// R10 points to the state throughout and is never an operand.
#define FORMS(X) \
 X(a,add,eax,edx) X(b,add,edx,eax) X(c,add,rax,rcx) X(d,add,rax,rdx) X(e,add,rdx,rax) \
 X(f,and,edx,eax) X(g,cmp,edx,eax) X(h,cmp,edx,ecx) \
 X(i,mov,eax,eax) X(j,mov,eax,ecx) X(k,mov,eax,edx) X(l,mov,ecx,eax) \
 X(m,mov,ecx,edx) X(n,mov,edx,eax) X(o,mov,edx,ecx) X(p,mov,r8,rcx) \
 X(q,mov,r8d,edx) X(r,mov,r9,r8) X(s,mov,rax,rcx) X(t,mov,rax,rdx) \
 X(u,mov,rbx,r9) X(v,mov,rbx,rcx) X(w,mov,rcx,rax) X(x,mov,rcx,rdx) \
 X(y,mov,rdx,rax) X(z,mov,rsi,r8) X(aa,or,eax,edx) X(ab,or,eax,r8d) \
 X(ac,or,edx,eax) X(ad,sub,eax,edx) X(ae,sub,edx,eax) X(af,sub,rax,rdx) \
 X(ag,sub,rdx,rax) X(ah,xor,eax,eax) X(ai,xor,ecx,ecx) X(aj,xor,r11d,r11d)

#define BODY(id,op,dst,src,dir) \
extern "C" void dir##_##id(State*); \
extern "C" const unsigned char dir##_##id##_pc[], dir##_##id##_end[]; \
asm(".text\n.globl " #dir "_" #id "\n.seh_proc " #dir "_" #id "\n" #dir "_" #id ":\n" \
    "push rbx\n.seh_pushreg rbx\npush rsi\n.seh_pushreg rsi\n.seh_endprologue\n" \
    "mov r10,rcx\nmov rax,[r10]\nmov rcx,[r10+8]\nmov rdx,[r10+16]\nmov rbx,[r10+24]\n" \
    "mov rsi,[r10+32]\nmov r8,[r10+40]\nmov r9,[r10+48]\nmov r11,[r10+56]\n" \
    "cmp rax,rdx\n" #dir "_" #id "_pc:\n" \
    "{" #dir "} " #op " " #dst "," #src "\n" #dir "_" #id "_end:\n" \
    "pushfq\npop QWORD PTR [r10+64]\n" \
    "mov [r10],rax\nmov [r10+8],rcx\nmov [r10+16],rdx\nmov [r10+24],rbx\n" \
    "mov [r10+32],rsi\nmov [r10+40],r8\nmov [r10+48],r9\nmov [r10+56],r11\n" \
    "pop rsi\npop rbx\nret\n.seh_endproc\n");
#define DEFINE(id,op,dst,src) BODY(id,op,dst,src,store) BODY(id,op,dst,src,load)
FORMS(DEFINE)

static void print_bytes(const unsigned char* p,const unsigned char* end) {
    auto size = reinterpret_cast<std::uintptr_t>(end)-reinterpret_cast<std::uintptr_t>(p);
    for (std::size_t i=0;i<size;++i) std::printf("%02X",p[i]);
}

constexpr U mask_add=0x8d5,mask_sub=mask_add,mask_mov=mask_add,mask_cmp=mask_add;
constexpr U mask_and=0x8c5,mask_or=mask_and,mask_xor=mask_and; // AF undefined
int main() {
    constexpr U edge[]{0,1,~U(0),0x7fffffff,0x80000000,0xffffffff,0x100000000,
                       0x7fffffffffffffffULL,0x8000000000000000ULL,0x5555555555555555ULL};
    U seed=0x9e3779b97f4a7c15ULL;
    constexpr unsigned cases=4096;
    for (unsigned n=0;n<cases;++n) {
        State input{};
        for (unsigned k=0;k<8;++k) {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            input[k] = n<10 ? edge[n] : n<110 ? edge[(n/10 + k*(n%10))%10] : seed;
        }
#define TEST(id,op,dst,src) do { \
    auto before=input,after=input; \
    store_##id(&before); load_##id(&after); \
    before[8]&=mask_##op; after[8]&=mask_##op; \
    if (before!=after) { std::fprintf(stderr,"mismatch " #id " %u\n",n); return 1; } \
    if (n+1==cases) { \
        print_bytes(store_##id##_pc,store_##id##_end); std::putchar(' '); \
        print_bytes(load_##id##_pc,load_##id##_end); std::printf(" %u\n",cases); \
    } \
} while(0);
        FORMS(TEST)
    }
}
