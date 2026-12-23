// Native whole-function checks for a fixed set of trusted test-fixture bodies.
// Link-time symbols only. No PE loading, in-process patching or indirect calls.
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>

using U = std::uint64_t;
struct State {
    U gp[16], flags, mxcsr, xmm[16][2], args[5];
};
static_assert(sizeof(State)==440);
extern "C" {
    State inputs{},outputs{};
    U starting_sp{};
}
using Buffer = std::array<U,32>;
static Buffer memory,seed_memory;
static void require(bool ok,const char* why) {
    if (!ok) {std::fprintf(stderr,"failed %s\n",why); std::exit(1);}
}
static void bytes(const unsigned char* p, const unsigned char* end) {
    auto n=reinterpret_cast<std::uintptr_t>(end)-reinterpret_cast<std::uintptr_t>(p);
    require(n && n<128,"symbol size");
    for(std::size_t i=0;i<n;++i) std::printf("%02X",p[i]);
}

#define PAIRS(X) \
 X(zero,0xcc5) X(lo,0xcd5) X(src,0xcd5) X(protocol,0xcc5) X(param,0xcd5) \
 X(argv,0xcd5) X(cfa,0xcd5) X(ip,0xcd5) X(info,0xcd5) X(setip,0xcd5) \
 X(init,0xcd5) X(equal,0xcd5) X(state,0xcc5) X(getaddr,0xcd5) X(setaddr,0xcd5) \
 X(getsize,0xcd5) X(setsize,0xcd5) X(spin,0xcd5) X(dllmain,0xcd5) X(destroy,0xcd5)

#define SYMBOLS(id) \
extern "C" const unsigned char id##_store[],end_##id##_store[],id##_load[],end_##id##_load[];
#define DECLARE(id,mask) \
SYMBOLS(id) \
extern "C" void run_##id##_store(); \
extern "C" void run_##id##_load();
PAIRS(DECLARE)
#define PRINT(id) do { \
    std::printf(#id " "); bytes(id##_store,end_##id##_store); std::putchar(' '); \
    bytes(id##_load,end_##id##_load); std::putchar('\n'); \
} while(0)

static U random64() {
    static U s=0x4bccf0420be5d7a1ULL;
    s^=s<<13; s^=s>>7; s^=s<<17;
    return s;
}

static void prepare(unsigned n) {
    for(auto& v:inputs.gp) v=random64();
    for(auto& v:inputs.args) v=random64();
    for(auto& reg:inputs.xmm) for(auto& lane:reg) lane=random64();
    for(auto& v:seed_memory) v=random64();
    if (n<64) seed_memory[4]=n<32 ? U(1)<<n : (n==32 ? 0 : ~U(0)>>(n-33));
    inputs.gp[1]=reinterpret_cast<U>(&memory[4]);
    inputs.gp[2]=reinterpret_cast<U>(&memory[n%3==0 ? 4 : 16]);
    if(n%2) inputs.args[4]=inputs.gp[8];
}
static void validate() {
    require(outputs.gp[4]==starting_sp,"stack balance");
    for (auto k:{3,5,6,7,12,13,14,15}) require(outputs.gp[k]==inputs.gp[k],"nonvolatile GPR");
    require(!std::memcmp(inputs.xmm,outputs.xmm,sizeof outputs.xmm),"XMM preservation");
    for (unsigned k=0;k<32;++k)
        if (k!=4 && k!=5 && k!=6 && k!=16) require(memory[k]==seed_memory[k],"buffer bounds");
}

// The throw probes use the original direct-call ABI with a test callee.
// Catch and cleanup both observe exactly which arguments crossed the frame.
struct Payload {unsigned mask; int value;};
struct Cleanup {int& n; ~Cleanup(){++n;}};
static int releases;
extern "C" __attribute__((noinline)) int throw_callback(int* storage,unsigned mask,int value) {
    Cleanup g{releases};
    *storage = value;
    if (value<0) throw Payload{mask,value};
    return value+int(mask);
}
#define EH_DECLARE(id) \
extern "C" int id(int*,int); \
extern "C" const unsigned char end_##id[];
EH_DECLARE(detach_store)
EH_DECLARE(detach_load)
EH_DECLARE(scope_store)
EH_DECLARE(scope_load)
#define CHECK_THROW(id,expected) do { \
    int value=0; \
    const int prev=releases; \
    require(id(&value,31)==31+expected && value==31,"normal call"); \
    bool caught=false; \
    try { (void)id(&value,-17); } \
    catch(const Payload& p) { caught=(p.mask==expected && p.value==-17); } \
    require(caught && value==-17 && releases==prev+2,"catch or cleanup"); \
} while(0)
#define PRINT_EH(id) do { \
    std::printf(#id " "); \
    bytes(reinterpret_cast<const unsigned char*>(&id##_store),end_##id##_store); std::putchar(' '); \
    bytes(reinterpret_cast<const unsigned char*>(&id##_load),end_##id##_load); std::putchar('\n'); \
} while(0)

int main() {
    constexpr unsigned rounds=4096;
    for(unsigned n=0;n<rounds;++n) {
        prepare(n);
#define COMPARE(id,mask) do { \
        if (n%2 && !std::strcmp(#id,"destroy")) inputs.gp[1]=0; \
        memory=seed_memory; \
        run_##id##_store(); validate(); outputs.flags&=mask; \
        const State first=outputs; const Buffer before=memory; \
        memory=seed_memory; \
        run_##id##_load(); validate(); outputs.flags&=mask; \
        require(!std::memcmp(&first,&outputs,sizeof(State)) && before==memory,#id); \
        if(n==rounds-1) PRINT(id); \
    } while(0);
        PAIRS(COMPARE)
    }
    for (int n=0;n<128;++n) {
        CHECK_THROW(detach_store,4); CHECK_THROW(detach_load,4);
        CHECK_THROW(scope_store,16); CHECK_THROW(scope_load,16);
    }
    PRINT_EH(detach);
    PRINT_EH(scope);
    std::puts("vectors=4096 forms=20 normal=512 caught=512");
}
