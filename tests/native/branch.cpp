// Record actual decisions and flags in our own test program. There is no
// path from this harness to the indirect call in the separate barrier fixture.
#include <windows.h>
#include <cstdio>
#include <cstdint>

struct Record {
    uint16_t word;
    uint8_t overflow, low, taken, padding[3];
};
static_assert(sizeof(Record) == 8);
extern "C" void word_loop(unsigned, unsigned, Record*);
extern "C" char word_loop_branch, word_loop_load, word_barrier, word_barrier_branch;

template<class T> static unsigned rva(T p) {
    return static_cast<unsigned>(reinterpret_cast<uintptr_t>(p) -
                                 reinterpret_cast<uintptr_t>(GetModuleHandleW(nullptr)));
}

int main() {
    struct Input { const char* name; unsigned limit, start; };
    const Input cases[] = {
        {"Bypass",0,0}, {"Partial overwrite",1,3}, {"Four visits",8,0},
        {"Count exhausted",2,0}, {"Whole word",1,256}, {"Signed overflow",1,32768},
        {"Carry into high byte",4,254}, {"All bits set",1,65535}
    };
    std::printf("{\"entry_rva\":%u,\"branch_rva\":%u,\"cases\":[",
                rva(&word_loop), rva(&word_loop_branch));
    bool first=true;
    for (auto c:cases) {
        Record trace[8]{};
        for (auto& row:trace) row.taken=0xff;
        word_loop(c.limit,c.start,trace);
        std::printf("%s{\"name\":\"%s\",\"registers\":{\"rcx\":%u,\"rdx\":%u,\"r8\":131072},\"observed\":[",
                    first?"":",",c.name,c.limit,c.start);
        first=false;
        unsigned i=0;
        for (auto row:trace) {
            if (row.taken==0xff) break;
            std::printf("%s{\"taken\":%s,\"loads\":{\"%u\":%u},\"flags\":{\"cf\":%u,\"pf\":%u,\"af\":%u,\"zf\":%u,\"sf\":%u,\"of\":%u}}",
                        i++?",":"",row.taken?"true":"false",rva(&word_loop_load),row.word,
                        row.low&1,(row.low>>2)&1,(row.low>>4)&1,(row.low>>6)&1,row.low>>7,row.overflow);
        }
        std::printf("]}");
    }
    std::printf("]}\n");
    std::printf("{\"entry_rva\":%u,\"branch_rva\":%u,\"cases\":["
                "{\"name\":\"Unknown call\",\"registers\":{\"rcx\":1,\"rdx\":3,\"r8\":131072}}]}\n",
                rva(&word_barrier),rva(&word_barrier_branch));
}
