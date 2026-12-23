// Windows x64 oracle for the frozen probe/frames fixture pair only.
// Read the OS image layout without executing the mapped files. The input
// lists describe the original and relocated functions under test.
#include <windows.h>
#include <imagehlp.h>
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
#ifndef SEC_IMAGE_NO_EXECUTE
#define SEC_IMAGE_NO_EXECUTE 0x11000000
#endif

static DWORD site;
static void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

struct Step { unsigned end, opcode, info, slot; };

static unsigned check_range(const unsigned char* base, RUNTIME_FUNCTION* fn,
                            unsigned prologue, unsigned stack,
                            const std::set<DWORD>& returns) {
    const auto* u = base + fn->UnwindData;
    require((u[0] & 7) == 1 && !(u[0] & 32) && u[1] == prologue &&
            (u[3] == 0 || u[3] == 5) && stack <= 128, "unsupported fixture header");
    std::vector<Step> steps;
    std::set<DWORD> stops{0, prologue};
    for (unsigned k = 0; k < u[2]; ++k) {
        const auto* p = u + 4 + 2*k;
        Step s{p[0], unsigned(p[1] & 15), unsigned(p[1] >> 4), 0};
        require(s.end <= prologue, "bad prologue offset");
        if (s.opcode == 4) { // inherited UWOP_SAVE_NONVOL
            require(++k < u[2], "truncated save");
            s.slot = p[2] + 256u*p[3];
            require(s.slot < stack/8, "save outside fixture frame");
        }
        steps.push_back(s);
        stops.insert(s.end);
    }
    std::reverse(steps.begin(), steps.end());
    for (auto pc : returns) stops.insert(pc - fn->BeginAddress);
    const auto image = reinterpret_cast<DWORD64>(base);
    constexpr DWORD64 ret = 0x123456789ULL;
    for (auto offset : stops) {
        site = fn->BeginAddress + offset;
        require(site < fn->EndAddress, "PC outside table range");
        alignas(16) DWORD64 scratch[512]{};
        auto* top = scratch + 257;
        auto* sp = top;
        *top = ret;
        CONTEXT c{};
        c.ContextFlags = CONTEXT_FULL;
        c.Rip = image + site;
        std::array<DWORD64*,16> regs{nullptr,nullptr,nullptr,&c.Rbx,nullptr,&c.Rbp,
            &c.Rsi,&c.Rdi,nullptr,nullptr,nullptr,nullptr,&c.R12,&c.R13,&c.R14,&c.R15};
        for (unsigned i=0;i<16;++i) if (regs[i]) *regs[i] = 0xab00 + i;
        // RET is reached after frame teardown. Otherwise simulate exactly
        // those prologue operations already completed at this instruction.
        if (!returns.count(site)) {
            for (auto s : steps) {
                if (s.end > offset) continue;
                auto* reg = regs[s.info];
                switch (s.opcode) {
                    case 0:
                        require(reg && sp>top-16,"bad push");
                        *--sp = *reg;
                        *reg = 0;
                        break;
                    case 2:
                        require(sp-(s.info+1) >= top-16, "oversized frame");
                        sp -= s.info+1;
                        break;
                    case 3:
                        require(u[3]==5, "bad frame register");
                        c.Rbp = reinterpret_cast<DWORD64>(sp);
                        break;
                    case 4:
                        require(reg && sp+s.slot<top, "bad save");
                        sp[s.slot] = *reg;
                        *reg = 0;
                        break;
                    default: throw std::runtime_error("unmodeled oracle operation");
                }
            }
            if (offset == prologue) require((top-sp)*8 == stack,"stack size");
        }
        c.Rsp = reinterpret_cast<DWORD64>(sp);
        PVOID handler = nullptr;
        DWORD64 frame = 0;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER,image,c.Rip,fn,&c,&handler,&frame,nullptr);
        require(c.Rip==ret && c.Rsp==reinterpret_cast<DWORD64>(top+1),"RIP/RSP recovery");
        for (unsigned i=0;i<16;++i) if (regs[i])
            require(*regs[i] == 0xab00 + i, "nonvolatile GPR recovery");
    }
    return static_cast<unsigned>(stops.size());
}

int main(int argc,char** argv) try {
    require(argc==4,"usage: unwind image ranges returns");
    DWORD stored=0, computed=0;
    require(MapFileAndCheckSumA(argv[1], &stored, &computed)==CHECKSUM_SUCCESS &&
            stored==computed,"ImageHlp checksum");
    HANDLE file = CreateFileA(argv[1],GENERIC_READ,FILE_SHARE_READ,nullptr,OPEN_EXISTING,0,nullptr);
    require(file!=INVALID_HANDLE_VALUE,"opening fixture");
    auto mapping = CreateFileMappingW(file,nullptr,PAGE_READONLY | SEC_IMAGE_NO_EXECUTE,0,0,nullptr);
    CloseHandle(file);
    require(mapping,"mapping fixture");
    auto base = static_cast<const unsigned char*>(MapViewOfFile(mapping,FILE_MAP_READ,0,0,0));
    CloseHandle(mapping);
    require(base,"reading fixture");
    auto dos = reinterpret_cast<const IMAGE_DOS_HEADER*>(base);
    auto pe = reinterpret_cast<const IMAGE_NT_HEADERS64*>(base+dos->e_lfanew);
    const auto& dir = pe->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_EXCEPTION];
    auto table = reinterpret_cast<PRUNTIME_FUNCTION>(const_cast<unsigned char*>(base)+dir.VirtualAddress);
    std::map<DWORD,PRUNTIME_FUNCTION> entries;
    for (unsigned k=0;k<dir.Size/sizeof(*table);++k) entries.emplace(table[k].BeginAddress,table+k);
    std::ifstream ranges(argv[2]), exits(argv[3]);
    std::map<DWORD,std::set<DWORD>> returns;
    DWORD begin,end,pc;
    while (exits >> begin >> pc) returns[begin].insert(pc);
    require(exits.eof(),"malformed return list");
    unsigned prologue,stack,regen,count=0,regenerated=0,checks=0,epilogues=0;
    while (ranges >> begin >> end >> prologue >> stack >> regen) {
        site = begin;
        auto* fn = entries.at(begin);
        require(fn->EndAddress == end,"range differs");
        checks += check_range(base,fn,prologue,stack,returns[begin]);
        epilogues += static_cast<unsigned>(returns[begin].size());
        returns.erase(begin);
        ++count;
        regenerated += regen;
    }
    require(count && ranges.eof() && returns.empty(),"incomplete range list");
    UnmapViewOfFile(base);
    std::cout << "checksum=" << computed << " records=" << count
              << " regenerated=" << regenerated << " preserved=" << (count-regenerated)
              << " returns=" << epilogues << " unwind_positions=" << checks << "\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "failed at RVA 0x" << std::hex << site << " " << e.what() << "\n";
    return 1;
}
