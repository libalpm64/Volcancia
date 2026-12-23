// Exercise emitted home-slot saves as data. No generated code is executed.
#include <windows.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    static unsigned char image[1024];
    FILE *in = fopen("home.bin", "rb");
    if (!in) return 2;
    const DWORD64 base = (DWORD64)image;
    const unsigned stops[] = {0,5,6,10,12,17,21,22};
    unsigned checks = 0;
    for (unsigned variant=0; variant<2; ++variant) {
        const unsigned offset = 256 + 128*variant;
        RUNTIME_FUNCTION fn = {offset,offset+24,64};
        if (fread(image+64,1,16,in)!=16 || fread(image+offset,1,24,in)!=24) return 3;
        for (unsigned i=0; i<sizeof(stops)/sizeof(stops[0]); ++i) {
            const unsigned pc = stops[i];
            DWORD64 stack[96] __attribute__((aligned(16))) = {0};
            DWORD64 *entry = stack+49;
            const DWORD64 rbx=0xbbcc, rdi=0x7788, ret=0x123456789ULL;
            entry[0]=ret;
            if (pc>=5) entry[1]=rbx;
            if (pc>=6) entry[-1]=rdi;
            CONTEXT c={0};
            c.Rip=base+offset+pc;
            c.Rbx=(pc==12)?0:rbx;
            c.Rdi=(pc>=6 && pc<22)?0:rdi;
            c.Rsp=(DWORD64)(entry - (pc>=6 && pc<22) - 4*(pc>=10 && pc<21));
            PVOID handler=NULL;
            DWORD64 frame=0;
            RtlVirtualUnwind(UNW_FLAG_NHANDLER,base,c.Rip,&fn,&c,&handler,&frame,NULL);
            if (c.Rip!=ret || c.Rsp!=(DWORD64)(entry+1) || c.Rbx!=rbx || c.Rdi!=rdi) {
                fprintf(stderr,"bad home unwind at variant %u pc %u\n",variant,pc);
                return 1;
            }
            ++checks;
        }
    }
    fclose(in);
    printf("%u home-slot unwind checks passed\n",checks);
    return 0;
}
