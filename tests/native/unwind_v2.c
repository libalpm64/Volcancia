// Standalone Windows oracle for the source-owned two_returns fixture.
// The synthetic code resides in data and is never called.
#include <windows.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    static unsigned char image[4096];
    FILE *input = fopen("slots.bin","rb");
    if (!input) return 2;
    const unsigned stops[] = {0,1,3,5,6,7,8};
    const DWORD64 base = (DWORD64)image;
    unsigned count = 0;
    for (unsigned v=0; v<2; ++v) {
        if (fread(image+64,1,16,input)!=16) return 2;
        for (unsigned offset=256; offset<=512; offset+=256) {
            RUNTIME_FUNCTION fn = {offset,offset+9,64};
            if (fread(image+offset,1,9,input)!=9) return 2;
            for (unsigned n=0; n<sizeof(stops)/sizeof(stops[0]); ++n) {
                const unsigned pc = stops[n];
                const int saved = pc!=0 && pc!=6 && pc!=8;
                DWORD64 stack[64] __attribute__((aligned(16))) = {0};
                stack[32]=0xabcde;
                stack[33]=0x123456789ULL;
                CONTEXT c = {0};
                c.Rbx = saved ? 0 : stack[32];
                c.Rsp = (DWORD64)&stack[saved ? 32 : 33];
                c.Rip = base+offset+pc;
                PVOID handler = NULL;
                DWORD64 frame = 0;
                RtlVirtualUnwind(UNW_FLAG_NHANDLER,base,c.Rip,&fn,&c,&handler,&frame,NULL);
                if (c.Rip!=stack[33] || c.Rsp!=(DWORD64)&stack[34] || c.Rbx!=stack[32]) {
                    fprintf(stderr,"unexpected recovery at form %u offset %u pc %u\n",v,offset,pc);
                    return 1;
                }
                ++count;
            }
        }
    }
    fclose(input);
    printf("%u synthetic v2 unwind checks passed\n",count);
    return 0;
}
