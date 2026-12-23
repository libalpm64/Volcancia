/* Only linked with the source-owned tail fixture. */
#include <windows.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t W;
__declspec(dllimport) W relay(W,W,W,W);
__declspec(dllimport) W bare(W,W,W,W,W,W);

static int check_unwind(W start, W jump) {
    DWORD64 base = 0;
    PRUNTIME_FUNCTION fn = RtlLookupFunctionEntry(start,&base,NULL);
    if (!fn || base+fn->BeginAddress!=start || jump>=base+fn->EndAddress) return 0;
    _Alignas(16) W stack[256]={0};
    W *entry=&stack[191];
    *entry=0x123456788ULL;
    entry[-1]=0x12481248;
    W positions[]={start,start+1,start+5,start+10,jump-5,jump-1,jump};
    for(unsigned i=0;i<sizeof positions/sizeof positions[0];++i){
        CONTEXT state={0};
        state.Rip=positions[i];
        state.Rsp=(W)entry;
        state.Rbp=entry[-1];
        if(i>=1 && i<=5)state.Rsp-=8;
        if(i>=2 && i<=4)state.Rsp-=80;
        if(i>=3 && i<=5)state.Rbp=(W)entry-24;
        PVOID data=NULL;
        DWORD64 frame=0;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER,base,state.Rip,fn,&state,&data,&frame,NULL);
        if(state.Rip!=*entry || state.Rsp!=(W)(entry+1) || state.Rbp!=entry[-1])return 0;
    }
    return 1;
}

int main(int argc,char **argv) {
    if(argc!=3)return 1;
    W image=(W)GetModuleHandleA("paths.dll");
    if(!image || !check_unwind(image+strtoul(argv[1],NULL,10),image+strtoul(argv[2],NULL,10)))return 2;
    W seed=84567;
    for(unsigned i=0;i<65536;++i){
        W a=seed=seed*6364136223846793005ULL+1;
        W b=~(a>>17);
        W c=(a<<11)+i;
        W d=(a>>5)^((W)i<<32);
        if(relay(a,b,c,d)!=(a+c)+((c^b)^d))return 3;
        if(bare(a,b,0,0,c,d)!=a+(c^d))return 4;
    }
    return 0;
}
