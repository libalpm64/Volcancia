/* Run the same caller against each DLL. Check unwind by simulating just the
   fixture's frame instructions on a private stack with distinct sentinels. */
#include <windows.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef uint64_t word;
typedef word (*kernel)(word, word, word, word, word, word);
#define IMPORT(fn) __declspec(dllimport) word fn(word,word,word,word,word,word)
IMPORT(sum6);
IMPORT(scratch);
IMPORT(large_frame);
IMPORT(accumulate);
IMPORT(invoice);
IMPORT(batch);
IMPORT(frame_base);
IMPORT(padded_arm);
IMPORT(update_words);
IMPORT(forward_words);
IMPORT(fill_words);
IMPORT(copy_words);
IMPORT(relay_words);
IMPORT(variable_words);
IMPORT(dynamic_words);
IMPORT(offset_small);
IMPORT(offset_large);
IMPORT(signed128);

static DWORD64 *saved(CONTEXT *c, unsigned n) {
    switch(n) {
        case 3: return &c->Rbx;
        case 5: return &c->Rbp;
        case 6: return &c->Rsi;
        case 7: return &c->Rdi;
        case 12: return &c->R12;
        case 13: return &c->R13;
        case 14: return &c->R14;
        case 15: return &c->R15;
        default: return NULL;
    }
}

static unsigned checks;
static int check_pc(CONTEXT state, word *entry, DWORD64 base,
                    PRUNTIME_FUNCTION fn, const unsigned char *pc) {
    PVOID data = NULL;
    DWORD64 frame = 0;
    state.Rip = (DWORD64)pc;
    RtlVirtualUnwind(UNW_FLAG_NHANDLER, base, state.Rip, fn, &state, &data, &frame, NULL);
    if (state.Rip != *entry || state.Rsp != (DWORD64)(entry+1)) return 0;
    for (unsigned j=0;j<16;++j)
        if (saved(&state,j) && *saved(&state,j) != (0x37510000ULL+j)) return 0;
    ++checks;
    return 1;
}

static int unwind(kernel k) {
    DWORD64 base=0;
    PRUNTIME_FUNCTION fn=RtlLookupFunctionEntry((DWORD64)k,&base,NULL);
    if (!fn || base+fn->BeginAddress!=(DWORD64)k) return 0;
    const unsigned char *pc=(const unsigned char *)k;
    const unsigned char *end=(const unsigned char *)(base+fn->EndAddress);
    const unsigned char *body=pc+((const unsigned char *)(base+fn->UnwindData))[1];
    if (body>=end) return 0;
    _Alignas(16) word stack[1024]={0};
    word *entry=&stack[767];
    *entry=0x123456780ULL;
    CONTEXT state={0};
    state.Rsp=(DWORD64)entry;
    for(unsigned i=0;i<16;++i)
        if(saved(&state,i)) *saved(&state,i)=0x37510000ULL+i;
    unsigned pushed[8], n=0, alloc=0, tail=1;
    while(pc<body){
        if(!check_pc(state,entry,base,fn,pc)) return 0;
        if(body-pc>=3 && pc[0]==0x48 && pc[1]==0x89 && pc[2]==0xe5){
            state.Rbp=state.Rsp;
            pc+=3;
        } else if(body-pc>=5 && pc[0]==0x48 && pc[1]==0x8d && pc[3]==0x24){
            int32_t bias=0;
            if(pc[2]==0x6c){bias=(int8_t)pc[4]; pc+=5;}
            else if(pc[2]==0xac && body-pc>=8){memcpy(&bias,pc+4,4); pc+=8;}
            else return 0;
            state.Rbp=state.Rsp+bias;
        } else if(body-pc>=4 && !memcmp(pc,"\x48\x83\xc4\x80",4)){
            alloc=128;
            state.Rsp-=alloc;
            pc+=4;
            tail+=4;
        } else if(body-pc>=4 && pc[0]==0x48 && pc[2]==0xec){
            if(pc[1]==0x83) {alloc=pc[3]; pc+=4; tail+=4;}
            else if(pc[1]==0x81 && body-pc>=7){memcpy(&alloc,pc+3,4); pc+=7; tail+=7;}
            else return 0;
            if(alloc>4096) return 0;
            state.Rsp-=alloc;
        } else {
            unsigned high=(*pc==0x41);
            pc+=high;
            if (pc>=body || (*pc&0xf8)!=0x50 || n==8) return 0;
            unsigned reg=8*high+(*pc++&7);
            if(!saved(&state,reg))return 0;
            pushed[n++]=reg;
            state.Rsp-=8;
            *(word *)state.Rsp=*saved(&state,reg);
            *saved(&state,reg)=0x88888000ULL+reg;
            tail+=1+high;
        }
    }
    if(!check_pc(state,entry,base,fn,body) || end-body<tail) return 0;
    pc=end-tail;
    if(alloc){
        if(!check_pc(state,entry,base,fn,pc))return 0;
        state.Rsp+=alloc;
        pc+=alloc<=127 || (alloc==128 && !memcmp(pc,"\x48\x83\xec\x80",4)) ? 4 : 7;
    }
    while(n){
        if(!check_pc(state,entry,base,fn,pc))return 0;
        unsigned reg=pushed[--n];
        *saved(&state,reg)=*(word *)state.Rsp;
        state.Rsp+=8;
        pc+=1+(reg>=8);
    }
    return pc==end-1 && *pc==0xc3 && check_pc(state,entry,base,fn,pc);
}

int main(void){
    // Imported function pointers may name a linker thunk in this EXE.
    // Unwind the DLL export itself while keeping the calls through the import library.
#define KERNEL(fn) {fn, #fn}
    const struct { kernel call; const char *name; } kernels[] = {
        KERNEL(sum6), KERNEL(scratch), KERNEL(large_frame),
        KERNEL(accumulate), KERNEL(invoice), KERNEL(batch),
        KERNEL(frame_base), KERNEL(padded_arm), KERNEL(update_words),
        KERNEL(forward_words), KERNEL(fill_words), KERNEL(copy_words),
        KERNEL(relay_words), KERNEL(variable_words), KERNEL(dynamic_words),
        KERNEL(offset_small), KERNEL(offset_large), KERNEL(signed128),
    };
#undef KERNEL
    HMODULE dll = GetModuleHandleA("framed.dll");
    if (!dll) return 2;
    const unsigned count=sizeof kernels / sizeof kernels[0];
    for(unsigned j=0;j<count;++j){
        kernel entry = (kernel)GetProcAddress(dll, kernels[j].name);
        if(!entry || !unwind(entry)){
            fprintf(stderr,"unwind failure function %s, check %u\n",kernels[j].name,checks);
            return 2;
        }
    }
    printf("%u Windows unwind checks passed\n",checks);
    FILE *out=fopen("results.bin","wb");
    FILE *buffers=fopen("buffers.bin","wb");
    if(!out || !buffers)return 3;
    word seed=74731;
    word edge[]={0,1,UINT64_MAX,1ULL<<63};
    for(unsigned i=0;i<65536;++i){
        word x[6];
        for(unsigned j=0;j<6;++j){
            seed=seed*6364136223846793005ULL+1;
            x[j]=i<4096 ? edge[(i>>(2*j))&3] : seed;
        }
        for(unsigned j=0;j<count;++j){
            if(j>=15){
                word got=kernels[j].call(x[0],x[1],x[2],x[3],x[4],x[5]);
                word expected=j==15? (x[0]^x[1])+x[4] :
                    j==16? (((x[0]+x[1])*(x[2]^x[3])+x[4]-x[5])^x[0]) : x[0]+x[4];
                if(got!=expected || fwrite(&got,sizeof got,1,out)!=1)return 9;
                continue;
            }
            if(j>=13){
                unsigned char dst[256],src[256],reference[256];
                unsigned len=i%257;
                for(unsigned k=0;k<256;++k){
                    dst[k]=reference[k]=(unsigned char)(x[0]+k);
                    src[k]=(unsigned char)(x[3]-k);
                }
                for(unsigned k=0;k<len;++k)reference[k]=j==13?(unsigned char)x[1]:src[k];
                word addr=(word)(uintptr_t)dst;
                word result=kernels[j].call(addr,j==13?x[1]:(word)(uintptr_t)src,len,x[3],x[4],x[5]);
                if(result!=addr || memcmp(reference,dst,256))return 7;
                for(unsigned k=0;k<256;++k)if(src[k]!=(unsigned char)(x[3]-k))return 8;
                /* Stack addresses vary across processes. Compare the returned offset. */
                result-=addr;
                if(fwrite(&result,sizeof result,1,out)!=1)return 4;
                continue;
            }
            word arrays[2][4]={{x[0],x[1],x[2],x[3]},{x[4],x[5],x[1],x[0]}};
            word a=j<8?x[0]:(word)(uintptr_t)arrays[0];
            word b=j<8?x[1]:(word)(uintptr_t)arrays[j>=10?1:(i&1)];
            word result=kernels[j].call(a,b,x[2],x[3],x[4],x[5]);
            if(j>=10){
                word expect[2][4]={{x[0],x[1],x[2],x[3]},{x[4],x[5],x[1],x[0]}};
                unsigned char *dst=(unsigned char *)expect[0]+(j==12?8:0);
                const unsigned char *src=(const unsigned char *)expect[1];
                unsigned len=j==10?17:19;
                for(unsigned k=0;k<len;++k)dst[k]=j==10?(unsigned char)x[2]:src[k];
                if(result!=(word)dst[len-1]+(j==12?x[2]:0) || memcmp(expect,arrays,sizeof arrays))return 6;
            }
            if(j>=8 && fwrite(arrays,sizeof arrays,1,buffers)!=1)return 5;
            if(fwrite(&result,sizeof result,1,out)!=1)return 4;
        }
    }
    return fclose(out)!=0 || fclose(buffers)!=0;
}
