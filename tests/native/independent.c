/* Rebuild the callers only. Local and imported callees stay in their own
   object files. Both of the callbacks are supplied by the test executable. */
#include <stdint.h>
typedef uint64_t Word;
typedef Word (*Callback)(Word,Word,Word *);
typedef struct {Word tag; Callback invoke;} Table;
#define ARGS Word a, Word b, Word *out, const Table *table
#define API __declspec(dllexport) __attribute__((noinline,noclone))

#if defined(PEER)
API Word remote(Word a,Word b,Word *out) {
    *out += a ^ b;
    return *out + 17;
}
#elif defined(LOCAL)
API Word local_sum(Word a,Word b,Word *out) {
    *out = *out*7 + a;
    return b ^ *out;
}
#elif defined(CALLERS)
extern Word local_sum(Word,Word,Word *);
__declspec(dllimport) Word remote(Word,Word,Word *);

API Word direct_path(ARGS) {
    if (a == 0) return b;
    Word x=local_sum(a,b,out);
    return (x + *out) ^ b;
}
API Word register_path(Word a,Word b,Word *out,Callback fn) {
    Word x=fn(a,b,out);
    return (x ^ *out) + a;
}
API Word memory_path(ARGS) {
    Word x=table->invoke(a,b,out);
    return x + *out + table->tag;
}
API Word import_path(ARGS) {
    Word x=remote(a,b,out);
    return *out ^ x;
}
API Word chained_path(ARGS) {
    Word x=local_sum(a,b,out);
    Word y=table->invoke(x,a,out);
    return remote(y,b,out) + *out;
}
#elif defined(HARNESS)
#include <stdio.h>
#define IMPORT __declspec(dllimport)
IMPORT Word direct_path(ARGS);
IMPORT Word register_path(Word,Word,Word *,Callback);
IMPORT Word memory_path(ARGS);
IMPORT Word import_path(ARGS);
IMPORT Word chained_path(ARGS);
static Word first(Word a,Word b,Word *out) {
    *out += b;
    return a + *out;
}
static Word second(Word a,Word b,Word *out) {
    *out ^= a;
    return b - *out;
}
int main(void) {
    FILE *file=fopen("observed.bin","wb");
    if(!file)return 2;
    Word seed=984423, edge[]={0,1,UINT64_MAX,1ULL<<63};
    for(unsigned i=0;i<65536;++i) {
        seed=seed*6364136223846793005ULL+1;
        Word a=i<16?edge[i%4]:seed;
        seed=seed*6364136223846793005ULL+1;
        Word b=i<16?edge[i/4]:seed;
        Table table={i^147u,(i&1)?first:second};
        Word values[10]={0};
        for(unsigned n=0;n<5;++n)values[n*2+1]=a+b+n;
        values[0]=direct_path(a,b,&values[1],&table);
        values[2]=register_path(a,b,&values[3],table.invoke);
        values[4]=memory_path(a,b,&values[5],&table);
        values[6]=import_path(a,b,&values[7],&table);
        values[8]=chained_path(a,b,&values[9],&table);
        if(fwrite(values,sizeof values,1,file)!=1)return 3;
    }
    return fclose(file)!=0;
}
#endif
