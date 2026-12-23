// Independent oracles for the two fixed, bounded array fixtures.
#include <cstdint>
#include <cstdio>
using U = std::uint64_t;
extern "C" U hist(U, U);
extern "C" U hist_opt(U, U);
extern "C" U mix(U, U);
extern "C" U mix_opt(U, U);

int main() {
    U seed = 0xeeefb101ca7e0531ULL;
    for(unsigned i=0; i<16384; ++i){
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        const U x = i<4 ? ~U{} : seed;
        const U bucket = (seed & ~U(3)) | (i % 4);
        U count=0;
        for(unsigned k=0; k<8; ++k)
            count+=((x>>(4*k))&3)==(bucket&3);
        const U high = U(1)<<63;
        const U changed = i%4==1 ? ((x+x)^high^23)
                        : i%4==2 ? (x^(high+x)^23)
                        : (x^high^(23+x));
        const U expected = x+x+changed;
        if(hist(x,bucket)!=count || hist_opt(x,bucket)!=count ||
           mix(x,bucket)!=expected || mix_opt(x,bucket)!=expected){
            std::fprintf(stderr,"array mismatch at %u\n", i);
            return 1;
        }
    }
}
