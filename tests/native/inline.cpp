// Unsigned reference functions for fixed inlining fixtures.
#include <cstdint>
#include <cstdio>
using U=std::uint64_t;
using W=std::uint32_t;
extern "C" U dispatch(U);
extern "C" U nested(U,U);
extern "C" U checkout(U,U,U);
int main(){
    U seed=0x4eeab1f8ee650176ULL;
    auto next=[&]{
        seed^=seed<<13;
        seed^=seed>>7;
        seed^=seed<<17;
        return seed;
    };
    for(unsigned k=0;k<16384;++k){
        const U x=k<16?~U{}:next();
        const U y=next();
        const U n=(next()&~U(15))|(k%16);
        const W repeated=W(y)*13u+W(x)*11u;
        const U count=n&15;
        if(dispatch(x)!=((x+7)*27+13) ||
           nested(x,y)!=U(repeated)*2 ||
           checkout(n,x,y)!=(y+count*x-(count/2)*(x/4))){
            std::fprintf(stderr,"inline mismatch at %u\n",k);
            return 1;
        }
    }
}
