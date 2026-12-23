#include <cstdint>
#include <initializer_list>
#include <cstdio>
using U = unsigned long long;
using Fn = U(*)(U,U);
struct Case { const char *name; Fn run; };
extern "C" {
U observe_cf_bytes(U,U), observe_cf_aux(U,U), observe_cf_lane(U,U);
U observe_fg_one(U,U), observe_fg_two(U,U), observe_fg_mask(U,U);
U rr_or_add(U,U);
U rr_ones_swap(U,U);
U rr_swap_pair(U,U);
U rr_rotate_pair(U,U);
U rr_inverse_pair(U,U);
U rr_xor_self(U,U);
U rr_or_self(U,U);
U rr_and_self(U,U);
U rr_add_zero(U,U);
U rr_mul_one(U,U);
U rr_xor_zero(U,U);
U rr_or_zero(U,U);
U rr_and_full(U,U);
U rr_double_not(U,U);
U rr_choices(U,U);
U rr_overlap(U,U);
U rr_capture(U,U);
U rr_wide_choices(U,U);
U rr_clobber_slot(U,U);
}
static void sample(const Case &c,U a,U b) {
    std::printf("%s %llx %llx %llx\n",c.name,a,b,c.run(a,b));
}
int main() {
    const Case flags[] = {{"fg_one",observe_fg_one},{"fg_two",observe_fg_two},{"fg_mask",observe_fg_mask}};
    const Case carry[] = {{"cf_bytes",observe_cf_bytes},{"cf_aux",observe_cf_aux},{"cf_lane",observe_cf_lane}};
    const Case rules[] = {
        {"rr_or_add",rr_or_add},
        {"rr_ones_swap",rr_ones_swap},
        {"rr_swap_pair",rr_swap_pair},
        {"rr_rotate_pair",rr_rotate_pair},
        {"rr_inverse_pair",rr_inverse_pair},
        {"rr_xor_self",rr_xor_self},
        {"rr_or_self",rr_or_self},
        {"rr_and_self",rr_and_self},
        {"rr_add_zero",rr_add_zero},
        {"rr_mul_one",rr_mul_one},
        {"rr_xor_zero",rr_xor_zero},
        {"rr_or_zero",rr_or_zero},
        {"rr_and_full",rr_and_full},
        {"rr_double_not",rr_double_not},
        {"rr_choices",rr_choices},
        {"rr_overlap",rr_overlap},
        {"rr_capture",rr_capture},
        {"rr_wide_choices",rr_wide_choices},
        {"rr_clobber_slot",rr_clobber_slot},
    };
    for(unsigned n=0;n<64;++n) {
        const unsigned bits[]={0,2,4,6,7,11};
        U mask=2;
        for(unsigned j=0;j<6;++j) mask|=U((n>>j)&1)<<bits[j];
        for(unsigned byte : {0u,1u,3u,128u})
            for(const Case &c:carry) sample(c,mask,byte);
        for(unsigned byte=0;byte<256;++byte)
            for(const Case &c:flags) sample(c,mask,byte);
    }
    U state=0x73bc10ea746a92bdULL;
    auto step=[&]() {state ^= state<<13; state ^= state>>7; state ^= state<<17; return state;};
    const U edge[]={0,1,~0ULL,1ULL<<63,(1ULL<<63)-1,0x5555555555555555ULL};
    for(unsigned i=0;i<512;++i) {
        U a=i<36 ? edge[i/6] : step();
        U b=i<36 ? edge[i%6] : step();
        for(const Case &c:rules) sample(c,a,b);
    }
}
