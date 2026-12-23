#include <stdint.h>
#include <string.h>
#include <limits.h>
typedef uint64_t U;
typedef int64_t I;
__declspec(dllimport) I widen(U), quotient_s(I,I), truncate_d(U);
__declspec(dllimport) U quotient_u(U,U), product_high(U,U), scalar(U,U), unordered(U,U), padding(U);
__declspec(dllimport) void fill_words(U *,U,U), copy_words(U *,U *,U);
__declspec(dllimport) U exchange_byte(U), exchange_word(uint32_t *,uint32_t), bit_update(U,U), shift_pair(U,U), shift_signed(U,U);
__declspec(dllimport) uint32_t *fill_dwords(uint32_t *,U,U);
__declspec(dllimport) U rotate_imm(U);
__declspec(dllimport) U double_left(U,U,U),double_right(U,U),mask_ps(U),mask_pd(U);
__declspec(dllimport) void copy_bytes(void*,void*,U),copy_dwords(void*,void*,U),fill_bytes(void*,U,U);
static U bits(double x) { U n; memcpy(&n,&x,8); return n; }
int main(void) {
    unsigned char src[16]={1,2,3,4,5,6,7,8,9}, dst[16]={0};
    fill_bytes(dst,0xab,15);
    copy_bytes(dst,src,9);
    if(memcmp(dst,src,9)||dst[9]!=0xab||dst[15])return 21;
    copy_dwords(dst,src,3);
    if(memcmp(dst,src,12)||dst[12]!=0xab)return 22;
    U x=1;
    for (U i=0;i<65536;i++) {
        x=x*6364136223846793005ULL+1;
        U d=(x>>35)+1;
        if(double_left(i,x,d)!=(U)(((((__uint128_t)x<<64)|d)<<(i&63))>>64))return 23;
        if(double_right(x,d)!=(uint32_t)(((d<<32)|(uint32_t)x)>>9))return 24;
        if(mask_ps(x)!=(((x>>31)&1)|((x>>62)&2))||mask_pd(x)!=(x>>63))return 25;
        double v=(double)(I)x+(double)d;
        if (widen(i)!=(int16_t)i || padding(x)!=x+3) return 1;
        if (quotient_u(x,d)!=x/d || quotient_s((I)x,d)!=(I)x/(I)d) return 2;
        if (product_high(x,d)!=(U)(((__uint128_t)x*d)>>64)) return 3;
        if (scalar(x,d)!=bits(v*(double)d) || truncate_d(bits(v/4))!=(I)(v/4)) return 4;
        if (unordered(bits(v),bits(v)) || !unordered(bits(v),0x7ff8000000000001ULL)) return 5;
        if (exchange_byte(x)!=((x&~65535ULL)|((x&255)<<8)|((x>>8)&255))) return 8;
        uint32_t cell=(uint32_t)x;
        if (exchange_word(&cell,(uint32_t)i)!=(uint32_t)x || cell!=i) return 9;
        if (bit_update(x,i)!=(((x|(1ULL<<(i&63)))&~(1ULL<<17))^(1ULL<<31))) return 10;
        if (__builtin_cpu_supports("bmi2")) {
            if (rotate_imm(x)!=((x>>13)|(x<<51))) return 13;
            if (shift_pair(x,i)!=((x<<(i&63))>>(i&63))) return 11;
            if (shift_signed(x,i)!=(U)((I)x>>(i&63))) return 12;
        }
        U a[10]={0};
        U n=i%9;
        uint32_t b[10]={0};
        if (fill_dwords(b,x,n)!=b+n) return 14;
        for (U j=0;j<10;j++) if (b[j]!=(j<n?(uint32_t)x:0)) return 15;
        fill_words(a,x,n);
        for (U j=0;j<10;j++) if (a[j]!=(j<n?x:0)) return 6;
        a[0]=i;
        copy_words(a+1,a,n);
        for (U j=0;j<10;j++) if (a[j]!=(j<=n?i:0)) return 7;
    }
    return truncate_d(0x7ff0000000000000ULL)!=INT64_MIN;
}
