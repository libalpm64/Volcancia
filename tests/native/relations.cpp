#include <cstdio>
using Word = unsigned long long;
extern "C" {
Word rel_join(Word,Word,Word);
Word rel_split(Word,Word,Word);
Word rel_loop(Word,Word);
Word rel_drift(Word,Word);
Word rel_xor(Word,Word);
Word rel_partial(Word,Word);
Word rel_barrier(Word,Word);
Word rel_other(Word,Word);
Word rel_low(Word,Word);
Word rel_slot(Word,Word,Word);
Word rel_equal(Word,Word);
Word rel_borrow(Word,Word);
Word rel_alias(Word,Word);
Word rel_capture(Word,Word);
Word rel_call(Word,Word);
Word rel_clobber(Word,Word);
}

int main() {
    Word state = 0x7dbf91305324af01ULL;
    for (Word i=0; i<256; ++i) {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        Word x = i < 32 ? ~i : (i < 64 ? i-32 : state);
        Word y = i % 13, branch = i & 1;
        Word results[] = {
            rel_join(x,y,branch), rel_split(x,y,branch),
            rel_loop(x,y), rel_drift(x,y), rel_xor(x,y), rel_partial(x,y),
            rel_barrier(x,y), rel_other(x,y), rel_low(x,y), rel_slot(x,y,branch),
            rel_equal(x,y), rel_borrow(x,y), rel_alias(x,y), rel_capture(x,y),
            rel_call(x,y), rel_clobber(x,y)
        };
        std::printf("%llu %llu %llu",x,y,branch);
        for (Word value : results) std::printf(" %llu",value);
        std::putchar('\n');
    }
}
