// Deterministic inputs for the fixed integer leaves in integer.S.
#include <cstdio>
#include <cstdlib>

using Word = unsigned long long;
#define DECLARE(name) extern "C" Word observe_##name(Word, Word, Word*)
DECLARE(sum64);
DECLARE(diff32);
DECLARE(diff16);
DECLARE(high8);
DECLARE(choose);
DECLARE(diamond);
DECLARE(countdown);
DECLARE(negate);
DECLARE(logical);
DECLARE(parity8);
DECLARE(read16);
DECLARE(folded);
DECLARE(frame_io);
DECLARE(write16);
DECLARE(nested_sum);
DECLARE(shl64);
DECLARE(shr32);
DECLARE(sar16);
DECLARE(shl8);
DECLARE(shr8);
DECLARE(rol8);
DECLARE(ror64);
DECLARE(rcl8);
DECLARE(rcr16);
DECLARE(rcl64);
DECLARE(rcr32);
DECLARE(adc_chain);
DECLARE(sbb_chain);
DECLARE(adc64);
DECLARE(sbb16);
DECLARE(borrow_mask);
DECLARE(imul64);
DECLARE(imul16);
DECLARE(imul8);
DECLARE(mul_high);
DECLARE(imul_high);
DECLARE(extend8);
DECLARE(extend16);
DECLARE(extend32);
DECLARE(sign16);
DECLARE(sign32);
DECLARE(sign64);
DECLARE(bt_reg);
DECLARE(bts_reg);
DECLARE(btr_reg);
DECLARE(btc_reg);
DECLARE(bt_imm);
DECLARE(bts_imm);
DECLARE(btr_imm);
DECLARE(btc_imm);
DECLARE(btc_mem);
DECLARE(bsf64);
DECLARE(bsr64);
DECLARE(tzcnt32);
DECLARE(lzcnt64);
DECLARE(popcnt16);
DECLARE(exchange_slot);
DECLARE(packed_io);
DECLARE(scalar_io);
DECLARE(atomic_xadd);
DECLARE(atomic_cmp);
DECLARE(div8);
DECLARE(idiv8);
DECLARE(div16);
DECLARE(idiv16);
DECLARE(div32);
DECLARE(idiv32);
DECLARE(div64);
DECLARE(idiv64);
DECLARE(shift_xmm);
DECLARE(zero_xmm);

static void sample(Word a, Word b, bool only_counts = false) {
    Word flags = 0;
    auto print = [&](const char* name, Word result) {
        std::printf("%s %llx %llx %llx %llx\n", name, a, b, result, flags);
    };
#define RUN(name) print(#name, observe_##name(a, b, &flags))
    RUN(shl64);
    RUN(shr32);
    RUN(sar16);
    RUN(shl8);
    RUN(shr8);
    RUN(rol8);
    RUN(ror64);
    RUN(rcl8);
    RUN(rcr16);
    RUN(rcl64);
    RUN(rcr32);
    if (only_counts) return;
    RUN(adc_chain);
    RUN(sbb_chain);
    RUN(sum64);
    RUN(diff32);
    RUN(diff16);
    RUN(high8);
    RUN(choose);
    RUN(diamond);
    RUN(countdown);
    RUN(negate);
    RUN(logical);
    RUN(parity8);
    RUN(folded);
    RUN(frame_io);
    RUN(nested_sum);
    RUN(adc64);
    RUN(sbb16);
    RUN(borrow_mask);
    RUN(imul64);
    RUN(imul16);
    RUN(imul8);
    RUN(mul_high);
    RUN(imul_high);
    RUN(extend8);
    RUN(extend16);
    RUN(extend32);
    RUN(sign16);
    RUN(sign32);
    RUN(sign64);
    RUN(bt_reg);
    RUN(bts_reg);
    RUN(btr_reg);
    RUN(btc_reg);
    RUN(bt_imm);
    RUN(bts_imm);
    RUN(btr_imm);
    RUN(btc_imm);
    RUN(btc_mem);
    RUN(bsf64);
    RUN(bsr64);
    if (__builtin_cpu_supports("bmi")) RUN(tzcnt32);
    if (__builtin_cpu_supports("lzcnt")) RUN(lzcnt64);
    if (__builtin_cpu_supports("popcnt")) RUN(popcnt16);
    RUN(exchange_slot);
    RUN(packed_io);
    RUN(scalar_io);
    RUN(atomic_xadd);
    RUN(atomic_cmp);
    RUN(div8);
    RUN(idiv8);
    RUN(div16);
    RUN(idiv16);
    RUN(div32);
    RUN(idiv32);
    RUN(div64);
    RUN(idiv64);
    RUN(shift_xmm);
    RUN(zero_xmm);
    Word cell = a;
    Word value = observe_write16(reinterpret_cast<Word>(&cell), b, &flags);
    if (value != cell) std::abort();
    print("write16", value);
    print("read16", observe_read16(reinterpret_cast<Word>(&a), b, &flags));
}

int main() {
    const Word edges[] = {
        0, 1, 2, 7, 15, 16, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff,
        0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
        0x7fffffffffffffff, 0x8000000000000000ULL, ~Word(1), ~Word(0)
    };
    for (Word a : edges) for (Word b : edges) sample(a,b);
    for (Word n = 0; n < 256; ++n) {
        sample(0, n, true);
        sample(0x8080000080008081ULL, n, true);
    }
    Word seed = 0x5015ac0125e1;
    auto next = [&]() {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        return seed;
    };
    for (int i = 0; i < 256; ++i) {
        Word a = next();
        sample(a, next());
    }
}
