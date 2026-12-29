// Compiled beside integer.S. A null slot is a declined target, never a fallback.
#include <stdint.h>
#include <stdio.h>

typedef uint64_t word;
typedef word observer(word, word, word *);
#define CASE(name, enabled) extern observer observe_##name;
#include "cases.inc"
#undef CASE

static observer *const observers[] = {
#define CASE(name, enabled) enabled ? observe_##name : NULL,
#include "cases.inc"
#undef CASE
};

int main(void) {
    FILE *in = fopen("inputs.bin", "rb"), *out = fopen("observed.bin", "wb");
    if (!in || !out) return 1;
    word args[2];
    while (fread(args, sizeof args, 1, in) == 1) {
        for (size_t i = 0; i < sizeof observers / sizeof *observers; i++) {
            if (!observers[i]) continue;
            // Ordinal, RAX, RFLAGS and the four post-call home slots.
            word result[7] = {i};
            result[1] = observers[i](args[0], args[1], &result[2]);
            if (fwrite(result, sizeof result, 1, out) != 1) return 2;
        }
    }
    return ferror(in) || fclose(in) || fclose(out);
}
