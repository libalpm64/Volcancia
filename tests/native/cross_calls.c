#include <stdint.h>
#include <stdio.h>

typedef uint64_t word;
extern word cross_driver(word *, word, word, word);

int main(void) {
    FILE *in = fopen("inputs.bin", "rb"), *out = fopen("observed.bin", "wb");
    if (!in || !out) return 1;
    word args[4];
    while (fread(args, sizeof args, 1, in) == 1) {
        word cells[6] = {0x1234, 1, 2, 3, args[3], 0xabcd};
        word result = cross_driver(cells + 1, args[0], args[1], args[2]);
        if (cells[0] != 0x1234 || cells[5] != 0xabcd) return 2;
        word record[5] = {result, cells[1], cells[2], cells[3], cells[4]};
        if (fwrite(record, sizeof record, 1, out) != 1) return 3;
    }
    return ferror(in) || fclose(in) || fclose(out);
}
