// A separate, single-frame observation fixture for the library replay API.
#include <cstdint>
#include <cstdio>

struct Meter {
    std::uint32_t reading;
    std::uint32_t toggle;
};
static_assert(sizeof(Meter) == 8);

extern "C" __declspec(dllexport) __attribute__((noinline))
std::uint32_t decode_meter(const volatile Meter* meter) {
    return meter->reading ^ meter->toggle;
}

int main() {
    Meter sample{0x57341278u, 0x10008000u};
    const auto result = decode_meter(&sample);
    if (std::fwrite(&sample, sizeof(sample), 1, stdout) != 1) return 1;
    return std::fwrite(&result, sizeof(result), 1, stdout) == 1 ? 0 : 2;
}
