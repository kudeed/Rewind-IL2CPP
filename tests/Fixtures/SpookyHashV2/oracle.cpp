// Oracle wrapper for Bob Jenkins' public-domain SpookyHash V2 reference sources.
// See SOURCE.txt for the pinned public-domain reference and whitespace-only normalization.
#include "SpookyV2.h"
#include <iostream>
#include <string>

static std::string hex(const std::string& bytes) {
    const char* digits = "0123456789abcdef";
    std::string result;
    for (unsigned char value : bytes) {
        result += digits[value >> 4];
        result += digits[value & 15];
    }
    return result;
}

static void emit(const std::string& message) {
    uint64 first = 0, second = 0;
    SpookyHash::Hash128(message.data(), message.size(), &first, &second);
    std::string bytes;
    for (uint64 word : {first, second})
        for (int shift = 0; shift < 64; shift += 8)
            bytes += static_cast<char>((word >> shift) & 255);
    std::cout << hex(message) << '\t' << hex(bytes) << '\n';
}

static void sample(int length, int seed) {
    std::string text;
    for (int i = 0; i < length; i++)
        text += static_cast<char>(32 + (i * 73 + i / 7 + seed * 31) % 95);
    emit(text);
}

int main() {
    const uint64 endian = 1;
    if (*reinterpret_cast<const unsigned char*>(&endian) != 1) {
        std::cerr << "Reference SpookyHash byte order requires a little-endian runner.\n";
        return 1;
    }
    for (int seed = 0; seed < 4; seed++) {
        for (int length = 192; length <= 512; length++) sample(length, seed);
        for (int length : {575,576,577,767,768,769,1023,1024,1025,4095,4096,4097,16383,16384}) sample(length, seed);
    }
    std::string unicode;
    for (int i = 0; i < 100; i++) unicode += "\xE4\xB8\xAD";
    emit(unicode);
    emit("Fixture.Container+Owner, Fixture, Version=1.2.3.4, Culture=neutral, PublicKeyToken=0102030405060708::Invoke(System.Int32&, mscorlib, Version=4.0.0.0, Culture=neutral, PublicKeyToken=null|System.Int64*, mscorlib, Version=4.0.0.0, Culture=neutral, PublicKeyToken=null)");
    if (!std::cout) {
        std::cerr << "Unable to write reference hash cases.\n";
        return 1;
    }
    return 0;
}
