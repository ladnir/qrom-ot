// SHA-256 of the four FS packets for reference v1 and compact v3.
// Only this test executable wraps the two OpenSSL random-byte APIs used by batch OT.
#include "../batch.hpp"

#include <openssl/evp.h>
#include <openssl/types.h>

#include <array>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>

namespace {
using namespace qrom_ot::batch;

class TestCoins {
    std::mt19937_64 engine_{0xd838ae3b09d3918aULL};
    std::uint64_t word_ = 0;
    unsigned remaining_ = 0;

public:
    void fill(Byte* out, std::size_t size) {
        for (std::size_t i = 0; i < size; ++i) {
            if (remaining_ == 0) {
                word_ = engine_();
                remaining_ = 8;
            }
            out[i] = static_cast<Byte>(word_);
            word_ >>= 8;
            --remaining_;
        }
    }
};

TestCoins coins;
using Digests = std::array<std::string_view, 4>;

// Both supported hash suites use the same coins, session, choices and messages.
#ifdef QROM_OT_BATCH_BLAKE3
constexpr Digests reference_hashes = {
    "878cfc7179e0a4146c479c63b146ab6bdc70c2ba8a63b4f5fdc4e327acf88ee8",
    "ed9dda6c54cda85b00055ad0a8ee5f4f3bc8249704410e0103a05045abd3d354",
    "960615805d80b91e24e813a345e68a62bd82ca1292c7324087dee2857c656969",
    "83aa15fe9d7f72578d2c8686055205cc91fada4fcd6a0fc7b9108ff1b1a6e5bf"
};
constexpr Digests compact_hashes = {
    "afbba9e6ca3c1f4e3c6e523de55e8dbf394ba8993419e8f30abf51666d50b0b6",
    "45eabb8a70f508142340958cae116ed63d46a701ebcfba8700394045011137cf",
    "b8175445209cf2d1b65c25d899f3e5d8091d53a3cfc7c0c66efd4a857c0450b6",
    "9b742d8c14509ad95b24be586db66dc77e5713b806d719d9b4d8c5c1eabfcc4a"
};
#else
constexpr Digests reference_hashes = {
    "c9232b42eb7834da4d04dba7ef92c865bacf851efc4942d7a54494fd11dcc1e8",
    "0435614dc124aecf965e10da5bb37b3bd16dd9d89cec6a9e922707a400d1f4c2",
    "960615805d80b91e24e813a345e68a62bd82ca1292c7324087dee2857c656969",
    "c4001060ee3f1b68bf1f3fe2f3de633d64106a6b58f3ed4b51ee05ffc8511694"
};
constexpr Digests compact_hashes = {
    "eb1813759fdf8e34c99800eea2e25978f82f1e17f6d4d4322d9981de36d169b2",
    "61c907551db4ab64fff28ac626158e0a578a6dc5ddd250e1303fc5fa565f70f7",
    "b8175445209cf2d1b65c25d899f3e5d8091d53a3cfc7c0c66efd4a857c0450b6",
    "e239c6c282639024baab4ce6b38d851d75c0dd5480270dc38fd68d179f59fc86"
};
#endif

std::string sha256(Input packet) {
    std::array<unsigned char, 32> bytes{};
    unsigned size = 0;
    if (!EVP_Digest(packet.data(), packet.size(), bytes.data(), &size, EVP_sha256(), nullptr) ||
        size != bytes.size())
        throw std::runtime_error("SHA-256 failed");
    constexpr char hex[] = "0123456789abcdef";
    std::string result;
    result.reserve(2 * bytes.size());
    for (Byte byte : bytes) {
        result.push_back(hex[byte >> 4]);
        result.push_back(hex[byte & 15]);
    }
    return result;
}

void fixture(Profile profile, const Digests& expected) {
    coins = TestCoins{};
    Session session{};
    Choices choices{};
    Messages messages{};
    for (unsigned i = 0; i < session.size(); ++i) session[i] = Byte(47 + 23 * i);
    for (unsigned i = 0; i < choices.size(); ++i) choices[i] = Byte(43 + 37 * i);
    for (unsigned i = 0; i < messages.size(); ++i)
        for (unsigned b = 0; b < 2; ++b)
            for (unsigned j = 0; j < messages[i][b].size(); ++j)
                messages[i][b][j] = Byte(31 * i + 137 * b + 11 * j);

    Receiver receiver(session, profile);
    Sender sender(session, profile);
    const auto first = receiver.start_fs();
    const auto response = sender.respond(first);
    const auto correction = receiver.correct(response, choices);
    const auto payload = sender.deliver(correction, messages);
    const auto output = receiver.finish(payload);
    for (unsigned i = 0; i < output.size(); ++i)
        if (output[i] != messages[i][(choices[i / 8] >> (i % 8)) & 1])
            throw std::runtime_error("incorrect FS output");

    const std::array<Input, 4> packets{first, response, correction, payload};
    const char* name = profile == Profile::reference ? "reference" : "compact";
    for (unsigned i = 0; i < packets.size(); ++i) {
        const auto actual = sha256(packets[i]);
        if (actual != expected[i])
            throw std::runtime_error(std::string(name) + " packet " + std::to_string(i + 1) +
                                     " SHA-256 " + actual + ", expected " + std::string(expected[i]));
    }
}
} // namespace

extern "C" int __wrap_RAND_bytes(unsigned char* out, int size) {
    if (size < 0) return 0;
    coins.fill(out, static_cast<std::size_t>(size));
    return 1;
}

extern "C" int __wrap_RAND_priv_bytes_ex(OSSL_LIB_CTX*, unsigned char* out, std::size_t size, unsigned) {
    coins.fill(out, size);
    return 1;
}

int main() {
    try {
        fixture(qrom_ot::batch::Profile::reference, reference_hashes);
        fixture(qrom_ot::batch::Profile::compact, compact_hashes);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
