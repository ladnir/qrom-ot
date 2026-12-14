// SHA-256 of the four packets produced by ce0aee081a5b7832a31dd1d4d15adff45b1495ce.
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
    "f1fb84b67241cf3e3d0ad7fc60995674db9aa24cec0dde6b4f0dc31d2ef28f71",
    "a3e1be8816d0b9696e11740ab02c026e5ab5a4762e239d84b4d25b77ac737ec9",
    "b8175445209cf2d1b65c25d899f3e5d8091d53a3cfc7c0c66efd4a857c0450b6",
    "1eabcd909c0ea5cf427c4f53e0f4c4ce11e665739287c2f0429e2b06a6da4e29"
};
#else
constexpr Digests reference_hashes = {
    "c9232b42eb7834da4d04dba7ef92c865bacf851efc4942d7a54494fd11dcc1e8",
    "0435614dc124aecf965e10da5bb37b3bd16dd9d89cec6a9e922707a400d1f4c2",
    "960615805d80b91e24e813a345e68a62bd82ca1292c7324087dee2857c656969",
    "c4001060ee3f1b68bf1f3fe2f3de633d64106a6b58f3ed4b51ee05ffc8511694"
};
constexpr Digests compact_hashes = {
    "c27c76d53fddc160bbe8848f79f4cd64ae6f326e7a38ca86ebff287d5830557a",
    "815bd84b8d57728ecee4f6fbaa4534c6e9ba49a79c01fc717084f0105a8e0757",
    "b8175445209cf2d1b65c25d899f3e5d8091d53a3cfc7c0c66efd4a857c0450b6",
    "2542757c25cfca19bc40e346efe24478ee00496b1691a708e3064e096f8a430b"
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
