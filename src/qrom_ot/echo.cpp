#include "echo.hpp"

#include <algorithm>
#include <array>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <utility>

#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>

namespace qrom_ot::echo {
namespace {

using Secret = std::array<Field, columns>;
constexpr unsigned symbol_bits = 7;
constexpr Field spacing = modulus / (1u << symbol_bits);
constexpr std::uint32_t coin_mask = (1u << symbols) - 1;
constexpr std::uint64_t accept_limit = (UINT64_C(1) << 32) / modulus * modulus;
static_assert(2 * rows * 255 < spacing);
static_assert(std::uint64_t(modulus - 1) * (modulus - 1)
              <= std::numeric_limits<std::uint64_t>::max() / 64);
static_assert(columns == 128 && symbols == (128 + symbol_bits - 1) / symbol_bits);

void random_bytes(std::span<Byte> out) {
    if (RAND_priv_bytes_ex(nullptr, out.data(), out.size(), 256) != 1)
        throw std::runtime_error("echo: private random generator failed");
}

std::uint32_t read_le32(const Byte* p) {
    return std::uint32_t(p[0]) | (std::uint32_t(p[1]) << 8)
         | (std::uint32_t(p[2]) << 16) | (std::uint32_t(p[3]) << 24);
}

void shake_update(EVP_MD_CTX* ctx, Input bytes) {
    if (EVP_DigestUpdate(ctx, bytes.data(), bytes.size()) != 1)
        throw std::runtime_error("echo: SHAKE absorption failed");
}

class Shake {
public:
    Shake(std::string_view domain, const Session& sid)
        : ctx_(EVP_MD_CTX_new(), EVP_MD_CTX_free) {
        if (!ctx_ || EVP_DigestInit_ex(ctx_.get(), EVP_shake256(), nullptr) != 1)
            throw std::runtime_error("echo: SHAKE initialization failed");
        // All domain strings below are distinct ASCII constants ending in NUL
        // on the wire. All subsequent fields have fixed lengths in this suite.
        shake_update(ctx_.get(), {reinterpret_cast<const Byte*>(domain.data()), domain.size()});
        constexpr Byte delimiter = 0;
        shake_update(ctx_.get(), {&delimiter, 1});
        shake_update(ctx_.get(), sid);
    }
    void update(Input bytes) { shake_update(ctx_.get(), bytes); }
    void output(std::span<Byte> out) {
        if (EVP_DigestFinalXOF(ctx_.get(), out.data(), out.size()) != 1)
            throw std::runtime_error("echo: SHAKE output failed");
    }
private:
    std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx_;
};

// Convert a uniform byte stream to uniform F_q entries by rejection. The
// short final request avoids oversampling on short key or secret vectors.
template<class Fill>
void sample_field(std::span<Field> out, Fill&& fill) {
    std::array<Byte, 16384> buf;
    while (!out.empty()) {
        const auto count = std::min(buf.size() / 4, out.size());
        fill(std::span{buf}.first(4 * count));
        for (std::size_t i = 0; i < count; ++i) {
            const auto x = read_le32(buf.data() + 4 * i);
            if (x < accept_limit) {
                out[0] = x % modulus;
                out = out.subspan(1);
            }
        }
    }
    OPENSSL_cleanse(buf.data(), buf.size());
}

void public_field(std::span<Field> out, std::string_view domain,
                  const Session& sid, Input address = {}) {
    std::uint32_t counter = 0;
    sample_field(out, [&](std::span<Byte> dest) {
        Shake xof(domain, sid);
        xof.update(address);
        const std::array<Byte, 4> c{Byte(counter), Byte(counter >> 8),
                                     Byte(counter >> 16), Byte(counter >> 24)};
        xof.update(c);
        xof.output(dest);
        ++counter;
    });
}

Packet encode(std::span<const Field> first, std::span<const Field> second = {}) {
    Packet result(((first.size() + second.size()) * 29 + 7) / 8);
    std::uint64_t carry = 0;
    unsigned bits = 0;
    std::size_t pos = 0;
    for (auto words : {first, second}) {
        for (Field value : words) {
            carry |= std::uint64_t(value) << bits;
            bits += 29;
            while (bits >= 8) {
                result[pos++] = Byte(carry);
                carry >>= 8;
                bits -= 8;
            }
        }
    }
    if (bits) result[pos] = Byte(carry);
    return result;
}

template<class Array>
std::array<Array, 2> decode_pair(Input bytes) {
    std::array<Array, 2> result;
    if (bytes.size() != (2 * result[0].size() * 29 + 7) / 8)
        throw std::invalid_argument("echo: incorrect packet length");
    std::uint64_t carry = 0;
    unsigned bits = 0;
    std::size_t pos = 0;
    for (auto& item : result) {
        for (auto& value : item) {
            while (bits < 29) {
                carry |= std::uint64_t(bytes[pos++]) << bits;
                bits += 8;
            }
            value = Field(carry & ((1u << 29) - 1));
            if (value >= modulus)
                throw std::invalid_argument("echo: noncanonical field element");
            carry >>= 29;
            bits -= 29;
        }
    }
    if (carry != 0) throw std::invalid_argument("echo: nonzero packet padding");
    return result;
}

Key hash_key(const Session& sid, const Key& key) {
    Key hash;
    public_field(hash, "QROM-OT/echo-v1/address", sid, encode(key));
    return hash;
}

std::array<Key, 2> recover_keys(const Session& sid, const std::array<Key, 2>& t) {
    if (t[0] == t[1]) throw std::invalid_argument("echo: repeated addresses");
    std::array<Key, 2> p;
    for (unsigned branch = 0; branch < 2; ++branch) {
        p[branch] = hash_key(sid, t[1 - branch]);
        for (std::size_t i = 0; i < rows; ++i)
            p[branch][i] = (p[branch][i] + t[branch][i]) % modulus;
    }
    return p;
}

// 64 products of canonical elements fit in 64 bits. Reduce at the
// two fixed boundaries in each 128-coordinate dot product.
template<std::size_t Stride>
Field dot(const Field* vec, const Secret& secret) {
    std::uint64_t low = 0, high = 0;
    for (std::size_t j = 0; j < columns / 2; ++j) {
        low += std::uint64_t(vec[j * Stride]) * secret[j];
        high += std::uint64_t(vec[(j + 64) * Stride]) * secret[j + 64];
    }
    return Field((low % modulus + high % modulus) % modulus);
}

std::array<Byte, symbols> unpack_block(const Block& x) {
    std::array<Byte, symbols> digits{};
    for (unsigned i = 0; i < 128; ++i)
        digits[i / symbol_bits] |= ((x[i / 8] >> (i % 8)) & 1u) << (i % symbol_bits);
    return digits;
}

void sample_coins(Coins& coins) {
    std::array<Byte, rows * 3> buf;
    random_bytes(buf);
    for (std::size_t i = 0; i < rows; ++i) {
        const Byte* p = buf.data() + 3 * i;
        coins[i] = (std::uint32_t(p[0]) | (std::uint32_t(p[1]) << 8) |
                    (std::uint32_t(p[2]) << 16)) & coin_mask;
    }
    OPENSSL_cleanse(buf.data(), buf.size());
}

Ciphertext encrypt(const Setup& setup, const Key& p, const Block& message, const Coins& coins) {
    Ciphertext ct;
    const auto digits = unpack_block(message);
    const auto A = setup.matrix();
    for (std::size_t k = 0; k < symbols; ++k) {
        std::array<std::uint64_t, columns> sum{};
        std::uint64_t v = std::uint64_t(spacing) * digits[k];
        for (std::size_t i = 0; i < rows; ++i) {
            const Field mask = Field(0) - ((coins[i] >> k) & 1u);
            const Field* ar = A.data() + i * columns;
            for (std::size_t j = 0; j < columns; ++j)
                sum[j] += ar[j] & mask;
            v += p[i] & mask;
        }
        for (std::size_t j = 0; j < columns; ++j)
            ct[j * symbols + k] = Field(sum[j] % modulus);
        ct[columns * symbols + k] = Field(v % modulus);
    }
    return ct;
}

Block decrypt(const std::array<Ciphertext, 2>& pair, const Secret& secret, bool branch) {
    Ciphertext ct;
    const Field mask = Field(0) - Field(branch);
    for (std::size_t j = 0; j < ct.size(); ++j)
        ct[j] = pair[0][j] ^ ((pair[0][j] ^ pair[1][j]) & mask);
    Block x{};
    for (std::size_t k = 0; k < symbols; ++k) {
        const auto raw = (ct[columns * symbols + k] + modulus -
                          dot<symbols>(ct.data() + k, secret)) % modulus;
        const auto lo = std::min(raw / spacing, Field(127));
        const auto hi = (lo + 1) & 127u;
        const auto left = raw - lo * spacing;
        const auto right = (hi == 0 ? modulus : hi * spacing) - raw;
        const auto digit = (left > right || (left == right && hi == 0)) ? hi : lo;
        for (unsigned bit = 0; bit < symbol_bits && k * symbol_bits + bit < 128; ++bit) {
            const auto i = k * symbol_bits + bit;
            x[i / 8] |= ((digit >> bit) & 1u) << (i % 8);
        }
    }
    return x;
}

enum class Phase { initial, waiting, payload, closed };

// Invalidate before performing any work, including an external proof call.
void consume(Phase& phase, Phase required) {
    if (std::exchange(phase, Phase::closed) != required)
        throw std::logic_error("echo: unexpected protocol phase");
}

template<class T>
struct Wipe {
    T& value;
    ~Wipe() { OPENSSL_cleanse(&value, sizeof value); }
};

} // namespace

Setup::Setup(const Session& sid) : sid_(sid), matrix_(rows * columns) {
    public_field(matrix_, "QROM-OT/echo-v1/matrix", sid_);
}

std::array<Byte, 64> Statement::digest() const {
    Shake xof("QROM-OT/echo-v1/proof-statement", setup.sid());
    xof.update(addresses);
    xof.update(ciphertext_encoding);
    std::array<Byte, 64> out;
    xof.output(out);
    return out;
}

bool satisfies(const Statement& stmt, const Witness& w) {
    for (unsigned a = 0; a < 2; ++a) {
        for (const auto word : w.coins[a])
            if (word > coin_mask) return false;
        if (encrypt(stmt.setup, stmt.keys[a], w.challenge, w.coins[a]) != stmt.ciphertexts[a])
            return false;
    }
    return true;
}

struct Receiver::State {
    explicit State(std::shared_ptr<const Setup> p) : setup(std::move(p)) {
        if (!setup) throw std::invalid_argument("echo: missing setup");
    }
    ~State() { OPENSSL_cleanse(secret.data(), sizeof secret); }
    std::shared_ptr<const Setup> setup;
    Phase phase = Phase::initial;
    bool choice = false;
    Secret secret{};
    std::array<Key, 2> keys{};
    Packet first;
};

Receiver::Receiver(std::shared_ptr<const Setup> p) : state_(std::make_unique<State>(std::move(p))) {}
Receiver::~Receiver() = default;

Packet Receiver::start(bool choice) {
    auto& s = *state_;
    consume(s.phase, Phase::initial);
    s.choice = choice;
    sample_field(s.secret, random_bytes);
    Key other;
    sample_field(other, random_bytes);
    const auto offset = hash_key(s.setup->sid(), other);
    // The selected error law is the difference of two independent bytes.
    std::array<Byte, rows * 2> noise;
    Wipe wipe{noise};
    random_bytes(noise);
    Key chosen_address;
    Key chosen_key;
    const auto A = s.setup->matrix();
    const Field mask = Field(0) - Field(choice);
    for (std::size_t i = 0; i < rows; ++i) {
        const auto inner = dot<1>(A.data() + i * columns, s.secret);
        chosen_key[i] = (inner + modulus + noise[2 * i] - noise[2 * i + 1]) % modulus;
        chosen_address[i] = (chosen_key[i] + modulus - offset[i]) % modulus;
    }
    if (chosen_address == other) throw std::invalid_argument("echo: repeated addresses");
    const auto other_offset = hash_key(s.setup->sid(), chosen_address);
    std::array<Key, 2> t;
    for (std::size_t i = 0; i < rows; ++i) {
        const auto other_key = (other[i] + other_offset[i]) % modulus;
        const auto key_swap = (chosen_key[i] ^ other_key) & mask;
        const auto addr_swap = (chosen_address[i] ^ other[i]) & mask;
        s.keys[0][i] = chosen_key[i] ^ key_swap;
        s.keys[1][i] = other_key ^ key_swap;
        t[0][i] = chosen_address[i] ^ addr_swap;
        t[1][i] = other[i] ^ addr_swap;
    }
    s.first = encode(t[0], t[1]);
    s.phase = Phase::waiting;
    return s.first;
}

Block Receiver::echo(Input confirmation, Verifier& verifier) {
    auto& s = *state_;
    consume(s.phase, Phase::waiting);
    if (confirmation.size() < ciphertext_bytes)
        throw std::invalid_argument("echo: truncated confirmation");
    const auto prefix = confirmation.first(ciphertext_bytes);
    const auto pair = decode_pair<Ciphertext>(prefix);
    const Statement stmt{*s.setup, s.first, prefix, s.keys, pair};
    if (!verifier.verify(stmt, confirmation.subspan(ciphertext_bytes)))
        throw std::invalid_argument("echo: equality proof rejected");
    const auto r = decrypt(pair, s.secret, s.choice);
    s.phase = Phase::payload;
    return r;
}

Block Receiver::finish(Input payloads) {
    auto& s = *state_;
    consume(s.phase, Phase::payload);
    const auto pair = decode_pair<Ciphertext>(payloads);
    return decrypt(pair, s.secret, s.choice);
}

struct Sender::State {
    explicit State(std::shared_ptr<const Setup> p) : setup(std::move(p)) {
        if (!setup) throw std::invalid_argument("echo: missing setup");
    }
    ~State() { OPENSSL_cleanse(expected.data(), expected.size()); }
    std::shared_ptr<const Setup> setup;
    Phase phase = Phase::initial;
    std::array<Key, 2> keys{};
    Block expected{};
};

Sender::Sender(std::shared_ptr<const Setup> p) : state_(std::make_unique<State>(std::move(p))) {}
Sender::~Sender() = default;

Packet Sender::confirm(Input first, Prover& prover) {
    auto& s = *state_;
    consume(s.phase, Phase::initial);
    const auto t = decode_pair<Key>(first);
    s.keys = recover_keys(s.setup->sid(), t);
    Witness w;
    Wipe wipe{w};
    random_bytes(w.challenge);
    std::array<Ciphertext, 2> ct;
    for (unsigned a = 0; a < 2; ++a) {
        sample_coins(w.coins[a]);
        ct[a] = encrypt(*s.setup, s.keys[a], w.challenge, w.coins[a]);
    }
    auto packet = encode(ct[0], ct[1]);
    const Statement stmt{*s.setup, first, packet, s.keys, ct};
    const auto proof = prover.prove(stmt, w);
    packet.insert(packet.end(), proof.begin(), proof.end());
    s.expected = w.challenge;
    s.phase = Phase::waiting;
    return packet;
}

Packet Sender::deliver(Input echo, const Messages& inputs) {
    auto& s = *state_;
    consume(s.phase, Phase::waiting);
    if (echo.size() != s.expected.size() ||
        CRYPTO_memcmp(echo.data(), s.expected.data(), s.expected.size()) != 0)
        throw std::invalid_argument("echo: challenge mismatch");
    Coins coins;
    Wipe wipe{coins};
    std::array<Ciphertext, 2> ct;
    for (unsigned a = 0; a < 2; ++a) {
        sample_coins(coins);
        ct[a] = encrypt(*s.setup, s.keys[a], inputs[a], coins);
    }
    return encode(ct[0], ct[1]);
}

} // namespace qrom_ot::echo
