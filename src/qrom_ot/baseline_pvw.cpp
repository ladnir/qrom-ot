#include "baseline_pvw.hpp"

#include <openssl/crypto.h>
#include <openssl/rand.h>

#include <algorithm>
#include <stdexcept>

namespace qrom_ot::pvw {
namespace {
using Word = __uint128_t;
constexpr Word one = 1;
constexpr Word modulus = (one << 89) - 1;
constexpr std::size_t encoded = 12;
constexpr std::size_t bit_batch = 4;

constexpr Word reduce(Word x) {
    x = (x & modulus) + (x >> 89);
    return x >= modulus ? x - modulus : x;
}

constexpr Word add(Word x, Word y) { return reduce(x + y); }
constexpr Word subtract(Word x, Word y) { return reduce(x + modulus - y); }

// 2^89 = 1 mod q. Split the 178-bit product at bits 64 and 128.
constexpr Word multiply(Word x, Word y) {
    const auto x0 = static_cast<std::uint64_t>(x);
    const auto y0 = static_cast<std::uint64_t>(y);
    const auto x1 = static_cast<std::uint64_t>(x >> 64);
    const auto y1 = static_cast<std::uint64_t>(y >> 64);
    const Word low = Word(x0) * y0;
    const Word mid = Word(x0) * y1 + Word(y0) * x1;
    const Word high = Word(x1) * y1;
    return reduce((low & modulus) + (low >> 89) + ((mid & ((one << 25) - 1)) << 64) + (mid >> 25) +
                  (high << 39));
}

static_assert(multiply(modulus - 1, modulus - 1) == 1);
static_assert(multiply(one << 76, one << 62) == (one << 49));

std::size_t sample_count(std::size_t n) {
    if (n == 0 || n > Crs::research_dimension)
        throw std::invalid_argument("PVW dimension outside implemented range [1,256]");
    return 2 * (n + 1) * 89;
}

void check_message_size(std::size_t n) {
    if (n == 0 || n > 16)
        throw std::invalid_argument("PVW message must contain 1 through 16 bytes");
}

void append(Packet &wire, Word value) {
    for (std::size_t i = 0; i < encoded; ++i) {
        wire.push_back(static_cast<std::uint8_t>(value));
        value >>= 8;
    }
}

Word read(const std::uint8_t *p) {
    Word value = 0;
    for (std::size_t i = encoded; i-- > 0;)
        value = (value << 8) | p[i];
    if (value >= modulus)
        throw std::invalid_argument("noncanonical PVW residue");
    return value;
}

class Coins {
public:
    ~Coins() { OPENSSL_cleanse(buffer_.data(), sizeof(buffer_)); }

    std::uint64_t next() {
        if (index_ == buffer_.size()) {
            if (RAND_priv_bytes(reinterpret_cast<unsigned char *>(buffer_.data()), sizeof(buffer_)) != 1)
                throw std::runtime_error("PVW OpenSSL randomness failed");
            index_ = 0;
        }
        return buffer_[index_++];
    }

    Word uniform_field() {
        Word x;
        do {
            const Word low = next();
            x = low | (Word(next() & ((1u << 25) - 1)) << 64);
        } while (x == modulus);
        return x;
    }

    // Discrete Laplace proposal followed by the integer Gaussian acceptance
    // coin of Canonne--Kamath--Steinke (t = sigma = a power of two).
    // The explicit tail cutoff is counted in baseline_pvw.md.
    template <unsigned Bits> Word gaussian() {
        static_assert(Bits <= 60);
        constexpr Word sigma = one << Bits;
        for (;;) {
            std::uint64_t u;
            do {
                u = next() & (static_cast<std::uint64_t>(sigma) - 1);
            } while (!exp_fraction(u, Bits));
            unsigned units = 0;
            while (units <= 20 && exp_one())
                ++units;
            const Word mag = Word(units) * sigma + u;
            if (mag > 20 * sigma)
                continue;
            const bool negative = next() & 1;
            if (negative && mag == 0)
                continue;
            const Word distance = mag >= sigma ? mag - sigma : sigma - mag;
            const Word h = distance >> Bits;
            const Word l = distance & (sigma - 1);
            const Word denominator = 2 * sigma * sigma;
            // distance^2/(2*sigma^2), split first so the square fits in 128 bits.
            const Word rem = (h & 1) * sigma * sigma + 2 * h * l * sigma + l * l;
            unsigned floor = static_cast<unsigned>(h * h / 2 + rem / denominator);
            bool accept = true;
            for (unsigned i = 0; i < floor; ++i) {
                if (!exp_one()) {
                    accept = false;
                    break;
                }
            }
            if (accept && exp_fraction(rem & (denominator - 1), 2 * Bits + 1))
                return negative ? modulus - mag : mag;
        }
    }

private:
    alignas(8) std::array<std::uint64_t, 1024> buffer_;
    std::size_t index_ = buffer_.size();

    bool one_in(std::uint64_t k) {
        if (k == 1)
            return true;
        // Lemire multiply-high bounded uniform draw.
        Word t = Word(next()) * k;
        if (static_cast<std::uint64_t>(t) < k) {
            std::uint64_t threshold = (std::uint64_t(0) - k) % k;
            while (static_cast<std::uint64_t>(t) < threshold)
                t = Word(next()) * k;
        }
        return (t >> 64) == 0;
    }

    bool exp_one() {
        std::uint64_t k = 2; // The first Bernoulli(1/1) always succeeds.
        while (one_in(k))
            ++k;
        return k % 2 == 1;
    }

    bool exp_fraction(Word numerator, unsigned bits) {
        if (numerator == 0)
            return true;
        const Word mask = (one << bits) - 1;
        std::uint64_t k = 1;
        for (;;) {
            Word draw = next();
            if (bits > 64)
                draw |= Word(next()) << 64;
            if ((draw & mask) >= numerator || !one_in(k))
                return k % 2 == 1;
            ++k;
        }
    }
};

bool decode_bit(Word delta) {
    // GPV decryption takes the nearest point on the circle, ties to one.
    constexpr Word half = modulus / 2;
    const Word d0 = std::min(delta, modulus - delta);
    const Word gap = delta > half ? delta - half : half - delta;
    return std::min(gap, modulus - gap) <= d0;
}
} // namespace

struct Crs::Storage {
    std::size_t n;
    std::size_t m;
    // Samples (rows of A^T), followed by v0 and v1.
    std::vector<Word> elements;
    const Word *a(std::size_t j) const { return elements.data() + j * n; }
    const Word *v(bool branch) const { return elements.data() + (n + branch) * m; }
    explicit Storage(std::size_t dim) : n(dim), m(sample_count(dim)), elements((n + 2) * m) {}
};

Crs::Crs(std::shared_ptr<const Storage> data) : data_(std::move(data)) {}
std::size_t Crs::dimension() const { return data_->n; }
std::size_t Crs::samples() const { return data_->m; }

Crs Crs::generate(std::size_t dimension) {
    auto data = std::make_shared<Storage>(dimension);
    Coins rng;
    for (Word &x : data->elements)
        x = rng.uniform_field();
    return Crs(std::move(data));
}

Crs Crs::parse(std::size_t n, Bytes wire) {
    if (wire.size() != encoded * (n + 2) * sample_count(n))
        throw std::invalid_argument("incorrect PVW CRS length");
    auto data = std::make_shared<Storage>(n);
    for (std::size_t i = 0; i < data->elements.size(); ++i)
        data->elements[i] = read(wire.data() + encoded * i);
    return Crs(std::move(data));
}

Packet Crs::serialize() const {
    Packet wire;
    wire.reserve(data_->elements.size() * encoded);
    for (Word x : data_->elements)
        append(wire, x);
    return wire;
}

struct Receiver::State {
    Crs crs;
    bool choice;
    std::size_t msg_bytes;
    enum { fresh, waiting, done } phase = fresh;
    std::vector<Word> secret;
    State(const Crs &c, bool b, std::size_t l) : crs(c), choice(b), msg_bytes(l) {}
    ~State() { OPENSSL_cleanse(secret.data(), sizeof(Word) * secret.size()); }
};

Receiver::Receiver(const Crs &crs, bool choice, std::size_t bytes) {
    check_message_size(bytes);
    state_ = std::make_unique<State>(crs, choice, bytes);
}
Receiver::~Receiver() = default;

Packet Receiver::start() {
    auto &s = *state_;
    if (s.phase != State::fresh)
        throw std::logic_error("PVW receiver already started");
    s.phase = State::done;
    const auto &crs = *s.crs.data_;
    Coins rng;
    s.secret.resize(crs.n);
    for (Word &x : s.secret)
        x = rng.uniform_field();
    Packet key;
    key.reserve(encoded * crs.m);
    for (std::size_t j = 0; j < crs.m; ++j) {
        Word p = rng.gaussian<10>();
        const Word *row = crs.a(j);
        for (std::size_t k = 0; k < crs.n; ++k)
            p = add(p, multiply(row[k], s.secret[k]));
        append(key, subtract(p, crs.v(s.choice)[j]));
    }
    s.phase = State::waiting;
    return key;
}

Packet send(const Crs &ref, Bytes receiver_key, const std::array<Bytes, 2> &messages) {
    check_message_size(messages[0].size());
    const auto &crs = *ref.data_;
    if (messages[0].size() != messages[1].size() || receiver_key.size() != encoded * crs.m)
        throw std::invalid_argument("incorrect PVW sender input length");
    std::vector<Word> key(crs.m);
    for (std::size_t j = 0; j < crs.m; ++j)
        key[j] = read(receiver_key.data() + encoded * j);

    Coins rng;
    const std::size_t bits = 8 * messages[0].size();
    Packet result;
    result.reserve(encoded * 2 * bits * (crs.n + 1));
    std::vector<std::array<Word, bit_batch>> accum(crs.n + 1);
    for (unsigned branch = 0; branch < 2; ++branch) {
        for (std::size_t pos = 0; pos < bits; pos += bit_batch) {
            std::fill(accum.begin(), accum.end(), std::array<Word, bit_batch>{});
            for (std::size_t j = 0; j < crs.m; ++j) {
                std::array<Word, bit_batch> tape;
                for (Word &e : tape)
                    e = rng.gaussian<60>();
                const Word *row = crs.a(j);
                for (std::size_t k = 0; k < crs.n; ++k) {
                    for (std::size_t l = 0; l < bit_batch; ++l)
                        accum[k][l] = add(accum[k][l], multiply(row[k], tape[l]));
                }
                const Word p = add(key[j], crs.v(branch)[j]);
                for (std::size_t l = 0; l < bit_batch; ++l)
                    accum[crs.n][l] = add(accum[crs.n][l], multiply(p, tape[l]));
            }
            for (std::size_t l = 0; l < bit_batch; ++l) {
                for (std::size_t k = 0; k < crs.n; ++k)
                    append(result, accum[k][l]);
                const std::size_t bit = pos + l;
                const Word msg = (messages[branch][bit / 8] >> (bit % 8)) & 1;
                append(result, add(accum[crs.n][l], msg * (modulus / 2)));
            }
        }
    }
    return result;
}

Packet Receiver::finish(Bytes ciphertexts) {
    auto &s = *state_;
    if (s.phase != State::waiting)
        throw std::logic_error("PVW receiver not awaiting ciphertexts");
    s.phase = State::done;
    const std::size_t n = s.crs.dimension(), bits = 8 * s.msg_bytes;
    if (ciphertexts.size() != 2 * bits * (n + 1) * encoded)
        throw std::invalid_argument("incorrect PVW ciphertext length");
    // Validate both branches before choosing the decryption computation.
    for (std::size_t j = 0; j < ciphertexts.size(); j += encoded)
        (void)read(ciphertexts.data() + j);
    Packet output(s.msg_bytes, 0);
    const std::uint8_t *ptr = ciphertexts.data() + s.choice * bits * (n + 1) * encoded;
    for (std::size_t bit = 0; bit < bits; ++bit) {
        Word head = 0;
        for (std::size_t k = 0; k < n; ++k, ptr += encoded)
            head = add(head, multiply(read(ptr), s.secret[k]));
        output[bit / 8] |= static_cast<std::uint8_t>(decode_bit(subtract(read(ptr), head)) << (bit % 8));
        ptr += encoded;
    }
    return output;
}
} // namespace qrom_ot::pvw
