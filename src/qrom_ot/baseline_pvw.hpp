#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <vector>

namespace qrom_ot::pvw {

using Packet = std::vector<std::uint8_t>;
using Bytes = std::span<const std::uint8_t>;

// One fresh, authenticated CRS for one receiver choice. Sample it outside
// both parties and distribute the serialized bytes. See baseline_pvw.md.
class Crs {
public:
    static constexpr std::size_t research_dimension = 256;
    static Crs generate(std::size_t dimension = research_dimension);
    static Crs parse(std::size_t dimension, Bytes wire);
    Packet serialize() const;
    std::size_t dimension() const;
    std::size_t samples() const;

private:
    struct Storage;
    std::shared_ptr<const Storage> data_;
    explicit Crs(std::shared_ptr<const Storage> data);
    friend class Receiver;
    friend Packet send(const Crs &, Bytes, const std::array<Bytes, 2> &);
};

// The two messages have the same public byte length, up to 16 bytes.
// A receiver instance owns its private key and completes at most once.
class Receiver {
public:
    Receiver(const Crs &crs, bool choice, std::size_t message_bytes);
    ~Receiver();
    Receiver(const Receiver &) = delete;
    Receiver &operator=(const Receiver &) = delete;
    Packet start();
    Packet finish(Bytes ciphertexts);

private:
    struct State;
    std::unique_ptr<State> state_;
};

Packet send(const Crs &crs, Bytes receiver_key, const std::array<Bytes, 2> &messages);

} // namespace qrom_ot::pvw
