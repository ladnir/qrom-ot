#pragma once

#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <vector>

namespace qrom_ot::echo {

using Byte = std::uint8_t;
using Input = std::span<const Byte>;
using Packet = std::vector<Byte>;
using Session = std::array<Byte, 32>;
using Block = std::array<Byte, 16>;
using Messages = std::array<Block, 2>;
using Field = std::uint32_t;
inline constexpr Field modulus = 469762049;
inline constexpr std::size_t rows = 4485, columns = 128, symbols = 19;
inline constexpr std::size_t address_bytes = 32517, ciphertext_bytes = 17770;

// Public parameters are reproducible from a fresh session ID. A is row-major.
class Setup {
public:
    explicit Setup(const Session& sid);
    Setup(const Setup&) = delete;
    Setup& operator=(const Setup&) = delete;
    const Session& sid() const noexcept { return sid_; }
    std::span<const Field> matrix() const noexcept { return matrix_; }
private:
    Session sid_;
    std::vector<Field> matrix_;
};

using Key = std::array<Field, rows>;
using Ciphertext = std::array<Field, (columns + 1) * symbols>; // row-major [U; V]
using Coins = std::array<std::uint32_t, rows>; // low 19 bits per row of Y

// Views last only for the synchronous prove/verify call. The suite, sid,
// first flight and both ciphertexts determine the entire public statement,
// including the SHAKE-derived matrix and both reconstructed keys.
struct Statement {
    const Setup& setup;
    Input addresses;
    Input ciphertext_encoding;
    const std::array<Key, 2>& keys;
    const std::array<Ciphertext, 2>& ciphertexts;
    std::array<Byte, 64> digest() const;
};
struct Witness {
    Block challenge;
    std::array<Coins, 2> coins;
};
// Check the binary encryption-coin relation on the typed statement prepared
// by these roles. Its digest commits to the wire statement for a proof system.
bool satisfies(const Statement&, const Witness&);

// Implement these with a common-plaintext NIZK satisfying the requirements
// of the paper. No default, proof-free or witness-disclosing backend.
class Prover {
public:
    virtual ~Prover() = default;
    virtual Packet prove(const Statement&, const Witness&) = 0;
};
class Verifier {
public:
    virtual ~Verifier() = default;
    virtual bool verify(const Statement&, Input proof) = 0;
};

// Separate one-use roles on an authenticated channel. An invalid step or
// failed proof/check is terminal. Only the proof backend handles proof bytes.
class Receiver {
public:
    explicit Receiver(std::shared_ptr<const Setup>);
    ~Receiver();
    Packet start(bool choice);
    Block echo(Input confirmation, Verifier&);
    Block finish(Input payloads);
private:
    struct State;
    std::unique_ptr<State> state_;
};
class Sender {
public:
    explicit Sender(std::shared_ptr<const Setup>);
    ~Sender();
    Packet confirm(Input addresses, Prover&);
    Packet deliver(Input echo, const Messages&);
private:
    struct State;
    std::unique_ptr<State> state_;
};

} // namespace qrom_ot::echo
