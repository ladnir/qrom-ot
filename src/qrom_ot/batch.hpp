#pragma once

#include <array>
#include <cstdint>
#include <memory>
#include <span>
#include <vector>

namespace qrom_ot::batch {

using Byte = std::uint8_t;
using Session = std::array<Byte, 32>;
using Packet = std::vector<Byte>;
using Input = std::span<const Byte>;
using Block = std::array<Byte, 16>;
using Choices = Block; // 128 bits, least significant bit first
using Messages = std::array<std::array<Block, 2>, 128>;
using Outputs = std::array<Block, 128>;
using Choices256 = std::array<Byte, 32>;
using Messages256 = std::array<std::array<Block, 2>, 256>;
using Outputs256 = std::array<Block, 256>;
inline constexpr std::array<std::size_t, 6> flight_bytes{
    543504, 52, 34, 221018, 32, 4130};

enum class Profile { reference, compact };
inline constexpr std::array<std::size_t,6> compact_flight_bytes{
    456976,52,34,188160,32,4130};

inline constexpr unsigned fs_checks=3200;
inline constexpr std::array<std::size_t,4> fs_flight_bytes{543504,221320,32,4130};
inline constexpr std::array<std::size_t,4> compact_fs_flight_bytes{456976,188462,32,4130};

inline constexpr unsigned fs256_checks = 4608;
inline constexpr std::array<std::size_t,4> fs256_flight_bytes{955152,387816,64,8226};
inline constexpr std::array<std::size_t,4> compact_fs256_flight_bytes{803088,330126,64,8226};

// One fresh, authenticated session per pair of objects. Supply just the packet
// body to each method. A rejected packet or an out-of-order call ends the session.
class Receiver {
public:
    explicit Receiver(const Session&, Profile = Profile::reference);
    ~Receiver();
    Packet start_fs();                               // four-round first packet
    Packet start();                                  // flight 1
    Packet challenge(Input digest);                  // flight 3
    Packet correct(Input opening, const Choices&);   // flight 5
    Outputs finish(Input payloads);
private:
    struct State;
    std::unique_ptr<State> state_;
};

class Sender {
public:
    explicit Sender(const Session&, Profile = Profile::reference);
    ~Sender();
    Packet respond(Input encoded_keys);               // four-round second packet
    Packet commit(Input encoded_keys);                // flight 2
    Packet open(Input challenge);                     // flight 4
    Packet deliver(Input correction, const Messages&); // flight 6
private:
    struct State;
    std::unique_ptr<State> state_;
};

// Four-round FS with 297 raw rows, 4,608 checks and 256 chosen blocks.
class Receiver256 {
public:
    explicit Receiver256(const Session&, Profile = Profile::reference);
    ~Receiver256();
    Packet start_fs();
    Packet correct(Input response, const Choices256&);
    Outputs256 finish(Input payload);
private:
    struct State;
    std::unique_ptr<State> state_;
};

class Sender256 {
public:
    explicit Sender256(const Session&, Profile = Profile::reference);
    ~Sender256();
    Packet respond(Input first);
    Packet deliver(Input correction, const Messages256&);
private:
    struct State;
    std::unique_ptr<State> state_;
};

// Experimental four-way FS only. Each public-key shift covers two raw bits.
// Independent sessions and fresh coins are required just as for binary FS.
namespace four_way {
template<unsigned N> class Receiver {
    static_assert(N == 128 || N == 256);
public:
    explicit Receiver(const Session&, Profile = Profile::reference);
    ~Receiver();
    Packet start_fs();
    Packet correct(Input, const std::array<Byte,N/8>&);
    std::array<Block,N> finish(Input);
private:
    struct State;
    std::unique_ptr<State> state_;
};

template<unsigned N> class Sender {
    static_assert(N == 128 || N == 256);
public:
    explicit Sender(const Session&, Profile = Profile::reference);
    ~Sender();
    Packet respond(Input);
    Packet deliver(Input, const std::array<std::array<Block,2>,N>&);
private:
    struct State;
    std::unique_ptr<State> state_;
};
} // namespace four_way
// One shared head per three raw bits. These are the 65/108-group
// schedules. The decoder, like the compact four-way decoder, is variable-time.
namespace eight_way {
template<unsigned N> class Receiver {
    static_assert(N == 128 || N == 256);
public:
    explicit Receiver(const Session&);
    ~Receiver();
    Packet start_fs();
    Packet correct(Input, const std::array<Byte,N/8>&);
    std::array<Block,N> finish(Input);
private:
    struct State;
    std::unique_ptr<State> state_;
};

template<unsigned N> class Sender {
    static_assert(N == 128 || N == 256);
public:
    explicit Sender(const Session&);
    ~Sender();
    Packet respond(Input);
    Packet deliver(Input, const std::array<std::array<Block,2>,N>&);
private:
    struct State;
    std::unique_ptr<State> state_;
};
} // namespace eight_way
} // namespace qrom_ot::batch
