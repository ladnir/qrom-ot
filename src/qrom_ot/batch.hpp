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
inline constexpr std::array<std::size_t, 6> flight_bytes{
    543504, 52, 34, 221018, 32, 4130};

enum class Profile { reference, compact };
inline constexpr std::array<std::size_t,6> compact_flight_bytes{
    455117,52,34,188160,32,4130};

inline constexpr unsigned fs_checks=3200;
inline constexpr std::array<std::size_t,4> fs_flight_bytes{543504,221320,32,4130};
inline constexpr std::array<std::size_t,4> compact_fs_flight_bytes{455117,188462,32,4130};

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
    template<bool Soft> Packet start_impl();
    template<bool Soft,bool FS> Packet correct_impl(Input, const Choices&);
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
    template<unsigned Checks> Packet open_impl(Input);
    template<bool Soft> Packet commit_impl(Input);
    struct State;
    std::unique_ptr<State> state_;
};

} // namespace qrom_ot::batch
