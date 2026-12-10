#include "baseline_pvw.hpp"

#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using namespace qrom_ot::pvw;

void require(bool value, const char *reason) {
    if (!value)
        throw std::runtime_error(reason);
}

template <class Exception, class F> void rejected(F test) {
    try {
        test();
    } catch (const Exception &) {
        return;
    }
    throw std::runtime_error("PVW accepted an invalid input or a repeated step");
}

void transfer(std::size_t n, bool choice) {
    const Crs receiver_crs = Crs::generate(n);
    const Packet crs_bytes = receiver_crs.serialize();
    require(crs_bytes.size() == 12 * (n + 2) * receiver_crs.samples(), "CRS wire length");
    const Crs sender_crs = Crs::parse(n, crs_bytes);
    std::array<std::uint8_t, 16> left{}, right{};
    for (std::size_t i = 0; i < left.size(); ++i) {
        left[i] = static_cast<std::uint8_t>(0x1f + 7 * i);
        right[i] = static_cast<std::uint8_t>(~left[i]);
    }
    Receiver receiver(receiver_crs, choice, left.size());
    rejected<std::logic_error>([&] { (void)receiver.finish({}); });
    const Packet key = receiver.start();
    require(key.size() == 12 * receiver_crs.samples(), "public key wire length");
    rejected<std::logic_error>([&] { (void)receiver.start(); });
    const Packet ct = send(sender_crs, key, {left, right});
    require(ct.size() == 2 * 128 * 12 * (n + 1), "ciphertext wire length");
    const auto &selected = choice ? right : left;
    const Packet out = receiver.finish(ct);
    require(std::ranges::equal(out, selected), "incorrect chosen 128-bit message");
    rejected<std::logic_error>([&] { (void)receiver.finish(ct); });
}

void bad_packets() {
    const Crs crs = Crs::generate(1);
    Packet crs_bytes = crs.serialize();
    rejected<std::invalid_argument>([&] { (void)Crs::parse(1, Bytes(crs_bytes).subspan(1)); });
    std::fill_n(crs_bytes.begin(), 11, 0xff);
    crs_bytes[11] = 1; // q itself
    rejected<std::invalid_argument>([&] { (void)Crs::parse(1, crs_bytes); });
    rejected<std::invalid_argument>([&] { Receiver r(crs, false, 0); });
    for (bool choice : {false, true}) {
        Receiver receiver(crs, choice, 1);
        Packet key = receiver.start();
        constexpr std::array<std::uint8_t, 1> msg{0x52};
        rejected<std::invalid_argument>([&] { (void)send(crs, key, {msg, {}}); });
        rejected<std::invalid_argument>([&] { (void)send(crs, Bytes(key).subspan(1), {msg, msg}); });
        key[11] = 0x80;
        rejected<std::invalid_argument>([&] { (void)send(crs, key, {msg, msg}); });
        Packet ct(2 * 8 * 2 * 12);
        ct[(choice ? 0 : ct.size() / 2) + 11] = 0x80; // unchosen branch
        rejected<std::invalid_argument>([&] { (void)receiver.finish(ct); });
        rejected<std::logic_error>([&] { (void)receiver.finish(ct); });
    }
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::string_view(argv[1]) == "--research-profile") {
            transfer(Crs::research_dimension, true);
        } else if (argc == 1) {
            for (bool choice : {false, true})
                transfer(4, choice);
            bad_packets();
        } else {
            std::cerr << "usage: baseline_test [--research-profile]\n";
            return 2;
        }
        std::cout << "PVW chosen-message OT tests passed\n";
    } catch (const std::exception &ex) {
        std::cerr << ex.what() << '\n';
        return 1;
    }
}
