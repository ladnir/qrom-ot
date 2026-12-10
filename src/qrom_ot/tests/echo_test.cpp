#include "../echo.hpp"

#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>

using namespace qrom_ot::echo;

namespace {

void check(bool condition, const char* diagnostic) {
    if (!condition) throw std::runtime_error(diagnostic);
}
template<class F>
void must_reject(F call) {
    try { call(); }
    catch (const std::logic_error&) { return; }
    throw std::runtime_error("echo test: unexpected acceptance");
}

// A private, shared test registry, equivalent to an ideal proof functionality.
// The verifier gets only a transcript-bound ticket. This is not a NIZK;
// neither this class nor its shared private record is in the library.
class IdealProof final : public Prover, public Verifier {
public:
    Packet prove(const Statement& stmt, const Witness& w) override {
        check(satisfies(stmt, w), "honest encryption relation");
        Witness wrong = w;
        wrong.challenge[15] ^= 0x80;
        check(!satisfies(stmt, wrong), "wrong plaintext accepted");
        wrong = w;
        wrong.coins[1][0] |= (1u << symbols);
        check(!satisfies(stmt, wrong), "nonbinary coins accepted");

        // Independent scalar reference of one U and V entry per branch.
        for (unsigned a = 0; a < 2; ++a) {
            constexpr unsigned j = 73, k = 1;
            unsigned digit = (w.challenge[0] >> 7 | (w.challenge[1] << 1)) & 127;
            std::uint64_t v = std::uint64_t(modulus / 128) * digit;
            std::uint64_t u = 0;
            for (std::size_t i = 0; i < rows; ++i) {
                if ((w.coins[a][i] >> k) & 1) {
                    u += stmt.setup.matrix()[i * columns + j];
                    v += stmt.keys[a][i];
                }
            }
            check(stmt.ciphertexts[a][j * symbols + k] == u % modulus, "U order");
            check(stmt.ciphertexts[a][columns * symbols + k] == v % modulus, "V order");
        }
        record = stmt.digest();
        issued = true;
        return {record.begin(), record.end()};
    }
    bool verify(const Statement& stmt, Input proof) override {
        return issued && stmt.digest() == record && std::ranges::equal(proof, record);
    }
private:
    std::array<Byte, 64> record{};
    bool issued = false;
};

Messages messages() {
    Messages x{};
    for (unsigned j = 0; j < 16; ++j) {
        x[0][j] = Byte(13 * j + 2);
        x[1][j] = Byte(255 - x[0][j]);
    }
    return x;
}

void round_trip(const std::shared_ptr<const Setup>& rp, const std::shared_ptr<const Setup>& sp,
                bool choice) {
    Receiver r(rp);
    Sender s(sp);
    IdealProof ideal;
    auto first = r.start(choice);
    auto second = s.confirm(first, ideal);
    auto third = r.echo(second, ideal);
    auto fourth = s.deliver(third, messages());
    check(r.finish(fourth) == messages()[choice], "wrong payload");
    check(first.size() == address_bytes && second.size() == ciphertext_bytes + 64 &&
          fourth.size() == ciphertext_bytes, "wire sizes");
    check(first.size() + second.size() + third.size() + fourth.size() == 68073 + 64, "wire total");
    must_reject([&] { r.finish(fourth); });
    must_reject([&] { s.deliver(third, messages()); });
}

void rejection_tests(const std::shared_ptr<const Setup>& p) {
    IdealProof ideal;
    Receiver r(p);
    auto first = r.start(true);
    for (int case_id = 0; case_id < 4; ++case_id) {
        Sender s(p);
        Packet bad = first;
        if (case_id == 0) bad.pop_back();
        if (case_id == 1) bad.back() |= 0x80; // nonzero unused high bits
        if (case_id == 2) std::fill_n(bad.begin(), 4, 255); // coefficient >= q
        if (case_id == 3) std::fill(bad.begin(), bad.end(), 0); // duplicate addresses
        must_reject([&] { s.confirm(bad, ideal); });
        must_reject([&] { s.confirm(first, ideal); });
    }
    Sender s(p);
    auto confirmation = s.confirm(first, ideal);
    const auto original = confirmation;
    confirmation.back() ^= 1;
    must_reject([&] { r.echo(confirmation, ideal); });
    must_reject([&] { r.echo(original, ideal); });

    Receiver r2(p);
    Sender s2(p);
    auto f2 = s2.confirm(r2.start(false), ideal);
    auto good = r2.echo(f2, ideal);
    auto bad = good;
    bad.back() ^= 128;
    must_reject([&] { s2.deliver(bad, messages()); });
    must_reject([&] { s2.deliver(good, messages()); });
    must_reject([&] { r2.finish(Input{}); });
    must_reject([&] { r2.finish(Packet(ciphertext_bytes)); });

    Receiver r3(p);
    Sender s3(p);
    auto f3 = s3.confirm(r3.start(true), ideal);
    f3[0] ^= 1; // changed statement still carrying the original ticket
    must_reject([&] { r3.echo(f3, ideal); });

    auto sid = p->sid();
    sid[0] ^= 1;
    Receiver different_session(std::make_shared<Setup>(sid));
    Sender s4(p);
    auto cross_session = s4.confirm(different_session.start(false), ideal);
    must_reject([&] { different_session.echo(cross_session, ideal); });

    Receiver fresh(p);
    must_reject([&] { fresh.finish(Input{}); });
    must_reject([&] { fresh.start(false); });
}
} // namespace

int main() {
    try {
        Session sid{};
        for (unsigned j = 0; j < sid.size(); ++j) sid[j] = Byte(j);
        auto rp = std::make_shared<Setup>(sid);
        auto sp = std::make_shared<Setup>(sid);
        constexpr std::array<Field, 6> golden{
            200382641, 77246874, 137994061, 140782036, 436526362, 40841705};
        check(std::ranges::equal(rp->matrix().first(6), golden), "public SHAKE test vector");
        round_trip(rp, sp, false);
        round_trip(rp, sp, true);
        rejection_tests(rp);
        std::cout << "echo: four flights, both choices, ideal proof only; tests passed\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
