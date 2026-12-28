#include "batch.hpp"
#include "compact_rows.hpp"

#include <algorithm>
#include <array>
#include <iostream>
#include <openssl/types.h>
#include <stdexcept>
#include <string_view>

using namespace qrom_ot::batch;
namespace {
void check(bool ok) {
    if (!ok) throw std::runtime_error("four-way OT test failed");
}

template<class F>
void rejects(F f, std::string_view reason) {
    try { f(); }
    catch (const std::invalid_argument& e) {
        if (reason == e.what()) return;
        throw;
    }
    throw std::runtime_error("accepted invalid input");
}

#ifdef QROM_TEST_FORCE_BRANCHES
std::size_t forced_count = 0;
#endif

template<unsigned N>
Packet start(four_way::Receiver<N>& r) {
#ifdef QROM_TEST_FORCE_BRANCHES
    forced_count = (N+64)/2;
#endif
    auto packet = r.start_fs();
#ifdef QROM_TEST_FORCE_BRANCHES
    check(forced_count == 0);
#endif
    return packet;
}

Session next_session() {
    static Byte seq=0;
    return Session{++seq};
}

template<unsigned N>
void roundtrip(Profile p, std::array<std::size_t,4> lengths) {
    auto sid=next_session();
    four_way::Receiver<N> r(sid,p);
    four_way::Sender<N> s(sid,p);
    std::array<Byte,N/8> choices;
    std::array<std::array<Block,2>,N> messages;
    for (unsigned i=0;i<choices.size();++i) choices[i]=Byte(i*71+15);
    for (unsigned i=0;i<N;++i)
        for (unsigned a=0;a<2;++a)
            for (unsigned j=0;j<16;++j) messages[i][a][j]=Byte(i+13*j+127*a);
    auto first=start(r);
    auto response=s.respond(first);
    auto correction=r.correct(response,choices);
    auto payload=s.deliver(correction,messages);
    check(lengths==std::array{first.size(),response.size(),correction.size(),payload.size()});
    auto out=r.finish(payload);
    for (unsigned i=0;i<N;++i) check(out[i]==messages[i][(choices[i/8]>>(i%8))&1]);
    rejects([&]{r.finish(payload);},"unexpected batch OT flight");
    rejects([&]{s.respond(first);},"unexpected batch OT flight");
}

void malformed(Profile p) {
    const bool soft=p==Profile::compact;
    const unsigned first_group=34+(soft ? 1052 : 1124);
    const unsigned packed=soft ? 1104 : 1298;
    for (unsigned mode=0;mode<5;++mode) {
        auto sid=next_session();
        four_way::Receiver<128> r(sid,p);
        four_way::Sender<128> s(sid,p);
        auto first=start(r);
        auto response=s.respond(first);
        if (mode<2) {
            // Group zero selects branch zero in the wrapped build. Both heads must be canonical.
            std::fill_n(response.begin()+first_group+mode*packed,packed,0xff);
            rejects([&]{r.correct(response,{});},soft ? "noncanonical compact head" :
                                                        "noncanonical reference head");
        } else if (mode==2) {
            response.pop_back();
            rejects([&]{r.correct(response,{});},"wrong opening length");
        } else {
            if (mode==3) response[first_group+2*packed+3*68+67]^=1;
            else for (unsigned j=0;j<864;++j) response[response.size()-1-j]^=0xff;
            rejects([&]{r.correct(response,{});},"label consistency check failed");
        }
        rejects([&]{r.correct(response,{});},"unexpected batch OT flight");
    }
    auto sid=next_session();
    four_way::Receiver<128> r(sid,p);
    four_way::Sender<128> s(sid,p);
    auto first=start(r);
    if (soft) {
        four_way::Sender<128> malformed_sender(sid,p);
        auto bad=first;
        std::fill_n(bad.end()-144-5,5,0xff);
        rejects([&]{malformed_sender.respond(bad);},"noncanonical compact key triple");
    }
    first.pop_back();
    rejects([&]{s.respond(first);},"wrong key packet length");
}

void compact_boundary() {
    namespace cm=qrom_ot::rows::compact;
    cm::Bins maximal;
    for (auto& h:maximal.head) h.fill(cm::head_bins-1);
    for (auto& t:maximal.tail) t.fill(cm::tail_bins-1);
    auto p=cm::pack(maximal);
    check(cm::is_canonical(p));
    for (auto& x:p) if (++x) break;
    check(!cm::is_canonical(p));
}
}

#ifdef QROM_TEST_FORCE_BRANCHES
// Linker interposition is confined to this executable. Only the first draw
// (raw branches) is controlled. All keys, seeds and encryption coins stay fresh.
extern "C" int __real_RAND_priv_bytes_ex(OSSL_LIB_CTX*,unsigned char*,std::size_t,unsigned);
extern "C" int __wrap_RAND_priv_bytes_ex(OSSL_LIB_CTX* ctx,unsigned char* dst,std::size_t n,unsigned bits) {
    if (forced_count) {
        check(n==forced_count);
        for (std::size_t i=0;i<n;++i) dst[i]=Byte(i%4);
        forced_count=0;
        return 1;
    }
    return __real_RAND_priv_bytes_ex(ctx,dst,n,bits);
}
#endif

int main() {
    compact_boundary();
    roundtrip<128>(Profile::compact,{259584,240030,32,4130});
    roundtrip<128>(Profile::reference,{308736,277350,32,4130});
    roundtrip<256>(Profile::compact,{432640,399102,64,8226});
    roundtrip<256>(Profile::reference,{514560,461254,64,8226});
    malformed(Profile::reference);
    malformed(Profile::compact);
    std::cout << "four-way OT tests passed\n";
}
