#include "../batch.hpp"
#include "../shake4.hpp"

#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <openssl/evp.h>
#ifdef QROM_OT_BATCH_BLAKE3
#include "../batch_blake3.hpp"
#endif
#include <openssl/rand.h>

namespace {
using namespace qrom_ot::batch;
void check(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}
#if defined(__AVX2__)
void test_parallel_shake() {
    auto ctx = std::unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)>(EVP_MD_CTX_new(),EVP_MD_CTX_free);
    check(bool(ctx),"EVP context allocation");
    for (unsigned size : {0u,1u,132u,133u,135u,136u,137u,272u,3201u}) {
        std::array<Packet,4> in;
        for (unsigned k=0; k<4; ++k) {
            in[k].resize(size);
            for (unsigned j=0; j<size; ++j) in[k][j]=Byte(31*j+17*k+j/256);
        }
        for (unsigned width : {1u,7u,8u,31u,32u,72u,135u,136u,137u,1088u,2048u}) {
            std::array<Packet,4> out;
            for (auto& lane : out) lane.resize(width);
            qrom_ot::detail::shake256x4({in[0].data(),in[1].data(),in[2].data(),in[3].data()},size,
                                        {out[0].data(),out[1].data(),out[2].data(),out[3].data()},width);
            for (unsigned k=0; k<4; ++k) {
                Packet expected(width);
                check(EVP_DigestInit_ex(ctx.get(),EVP_shake256(),nullptr)==1 &&
                      EVP_DigestUpdate(ctx.get(),in[k].data(),size)==1 &&
                      EVP_DigestFinalXOF(ctx.get(),expected.data(),width)==1,"OpenSSL SHAKE256 failed");
                check(out[k]==expected,"parallel SHAKE256 differs from OpenSSL");
            }
        }
    }
}
#endif
#ifdef QROM_OT_B3_X8
void test_blake3_lanes() {
    std::array<Byte,2049> msg{};
    for (unsigned i=0;i<msg.size();++i) msg[i]=Byte(i*31+i/251);
    for (unsigned len : {0,1,63,64,65,127,128,1023,1024,1025,2049}) {
        blake3_hasher h;
        blake3_hasher_init(&h);
        blake3_hasher_update(&h,msg.data(),len);
        for (unsigned n : {1,511,512,513,2049}) {
            Packet expected(n), actual(n);
            blake3_hasher_finalize(&h,expected.data(),n);
            b3::finish(h,actual);
            check(actual==expected,"BLAKE3 XOF disagrees with reference");
        }
    }
    for (unsigned len : {0,27,28,63,64,65,91,92,128}) {
        blake3_hasher h;
        blake3_hasher_init(&h);
        blake3_hasher_update(&h,msg.data(),len);
        for (unsigned count=1;count<=17;++count) {
            unsigned seen=0;
            b3::labels<16>(h,count,[&](unsigned i,Byte* p) {
                std::copy_n(msg.data()+i,37,p);
            },[&](unsigned i,const Block& got) {
                Block expected;
                auto ref=h;
                blake3_hasher_update(&ref,msg.data()+i,37);
                blake3_hasher_finalize(&ref,expected.data(),expected.size());
                check(i==seen++ && got==expected,"BLAKE3 label disagrees with reference");
            });
            check(seen==count,"BLAKE3 lane count");
        }
    }
}
#endif
template<class Callable>
void rejected(Callable&& f) {
    try { f(); }
    catch (const std::invalid_argument&) { return; }
    throw std::runtime_error("invalid flight accepted");
}
Session session() {
    Session id;
    check(RAND_bytes(id.data(),id.size())==1,"randomness failure");
    return id;
}
template<class MessagePairs=Messages>
MessagePairs fixture() {
    MessagePairs m;
    for (unsigned j=0; j<m.size(); ++j) for (unsigned b=0;b<2;++b)
        for (unsigned k=0;k<16;++k) m[j][b][k]=Byte(31*j+137*b+11*k);
    return m;
}
void exchange(Choices choices,Profile profile=Profile::reference) {
    auto id=session();
    Receiver receiver(id,profile);
    Sender sender(id,profile);
    auto m=fixture();
    auto one=receiver.start();
    auto two=sender.commit(one);
    auto three=receiver.challenge(two);
    auto four=sender.open(three);
    auto five=receiver.correct(four,choices);
    auto six=sender.deliver(five,m);
    auto out=receiver.finish(six);
    check(std::array{one.size(),two.size(),three.size(),four.size(),five.size(),six.size()}==(profile==Profile::compact ? compact_flight_bytes : flight_bytes),
          "flight lengths differ from specification");
    for (unsigned j=0;j<128;++j)
        check(out[j]==m[j][(choices[j/8]>>(j%8))&1],"incorrect transfer");
    rejected([&]{sender.deliver(five,m);});
    rejected([&]{receiver.finish(six);});
}
template<bool Wide=false>
void fs_exchange(Profile profile,bool tamper) {
    auto id=session();
    std::conditional_t<Wide,Sender256,Sender> sender(id,profile);
    std::conditional_t<Wide,Receiver256,Receiver> receiver(id,profile);
    std::conditional_t<Wide,Choices256,Choices> choices{};
    for (unsigned i=0;i<choices.size();++i) choices[i]=Byte(i*37+43);
    auto first=receiver.start_fs();
    auto response=sender.respond(first);
    if (tamper) {
        response.back()^=0xc0; // invert both branches of the last check
        rejected([&]{receiver.correct(response,choices);});
        rejected([&]{receiver.correct(response,choices);});
        return;
    }
    auto correction=receiver.correct(response,choices);
    auto messages=fixture<std::conditional_t<Wide,Messages256,Messages>>();
    auto payload=sender.deliver(correction,messages);
    auto out=receiver.finish(payload);
    check(std::array{first.size(),response.size(),correction.size(),payload.size()}==
        (profile==Profile::compact ? (Wide ? compact_fs256_flight_bytes : compact_fs_flight_bytes)
                                     : (Wide ? fs256_flight_bytes : fs_flight_bytes)),"FS packet sizes");
    for (unsigned j=0;j<out.size();++j)
        check(out[j]==messages[j][(choices[j/8]>>(j%8))&1],"incorrect FS transfer");
}
void bad_tags(bool padding) {
    auto id=session();
    Receiver r(id);
    Sender s(id);
    auto p=s.open(r.challenge(s.commit(r.start())));
    if (padding) p.back() |= 0x80; else p[p.size()-498] ^= 3; // both slots of check zero
    rejected([&]{r.correct(p,{});});
    rejected([&]{r.correct(p,{});});
}
void bad_opening() {
    auto id=session();
    Receiver r(id);
    Sender s(id);
    auto p=s.open(r.challenge(s.commit(r.start())));
    p[0] ^= 1;
    rejected([&]{r.correct(p,{});});
}
// Simulate a sender committing to an invalid but correctly sized packet.
// Keep the digest valid to exercise field/row decoding independently of binding.
void malformed_committed(bool bad_field,Profile profile=Profile::reference) {
    auto id=session();
    Receiver r(id,profile);
    r.start();
    const bool compact=profile==Profile::compact;
    Packet p(compact ? compact_flight_bytes[3] : flight_bytes[3],0);
    if (bad_field) std::fill_n(p.begin()+34,compact ? 1052 : 2,0xff);
    else std::fill_n(p.begin()+34+(compact ? 1052 : 1124),compact ? 1104 : 1298,0xff);
    const std::size_t body_size=p.size()-498;
    std::string prefix(compact ? "qrom-ot/batch169/v2" : "qrom-ot/batch169/v1");
    prefix.push_back('\0');
    prefix.append(reinterpret_cast<const char*>(id.data()),id.size());
    prefix.append("bind",5);
    prefix.append(reinterpret_cast<const char*>(p.data()),body_size);
    Packet h(52);
#ifdef QROM_OT_BATCH_BLAKE3
    blake3_hasher hash;
    blake3_hasher_init(&hash);
    blake3_hasher_update(&hash,prefix.data(),prefix.size());
    blake3_hasher_finalize(&hash,h.data(),h.size());
#else
    EVP_MD_CTX* ctx=EVP_MD_CTX_new();
    check(ctx && EVP_DigestInit_ex(ctx,EVP_shake256(),nullptr)==1 &&
          EVP_DigestUpdate(ctx,prefix.data(),prefix.size())==1 &&
          EVP_DigestFinalXOF(ctx,h.data(),h.size())==1,"SHAKE failure");
    EVP_MD_CTX_free(ctx);
#endif
    r.challenge(h);
    try { r.correct(p,{}); }
    catch (const std::invalid_argument& err) {
        check(std::string(err.what())!="wrong packet opening","test packet not bound to digest");
        return;
    }
    throw std::runtime_error("accepted invalid committed packet");
}
} // namespace

int main() {
    try {
#ifdef QROM_OT_B3_X8
        test_blake3_lanes();
#endif
        for (auto profile : {Profile::reference,Profile::compact}) {
            fs_exchange(profile,false);
            fs_exchange(profile,true);
            fs_exchange<true>(profile,false);
            fs_exchange<true>(profile,true);
        }
        Choices compact_choices{};
        for (unsigned j=0;j<16;++j) compact_choices[j]=Byte(5+71*j);
        exchange(compact_choices,Profile::compact);
#if defined(__AVX2__)
        test_parallel_shake();
#endif
        Choices c{};
        exchange(c);
        c.fill(0xff);
        exchange(c);
        for (unsigned i=0;i<c.size();++i) c[i]=Byte(i*73+19);
        exchange(c);
        bad_opening();
        bad_tags(false);
        bad_tags(true);
        malformed_committed(true);
        malformed_committed(false);
        malformed_committed(true,Profile::compact);
        malformed_committed(false,Profile::compact);
        {
            auto sid=session();
            Sender compact(sid,Profile::compact);
            Receiver ref(sid);
            auto wrong_profile=ref.start();
            rejected([&]{compact.commit(wrong_profile);});
            Sender compact_again(sid,Profile::compact);
            Packet malformed(compact_flight_bytes[0],0xff);
            rejected([&]{compact_again.commit(malformed);});
            rejected([&]{compact_again.commit(malformed);});
        }
        auto id=session();
        Receiver r(id);
        Sender s(id);
        auto f=r.start();
        f[0]=f[1]=0xff;
        rejected([&]{s.commit(f);});
        rejected([&]{s.commit(f);});
        rejected([&]{r.challenge({});});
        Receiver out_of_order(id);
        rejected([&]{out_of_order.finish({});});
        rejected([&]{out_of_order.start();});
        std::cout << "Batch OT protocol tests passed\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return EXIT_FAILURE;
    }
}
