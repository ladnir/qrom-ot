#include "batch.hpp"
#include "sender_profile.hpp"
#include "baseline_pvw.hpp"
#include <openssl/rand.h>
#include <algorithm>
#include <charconv>
#include <chrono>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string_view>

namespace {
using Clock = std::chrono::steady_clock;
using namespace qrom_ot;
double elapsed(Clock::time_point start, Clock::time_point end) {
    return std::chrono::duration<double,std::milli>(end-start).count();
}
template<class T>
void randomize(T& v) {
    if (RAND_bytes(reinterpret_cast<unsigned char*>(&v),sizeof(v))!=1)
        throw std::runtime_error("randomness failure");
}
void batch_trial(unsigned trial,batch::Profile profile,bool fs) {
    batch::Session sid;
    batch::Choices choice;
    batch::Messages messages;
    randomize(sid);
    randomize(choice);
    randomize(messages);
    batch::Sender s(sid,profile);
    batch::Receiver r(sid,profile);
    std::array<Clock::time_point,8> t;
#ifdef QROM_OT_SENDER_PROFILE
    sender_profile::times = {};
#endif
    t[0]=Clock::now();
    auto f1=fs ? r.start_fs() : r.start(); t[1]=Clock::now();
    batch::Packet f2,f3,f4;
    if (fs) {
        f4=s.respond(f1); t[2]=t[3]=t[4]=Clock::now();
    } else {
        f2=s.commit(f1); t[2]=Clock::now();
        f3=r.challenge(f2); t[3]=Clock::now();
        f4=s.open(f3); t[4]=Clock::now();
    }
    auto f5=r.correct(f4,choice); t[5]=Clock::now();
    auto f6=s.deliver(f5,messages); t[6]=Clock::now();
    auto out=r.finish(f6); t[7]=Clock::now();
    for (unsigned i=0;i<out.size();++i)
        if (out[i]!=messages[i][(choice[i/8]>>(i%8))&1])
            throw std::runtime_error("batch benchmark produced an incorrect output");
    std::cout << trial << ',' << f2.size()+f4.size()+f6.size() << ','
              << f1.size()+f3.size()+f5.size() << ','
              << elapsed(t[1],t[2])+elapsed(t[3],t[4])+elapsed(t[5],t[6]) << ','
              << elapsed(t[0],t[1])+elapsed(t[2],t[3])+elapsed(t[4],t[5])+elapsed(t[6],t[7])
              << ',' << elapsed(t.front(),t.back());
#ifdef QROM_OT_SENDER_PROFILE
    const auto& p = sender_profile::times;
    for (const auto duration : {p.matrices, p.keys, p.encryption, p.products, p.addresses, p.key_expansion,
                                p.transcript, p.check_maps, p.check_tags, p.pads, p.key_decode})
        std::cout << ',' << std::chrono::duration<double,std::milli>(duration).count();
#endif
    std::cout << '\n';
}

void pvw_trial(unsigned trial) {
    batch::Block m0,m1;
    randomize(m0);
    randomize(m1);
    bool choice = (trial % 2) != 0;
    const auto t0=Clock::now();
    auto crs=pvw::Crs::generate();
    const auto t1=Clock::now();
    pvw::Receiver r(crs,choice,m0.size());
    auto first=r.start();
    const auto t2=Clock::now();
    auto second=pvw::send(crs,first,{m0,m1});
    const auto t3=Clock::now();
    auto result=r.finish(second);
    const auto t4=Clock::now();
    const auto& selected=choice ? m1 : m0;
    if (!std::equal(result.begin(),result.end(),selected.begin(),selected.end()))
        throw std::runtime_error("PVW benchmark produced an incorrect output");
    std::cout << trial << ',' << crs.serialize().size() << ',' << second.size() << ','
              << first.size() << ',' << elapsed(t0,t1) << ',' << elapsed(t2,t3)
              << ',' << elapsed(t1,t2)+elapsed(t3,t4) << '\n';
}
}

int main(int argc, char** argv) {
    try {
        if (argc!=3) throw std::invalid_argument("usage: qrom_ot_bench batch[-compact][-interactive]|pvw TRIALS");
        unsigned trials;
        std::string_view arg(argv[2]);
        auto [end,error]=std::from_chars(arg.begin(),arg.end(),trials);
        if (error!=std::errc{} || end!=arg.end() || !trials)
            throw std::invalid_argument("trials must be a positive integer");
        std::cout << std::fixed << std::setprecision(3);
        std::string_view scheme(argv[1]);
        const bool interactive=scheme.ends_with("-interactive");
        if (interactive) scheme.remove_suffix(std::string_view("-interactive").size());
        if (scheme=="batch" || scheme=="batch-compact") {
            std::cout << "trial,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms";
#ifdef QROM_OT_SENDER_PROFILE
            std::cout << ",public_matrices_ms,recover_keys_ms,encryption_ms,poly_products_ms,address_hash_ms,key_expansion_ms,transcript_ms,check_maps_ms,check_tags_ms,pads_ms,key_decode_ms";
#endif
            std::cout << '\n';
            for (unsigned i=0;i<trials;++i) batch_trial(i,scheme=="batch" ? batch::Profile::reference : batch::Profile::compact,!interactive);
        } else if (scheme=="pvw" && !interactive) {
            std::cout << "trial,crs_bytes,sender_bytes,receiver_bytes,crs_ms,sender_ms,receiver_ms\n";
            for (unsigned i=0;i<trials;++i) pvw_trial(i);
        } else throw std::invalid_argument("unknown scheme");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return EXIT_FAILURE;
    }
}
