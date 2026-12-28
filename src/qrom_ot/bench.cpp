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
#include <type_traits>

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

struct BatchTiming {
    std::size_t sender_bytes = 0, receiver_bytes = 0;
    double sender_ms = 0, receiver_ms = 0;

    void add(const BatchTiming& other) {
        sender_bytes += other.sender_bytes;
        receiver_bytes += other.receiver_bytes;
        sender_ms += other.sender_ms;
        receiver_ms += other.receiver_ms;
    }
};

// Match batch_trial's timing boundaries. Each endpoint pair has a fresh
// session and fresh protocol coins. Check every selected payload after timing.
template<class Sender, class Receiver, class Choices, class Messages, class... Options>
BatchTiming run_fs(const Choices& choice, const Messages& messages, Options... options) {
    batch::Session sid;
    randomize(sid);
    Sender sender(sid,options...);
    Receiver receiver(sid,options...);
    const auto t0=Clock::now();
    auto keys=receiver.start_fs();
    const auto t1=Clock::now();
    auto response=sender.respond(keys);
    const auto t2=Clock::now();
    auto correction=receiver.correct(response,choice);
    const auto t3=Clock::now();
    auto payload=sender.deliver(correction,messages);
    const auto t4=Clock::now();
    auto outputs=receiver.finish(payload);
    const auto t5=Clock::now();
    for (unsigned i=0;i<outputs.size();++i)
        if (outputs[i]!=messages[i][(choice[i/8]>>(i%8))&1])
            throw std::runtime_error("FS batch comparison produced incorrect output");
    return {response.size()+payload.size(),keys.size()+correction.size(),
            elapsed(t1,t2)+elapsed(t3,t4),elapsed(t0,t1)+elapsed(t2,t3)+elapsed(t4,t5)};
}

template<class Sender, class Receiver, class Choices, class Messages>
BatchTiming time_fs(batch::Profile profile, const Choices& choice, const Messages& messages) {
    return run_fs<Sender,Receiver>(choice,messages,profile);
}

template<unsigned N>
void compare_eight(unsigned trials) {
    // Rotate all six orderings, keeping the application inputs fixed per trial.
    constexpr unsigned order[6][3]={{0,1,2},{1,2,0},{2,0,1},{2,1,0},{1,0,2},{0,2,1}};
    constexpr const char* names[]={"compact","reference","one-head"};
    for (std::uint64_t trial=0;trial<std::uint64_t(trials)+3;++trial) {
        std::array<std::array<batch::Block,2>,N> messages;
        std::array<batch::Byte,N/8> choices;
        randomize(messages);
        randomize(choices);
        for (unsigned which:order[trial%6]) {
            const auto v=which==2
                ? run_fs<batch::eight_way::Sender<N>,batch::eight_way::Receiver<N>>(choices,messages)
                : run_fs<batch::four_way::Sender<N>,batch::four_way::Receiver<N>>(
                    choices,messages,which ? batch::Profile::reference : batch::Profile::compact);
            if (trial>=3)
                std::cout << trial-3 << ',' << names[which] << ',' << N << ',' << (which==2 ? 8 : 4)
                          << ',' << v.sender_bytes << ',' << v.receiver_bytes << ',' << v.sender_ms
                          << ',' << v.receiver_ms << ',' << v.sender_ms+v.receiver_ms << '\n';
        }
    }
}

void compare_fs(unsigned trials) {
    std::cout << "trial,profile,layout,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms\n";
    for (std::uint64_t run=0;run<std::uint64_t(trials)+2;++run) {
        batch::Messages256 messages;
        batch::Choices256 choices;
        randomize(messages);
        randomize(choices);
        std::array<batch::Messages,2> split_messages;
        std::array<batch::Choices,2> split_choices;
        for (unsigned h=0;h<2;++h) {
            std::copy_n(messages.begin()+h*128,128,split_messages[h].begin());
            std::copy_n(choices.begin()+h*16,16,split_choices[h].begin());
        }
        for (unsigned p=0;p<2;++p) {
            const bool compact=(p^(run&1))==0;
            const auto profile=compact ? batch::Profile::compact : batch::Profile::reference;
            for (unsigned order=0;order<2;++order) {
                const bool large=((order+(run/2)+unsigned(compact))%2)==0;
                BatchTiming v;
                if (large) {
                    v=time_fs<batch::Sender256,batch::Receiver256>(profile,choices,messages);
                } else {
                    for (unsigned h=0;h<2;++h)
                        v.add(time_fs<batch::Sender,batch::Receiver>(profile,split_choices[h],split_messages[h]));
                }
                if (run>=2)
                    std::cout << run-2 << ',' << (compact ? "compact" : "reference") << ','
                              << (large ? "1x256" : "2x128") << ',' << v.sender_bytes << ','
                              << v.receiver_bytes << ',' << v.sender_ms << ',' << v.receiver_ms
                              << ',' << v.sender_ms+v.receiver_ms << '\n';
            }
        }
    }
}

template<unsigned N>
void compare_branches(unsigned trials) {
    using BinarySender = std::conditional_t<N==128,batch::Sender,batch::Sender256>;
    using BinaryReceiver = std::conditional_t<N==128,batch::Receiver,batch::Receiver256>;
    for (std::uint64_t run=0;run<std::uint64_t(trials)+2;++run) {
        std::array<std::array<batch::Block,2>,N> messages;
        std::array<batch::Byte,N/8> choices;
        randomize(messages);
        randomize(choices);
        for (unsigned p=0;p<2;++p) {
            const bool compact=(p^(run&1))==0;
            const auto profile=compact ? batch::Profile::compact : batch::Profile::reference;
            for (unsigned order=0;order<2;++order) {
                const bool paired=((order+run+unsigned(compact))%2)==0;
                const auto v=paired
                    ? time_fs<batch::four_way::Sender<N>,batch::four_way::Receiver<N>>(profile,choices,messages)
                    : time_fs<BinarySender,BinaryReceiver>(profile,choices,messages);
                if (run>=2)
                    std::cout << run-2 << ',' << (compact ? "compact" : "reference") << ',' << N
                              << ',' << (paired ? 4 : 2) << ',' << v.sender_bytes << ',' << v.receiver_bytes
                              << ',' << v.sender_ms << ',' << v.receiver_ms << ','
                              << v.sender_ms+v.receiver_ms << '\n';
            }
        }
    }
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
        if (argc!=3) throw std::invalid_argument("usage: qrom_ot_bench batch[-compact][-interactive]|compare-fs|compare-branches|compare-eight|pvw TRIALS");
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
        } else if (scheme=="compare-eight" && !interactive) {
            std::cout << "trial,profile,ots,branches,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms\n";
            compare_eight<128>(trials);
            compare_eight<256>(trials);
        } else if (scheme=="compare-branches" && !interactive) {
            std::cout << "trial,profile,ots,branches,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms\n";
            compare_branches<128>(trials);
            compare_branches<256>(trials);
        } else if (scheme=="compare-fs" && !interactive) {
            compare_fs(trials);
        } else if (scheme=="pvw" && !interactive) {
            std::cout << "trial,crs_bytes,sender_bytes,receiver_bytes,crs_ms,sender_ms,receiver_ms\n";
            for (unsigned i=0;i<trials;++i) pvw_trial(i);
        } else throw std::invalid_argument("unknown scheme");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return EXIT_FAILURE;
    }
}
