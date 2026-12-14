#include "batch.hpp"
#include "sender_profile.hpp"
#ifdef QROM_OT_BATCH_BLAKE3
#include "batch_blake3.hpp"
#else
#include "shake4.hpp"
#endif
#include "rows.hpp"
#include "compact_rows.hpp"

#include <algorithm>
#include <bit>
#include <cstring>
#include <stdexcept>
#include <string_view>
#if defined(__AVX2__)
#include <immintrin.h>
#endif
#if defined(__PCLMUL__)
#include <wmmintrin.h>
#endif
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>

namespace qrom_ot::batch {
namespace {

constexpr unsigned slack = 41, interactive_checks = 1989;
using rows::Key;
using rows::Label;
using Address = std::array<Byte, 72>;
using Digest = std::array<Byte, 52>;
template<bool Soft> struct Wire {
    using Packed=std::conditional_t<Soft,rows::compact::Packed,rows::Packed>;
    using TailOffsets=std::conditional_t<Soft,rows::compact::TailOffsets,rows::TailOffsets>;
    static constexpr unsigned q=Soft ? rows::compact::q : rows::modulus;
    static constexpr std::size_t key_bytes=Soft ? 2549 : sizeof(Key);
    static constexpr std::size_t first_row=key_bytes+2*sizeof(Address);
    static constexpr std::size_t offset_bytes=Soft ? 1052 : sizeof(TailOffsets);
};

template<unsigned outputs>
struct Dimensions {
    static_assert(outputs == 128 || outputs == 256);
    static constexpr unsigned raw = outputs + slack;
    static constexpr unsigned checks = outputs == 128 ? fs_checks : fs256_checks;
    static constexpr unsigned seed_bytes = 8 * (outputs / 64);
    static constexpr unsigned correction_bytes = seed_bytes + outputs / 8;
    static constexpr unsigned payload_bytes = sizeof(Label) + 2 * outputs * sizeof(Block);
};

template<bool Soft, unsigned outputs> struct PacketLayout : Wire<Soft> {
    using D = Dimensions<outputs>;
    static constexpr auto first_bytes = D::raw * Wire<Soft>::first_row;
    static constexpr auto body_bytes = sizeof(Label) + Wire<Soft>::offset_bytes +
                                       D::raw * sizeof(typename Wire<Soft>::Packed);
    static constexpr auto sizes = std::array<std::size_t,4>{
        first_bytes, body_bytes + (2 * D::checks + 7) / 8, D::correction_bytes, D::payload_bytes};
    static_assert(sizes == (outputs == 128 ? (Soft ? compact_fs_flight_bytes : fs_flight_bytes)
                                          : (Soft ? compact_fs256_flight_bytes : fs256_flight_bytes)));
    static_assert(outputs != 128 || body_bytes + (2*interactive_checks+7)/8 ==
                  (Soft ? compact_flight_bytes : flight_bytes)[3]);
};

constexpr char reference_domain[] = "qrom-ot/batch169/v1", compact_domain[] = "qrom-ot/batch169/v2";
constexpr char reference256_domain[] = "qrom-ot/batch297/v1", compact256_domain[] = "qrom-ot/batch297/v2";
static_assert(sizeof(reference_domain) == sizeof(compact_domain) &&
              sizeof(reference_domain) == sizeof(reference256_domain) &&
              sizeof(reference_domain) == sizeof(compact256_domain));

template<unsigned outputs> const char* domain(Profile profile) {
    if constexpr (outputs == 128) return profile == Profile::compact ? compact_domain : reference_domain;
    return profile == Profile::compact ? compact256_domain : reference256_domain;
}

void require(bool ok, const char* why) {
    if (!ok) throw std::invalid_argument(why);
}
void crypto(int result) {
    if (result != 1) throw std::runtime_error("OpenSSL operation failed");
}
void random_bytes(std::span<Byte> dst) {
    crypto(RAND_priv_bytes_ex(nullptr, dst.data(), dst.size(), 256));
}
template<std::size_t N> std::array<Byte,N> draw() {
    std::array<Byte,N> result;
    random_bytes(result);
    return result;
}
unsigned le16(const Byte* p) { return p[0] | (unsigned(p[1]) << 8); }
void put16(Byte* p, unsigned x) { p[0] = Byte(x); p[1] = Byte(x >> 8); }
std::uint64_t le64(const Byte* p) {
    std::uint64_t v = 0;
    for (unsigned i = 0; i < 8; ++i) v |= std::uint64_t(p[i]) << (8*i);
    return v;
}
unsigned bit(Input x, unsigned i) { return (x[i/8] >> (i%8)) & 1; }
void set_bit(std::span<Byte> x, unsigned i, unsigned b) {
    x[i/8] |= Byte(b << (i%8)); // output initialized to zero
}
template<std::size_t N>
std::array<Byte,N> add(std::array<Byte,N> a, const std::array<Byte,N>& b) {
    for (unsigned i = 0; i < N; ++i) a[i] ^= b[i];
    return a;
}
void masked_add(Label& a, const Label& b, unsigned flag) {
    const auto mask = Byte(0u - flag);
    for (unsigned i = 0; i < a.size(); ++i) a[i] ^= mask & b[i];
}
// Addresses have a fixed prefix, 32-byte session, NUL-terminated ASCII
// domain, and fixed-size fields within each domain.
class Xof {
    const Session& sid;
#ifndef QROM_OT_BATCH_BLAKE3
    std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx{EVP_MD_CTX_new(), EVP_MD_CTX_free};
    std::unique_ptr<EVP_MD, decltype(&EVP_MD_free)> shake{EVP_MD_fetch(nullptr, "SHAKE256", nullptr), EVP_MD_free};
#endif
public:
    const char* const prefix;
    explicit Xof(const Session& id, const char* batch_domain) : sid(id), prefix(batch_domain) {
#ifndef QROM_OT_BATCH_BLAKE3
        if (!ctx) throw std::bad_alloc();
        if (!shake) throw std::runtime_error("SHAKE256 provider unavailable");
#endif
    }
#ifdef QROM_OT_BATCH_BLAKE3
    blake3_hasher absorb(std::string_view domain, std::initializer_list<Input> args) const {
        blake3_hasher hash;
        blake3_hasher_init(&hash);
        const Byte nul=0;
        blake3_hasher_update(&hash,prefix,sizeof(reference_domain));
        blake3_hasher_update(&hash,sid.data(),sid.size());
        blake3_hasher_update(&hash,domain.data(),domain.size());
        blake3_hasher_update(&hash,&nul,1);
        for (auto arg:args) if (!arg.empty()) blake3_hasher_update(&hash,arg.data(),arg.size());
        return hash;
    }
#endif
    void operator()(std::string_view domain, std::initializer_list<Input> args,
                    std::span<Byte> out) {
#ifdef QROM_OT_BATCH_BLAKE3
        b3::finish(absorb(domain,args),out);
#else
        const Byte nul = 0;
        crypto(EVP_DigestInit_ex(ctx.get(), shake.get(), nullptr));
        crypto(EVP_DigestUpdate(ctx.get(), prefix, sizeof(reference_domain)));
        crypto(EVP_DigestUpdate(ctx.get(), sid.data(), sid.size()));
        crypto(EVP_DigestUpdate(ctx.get(), domain.data(), domain.size()));
        crypto(EVP_DigestUpdate(ctx.get(), &nul, 1));
        for (Input arg : args) crypto(EVP_DigestUpdate(ctx.get(), arg.data(), arg.size()));
        crypto(EVP_DigestFinalXOF(ctx.get(), out.data(), out.size()));
#endif
    }
};

// Append the prefix of accepted little-endian words that fits in dst.
// If fewer than capacity words are returned, the whole block was consumed.
template<bool Soft>
std::size_t accept_fields(Byte* dst, std::size_t capacity, Input block) {
    constexpr unsigned q=Wire<Soft>::q;
    constexpr unsigned limit=(65536/q)*q;
    std::size_t n=0, pos=0;
    while (pos < block.size() && n < capacity) {
#if defined(__AVX2__)
        if (!Soft && pos+32 <= block.size() && n+16 <= capacity) {
            const auto words = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(block.data()+pos));
            const auto excess = _mm256_subs_epu16(words, _mm256_set1_epi16(short(q-1)));
            if (_mm256_testz_si256(excess,excess)) {
                _mm256_storeu_si256(reinterpret_cast<__m256i*>(dst+2*n),words);
                n += 16;
                pos += 32;
                continue;
            }
        }
#endif
        const auto v = static_cast<std::uint16_t>(le16(block.data()+pos));
        if (v < limit) {
            const std::uint16_t field=Soft ? v%q : v;
            std::memcpy(dst+2*n,&field,sizeof(field));
            ++n;
        }
        pos += 2;
    }
    return n;
}

// Canonical rejection sampling, independently indexed XOF inputs so that
// retrying after a rejected field element never reuses an input.
template<bool Soft,class T>
T public_fields(Xof& hash, std::string_view domain, Input index = {}, Input address = {}) {
    T out;
    constexpr std::size_t count = sizeof(T) / sizeof(std::uint16_t);
    static_assert(sizeof(rows::Matrix) == 6 * 512 * 2 && sizeof(rows::HeadOffset) == 2 * 512 * 2 &&
                  sizeof(Key) == 3 * 512 * 2);
    auto* dst = reinterpret_cast<Byte*>(&out);
    std::array<Byte, 2048> buf;
    std::size_t produced = 0;
    for (std::uint32_t block = 0; produced < count; ++block) {
        if (block == UINT32_MAX) throw std::length_error("field stream exhausted");
        const std::array<Byte,4> ctr{Byte(block),Byte(block>>8),Byte(block>>16),Byte(block>>24)};
        // XOF outputs are prefix-consistent. On the last block, squeeze
        // only the part likely to be needed. If too many candidates are
        // rejected, resume at the same offset in that same full block.
        std::size_t len = std::min(buf.size(), 2 * ((count-produced)*(Soft ? 111u : 100u)/100+16));
        hash(domain, {index,address,ctr}, std::span(buf).first(len));
        produced += accept_fields<Soft>(dst+2*produced,count-produced,Input(buf).first(len));
        if (produced < count && len < buf.size()) {
            hash(domain, {index,address,ctr}, buf);
            produced += accept_fields<Soft>(dst+2*produced,count-produced,Input(buf).subspan(len));
        }
    }
    return out;
}
std::array<Byte,2> index16(unsigned i) { return {Byte(i),Byte(i>>8)}; }
std::array<Byte,3> row_branch(unsigned i, unsigned a) { return {Byte(i),Byte(i>>8),Byte(a)}; }
template<bool Soft>
rows::Matrix matrix(Xof& h, unsigned i) {
    return public_fields<Soft,rows::Matrix>(h, "A", index16(i));
}
template<bool Soft>
rows::HeadOffset head_offset(Xof& h) {
    return public_fields<Soft,rows::HeadOffset>(h, "DU");
}
template<bool Soft>
Key key_offset(Xof& h, unsigned i, unsigned a, const Address& z) {
    return public_fields<Soft,Key>(h, "F", row_branch(i,a), z);
}
Address inner(Xof& h, unsigned i, unsigned a, Input t, const Address& d) {
    Address result;
    h("H", {row_branch(i,a), t, d}, result);
    return result;
}
template<bool Soft>
void encode_key(Byte* dst, const Key& a, const Key& minus) {
    constexpr unsigned q=Wire<Soft>::q;
    if constexpr (Soft) {
        Key difference;
        for (unsigned k=0;k<3;++k) for (unsigned j=0;j<512;++j)
            difference[k][j]=(unsigned(a[k][j])+q-minus[k][j])%q;
        rows::compact::write_key(std::span<Byte,2549>(dst,2549),difference);
        return;
    }
    for (unsigned k = 0; k < 3; ++k) for (unsigned j = 0; j < 512; ++j) {
        put16(dst, (unsigned(a[k][j]) + q - minus[k][j]) % q);
        dst += 2;
    }
}
template<bool Soft>
Key parse_key(Input t) {
    if constexpr (Soft) return rows::compact::read_key(t.first<2549>());
    constexpr unsigned q=Wire<Soft>::q;
    Key k;
    std::size_t pos = 0;
    for (auto& p : k) for (auto& v : p) {
        v = static_cast<std::uint16_t>(le16(t.data()+pos));
        require(v < q, "noncanonical key coefficient");
        pos += 2;
    }
    return k;
}
template<std::size_t N> std::array<Byte,N> read_bytes(Input p, std::size_t pos) {
    std::array<Byte,N> v;
    std::memcpy(v.data(),p.data()+pos,N);
    return v;
}
template<bool Soft>
void add_base_key(Key& key, const Key& base) {
    constexpr unsigned q=Wire<Soft>::q;
    for (unsigned j=0; j<key.size(); ++j) for (unsigned l=0; l<key[j].size(); ++l) {
        const unsigned sum = unsigned(key[j][l])+base[j][l];
        key[j][l] = static_cast<std::uint16_t>(sum >= q ? sum-q : sum);
    }
}
template<bool Soft>
std::array<Key,2> recover_keys(Xof& h, unsigned i, Input row) {
    constexpr auto key_bytes=Wire<Soft>::key_bytes;
    Input t = row.first(key_bytes);
    Key k = [&] {
        QROM_SENDER_TIMER(key_decode);
        return parse_key<Soft>(t);
    }();
    std::array<Address,2> d{read_bytes<72>(row,key_bytes),read_bytes<72>(row,key_bytes+72)};
    std::array<Key,2> result;
    for (unsigned a = 0; a < 2; ++a) {
        Address z;
        {
            QROM_SENDER_TIMER(addresses);
            z = add(d[1-a],inner(h,i,a,t,d[a]));
        }
        {
            QROM_SENDER_TIMER(key_expansion);
            result[a] = key_offset<Soft>(h,i,a,z);
        }
        add_base_key<Soft>(result[a],k);
    }
    return result;
}

#if defined(__AVX2__) && !defined(QROM_OT_BATCH_BLAKE3)
constexpr std::size_t branch_prefix = sizeof(reference_domain) + sizeof(Session) + 2 + 3;
template<std::size_t N>
using Four = std::array<std::array<Byte,N>,4>;

template<std::size_t N>
void branch_headers(Four<N>& in, const Session& sid, unsigned row, char domain,const char* prefix) {
    for (unsigned k=0; k<4; ++k) {
        auto* p = in[k].data();
        std::memcpy(p,prefix,sizeof(reference_domain));
        p += sizeof(reference_domain);
        std::memcpy(p,sid.data(),sid.size());
        p += sid.size();
        p[0] = Byte(domain);
        p[1] = 0;
        put16(p+2,row+k/2);
        p[4] = Byte(k%2);
    }
}
template<std::size_t N, std::size_t M>
void digest_four(const Four<N>& in, Four<M>& out, std::size_t len=M) {
    detail::shake256x4({in[0].data(),in[1].data(),in[2].data(),in[3].data()},N,
                       {out[0].data(),out[1].data(),out[2].data(),out[3].data()},len);
}

using KeyPair = std::array<Key,2>;
template<bool Soft>
std::array<KeyPair,2> recover_two_rows(Xof& h, const Session& sid, unsigned i, Input rows) {
    constexpr auto key_bytes=Wire<Soft>::key_bytes,first_row=Wire<Soft>::first_row;
    const auto base=[&] {
        QROM_SENDER_TIMER(key_decode);
        return std::array<Key,2>{parse_key<Soft>(rows.first(key_bytes)),
                                 parse_key<Soft>(rows.subspan(first_row,key_bytes))};
    }();
    Four<sizeof(Address)> z;
    {
        QROM_SENDER_TIMER(addresses);
        Four<branch_prefix+key_bytes+sizeof(Address)> in;
        branch_headers(in,sid,i,'H',h.prefix);
        for (unsigned k=0; k<4; ++k) {
            const Byte* row = rows.data()+(k/2)*first_row;
            auto* data = in[k].data()+branch_prefix;
            std::memcpy(data,row,key_bytes);
            std::memcpy(data+key_bytes,row+key_bytes+(k%2)*sizeof(Address),sizeof(Address));
        }
        digest_four(in,z);
        for (unsigned k=0; k<4; ++k)
            z[k] = add(z[k],read_bytes<sizeof(Address)>(rows,(k/2)*first_row+key_bytes+(1-k%2)*sizeof(Address)));
    }
    std::array<KeyPair,2> result;
    {
        QROM_SENDER_TIMER(key_expansion);
        Four<branch_prefix+sizeof(Address)+4> in;
        branch_headers(in,sid,i,'F',h.prefix);
        for (unsigned k=0; k<4; ++k) std::memcpy(in[k].data()+branch_prefix,z[k].data(),z[k].size());
        constexpr unsigned count = sizeof(Key)/2;
        std::array<std::size_t,4> n{};
        Four<2048> block;
        // Each counter starts a fresh SHAKE. Eight rate blocks normally
        // finish the second counter for all lanes. A short lane replays
        // the scalar sampler, including the unread suffix of that counter.
        for (unsigned ctr=0; ctr<2; ++ctr) {
            for (auto& lane : in) {
                auto* p = lane.data()+branch_prefix+sizeof(Address);
                p[0] = Byte(ctr); p[1] = p[2] = p[3] = 0;
            }
            const std::size_t len = ctr == 0 ? 2048 : (Soft ? 11 : 8)*136;
            digest_four(in,block,len);
            for (unsigned k=0; k<4; ++k) {
                auto* dst = reinterpret_cast<Byte*>(&result[k/2][k%2]);
                n[k] += accept_fields<Soft>(dst+2*n[k],count-n[k],Input(block[k]).first(len));
            }
        }
        for (unsigned k=0; k<4; ++k) if (n[k] < count)
            result[k/2][k%2] = key_offset<Soft>(h,i+k/2,k%2,z[k]);
    }
    for (unsigned k=0; k<4; ++k) add_base_key<Soft>(result[k/2][k%2],base[k/2]);
    return result;
}
#endif

std::uint64_t times_x(std::uint64_t a) {
    return (a << 1) ^ ((0-(a >> 63)) & 0x1b);
}
// The check grids have at most 13-bit points. The unreduced product spills
// at most twelve bits and needs only one reduction modulo X^64+X^4+X^3+X+1.
std::uint64_t grid_mul(std::uint64_t a, unsigned t) {
#if defined(__PCLMUL__) && defined(__x86_64__)
    const auto v = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(t), 0);
    const std::uint64_t hi = _mm_cvtsi128_si64(_mm_srli_si128(v,8));
    return std::uint64_t(_mm_cvtsi128_si64(v)) ^ hi ^ (hi<<1) ^ (hi<<3) ^ (hi<<4);
#else
    std::uint64_t r = 0;
    for (; t; t >>= 1, a=times_x(a)) r ^= (0-std::uint64_t(t & 1)) & a;
    return r;
#endif
}
// A trace against the trace-dual input basis is a dot product with
// the *polynomial* coefficients of beta*t^k. Evaluate eight inputs
// at a time with the public-index subset tables used by bench_batch_maps.
template<unsigned checks, std::size_t raw>
std::vector<Label> check_labels(Xof& h, const Label& rho, const std::array<Label,raw>& labels) {
    std::array<Byte,8*checks> words;
    h("checks", {rho}, words);
    constexpr unsigned blocks = (raw+63)/64;
    static_assert(blocks == 3 || blocks == 5);
    std::array<std::array<std::uint64_t,blocks>,checks> masks;
    for (unsigned j=0;j<checks;++j) {
        auto b = le64(&words[8*j]);
        if (!b) b = 1;
        const auto t = j^(j>>1);
        const auto bt = grid_mul(b,t);
        const auto bt2 = grid_mul(bt,t);
        if constexpr (blocks == 3) {
            masks[j] = {b, bt, bt2};
        } else {
            const auto bt3 = grid_mul(bt2,t);
            masks[j] = {b, bt, bt2, bt3, grid_mul(bt3,t)};
        }
    }
    std::vector<Label> sums(checks);
    std::array<Label,256> table;
    table[0] = {};
    for (unsigned start=0; start<raw; start+=8) {
        const unsigned width = std::min(8u,unsigned(raw)-start);
        for (unsigned b=0; b<width; ++b)
            for (unsigned k=0; k<(1u<<b); ++k)
                table[k+(1u<<b)] = add(table[k],labels[start+b]);
        for (unsigned j=0;j<checks;++j) {
            const unsigned mask = (masks[j][start/64] >> (start%64)) & ((1u<<width)-1);
            sums[j] = add(sums[j],table[mask]);
        }
    }
    OPENSSL_cleanse(table.data(),sizeof(table));
    return sums;
}
template<unsigned outputs>
std::array<Label,outputs> out_labels(Input seed, const std::array<Label,outputs+slack>& labels) {
    std::array<Label,outputs> out;
    std::copy_n(labels.begin(),outputs,out.begin());
    for (unsigned block=0; block<outputs/64; ++block) {
        auto word = le64(seed.data()+8*block);
        for (unsigned j=0;j<64;++j,word=times_x(word)) {
            auto bits = word & ((std::uint64_t{1}<<slack)-1);
            while (bits) {
                const unsigned k = std::countr_zero(bits);
                out[64*block+j] = add(out[64*block+j], labels[outputs+k]);
                bits &= bits-1;
            }
        }
    }
    return out;
}
Label tweak(Xof& h, const Label& rho) {
    Label g;
    h("tweak", {rho}, g);
    g[0] &= 0xfe;
    return g;
}
// The tag and pad domains share the same fixed-length per-label suffix.
struct HashLabel {
    unsigned index, branch;
    Label label;
};
template<size_t bytes,class InputAt,class Consume>
void label_hashes(Xof& h,std::string_view domain,Input first,Input second,unsigned count,
                  InputAt input,Consume consume) {
#ifdef QROM_OT_B3_X8
    auto prefix=h.absorb(domain,{first,second});
    b3::labels<bytes>(prefix,count,[&](unsigned i,Byte* p) {
        const auto item=input(i);
        put16(p,item.index);
        p[2]=Byte(item.branch);
        std::memcpy(p+3,item.label.data(),item.label.size());
    },consume);
#else
    for (unsigned i=0;i<count;++i) {
        auto [j,v,x]=input(i);
        std::array<Byte,bytes> out;
        h(domain,{first,second,index16(j),std::array<Byte,1>{Byte(v)},x},out);
        consume(i,out);
    }
#endif
}
Label slot(Label x, unsigned v, const Label& delta) {
    masked_add(x,delta,v^(x[0]&1));
    return x;
}
template<bool Soft>
auto draw_offsets() {
    constexpr unsigned q=Wire<Soft>::q,limit=(65536/q)*q;
    typename Wire<Soft>::TailOffsets d;
    std::array<Byte,256> buf;
    std::size_t pos = buf.size();
    for (auto& tail : d) for (auto& v : tail) {
        do {
            if (pos == buf.size()) {random_bytes(buf); pos=0;}
            v = static_cast<std::uint16_t>(le16(buf.data()+pos));
            pos += 2;
        } while (v>=limit);
        if constexpr (Soft) v%=q;
    }
    return d;
}
enum class Phase { initial, third, fifth, final, closed };
void enter(Phase& phase, Phase expected) {
    const auto current = phase;
    phase = Phase::closed;
    require(current == expected, "unexpected batch OT flight");
}

template<unsigned outputs>
struct ReceiveState {
    using D = Dimensions<outputs>;
    using Choices = std::array<Byte,outputs/8>;
    using Outputs = std::array<Block,outputs>;
    static constexpr unsigned raw = D::raw;
    Packet start_fs();
    Packet start();
    Packet challenge(Input digest);
    Packet correct(Input opening, const Choices&);
    Outputs finish(Input payload);
    template<bool Soft> Packet start_impl();
    template<bool Soft,bool FS> Packet correct_impl(Input, const Choices&);

    Session sid;
    Profile profile;
    Phase phase = Phase::initial;
    std::array<rows::Secret,raw> secrets{};
    std::array<Byte,raw> choices{};
    bool fiat_shamir=false;
    Digest digest{};
    Label rho{};
    std::array<Label,outputs> mixed{};
    Choices selected{}, correction{};
    ReceiveState(const Session& id, Profile p) : sid(id),profile(p) {}
    ~ReceiveState() { OPENSSL_cleanse(this,sizeof(*this)); }
};
template<unsigned outputs>
struct SendState {
    using D = Dimensions<outputs>;
    using Messages = std::array<std::array<Block,2>,outputs>;
    static constexpr unsigned raw = D::raw;
    Packet respond(Input first);
    Packet commit(Input first);
    Packet open(Input challenge);
    Packet deliver(Input correction, const Messages&);
    template<unsigned checks> Packet open_impl(Input);
    template<bool Soft> Packet commit_impl(Input);

    Session sid;
    Profile profile;
    Phase phase = Phase::initial;
    Packet body;
    std::array<Label,raw> labels{};
    Label delta{}, eta{};
    SendState(const Session& id, Profile p) : sid(id),profile(p) {}
    ~SendState() {
        OPENSSL_cleanse(&labels,sizeof(labels));
        OPENSSL_cleanse(&delta,sizeof(delta));
    }
};
template<unsigned outputs>
Packet ReceiveState<outputs>::start_fs() {
    auto packet=start();
    auto& s=*this;
    Xof h(s.sid,domain<outputs>(s.profile));
    h("fs-first",{packet},s.digest);
    s.fiat_shamir=true;
    s.phase=Phase::fifth;
    return packet;
}
template<unsigned outputs>
Packet ReceiveState<outputs>::start() {
    if (profile==Profile::compact) return start_impl<true>();
    return start_impl<false>();
}

template<unsigned outputs>
template<bool Soft>
Packet ReceiveState<outputs>::start_impl() {
    constexpr auto key_bytes=Wire<Soft>::key_bytes,first_row=Wire<Soft>::first_row;
    auto& s = *this;
    enter(s.phase,Phase::initial);
    Xof h(s.sid,domain<outputs>(s.profile));
    Packet packet(PacketLayout<Soft,outputs>::first_bytes);
    random_bytes(s.choices);
    for (unsigned i=0;i<raw;++i) {
        unsigned a = s.choices[i] &= 1;
        Byte* dst = packet.data()+i*first_row;
        const auto public_matrix=matrix<Soft>(h,i);
        const Key chosen = [&] {
            if constexpr (Soft) return rows::compact::keygen(public_matrix,s.secrets[i]);
            else return rows::keygen(public_matrix,s.secrets[i]);
        }();
        const Address z = draw<72>();
        encode_key<Soft>(dst,chosen,key_offset<Soft>(h,i,a,z));
        std::array<Address,2> d;
        d[a] = draw<72>();
        d[1-a] = add(z,inner(h,i,a,{dst,key_bytes},d[a]));
        std::memcpy(dst+key_bytes,d.data(),sizeof(d));
    }
    s.phase = Phase::third;
    return packet;
}
template<unsigned outputs>
Packet SendState<outputs>::respond(Input first) {
    auto digest=commit(first);
    Xof h(sid,domain<outputs>(profile));
    Digest first_hash;
    Label rho;
    {
        QROM_SENDER_TIMER(transcript);
        h("fs-first",{first},first_hash);
        h("fs-challenge",{first_hash,digest},rho);
    }
    return open_impl<D::checks>(rho);
}
template<unsigned outputs>
Packet SendState<outputs>::commit(Input first) {
    if (profile==Profile::compact) return commit_impl<true>(first);
    return commit_impl<false>(first);
}

template<unsigned outputs>
template<bool Soft>
Packet SendState<outputs>::commit_impl(Input first) {
    constexpr auto first_row=Wire<Soft>::first_row,body_bytes=PacketLayout<Soft,outputs>::body_bytes;
    auto& s = *this;
    enter(s.phase,Phase::initial);
    require(first.size()==PacketLayout<Soft,outputs>::first_bytes,"wrong key packet length");
    Xof h(s.sid,domain<outputs>(s.profile));
    const auto du = head_offset<Soft>(h);
    const auto offsets = draw_offsets<Soft>();
    s.eta = draw<34>();
    s.delta = draw<34>();
    s.delta[0] |= 1;
    s.body.resize(body_bytes);
    std::copy(s.eta.begin(),s.eta.end(),s.body.begin());
    std::size_t pos = sizeof(Label);
    if constexpr (Soft) {
        rows::compact::write_offsets(std::span<Byte,1052>(s.body.data()+sizeof(Label),1052),offsets);
        pos+=1052;
    } else for (const auto& d : offsets) for (auto v : d) {
        put16(s.body.data()+pos,v);
        pos += 2;
    }
    random_bytes({reinterpret_cast<Byte*>(s.labels.data()),sizeof(s.labels)});
    auto encrypt_row = [&](unsigned i, const std::array<Key,2>& keys) {
        auto public_matrix = [&] {
            QROM_SENDER_TIMER(matrices);
            return matrix<Soft>(h,i);
        }();
        auto packed = [&] {
            QROM_SENDER_TIMER(encryption);
            const std::array pair{s.labels[i],add(s.labels[i],s.delta)};
            if constexpr (Soft) return rows::compact::encrypt(public_matrix,keys,du,offsets,pair);
            else return rows::encrypt(public_matrix,keys,du,offsets,pair);
        }();
        std::memcpy(s.body.data()+pos,packed.data(),packed.size());
        pos += packed.size();
    };
    unsigned i = 0;
#if defined(__AVX2__) && !defined(QROM_OT_BATCH_BLAKE3)
    for (; i+1 < raw; i+=2) {
        auto keys = [&] {
            QROM_SENDER_TIMER(keys);
            return recover_two_rows<Soft>(h,s.sid,i,first.subspan(i*first_row,2*first_row));
        }();
        encrypt_row(i,keys[0]);
        encrypt_row(i+1,keys[1]);
    }
#endif
    for (; i<raw; ++i) {
        auto keys = [&] {
            QROM_SENDER_TIMER(keys);
            return recover_keys<Soft>(h,i,first.subspan(i*first_row,first_row));
        }();
        encrypt_row(i,keys);
    }
    Packet digest(sizeof(Digest));
    {
        QROM_SENDER_TIMER(transcript);
        h("bind",{s.body},digest);
    }
    s.phase = Phase::third;
    return digest;
}
template<unsigned outputs>
Packet ReceiveState<outputs>::challenge(Input digest) {
    auto& s = *this;
    enter(s.phase,Phase::third);
    require(digest.size()==s.digest.size(),"wrong digest length");
    std::copy(digest.begin(),digest.end(),s.digest.begin());
    s.rho = draw<34>();
    s.phase = Phase::fifth;
    return {s.rho.begin(),s.rho.end()};
}
template<unsigned outputs>
Packet SendState<outputs>::open(Input challenge) {
    return open_impl<interactive_checks>(challenge);
}
template<unsigned outputs>
template<unsigned checks>
Packet SendState<outputs>::open_impl(Input challenge) {
    auto& s = *this;
    enter(s.phase,Phase::third);
    require(challenge.size()==sizeof(Label),"wrong challenge length");
    const auto rho = read_bytes<34>(challenge,0);
    Xof h(s.sid,domain<outputs>(s.profile));
    s.delta = add(s.delta,tweak(h,rho));
    auto sums = [&] {
        QROM_SENDER_TIMER(check_maps);
        return check_labels<checks>(h,rho,s.labels);
    }();
    auto packet = std::move(s.body);
    const auto body_bytes=packet.size();
    packet.resize(body_bytes+(2*checks+7)/8);
    auto tags = std::span<Byte>(packet).subspan(body_bytes);
    QROM_SENDER_TIMER(check_tags);
    label_hashes<1>(h,"bit",s.eta,rho,2*checks,[&](unsigned i) {
        return HashLabel{i/2,i%2,slot(sums[i/2],i%2,s.delta)};
    },[&](unsigned i,const auto& digest) { set_bit(tags,i,digest[0]&1); });
    s.phase = Phase::fifth;
    return packet;
}
template<unsigned outputs>
Packet ReceiveState<outputs>::correct(Input opening, const Choices& choices) {
    if constexpr (outputs == 128) {
        if (!fiat_shamir) {
            if (profile==Profile::compact) return correct_impl<true,false>(opening,choices);
            return correct_impl<false,false>(opening,choices);
        }
    }
    if (profile==Profile::compact) return correct_impl<true,true>(opening,choices);
    return correct_impl<false,true>(opening,choices);
}

template<unsigned outputs>
template<bool Soft,bool FS>
Packet ReceiveState<outputs>::correct_impl(Input opening, const Choices& choices) {
    constexpr unsigned checks=FS ? D::checks : interactive_checks;
    constexpr auto body_bytes=PacketLayout<Soft,outputs>::body_bytes;
    auto& s = *this;
    enter(s.phase,Phase::fifth);
    require(opening.size()==body_bytes+(2*checks+7)/8,"wrong opening length");
    Xof h(s.sid,domain<outputs>(s.profile));
    Digest digest;
    h("bind",{opening.first(body_bytes)},digest);
    if constexpr (FS)
        h("fs-challenge",{s.digest,digest},s.rho);
    else
        require(CRYPTO_memcmp(digest.data(),s.digest.data(),digest.size())==0,"wrong packet opening");
    Input tags = opening.subspan(body_bytes);
    if constexpr ((2*checks)%8) require((tags.back() >> ((2*checks)%8))==0,"noncanonical tag padding");
    const auto eta = read_bytes<34>(opening,0);
    typename Wire<Soft>::TailOffsets offsets;
    std::size_t pos = sizeof(Label);
    if constexpr (Soft) {
        offsets=rows::compact::read_offsets(opening.subspan<sizeof(Label),1052>());
        pos+=1052;
    } else for (auto& d : offsets) for (auto& v : d) {
        v = static_cast<std::uint16_t>(le16(opening.data()+pos));
        require(v<Wire<Soft>::q,"noncanonical tail offset");
        pos += 2;
    }
    const auto du = head_offset<Soft>(h);
    const auto gamma = tweak(h,s.rho);
    std::array<Label,raw> labels;
    for (unsigned i=0;i<raw;++i) {
        auto packed = read_bytes<sizeof(typename Wire<Soft>::Packed)>(opening,pos);
        // decrypt validates the *whole* packed integer before selecting a tail.
        if constexpr (Soft) labels[i]=rows::compact::decrypt(s.secrets[i],s.choices[i],du,offsets,packed);
        else labels[i]=rows::decrypt(s.secrets[i],s.choices[i],du,offsets,packed);
        masked_add(labels[i],gamma,s.choices[i]);
        pos += packed.size();
    }
    auto sums = check_labels<checks>(h,s.rho,labels);
    unsigned mismatch = 0;
    label_hashes<1>(h,"bit",eta,s.rho,checks,[&](unsigned j) {
        return HashLabel{j,sums[j][0]&1u,sums[j]};
    },[&](unsigned j,const auto& digest) {
        mismatch |= bit(tags,2*j+(sums[j][0]&1)) ^ (digest[0]&1);
    });
    require(mismatch==0,"label consistency check failed");
    Packet correction(D::correction_bytes);
    random_bytes(std::span<Byte>(correction).first(D::seed_bytes));
    s.mixed = out_labels<outputs>(Input(correction).first(D::seed_bytes),labels);
    s.selected = choices;
    s.correction = choices;
    for (unsigned j=0;j<outputs;++j)
        s.correction[j/8] ^= Byte((s.mixed[j][0]&1)<<(j%8));
    std::copy(s.correction.begin(),s.correction.end(),correction.begin()+D::seed_bytes);
    s.phase = Phase::final;
    return correction;
}
template<unsigned outputs>
Packet SendState<outputs>::deliver(Input correction, const Messages& messages) {
    auto& s = *this;
    enter(s.phase,Phase::fifth);
    require(correction.size()==D::correction_bytes,"wrong correction length");
    Xof h(s.sid,domain<outputs>(s.profile));
    auto mixed = out_labels<outputs>(correction.first(D::seed_bytes),s.labels);
    Packet payload(D::payload_bytes);
    auto salt = std::span<Byte>(payload).first(34);
    random_bytes(salt);
    QROM_SENDER_TIMER(pads);
    label_hashes<16>(h,"out",salt,{},2*outputs,[&](unsigned i) {
        unsigned j=i/2, v=(i%2)^bit(correction.subspan(D::seed_bytes),j);
        return HashLabel{j,v,slot(mixed[j],v,s.delta)};
    },[&](unsigned i,const Block& pad) {
        auto y=add(messages[i/2][i%2],pad);
        std::memcpy(payload.data()+34+16*i,y.data(),16);
    });
    return payload;
}
template<unsigned outputs>
auto ReceiveState<outputs>::finish(Input payload) -> Outputs {
    auto& s = *this;
    enter(s.phase,Phase::final);
    require(payload.size()==D::payload_bytes,"wrong payload length");
    Xof h(s.sid,domain<outputs>(s.profile));
    Outputs result;
    label_hashes<16>(h,"out",payload.first(34),{},outputs,[&](unsigned j) {
        return HashLabel{j,bit(s.selected,j)^bit(s.correction,j),s.mixed[j]};
    },[&](unsigned j,const Block& pad) {
        auto y=read_bytes<16>(payload,34+16*(2*j+bit(s.selected,j)));
        result[j]=add(y,pad);
    });
    return result;
}

} // namespace

struct Receiver::State : ReceiveState<128> { using ReceiveState::ReceiveState; };
Receiver::Receiver(const Session& sid, Profile profile) : state_(std::make_unique<State>(sid,profile)) {}
Receiver::~Receiver() = default;
struct Sender::State : SendState<128> { using SendState::SendState; };
Sender::Sender(const Session& sid, Profile profile) : state_(std::make_unique<State>(sid,profile)) {}
Sender::~Sender() = default;
Packet Receiver::start_fs() { return state_->start_fs(); }
Packet Sender::respond(Input first) { return state_->respond(first); }
Packet Receiver::correct(Input opening, const Choices& choices) { return state_->correct(opening,choices); }
Packet Sender::deliver(Input correction, const Messages& messages) { return state_->deliver(correction,messages); }
Outputs Receiver::finish(Input payload) { return state_->finish(payload); }
Packet Receiver::start() { return state_->start(); }
Packet Receiver::challenge(Input digest) { return state_->challenge(digest); }
Packet Sender::commit(Input first) { return state_->commit(first); }
Packet Sender::open(Input challenge) { return state_->open(challenge); }

struct Receiver256::State : ReceiveState<256> { using ReceiveState::ReceiveState; };
Receiver256::Receiver256(const Session& sid, Profile profile) : state_(std::make_unique<State>(sid,profile)) {}
Receiver256::~Receiver256() = default;
struct Sender256::State : SendState<256> { using SendState::SendState; };
Sender256::Sender256(const Session& sid, Profile profile) : state_(std::make_unique<State>(sid,profile)) {}
Sender256::~Sender256() = default;
Packet Receiver256::start_fs() { return state_->start_fs(); }
Packet Sender256::respond(Input first) { return state_->respond(first); }
Packet Receiver256::correct(Input opening, const Choices256& choices) { return state_->correct(opening,choices); }
Packet Sender256::deliver(Input correction, const Messages256& messages) { return state_->deliver(correction,messages); }
Outputs256 Receiver256::finish(Input payload) { return state_->finish(payload); }

} // namespace qrom_ot::batch
