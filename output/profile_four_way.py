"""Time the two four-way OT implementations without modifying the library.

Linux x86-64. First build qrom_ot and bench_aesop as in src/qrom_ot/README.md.
Run: python3 output/profile_four_way.py /path/to/qrom-build 2 /path/to/kyber > profile.csv
All workloads run sequentially on the given logical CPU.
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
src = root / 'src/qrom_ot'
build = Path(sys.argv[1]).resolve()
cpu = int(sys.argv[2])
kyber = Path(sys.argv[3]).resolve() / 'avx2'
aesop = (src/'bench_aesop.cpp').read_text()
# Restrict instrumentation to the original code. Eight-way repeats several anchors.
batch, separator, eight_way = (src/'batch.cpp').read_text().partition('namespace eight_way {')

def insert(s, fragment, prefix='', suffix=''):
    if s.count(fragment) != 1:
        raise ValueError('expected a unique anchor: '+fragment)
    return s.replace(fragment, prefix+'\n'+fragment+'\n'+suffix)

# Mark the end of each interval. A profile row partitions a whole timed trial.
# Base = first n/2 groups. Extra = remaining 32. Protocol-wide work is separate.
common = r'''
#include <chrono>
#include <cstdio>
#include "batch.hpp"
namespace meter {
using Clock = std::chrono::steady_clock;
enum Field { Keygen, RAddress, SAddress, Matrix, Enc, Dec, SMask, RMask, RExpand, SExpand, RCodec, SCodec,
             Fields, Fixed = Fields*2, Transcript, ChecksS, ChecksR, Final, End };
inline Clock::duration time[End];
inline Clock::time_point last;
inline unsigned groups;
inline void start(unsigned bits, Clock::time_point t) {
    groups = bits/2;
    for(auto& d:time) d={};
    last=t;
}
inline void mark(Field f,unsigned i=0) {
#ifndef CONTROL
    auto t=Clock::now();
    time[int(f)+(i>=groups ? int(Fields) : 0)]+=t-last;
    last=t;
#endif
}
inline double ms(Clock::duration d) {return std::chrono::duration<double,std::milli>(d).count();}
inline void report(int id,const char* scheme,unsigned bits,size_t s,size_t r,
                   Clock::duration st,Clock::duration rt) {
    if(id<0) return;
    std::printf("%d,%s,%u,%zu,%zu,%.6f,%.6f,%.6f",id,scheme,bits,s,r,ms(st),ms(rt),ms(st+rt));
    for(auto d:time) std::printf(",%.6f",ms(d));
    std::puts("");
}
}
'''

def end(s, token, name, group=True):
    return insert(s, token, suffix='meter::mark(meter::'+name+(',i' if group else '')+');')

batch = end(batch,'random_bytes(s.choices);','Fixed',False)
batch = end(batch,'else return rows::keygen(public_matrix,s.secrets[i]);\n        }();','Keygen')
batch = end(batch,'std::memcpy(dst+key_bytes,d.data(),sizeof(d));','RAddress')
batch = end(batch,'h("fs-first",{packet},s.digest);','Transcript',False)
batch = end(batch,'random_bytes({reinterpret_cast<Byte*>(s.labels.data()),sizeof(s.labels)});','Fixed',False)
batch = end(batch,'const auto y = read_bytes<72>(first,key_bytes+72);','SCodec')
batch = end(batch,'const auto z=add(y,inner(h,i,a,t,project_pad(x,y,a)));','SAddress')
batch = batch.replace('encode_key<Soft>(dst,chosen,key_offset<Soft>(h,i,a,z));',
                      'const auto offset=key_offset<Soft>(h,i,a,z); meter::mark(meter::RExpand,i); '
                      'encode_key<Soft>(dst,chosen,offset); meter::mark(meter::RCodec,i);')
batch = end(batch,'const auto A = matrix<Soft>(h,i);','Matrix')
batch = end(batch,'random_bytes({reinterpret_cast<Byte*>(&seeds),sizeof(seeds)});','SMask')
batch = end(batch,'add_base_key<Soft>(keys[b],base);\n        }','SExpand')
batch = end(batch,'dst+=ct.size();','Enc')
batch = end(batch,'OPENSSL_cleanse(&seeds,sizeof(seeds));','SMask')
batch = end(batch,'s.delta = add(s.delta,tweak(h,rho));','Transcript',False)
batch = end(batch,'const auto eta = read_bytes<34>(opening,0);','Transcript',False)
batch = end(batch,'const auto gamma = tweak(h,s.rho);','Fixed',False)
batch = end(batch,'else return rows::decrypt(secret,a%2,du,offsets,heads[a/2]);\n    }();','Dec')
batch = end(batch,'masked_add(r[j],gamma,(a>>(1-j))&1);\n    }','RMask')
batch = end(batch,'require(mismatch==0,"label consistency check failed");','ChecksR',False)

aesop = insert(aesop,'const auto t0=Clock::now();',suffix='meter::start(2*M,t0);')
aesop = end(aesop,'randomize(opening);','Fixed',False)
aesop = end(aesop,'Word rho=addr.expand(c,shift);','RExpand')
aesop = end(aesop,'makeOffset(r,secrets[i],shift,rho,noise);','Keygen')
aesop = end(aesop,'z=rijndael<false>(addr.key(r),c);','RAddress')
aesop = end(aesop,'randomize(coins);','Fixed',False)
aesop = end(aesop,'polyvec_frombytes(&offset,r.data());','SCodec')
aesop = end(aesop,'Word c=rijndael<true>(addr.key(r),z);','SAddress')
aesop = end(aesop,'polyvec_reduce(&pk);','SExpand')
aesop = end(aesop,'encrypt(second[i][a],pk,rho,table[i][a],coins[i][a]);','Enc')
aesop = end(aesop,'const auto t3=Clock::now();','Dec',False)
aesop = aesop[:aesop.index('    using Ms=')] + r'''
    meter::report(id,"aesop",2*M,sizeof(second),sizeof(first),t2-t1,(t1-t0)+(t3-t2));
}
''' + aesop[aesop.index('Word hex('):]
aesop = aesop.replace('int main() {','void tests() {').split('    std::puts("trial,')[0]+'}\n'
driver = r'''
namespace ot = qrom_ot::batch;
template<unsigned N> void run(int id,int scheme) {
    if(scheme==0) return trial<N/2>(id);
    auto p=scheme==1 ? ot::Profile::compact : ot::Profile::reference;
    ot::Session sid;
    std::array<std::array<ot::Block,2>,N> inputs;
    std::array<ot::Byte,N/8> choices;
    randomize(sid);
    randomize(inputs);
    randomize(choices);
    ot::four_way::Sender<N> s(sid,p);
    ot::four_way::Receiver<N> r(sid,p);
    auto t0=Clock::now();
    meter::start(N,t0);
    auto first=r.start_fs();
    auto t1=Clock::now();
    auto reply=s.respond(first);
    auto t2=Clock::now();
    meter::mark(meter::ChecksS);
    auto correction=r.correct(reply,choices);
    auto t3=Clock::now();
    auto payload=s.deliver(correction,inputs);
    auto t4=Clock::now();
    auto out=r.finish(payload);
    auto t5=Clock::now();
    meter::mark(meter::Final);
    for(unsigned j=0;j<N;++j) check(out[j]==inputs[j][(choices[j/8]>>(j%8))&1]);
    meter::report(id,scheme==1?"compact":"reference",N,reply.size()+payload.size(),
                  first.size()+correction.size(),(t2-t1)+(t4-t3),(t1-t0)+(t3-t2)+(t5-t4));
}
int main(){
    tests();
    std::puts("trial,scheme,bits,sender_bytes,receiver_bytes,sender_ms,receiver_ms,total_ms,"
              "keygen,r_addr,s_addr,matrix,enc,dec,s_mask,r_mask,r_expand,s_expand,r_codec,s_codec,"
              "extra_keygen,extra_r_addr,extra_s_addr,extra_matrix,extra_enc,extra_dec,extra_s_mask,extra_r_mask,"
              "extra_r_expand,extra_s_expand,extra_r_codec,extra_s_codec,"
              "fixed,transcript,s_checks,r_checks,final");
    for(int i=-2;i<36;++i) {
        for(int k=0;k<3;++k) {
            int s=(i+3+(i%2==0?k:2-k))%3;
            if(i%2==0) { run<128>(i,s); run<256>(i,s); }
            else { run<256>(i,s); run<128>(i,s); }
        }
    }
}
'''
with tempfile.TemporaryDirectory(dir=build) as tmp:
    wd=Path(tmp)
    (wd/'batch.cpp').write_text(common+batch+separator+eight_way)
    (wd/'driver.cpp').write_text(common+aesop+driver)
    cmd=['g++','-O3','-march=native','-std=gnu++20','-DNDEBUG','-DQROM_OT_BATCH_BLAKE3',
         '-DKYBER_K=2','-I'+str(src),'-I'+str(kyber),'-I'+str(build/'_deps/blake3_ref-src/c'),
         'batch.cpp','driver.cpp',build/'libqrom_ot.a',*sorted((build/'aesop').glob('*.o')),
         build/'_deps/blake3_ref-build/libblake3.a','-lcrypto','-lgmp','-Wl,-z,noexecstack',
         '-o','profile']
    if os.environ.get('CONTROL'):
        cmd.insert(1,'-DCONTROL')
    subprocess.run(cmd,cwd=wd,check=True)
    subprocess.run(['taskset','-c',str(cpu),'./profile'],cwd=wd,check=True)
