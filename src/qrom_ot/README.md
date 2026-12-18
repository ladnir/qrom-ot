# Base OT implementations

The four-round Fiat-Shamir implementation transfers 128 or 256 chosen 16-byte strings per session. The library has separate sender and receiver objects. Only byte packets cross the boundary. The caller supplies a fresh shared session identifier and an authenticated transport with message boundaries.

| Implementation | Transfer | Setup and proof scope |
|---|---|---|
| [FiatÃ¢â‚¬â€œShamir correlated-label batch](batch.hpp) | 128 or 256 chosen strings, 4 messages | Both lattice profiles implement the [session-local QROM construction](../../lean/QromOT/Protocol/FiatShamirProtocol.lean). The parties derive 3,200 or 4,608 checks from the first packet and the encrypted-label body. |
| [Interactive correlated-label batch](batch.hpp) | 128 chosen strings, 6 messages, 768,770 bytes | Implements the concrete rank-two module-LWE protocol. BLAKE3 XOF instantiates all session-local oracle domains by default. |
| [Correlated-label batch, soft decoder](compact_rows.hpp) | 128 chosen strings, 6 messages, 647,525 bytes | Rank two over the degree-512 ring with modulus 9,901. Uses the shorter ciphertext and BCH decoder of the compact-batch theorem. |
| [Common-challenge echo](echo.hpp) | 1 chosen string, 4 messages, 68,073 bytes plus the proof | Packed plain-LWE encryption and the full protocol around a required external common-plaintext NIZK. The library supplies the statement and witness relation. The test uses a private ideal-proof registry. |
| [PVW lattice OT](baseline_pvw.hpp) | One choice between two 1Ã¢â‚¬â€œ16 byte strings, 2 messages | Independent reference implementation of the common-reference-string approach. It uses no random oracle. See [setup, parameter choices, and limitations](baseline_pvw.md) before comparing costs. |

The batch and echo operate with ordinary classical messages. QROM describes the adversary's oracle access in the security argument. Running the code checks the classical protocol and its encodings. It does not verify the underlying hardness assumption, establish a security level for a hash instantiation, or certify side-channel resistance.

## Build and test

With GCC or Clang on 64-bit Linux (including Ubuntu on WSL), CMake, OpenSSL 3, and GMP with 64-bit limbs, run from the repository root. Ubuntu supplies the development headers in `libssl-dev` and `libgmp-dev`.

```sh
cmake -S src/qrom_ot -B /tmp/qrom-ot-build -DCMAKE_BUILD_TYPE=Release -DQROM_OT_NATIVE=ON
cmake --build /tmp/qrom-ot-build -j4
ctest --test-dir /tmp/qrom-ot-build --output-on-failure
```

`QROM_OT_NATIVE` enables the ISA available to the build host, including the AVX2 row kernel and carryless multiplication on supported x86 CPUs. The default build uses portable arithmetic on compilers supporting 128-bit integers.

The default batch build uses BLAKE3 1.8.2. On AVX2, it processes eight check tags or output pads together and squeezes long single-chunk XOF outputs eight blocks at a time. Large transcripts use the upstream tree implementation. Set `-DQROM_OT_BATCH_BLAKE3=OFF` to reproduce the SHAKE256 results below. Both endpoints must agree on the hash suite. The security theorem models the packet commitment as a 416-bit random oracle. BLAKE3 has a 256-bit internal chaining value, so its 52-byte output does not directly instantiate the theoremÃ¢â‚¬â„¢s ideal collision bound.

## Batch call order

```cpp
using namespace qrom_ot::batch;
// sid: Session, choice: Choices, messages: Messages.
Receiver r(sid, Profile::compact);
Sender s(sid, Profile::compact);
auto first = r.start_fs();
auto response = s.respond(first);
auto correction = r.correct(response, choice);
auto payload = s.deliver(correction, messages);
Outputs out = r.finish(payload);
```

Choice bit `j` is bit `j % 8` of byte `j / 8`. Receiver output `out[j]` equals `messages[j][choice_bit_j]`. Instances are single-use. A protocol error ends the session. The four compact FS packets occupy 455,117, 188,462, 32 and 4,130 bytes. Run `qrom_ot_bench batch-compact 25` for FS or `qrom_ot_bench batch-compact-interactive 25` for the six-round experiment. The interactive call order is `start, commit, challenge, open, correct, deliver, finish`. The reference codec is the constructor default. Its six interactive packet sizes in order are 543,504, 52, 34, 221,018, 32, and 4,130 bytes. For the smaller profile, pass `Profile::compact` as the second argument to **both** constructors. Its packet sizes are 455,117, 52, 34, 188,160, 32 and 4,130 bytes. Setup matrices are derived locally. Transport framing, session identifiers and authentication are external.

For 256 transfers, use `Sender256`, `Receiver256`, `Messages256` and `Choices256`. Both endpoints use the same four-round call sequence as FS-128. The new domain prefixes are `qrom-ot/batch297/v1` (reference) and `qrom-ot/batch297/v2` (compact).

### Experimental four-way batches

Use `four_way::Receiver<128>` and `four_way::Sender<128>` with the same four calls and final `finish` as above. For 256 transfers use `<256>` and the 256-bit choice and message types. The caller must select the same variant and profile on both sides. The [grouped Lean proof](../../lean/README.md#four-way-benchmark-bounds) covers both layouts and the four-way correction and Fiat-Shamir bounds. The [Gaussian LWE proof](../../lean/README.md#growing-four-way-gaussian-lwe-family) uses a separate growing family. The fixed-profile bounds still take the encryption hypotheses as inputs and do not certify this C++ code.

The receiver uses one public-key shift for each pair of raw choices, following the grouping idea of [AESOP, Section 5](https://eprint.iacr.org/2026/3223). We use 96 or 160 pairs, 64 extra raw bits, and 3,456 or 4,864 checks. The output map uses all 64 bits of each field product. The four-way prefixes are `qrom-ot/four-192/v1` and `qrom-ot/four-320/v1` for reference, with `v2` for compact. The encoding conventions below apply with the following changes.

- A group uses matrix `A` indexed by the group. Its first packet entry is the encoded shift `t` and two 72-byte pads `x,y`. For branch `a = 2*b0 + b1`, compute `l = x + a*y`, `z = y XOR H(i,a,t,l)`, and the key `t + F(i,a,z)`. Pad arithmetic uses two-bit elements of GF(4) in the polynomial basis modulo XÂ² + X + 1, low coefficient first.
- After the opening salt and shared offsets, each group contains two two-tail ciphertexts and four 68-byte masked label pairs. Head `b0` and tail `b1` encrypt an independent 34-byte seed. Both heads use fresh encryption randomness. The pad is the first 68 XOF bytes for `seed-pad` with the session prefix, LE16 group index, branch byte and seed. The two labels correspond to raw positions `2*i` and `2*i+1`. The challenge tweak is added according to `b0` and `b1`, respectively. The packet digest covers both heads and all four masks in each group.
- The receiver checks both packed ciphertexts for canonical encoding before decoding its selected seed. As with the binary protocol, these measurements use variable-time research code.

Run `taskset -c 2 /tmp/qrom-ot-build/qrom_ot_bench compare-branches 32` for a serial comparison. Each pair shares the requested messages and choices, with independent session IDs and protocol randomness. Two warmups precede 32 measured trials per configuration. The order alternates. Timings below are independent medians in milliseconds on the i7-13700H with native BLAKE3, excluding network latency. Total time is the median of the per-trial sums. [Raw results](../../output/qrom-ot-four-way-i7-13700h.csv) and [build details](../../output/qrom-ot-four-way-i7-13700h.txt) accompany the experiment.

| Profile | OTs | Branches | Sender bytes | Receiver bytes | Sender ms | Receiver ms | Total ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| Compact | 128 | 2 | 192,592 | 455,149 | 26.50 | 25.92 | 52.35 |
| Compact | 128 | 4 | 244,160 | 258,560 | 23.31 | 15.43 | 38.67 |
| Compact | 256 | 2 | 338,352 | 799,885 | 46.01 | 45.60 | 92.86 |
| Compact | 256 | 4 | 407,328 | 430,944 | 38.17 | 25.82 | 63.98 |
| Reference | 128 | 2 | 225,450 | 543,536 | 13.35 | 16.79 | 30.17 |
| Reference | 128 | 4 | 281,480 | 308,768 | 15.08 | 10.19 | 25.48 |
| Reference | 256 | 2 | 396,042 | 955,216 | 23.77 | 30.57 | 54.54 |
| Reference | 256 | 4 | 469,480 | 514,624 | 25.88 | 17.58 | 43.47 |

### Encoding the local oracle

Each 128-transfer reference batch oracle input begins with the ASCII string `qrom-ot/batch169/v1` including its terminating NUL, the 32 session bytes, and the NUL-terminated domain. The following fields have fixed lengths within each domain. Row and check indices are unsigned 16-bit little endian, a branch or slot is one byte, and field coefficients are 16-bit little endian. All bit vectors are least-significant-bit first.

| Domain | Remaining input fields, in order |
|---|---|
| `fs-first` | Entire canonical first packet. Read 52 bytes. |
| `fs-challenge` | The 52-byte first-packet digest followed by the 52-byte `bind` digest of the body. Read 34 bytes. |
| `A`, `DU`, `F` | row index for `A`; no index for `DU`; row, branch, 72-byte address for `F`. Append a 32-bit little-endian block counter starting at zero. Read 2,048 XOF bytes per counter and reject 16-bit words Ã¢â€°Â¥65,437. |
| `H` | row, branch, encoded key offset, 72-byte pad |
| `bind` | complete opening packet body (excluding check bits) |
| `checks`, `tweak` | the 34-byte receiver challenge. For `checks`, read one little-endian 64-bit word per check (1,989 interactive, 3,200 at FS-128, or 4,608 at FS-256) and replace each zero by one. For `tweak`, clear the low bit. |
| `bit` | 34-byte opening salt, receiver challenge, check index, slot, 34-byte mixed label. Use the low bit of the first output byte. |
| `out` | fresh 34-byte output salt, output index, slot, 34-byte mixed label. Read 16 bytes. |

The compact suite uses prefix `qrom-ot/batch169/v2` including its terminating NUL. In `A`, `DU`, and `F`, accept little-endian words below 59,406 and reduce modulo 9,901. The `H` input uses the on-wire key shift. Pack its 1,536 coefficients into one 2,549-byte little-endian base-9,901 integer, and pack the 634 tail offsets together into 1,052 bytes. The 1,104-byte row ciphertext contains 1,024 radix-130 digits followed by two sets of 317 radix-six digits, least significant first. The soft decoder uses data-dependent syndrome, erasure and candidate processing. The benchmark measures this variable-time implementation.

Private coins use OpenSSL's OS-seeded random generator. The setup and key-address samplers use rejection to produce uniform coefficients. The ciphertext codec packs both branches jointly and rejects integers outside the specified mixed-radix range.

## Measuring the protocols

`qrom_ot_bench batch 7` runs seven complete fresh batches serially, checks every output, and emits per-trial CSV. The sender and receiver times include byte encoding and decoding, local public-parameter generation, and private randomness. They exclude transport latency. `qrom_ot_bench pvw 1` runs one 128-bit choice at the PVW reference profile and reports external CRS generation separately; this is a different setup model and batch size. The echo requires a concrete proof provider before its end-to-end performance can be compared.

For a same-binary profile comparison, use `qrom_ot_bench batch 11` followed by `qrom_ot_bench batch-compact 11`. The measurements below used a native Release build with GCC 13.3 (`-O3 -DNDEBUG -march=native`), Ubuntu 24.04.4 under WSL, OpenSSL 3.0.13 and a Core i7-13700H. Both commands were pinned to logical CPU 2 and ran sequentially after two warmup batches per profile. Each column gives the median over 11 new sessions. The binary SHA-256 was `98867158f1a9e71734ea3524c3508adfe4ab9bd583bc0dab7e2a7c4d39d1041c`.

| Profile | Sender bytes | Receiver bytes | Sender ms | Receiver ms | Total ms |
|---|---:|---:|---:|---:|---:|
| [Reference](../../output/qrom-ot-batch-reference-vs-soft-i7-13700h.csv) | 225,200 | 543,570 | 19.316 | 22.925 | 42.281 |
| [Soft decoder](../../output/qrom-ot-batch-soft-i7-13700h.csv) | 192,342 | 455,183 | 36.398 | 35.929 | 72.778 |

The following earlier runs used a single thread on an Intel Core i7-13700H under Ubuntu 24.04 on WSL, with GCC 13.3, OpenSSL 3.0.13 and a native Release build. Each role ran to completion on its incoming packets. The batch times are independent column medians over 11 sessions. The PVW times are a single observation at the uncalibrated research profile.

| Protocol | Choices | Sender time | Receiver time | Combined time | Protocol bytes |
|---|---:|---:|---:|---:|---:|
| [Correlated-label batch, original](../../output/qrom-ot-batch-i7-13700h.csv) | 128 | 50.36 ms | 77.60 ms | 129.07 ms | 768,770 |
| [Correlated-label batch, optimized](../../output/qrom-ot-batch-opt-i7-13700h.csv) | 128 | 28.91 ms | 23.59 ms | 52.50 ms | 768,770 |
| [Correlated-label batch, sender FFT](../../output/qrom-ot-batch-fft-i7-13700h.csv) | 128 | 25.09 ms | 24.90 ms | 49.61 ms | 768,770 |
| [Correlated-label batch, four-way branch-key reconstruction](../../output/qrom-ot-batch-branch-x4-i7-13700h.csv) | 128 | 19.89 ms | 23.24 ms | 42.97 ms | 768,770 |
| [PVW](../../output/qrom-ot-pvw-i7-13700h.csv) | 1 | 22.18 s | 90.03 ms | 22.27 s | 1,338,456 |

The original receiver decoded each 1,298-byte ciphertext with 342 successive divisions. The optimized codec splits the head into halves recursively at precomputed powers of 360 and handles the octal tail separately. The AVX2 row kernel computes four adjacent product coefficients per polynomial-vector load. The field sampler copies stretches of valid coefficients in groups of 16 and requests only a prefix of the final SHAKE block when sufficient.

Generating the 141,629,616-byte PVW CRS took another 229 ms. The batch derives its public parameters locally within the reported times.

### Sender profile

Configure a second native Release build with `-DQROM_OT_SENDER_PROFILE=ON` and run `qrom_ot_bench batch 11`. Timers cover all 169 rows. Public-matrix generation expands the `A` domain and samples its field coefficients. Branch-key reconstruction also hashes the addresses and expands the `F` domain. Row encryption includes sampling its private randomness, polynomial products, quantization, and packing.

| Sender work per batch | [Integer kernel](../../output/qrom-ot-sender-profile-before-i7-13700h.csv) | [FFT kernel](../../output/qrom-ot-sender-profile-after-i7-13700h.csv) |
|---|---:|---:|
| Generate public matrices | 3.56 ms | 3.53 ms |
| Reconstruct branch keys | 7.12 ms | 7.22 ms |
| Encrypt rows, inclusive | 13.28 ms | 8.26 ms |
| Polynomial products within encryption | 9.10 ms | 3.93 ms |

The uninstrumented binaries ran consecutively under the same 11-batch workload. The previous sender took 30.20 ms and the FFT sender took 25.09 ms. Full batch medians were 58.29 ms and 49.61 ms. Host timing varied across runs, including for the receiver, which uses the same code in both binaries. [Previous binary rerun](../../output/qrom-ot-batch-pre-fft-i7-13700h.csv) and [FFT rerun](../../output/qrom-ot-batch-fft-i7-13700h.csv).

### Compact Fiat-Shamir sender profile

On one i7-13700H logical CPU under WSL2, the median over 24 measured batches of 128 OTs was 0.28 ms for the three sender transcript hashes, 0.51 ms for 6,400 tag bits and 0.014 ms for 256 payload pads. The two long transcript hashes use BLAKE3 tree SIMD. Tags and pads use eight independent lanes with the common prefix cached per group of calls.

Public matrix generation took 4.05 ms and branch-key expansion took 4.14 ms, including field rejection sampling. They use eight output blocks per SIMD group on long single-chunk XOFs and upstream finalization for the tail. Branch-address recovery took 1.63 ms across 338 calls: each address uses upstream BLAKE3, with branches processed successively. Decoding the 169 packed public keys took 11.80 ms. This timer covers conversion from the wire radix to field coefficients.

To reproduce, build with `-DCMAKE_BUILD_TYPE=Release -DQROM_OT_NATIVE=ON -DQROM_OT_SENDER_PROFILE=ON` and run `taskset -c 2 ./qrom_ot_bench batch-compact 25`. Discard trial zero and take the median of each column. The sender timers overlap: branch-key reconstruction includes decoding, address recovery and field expansion. [Four-round samples](../../output/batch-compact-hash-audit.csv) and [six-round samples](../../output/batch-compact-interactive-hash-audit.csv).

### Branch-key reconstruction

The sender reconstructs two keys for each of 169 rows. For each branch, the `H` domain absorbs 3,201 bytes and outputs a 72-byte digest used to recover the address. The `F` domain hashes 133-byte inputs (one per counter) and expands the address into 1,536 field coefficients by rejection sampling. The profile includes address assembly and XOR in the first measurement and rejection sampling in the second.

| Sender work per batch | [Scalar SHAKE](../../output/qrom-ot-branch-profile-before-i7-13700h.csv) | [Four-way SHAKE](../../output/qrom-ot-branch-profile-after-i7-13700h.csv) |
|---|---:|---:|
| Address hashing and recovery | 3.26 ms | 1.40 ms |
| Key expansion | 3.60 ms | 1.51 ms |
| Other reconstruction work, including parsing and adding the base keys | 0.36 ms | 0.29 ms |
| Total branch-key reconstruction | 7.27 ms | 3.19 ms |

Each entry is a median over 11 trials. The AVX2 kernel runs both branches of two adjacent rows in four SHAKE256 lanes. The final unpaired row uses OpenSSL. If a lane needs more field candidates than the vectorized prefix supplies, the sender replays that lane's scalar stream from its original address. Native tests compare each lane against OpenSSL across absorb and squeeze boundaries.

With profiling disabled, the sender median fell from 24.56 ms to 19.89 ms and the full batch from 49.16 ms to 42.97 ms. Both binaries used the same native build settings and ran consecutively. [Before](../../output/qrom-ot-batch-pre-branch-x4-i7-13700h.csv) and [after](../../output/qrom-ot-batch-branch-x4-i7-13700h.csv).

### Exact recovery of sender polynomial products

The AVX2/FMA sender uses a 256-point complex FFT for multiplication in the degree-512 negacyclic ring. Writing each polynomial as its low half plus $i$ times its high half imposes $X^{256}=i$. Twisting coefficient $j$ by $\exp(i\pi j/512)$ converts the product into a cyclic convolution. The sender transforms its three private polynomials once per row. For each of the four output polynomials, it sums the three pointwise products before applying one inverse transform. The integer kernel remains available on portable builds.

For these parameters, rounding to the nearest integer recovers every coefficient. Let $u=2^{-52}$ bound binary64 relative roundoff under any IEEE rounding direction. The implementation constructs its unit roots with at least 64 bits of significand precision. Each of at most 255 complex multiplications adds at most $6\cdot2^{-63}$ of relative error, including error in the stored primitive root. Conversion to binary64 leaves each root within $4u$ in complex norm of its exact value.

For an absolute error bound through cancellation, bound an addition by the sum of the two input magnitude bounds, and a multiplication by their product. A complex multiplication adds at most $4u$ times its magnitude bound in roundoff. Thus one radix-four stage (two addition layers and at most one multiplication by an approximate unit root on any path) increases its error factor by at most $1+32u$ against this absolute bound. The same allowance covers one twist or one pointwise operation. Counting both forward transforms, the pointwise product and sum of three terms, the inverse transform and the final untwist takes fewer than 32 such factors. The inverse normalization by 256 is exact.

The packed input magnitudes are bounded by $\sqrt{2}\cdot32718$ and $\sqrt{2}\cdot66$. Each forward transform contributes a factor of 256 to the magnitude bound. The normalized inverse contributes a factor of one. Hence the absolute error in a recovered coefficient is at most

$$3\cdot256^2\cdot2\cdot32718\cdot66\,\big((1+32u)^{32}-1\big)<0.194.$$

The native differential test compares every coefficient to signed 64-bit integer convolution under all four IEEE rounding directions. It covers dense random inputs, maximal coefficients, negacyclic wraparound, and both output lengths.

### Reproducing the manuscript comparison

The four batch modes, MR19 and the fresh-exponent curve baseline each use 33 fresh sessions on logical CPU 2 of the i7-13700H. Discard the first session. The two role times are separate medians. Run these commands consecutively from the repository root on Linux. The MR19 harness reads the historical KyberOT sources from a local libOTe clone. The Ristretto255 harness uses libsodium 1.0.18. All three harnesses check the 128 selected messages on every trial.

```sh
mkdir -p measurements
bash tools/bench-profiles.sh 2 build measurements
bash tools/bench-mr19-kyber.sh ../libOTe 2 measurements/mr19.csv
cc -std=gnu11 -O3 -march=native tools/bench-bmm-ristretto.c -lsodium -o build/bmm-ristretto
taskset -c 2 build/bmm-ristretto > measurements/bmm.csv
```

The manuscript data are in `output/impl-*-i7-13700h.csv`, `output/mr19-kyber-i7-13700h.csv` and `output/bmm-ristretto-i7-13700h.csv`. The Edwards25519 shared-key entry is a wire count from libOTe.

## One 256-transfer batch or two 128-transfer batches

Each layout transfers 256 chosen 16-byte strings. One FS-256 session generates 297 encrypted rows and 4,608 checks. Two independent FS-128 sessions generate 338 rows and 6,400 checks. The table counts application packet bodies in both directions. The timing columns give separate medians across two runs of 40 paired trials on logical CPU 2 of the i7-13700H, using native Release code, BLAKE3, and in-memory delivery. Each trial runs both layouts sequentially on the same input messages and choices with fresh protocol randomness. The harness varies the execution order, discards two warmups per layout, and verifies every output after timing. Timing starts at the receiver's first protocol call and ends when it recovers the payloads. Network latency, endpoint construction, and application input generation are excluded.

| Profile | Layout | Sender bytes | Receiver bytes | Sender ms | Receiver ms | Total ms |
|---|---|---:|---:|---:|---:|---:|
| Compact | 2 Ãƒâ€” 128 | 385,184 | 910,298 | 53.40 | 53.13 | 106.70 |
| Compact | 1 Ãƒâ€” 256 | 338,352 | 799,885 | 47.80 | 47.91 | 97.10 |
| Reference | 2 Ãƒâ€” 128 | 450,900 | 1,087,072 | 27.25 | 34.85 | 62.17 |
| Reference | 1 Ãƒâ€” 256 | 396,042 | 955,216 | 24.37 | 30.37 | 54.81 |

Reproduce with `taskset -c 2 build/qrom_ot_bench compare-fs 40`. All timings use a single thread. [First run](../../output/fs256-compare-i7-13700h.csv) Ã‚Â· [Second run](../../output/fs256-compare-i7-13700h-repeat.csv)

### Lattice estimate at 297 rows

The native reductions use a single rank-two MLWE challenge with five ring samples per row. The estimator models rotations as generic scalar equations. Rank two and degree 512 give dimension 1,024. Reserving two of the 1,485 ring samples for normal form leaves 759,296 scalar samples. With Sage 10.6, lattice-estimator revision `1d5c3f5c2365ea41c536805626d3f937c4412e55`, and the ADPS16 quantum cost model, the base-two work estimates were:

| Profile | Primal uSVP | Primal BDD | Optimized dual | Clean-equation screen, ignoring polynomial overhead |
|---|---:|---:|---:|---:|
| Compact, q = 9,901 | 165.89 | 166.63 | 150.65 | 133.69 |
| Reference, q = 65,437 | 153.44 | 154.44 | 146.62 | 153.44 |

The last column repeats the paper's additional scalar sensitivity check. For compact it attains its minimum on the tested grid at 840 guessed error-free equations, down from 134.16 bits with 169 rows. For reference the minimizing grid point guesses zero equations. These work estimates are heuristic and do not establish a lower bound on MLWE advantage. [All estimator results](../../output/batch-256-lwe.jsonl)

With the pinned estimator on `PYTHONPATH`, run the two jobs serially from the repository root:

```sh
attacks=usvp,bdd,dual-fit,zero-screen,gb,bkw,dual-hybrid,dual
sage -python tools/estimate_batch_retune.py 9901 11/2 3 --raw-rows 297 --attacks "$attacks"
sage -python tools/estimate_batch_retune.py 65437 2 3 --raw-rows 297 --attacks "$attacks"
```
