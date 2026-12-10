# PVW two-message OT comparison

This code implements the real-party algorithms of Peikert, Vaikuntanathan and
Waters, Section 7.3, for a single receiver choice in an authenticated common
random string (CRS). The protocol uses classical messages and makes zero
oracle queries. Liu, Krämer, Hu and Buchmann analyze post-quantum UC security
of the PVW framework in the CRS model. These results explain the choice of
comparison protocol. The finite parameters and noise distribution used here
carry no calibrated work-factor claim. [PVW, Section 7.3](https://web.eecs.umich.edu/~cpeikert/pubs/OTpaper.pdf)
and [Liu et al.](https://doi.org/10.1631/FITEE.1700039).

## Wire protocol

The CRS consists of a uniform matrix $A\in\mathbb Z_q^{n\times m}$ and
independent uniform offsets $v_0,v_1\in\mathbb Z_q^m$. An external setup
provider calls `Crs::generate` and distributes its serialized bytes through
an authenticated channel to both parties. A receiver choice consumes its
offset pair. PVW also describes sharing the matrix across a predetermined
number of choices with fresh offsets for each. This implementation exposes
the single-choice case.

1. For choice $b$, the receiver samples a uniform secret $s\in\mathbb Z_q^n$
   and a private error vector $x\in\mathbb Z^m$. It sends
   $w=A^Ts+x-v_b\pmod q$.
2. The sender owns two strings of equal public length. For every branch $j$
   and each bit $\mu$ of that branch's string, it independently samples
   $e\in\mathbb Z^m$ and sends
   $(U,V)=(Ae,(w+v_j)^Te+\lfloor q/2\rfloor\mu)\pmod q$.
3. On its branch, the receiver obtains
   $V-s^TU=\lfloor q/2\rfloor\mu+x^Te\pmod q$. It decodes to the
   nearer of $0$ and $\lfloor q/2\rfloor$ in circular distance. Bits
   are little-endian within each byte.

PVW describes the dual-mode scheme for one bit. The variant here encrypts
the bits of a single string under one pair of branch keys. Conditional on a
fixed key with a messy branch, hiding a length-$L$ string on that branch
costs at most $L$ times its one-bit statistical distance by a product hybrid.
The choice and the good-CRS event are shared across all bits. In the other
simulation mode one trapdoor key pair decrypts every component. Fresh
Gaussian tapes in step 2 are essential for this argument. The implementation
uses the GPV encryption algorithm that PVW specifies for the messy-key
test. [GPV, Section 8](https://web.eecs.umich.edu/~cpeikert/pubs/trap_lattice.pdf).

## Profile and costs

The public profile uses $n=256$, $q=2^{89}-1$ prime and
$m=2(n+1)\lceil\log_2q\rceil=45{,}746$. Residues have a canonical
12-byte little-endian encoding. The CRS encodes the successive columns
of $A$, then $v_0,v_1$. Each response encodes all ciphertexts on branch
zero, then all ciphertexts on branch one. Sizes for two 16-byte inputs
and a single choice are:

| Data | Formula in bytes | Bytes |
|---|---:|---:|
| Authenticated CRS | $12(n+2)m$ | 141,629,616 |
| Receiver to sender | $12m$ | 548,952 |
| Sender to receiver | $12\cdot2\cdot128(n+1)$ | 789,504 |
| Two protocol messages | | 1,338,456 |

The sender samples 11,710,976 wide Gaussian coefficients and does
3,009,720,832 modular multiply-accumulates for the 256 ciphertexts.
The implementation accumulates four independent encryptions on each pass
through the matrix. The setup cost and the two protocol messages are
reported separately because the QROM construction uses a different setup
assumption.

## Noise and proof scope

Coordinates of $x$ and $e$ are discrete Gaussians with mass proportional
to $\exp(-k^2/(2\sigma^2))$, conditioned on $|k|\le20\sigma$.
Their respective widths are $\sigma_x=2^{10}$ and $\sigma_e=2^{60}$.
The integer rejection sampler specializes the discrete-Laplace proposal and
Bernoulli exponentials of Canonne, Kamath and Steinke. OpenSSL's private
DRBG supplies its coins. The tail conditioning changes each untruncated
draw by less than $2^{-280}$ in statistical distance for these widths.
The sampler has data-dependent running time. The code is intended for
protocol and performance experiments on trusted endpoints.
[Discrete Gaussian sampling algorithms](https://arxiv.org/abs/2004.00010).

In GPV's convention $r=\sqrt{2\pi}\sigma_e$. Here
$m\ge2(n+1)\log_2q$, $r/(\sqrt{qm}\,(\log_2m)^2)>2.26$ and
$q/(5rm)>936$, as required for the relevant width inequalities in PVW
Proposition 7.8. PVW uses rounded continuous Gaussian LWE error in key
generation. Here the computational assumption would be decisional quantum
LWE for the specified discrete error, modulus, dimension and sample count.
Changing the error law requires making that assumption explicit. Neither
those width inequalities nor the correctness calculation below prices it.
PVW's negligible terms for the trapdoor, bad CRS and messy-branch
identification also have no concrete security calibration here.

For honest parties the chosen plaintext error is $x^Te$. A centered integer
Gaussian of width $\sigma_e$ has moment-generating function at most
$\exp(t^2\sigma_e^2/2)$ by completing the square and using maximal
Gaussian mass for the untranslated integer lattice. Conditioning symmetrically
on the cutoff only reduces the expectation of $\cosh(t e_j)$. Thus for
every allowed $x$, $x^Te$ is $\sigma_e\lVert x\rVert_2$-subgaussian.
Taking $T=\lfloor q/4\rfloor-1$ and using
$\lVert x\rVert_2^2\le m(20\sigma_x)^2$, the probability of any decoding
error in a 128-bit chosen string is at most
$256\exp(-T^2/(2\sigma_e^2m(20\sigma_x)^2))<2^{-669}$.

`baseline_test` exercises both choices, independent CRS serialization and
parsing, full 16-byte strings, malformed public fields on both branches,
and repeated calls at a small test dimension. Run
`baseline_test --research-profile` for one complete 16-byte transfer at
the table's dimension.
