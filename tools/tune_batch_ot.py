"""Screen the batch-OT row parameters and certify two bounds with interval arithmetic.

For a decoder correcting t bits, use a shortened length-511 binary BCH code
of designed distance 2t+1. Its redundancy is the number of distinct roots
in the defining cyclotomic cosets. Shorten to exactly 272 message bits.

For k=t+1 hard errors, some signed sum of k distinct unwrapped errors is
>=kq/4. For the soft decoder the paper proves the same implication with
k=2t+1 using reliability-ordered erasures and minimum Lee distance.
After averaging the iid ternary multipliers, the factors in one negacyclic
product each depend on k distinct tape (or rounding) coordinates. Each
coordinate occurs in k factors. Generalized Holder on the product measure,
with exponent k for each factor, bounds the expectation by the product of
their L^k norms. Expand a factor's kth moment using k independent ternary
multipliers: if their sum is u and g bounds the input MGF at either sign,
the moment is <= E[g(|u|s)^k] at tilt s. The independent tail rounding
errors contribute g_tail(s)^k. Union bound over signs, k-subsets, and the
169 selected branches. At t=1 and density 1/2 this recovers price_paired_ot.

The sweep takes the largest prime congruent to 5 mod 8 at each bit width;
it searches a finite grid of head/tail bins and tilts. Search runs in float.
Every reported point passes a separate interval and integer check.
"""

import argparse
import json
import math
from fractions import Fraction

import numpy as np
from mpmath import iv
from sympy import prevprime


def bch_length(correct):
    """Degree of the primitive binary BCH generator is the size of this union."""
    roots = {i * 2**j % 511 for i in range(1, 2*correct+1) for j in range(9)}
    return 272 + len(roots)


def packed_size(radix, count):
    return ((radix**count - 1).bit_length() + 7) // 8


def crt_limit(q):
    """Least sup norm of a nonzero coefficient pair killed by one CRT factor."""
    from sympy.ntheory import sqrt_mod
    root = int(sqrt_mod(-1, q))
    best = q
    b = 1
    while b < best:
        a = root*b % q
        best = min(best, max(b, min(a, q-a)))
        b += 1
    return best


def packets(q, rank, samples, head, tail, length, packed=False):
    # Pack each address polynomial vector and each offset vector at fixed bit width.
    width = q.bit_length()
    row_bins = head ** (512 * rank) * tail**(2 * length)
    row_bytes = ((row_bins - 1).bit_length() + 7) // 8
    address = packed_size(q, 512*samples) if packed else 64*samples*width
    offsets = packed_size(q, 2*length) if packed else (2*length*width+7)//8
    return [169 * (address + 144), 52, 34,
            34 + offsets + 169 * row_bytes + 498, 32, 4130]


def sum_weights(k, den):
    """Integer counts for the absolute sum of k iid symmetric ternary coefficients."""
    inv_density = Fraction(den)
    neg = inv_density.denominator
    zero = 2*(inv_density.numerator-neg)
    counts = [1]
    for _ in range(k):
        following = [0] * (len(counts) + 2)
        for j, count in enumerate(counts):
            following[j] += neg*count
            following[j+1] += zero*count
            following[j+2] += neg*count
        counts = following
    return [counts[k]] + [2 * value for value in counts[k+1:]]


def verify(q, rank, samples, h, v, alpha, scaled_tilt, denominator, dec_bits, hide_bits, correct, soft=False):
    from sympy import isprime
    assert isprime(q) and q % 8 == 5 and h % 2 == v % 2 == 0 and alpha % 2 == 1
    assert denominator >= 1 and hide_bits > 0
    assert alpha-1 < crt_limit(q)
    length, k = bch_length(correct), (2*correct if soft else correct) + 1
    assert 1 <= correct and length <= 511
    outcomes = h**(512 * rank) * v**(2 * length)
    assert outcomes << (2 * hide_bits - 2) <= alpha**(512 * samples)
    iv.dps = 50
    t = iv.mpf(str(scaled_tilt)) / q

    def c(k, x):
        return iv.exp(-(k - 1) * x / 2) * iv.expm1(k * x) / (k * iv.expm1(x))

    def rounding(k, x):
        return iv.exp(x / (2 * k)) * c(q, x / k) * c(k, x / k)

    def joint(mgf):
        w = sum_weights(k, denominator)
        moment = w[0] + sum(w[j]*mgf(j*t)**k for j in range(1,k+1))
        return (moment/sum(w))**(iv.mpf(1)/k)

    failure = (2**k * 169 * math.comb(length, k) * iv.exp(-t * q * k/4) *
               joint(lambda x: c(alpha, x))**(512 * samples) *
               joint(lambda x: rounding(h, x))**(512 * rank) * rounding(v, t)**k)
    assert failure < iv.mpf(2)**-dec_bits
    return float((iv.ln(failure) / iv.ln(2)).b)


def search(q, rank, samples, denominator, dec_bits, hide_bits, correct, packed=False, soft=False,
           tilts=range(34, 771, 8)):
    h, v = np.meshgrid(np.arange(24, 770, 2), np.arange(2, 34, 2))
    h, v = h.ravel(), v.ravel()
    length, k = bch_length(correct), (2*correct if soft else correct) + 1
    w = sum_weights(k, denominator)
    bin_bits = 512 * rank * np.log2(h) + 2 * length * np.log2(v)
    alpha = 2 * np.ceil((np.exp2((bin_bits + 2 * hide_bits - 2) / (512 * samples)) - 1) / 2) + 1
    keep = alpha - 1 < crt_limit(q)
    if not np.any(keep):
        return
    h, v, alpha, bin_bits = [x[keep] for x in (h, v, alpha, bin_bits)]
    best = np.full_like(alpha, np.inf)
    tilt = np.zeros_like(alpha)
    for scaled in tilts:
        t = scaled / q

        def c(k, x):
            return np.sinh(k * x / 2) / (k * np.sinh(x / 2))

        def rounding(k, x):
            return np.exp(x / (2 * k)) * c(q, x / k) * c(k, x / k)

        def log_joint(mgf):
            # Large positive costs cannot win the screen; the interval test
            # independently certifies every surviving grid point.
            with np.errstate(over="ignore"):
                moment = w[0] + sum(w[j]*mgf(j*t)**k for j in range(1,k+1))
            return np.log(moment / sum(w))/k

        f = ((math.log(2**k * 169 * math.comb(length, k)) - scaled*k/4 +
              512 * samples * log_joint(lambda x: c(alpha, x)) +
              512 * rank * log_joint(lambda x: rounding(h, x)) +
              k * np.log(rounding(v, t))) / math.log(2))
        tilt = np.where(f < best, scaled, tilt)
        best = np.minimum(f, best)
    valid = np.flatnonzero(best < -dec_bits)
    if not valid.size:
        return
    i = valid[np.argmin(bin_bits[valid])]
    head, tail, alphabet, scaled = map(int, (h[i], v[i], alpha[i], tilt[i]))
    decoder = verify(q, rank, samples, head, tail, alphabet, scaled, denominator, dec_bits, hide_bits, correct, soft)
    sizes = packets(q, rank, samples, head, tail, length, packed)
    return dict(q=q, rank=rank, samples=samples, head=head, tail=tail, alphabet=alphabet,
                density_den=int(denominator) if int(denominator)==denominator else str(denominator),
                hide_bits=hide_bits, dec_bits=dec_bits, correct=correct,
                scaled_tilt=scaled, log2_failure_upper=decoder, rounds=sizes, bytes=sum(sizes),
                code_length=length, packed_q=packed, soft=soft)


def verify_paper():
    """Verify the integer and interval certificates for the 647,525-byte batch."""
    from sympy.ntheory import n_order

    q = 9901
    assert n_order(q, 1024) == 256 and 1000**2 % q == q - 1
    element = 1
    powers = set()
    for _ in range(511):
        powers.add(element)
        element <<= 1
        if element & 512:
            element ^= (1 << 9) | (1 << 4) | 1
    assert element == 1 and len(powers) == 511 and bch_length(5) == 317
    failure = verify(q, 2, 3, 130, 6, 65, 61, Fraction(11, 2), 43, 211, 5, soft=True)
    sizes = packets(q, 2, 3, 130, 6, 317, packed=True)
    assert failure < -43.02 and sizes == [455117, 52, 34, 188160, 32, 4130]
    assert sum(sizes) == 647525
    return dict(modulus=q, code_length=317, code_dimension=272, designed_distance=11,
                hiding_bits=211, log2_failure_upper=math.nextafter(failure, math.inf),
                rounds=sizes, bytes=sum(sizes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-paper", action="store_true", help="verify the published soft-decoder profile")
    parser.add_argument("--rank", type=int, default=2)
    parser.add_argument("--correct", type=int, nargs="+", default=[1])
    parser.add_argument("--density-den", type=Fraction, nargs="+", default=[2])
    parser.add_argument("--dec-bits", type=int, default=69)
    parser.add_argument("--hide-bits", type=int, default=228)
    parser.add_argument("--samples", type=int, nargs="+", default=[2, 3, 4])
    parser.add_argument("--bits", type=int, nargs="+", default=list(range(13, 21)))
    parser.add_argument("--modulus", type=int, nargs="+", help="explicit primes congruent to 5 mod 8")
    parser.add_argument("--packed", action="store_true", help="encode shifts and offsets in base q")
    parser.add_argument("--soft", action="store_true", help="reliability-ordered errors/erasures BCH decoding")
    parser.add_argument("--tilts", nargs=3, type=int, metavar=("START","STOP","STEP"),
                        default=(34,771,8), help="grid of scaled Chernoff tilts as a Python range")
    args = parser.parse_args()
    if args.verify_paper:
        print(json.dumps(verify_paper()))
        raise SystemExit
    primes = args.modulus
    if primes is None:
        primes = []
        for bits in args.bits:
            q = int(prevprime(1 << bits))
            while q % 8 != 5:
                q = int(prevprime(q))
            primes.append(q)
    for q in primes:
        from sympy import isprime
        if q % 8 != 5 or not isprime(q):
            parser.error(f"invalid modulus {q}")
        for s in args.samples:
            for den in args.density_den:
                for correct in args.correct:
                    candidate = search(q, args.rank, s, den, args.dec_bits, args.hide_bits, correct,
                                       args.packed, args.soft, range(*args.tilts))
                    if candidate:
                        print(json.dumps(candidate), flush=True)
