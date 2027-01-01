"""Numerical check of the eight-tail BCH decoder with capped fallback.

Run python tools/check-eight-list.py with mpmath. See sections/ot-eight-details.tex
for the list inclusion argument. The decoder minimizes circular error
over validated candidates, with early exit only for a certified winner.

If a rival at distance j beats or ties the transmitted word, the errors
on their difference support sum to at least jq/4 by the triangle inequality.
For j >= 19, some 19 of those errors sum to at least 19q/4. For j < 19,
the support belongs to a nonzero codeword of a linear code of distance 9.
Thus j=9,...,18 charge code supports and j=19 charges ALL subsets once.
We replace circular errors by absolute unwrapped errors, then union over
the signs. No assumptions on independence across different error sets.

The coefficient law is Pr[-1] = Pr[1] = 3/32 for both secret and key noise.
Each of three tape polynomials uses differences of independent uniforms
on [0,T). The two head error polynomials and selected tail have independent
uniform offsets and fresh randomized rounding as in the compact profile.
The check is per selected seed. It bounds the number of fallback trials.
It does not test a decoder implementation or evaluate a hardness assumption.
"""

from fractions import Fraction as F
from math import comb, factorial

from mpmath import iv


N, Q, M, T = 512, 21613, 154, 103
B, DISTANCE, LIST = 308, 9, 19
RHO, PROXY, MAX_TILT = F(3, 16), F(6, 25), F(21, 100)

# Rounded upper endpoints in units of 2^-80 for BCH.numerical_corollary
# in lean/QromOT/Grouped/EightSpectrum.lean. EightCertTable.lean independently
# verifies all 17 inequalities using the Lean kernel.
CODE_CAPS = (95_080_000, 4_211_000, 530_000, 38_000, 5_100, 650, 90, 24, 5, 2)
LIST_CAPS = (432_941_000_000_000, 42_852_000_000_000, 5_045_000_000_000,
             647_600_000_000, 86_100_000_000, 14_551_000_000)
ALL_19_CAP = 96_525_000

# Fixed Chernoff parameters t for exp(t X/q). Entry s-1 corresponds to
# maximum edge multiplicity s. No numerical optimization during checking.
TILTS = {
    9: (70, 69, 67, 66, 64, 63, 61, 60),
    10: (69, 67, 66, 64, 62, 61, 60, 58, 57),
    11: (68, 66, 64, 62, 61, 59, 58, 57, 56, 55),
    12: (66, 65, 63, 61, 59, 58, 56, 55, 54, 53, 52),
    13: (65, 63, 61, 59, 57, 56, 55, 54, 53, 52, 51, 50),
    14: (63, 61, 59, 57, 56, 54, 53, 52, 51, 50, 49, 49, 48),
    15: (62, 60, 58, 56, 54, 53, 52, 51, 50, 49, 48, 47, 47, 46),
    16: (60, 58, 56, 54, 53, 51, 50, 49, 48, 48, 47, 46, 46, 45, 44),
    17: (58, 56, 54, 52, 51, 50, 49, 48, 47, 46, 46, 45, 44, 44, 43, 43),
    18: (56, 54, 52, 51, 50, 48, 47, 47, 46, 45, 44, 44, 43, 43, 42, 42, 41),
    19: (53, 52, 51, 49, 48, 47, 46, 45, 44, 44, 43, 43, 42, 42, 41, 41, 40, 40),
}


def interval(x):
    return iv.mpf(x.numerator) / x.denominator


def verify_proxy():
    """For h ternary of density p<=.21, E exp(xh) <= exp(.24 x^2/2)."""
    # The LHS increases in p. At p=.21, take exp(.24 x^2/2) minus the
    # LHS, put u=x^2 and divide by u. The first four terms form P(u).
    a, b, c, d = (
        (PROXY / 2)**i / factorial(i) - MAX_TILT / factorial(2*i)
        for i in range(1, 5)
    )
    # At u>=0, P(u) >= P(12) + P'(12)(u-12) + (c+24d)(u-12)^2.
    p = a + 12*b + 144*c + 1728*d
    dp = b + 24*c + 432*d
    assert d > 0 and c + 24*d > 0 and 4*p*(c + 24*d) > dp**2
    # The Gaussian/ternary coefficient ratio at degree 2i increases
    # by (2i+1)*PROXY for i>=4. All remaining terms are nonnegative.
    assert 9*PROXY > 1


def packing(j, fixed, packed):
    """Upper bound on supports containing 'fixed' specified positions."""
    # Removing u<=4 unfixed positions from a code support uniquely
    # identifies it, since distinct words have distance >=9. For j=19
    # no packing applies. Each support gives comb(j-fixed,u) subpatterns.
    u = min((DISTANCE - 1)//2, j - fixed) if packed else 0
    return comb(B - fixed, j - fixed - u) // comb(j - fixed, u)


def support_counts(j, packed):
    """Bound the number with maximum cyclic edge multiplicity exactly s."""
    # Each distance l in (0,N/2) has a graph i -> i+l (mod N) restricted
    # to [0,B). Its cycles on the full ring have size >=4 and span >=3N/4.
    # Thus the induced graph is a forest of paths. Distance N/2 cancels
    # in the negacyclic autocorrelation. Every j>=3 has s>=1.
    assert N == 512 and B <= 3*N//4 and j >= 3
    upper = packing(j, 0, packed)
    for s in range(1, j):
        # If the maximum is >=s, mark s edges in one graph. For h runs,
        # choose their starting arcs, then positive lengths in start order.
        # These runs fix exactly s+h vertices. Overcounts are harmless.
        total = 0
        for h in range(1, min(s, j - s) + 1):
            starts = sum(comb(B - l + max(0, B - N + l), h)
                         for l in range(1, N//2))
            total += starts * comb(s - 1, h - 1) * packing(j, s + h, packed)
        upper = min(upper, total)
        yield upper


def log_mgf(j, t):
    """Return b,c such that log E exp(tX/q) <= b+cR, excluding tail."""
    # For any signed j-set, its negacyclic convolution matrix W is a sum
    # of j signed permutations. Write WW^t=jI+A. Then A has zero diagonal,
    # norm <= L=j(j-1) and tr(A^2)=NR. Here R is the squared row norm of A.
    # Reversal of a polynomial in the bilinear form preserves these facts.
    #
    # Each centered discrete uniform of length m is subgaussian with
    # variance proxy (m^2-1)/12 via the Euler product for sinh. The centered
    # tape and head proxies below add independent variances. A head shift
    # of -1/(2M) costs at most 2Njt/(2Mq) in the log mgf.
    shift = interval(F(2*N*j*t, 2*M*Q))
    intercept, slope = shift, iv.mpf(0)
    L = j*(j - 1)
    for count, variance in ((3*N, F(T*T - 1, 6)),
                            (2*N, F(Q*Q + M*M - 2, 12*M*M))):
        # Condition on ternary h. The mgf is bounded by exp(alpha h^t WW^t h).
        # Absorb the diagonal by tilting each h_i, normalizer D.
        alpha = interval(variance * F(t*t, 2*Q*Q))
        active = interval(RHO) * iv.exp(j*alpha)
        D = interval(1 - RHO) + active
        assert active/D < interval(MAX_TILT)
        # Zero diagonal lets us replace each tilted h_i by a Gaussian
        # of variance PROXY: fixing all other variables leaves a linear
        # exponent in that coordinate. The resulting mgf is
        # det(I-2*alpha*PROXY*A)^(-1/2). Its log expansion starts at
        # degree two, and |tr(A^v)| <= NR L^(v-2) for v>=2.
        z = 2*alpha*interval(PROXY)*L
        assert 0 < z < 1
        intercept += count*iv.ln(D)
        slope += count*(-iv.ln(1-z) - z)/(2*L*L)
    assert slope > 0
    return intercept, slope


def sign_log_factor(j, s, slope):
    """Log upper bound on the mean over signs of exp(slope R)."""
    # R=2 sum_l S_l^2 over 1<=l<N/2. S_l is a sum of r_l edge
    # products of vertex signs with fixed wrap signs. Within each path
    # forest these products are independent fair signs. Each vertex sign
    # belongs to at most j-1 factors. Finner with exponent j-1 applies.
    # For a=2*slope*(j-1) and Z standard normal,
    # E exp(a S_l^2)=E cosh(sqrt(2a) Z)^r_l. Its log is convex in r_l
    # and vanishes at zero. Use r_l<=s and sum_l r_l <= j(j-1)/2.
    a = 2*slope*(j-1)
    moment = sum(comb(s, i)*iv.exp(a*(s-2*i)**2)
                 for i in range(s+1)) / (1 << s)
    return j*iv.ln(moment)/(2*s)


def tail_log_factor(j, t):
    """Chernoff prefactor for the selected tail and threshold jq/4."""
    # A signed tail error (coin + centered residue)/4 is dominated by
    # q/8 + 5/8 - U with U uniform on [0,q/4]. Couple the signed discrete
    # residue to a continuous one by adding a uniform in [0,1); the signed
    # coin is <=2. Given non-tail sum X the crossing event is bounded by
    # the volume of a simplex, (4/q)^j (X-jq/8+5j/8)_+^j / j!.
    # Apply x_+^j <= (jq/(et))^j exp(tx/q).
    return (j*iv.ln(interval(F(4*j, t))) - j - iv.ln(factorial(j))
            - interval(F(j*t, 8)) + interval(F(5*j*t, 8*Q)))


def failure(j, packed):
    """Upper bound on the expected count of bad j-subsets in this class."""
    assert len(TILTS[j]) == j-1
    result = iv.mpf(0)
    for s, (count, t) in enumerate(zip(support_counts(j, packed), TILTS[j]), 1):
        b, c = log_mgf(j, t)
        log_p = b + sign_log_factor(j, s, c) + tail_log_factor(j, t)
        result += count * (1 << j) * iv.exp(log_p)
    return result


def decoder():
    if not __debug__:
        raise RuntimeError("Run without -O to check all assertions")
    iv.dps = 65
    verify_proxy()
    total = iv.mpf(0)
    for j in range(DISTANCE, LIST+1):
        error = failure(j, j < LIST)
        cap = CODE_CAPS[j-DISTANCE] if j < LIST else ALL_19_CAP
        assert error * (1 << 80) <= cap
        total += error
        kind = "all sets" if j == LIST else "code supports"
        print(f"j={j:2d} {kind:13s} log2 bound", float((iv.ln(error)/iv.ln(2)).b))
    bound = iv.ln(total)/iv.ln(2)
    print("log2 rival bound", bound)
    assert bound < -interval(F(5245, 100))
    enter = iv.ln(failure(9, False))/iv.ln(2)
    assert enter < -interval(F(2788, 100))

    # Flip any subset of the first 14 positions in reliability order,
    # plus all weight-j patterns on the wider prefixes, counting once.
    cuts = (80, 46, 30, 21, 17, 14)
    trials = (1 << cuts[-1]) + sum(comb(L, j)-comb(cuts[-1], j)
                                    for j, L in enumerate(cuts[:-1], 1))
    assert trials == 30260 and trials*iv.exp(enter*iv.ln(2)) < interval(F(1, 8000))
    miss = iv.mpf(0)
    for e, L in enumerate(cuts, 5):
        # Failure at e hard errors (>=10 when e=10) forces at least
        # C(L-e+5,5) different bad subsets of e+5 positions.
        error = failure(e+5, False)
        assert error * (1 << 80) <= LIST_CAPS[e-5]
        miss += error/comb(L-e+5, 5)
    print("fallback cap", trials, "log2 entry", float(enter.b))
    print("log2 list miss", float((iv.ln(miss)/iv.ln(2)).b))
    dec = iv.ln(miss+total)/iv.ln(2)
    print("log2 per selected seed", dec)
    assert dec < -interval(F(5094, 100))
    return miss+total


if __name__ == "__main__":
    decoder()
