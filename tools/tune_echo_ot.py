"""Screen packed Regev parameters by wire size before running estimate_echo_ot.py.

Columns are error bound, bytes before proof, dimension, prime, sample count,
and bits per plaintext symbol. Example searches:

    python tools/tune_echo_ot.py --beta 516
    python tools/tune_echo_ot.py --beta 510
    python tools/tune_echo_ot.py --beta 520 --radius 7 --bounds 1

Radius zero uses the binary relation in Section 3. Positive radius prices a
different proof relation with centered integer coins and checks its entropy
and worst-case error conditions. The screen is only a primal GSA filter.
"""

import argparse
import math
from sympy import nextprime


def packing_modulus(n, bound, g, radius=0):
    # Least prime admitting g-bit packing at the theorem's sample count.
    entropy = math.log2(2 * radius + 1) if radius else 1
    samples = math.ceil(768 / entropy)
    while True:
        q = int(nextprime(((2 * samples * bound * max(1, radius) + 1) << g) - 1))
        required = math.ceil(((n + 1) * math.log2(q) + 768) / entropy)
        if required == samples:
            return q, samples
        samples = required


def passes_primal_screen(n, q, samples, sigma, beta):
    # Upstream primal GSA predicate after normal form (tau=sigma, xi=1).
    ld = (math.log(beta / (2 * math.pi * math.e)) +
          math.log(math.pi * beta) / beta) / (2 * (beta - 1))
    c = (n + 1) * math.log(q) - math.log(sigma)
    d = min(samples - n, max(n, beta, math.sqrt(c / ld)))
    rhs = ld * (2 * beta - 1 - d) + math.log(q) - c / d
    return rhs < math.log(sigma * math.sqrt(beta))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--beta", type=int, default=520)
    parser.add_argument("--radius", type=int, default=0, help="0 for binary coins, r for [-r,r]")
    parser.add_argument("--bounds", type=int, nargs="+", default=[1, 2, 3, 4, 7, 15, 31, 63, 127, 255, 1023, 4095])
    args = parser.parse_args()
    for bound in args.bounds:
        sigma = math.sqrt(bound * (bound + 1) / 3)
        candidates = []
        for g in range(2, 18):
            for n in range(512, 2561, 8):
                q, samples = packing_modulus(n, bound, g, args.radius)
                if passes_primal_screen(n, q, samples, sigma, args.beta):
                    w = q.bit_length()
                    size = ((2 * samples * w + 7) // 8 + 16 +
                            2 * ((2 * (n + 1) * math.ceil(128 / g) * w + 7) // 8))
                    candidates.append((size, n, q, samples, g))
                    break
        print(bound, *min(candidates), flush=True)


if __name__ == "__main__":
    main()
