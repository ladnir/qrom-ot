"""Single-OT LWE and wire-size estimates. Run serially with Sage 10.6.

Use malb/lattice-estimator at 1d5c3f5c2365ea41c536805626d3f937c4412e55
on PYTHONPATH. Each positional dimension emits JSON lines, one per attack.
"""

import argparse
import json
from math import ceil, log, log2, sqrt

from sage.all import QQ, RR, is_prime, oo
from estimator import LWE, ND, RC
from estimator.lwe_dual import MATZOV
from estimator.reduction import ADPS16, delta


def dual_sample_scan(params, model, *, small_error=False):
    """Search the upstream FFT dual cost with a freely chosen sample count."""
    from scipy.optimize import differential_evolution

    params = params.normalize()

    def cost(point):
        beta, enum, fft, p = map(round, point)
        kept = params.n - enum - fft
        # This minimizes the log of MATZOV's vector-length expression in m.
        samples = round(sqrt(kept * log(params.q) / log(float(delta(beta)))) - kept)
        samples = min(params.m, max(1, beta - kept, samples))
        return MATZOV.cost(beta, params, m=samples, p=p, k_enum=enum,
                           k_fft=fft, red_cost_model=model)

    bounds = [(40, min(1000, params.n * 2)), (0, 24), (0, 80), (2, 1024)]
    if small_error:
        bounds = [bounds[0], (0, 60), (0, 180), (2, 12)]
    best = differential_evolution(
        lambda point: float(RR(cost(point)["rop"]).log2()),
        bounds,
        integrality=[True] * 4, seed=128, tol=0.00001, polish=False,
    )
    return cost(best.x)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimension", nargs="+", type=int)
    parser.add_argument("--attacks", default="usvp,bdd,dual,dual-scan,bkw")
    parser.add_argument("--q", type=int, default=469762049)
    parser.add_argument("--coin-radius", type=int, default=0, metavar="R",
                        help="0 for the manuscript's binary coins, R for digits in [-R,R]")
    parser.add_argument("--uniform-error", type=int, metavar="B",
                        help="use uniform errors on [-B,B] instead of the byte difference")
    parser.add_argument("--sieve", choices=["quantum", "classical", "paranoid", "matzov"],
                        default="quantum")
    args = parser.parse_args()
    q = args.q
    if (not is_prime(q) or (args.uniform_error is not None and args.uniform_error < 1)
            or not 0 <= 2 * args.coin_radius < q):
        parser.error("require prime q, positive error bound, and distinct coin digits modulo q")
    bound = 255 if args.uniform_error is None else args.uniform_error
    width = q.bit_length()
    model = RC.MATZOV if args.sieve == "matzov" else ADPS16(mode=args.sieve)
    attacks = {"usvp": LWE.primal_usvp, "bdd": LWE.primal_bdd, "dual": LWE.dual,
               "dual-hybrid": LWE.dual_hybrid, "dual-scan": dual_sample_scan}
    for n in args.dimension:
        entropy = log2(2 * args.coin_radius + 1) if args.coin_radius else 1
        samples = ceil(((n + 1) * log2(q) + 6 * 128) / entropy)
        twice_error = 2 * samples * bound * max(1, args.coin_radius)
        g = max(i for i in range(1, width) if q // (1 << i) > twice_error)
        symbols = ceil(128 / g)
        addresses = ceil(2 * samples * width / 8)
        ciphertext_pair = ceil(2 * (n + 1) * symbols * width / 8)
        if args.uniform_error is None:
            error = ND.NoiseDistribution(mean=RR(0), stddev=RR(QQ(65535) / 6).sqrt(),
                                         bounds=(-255, 255), _density=QQ(255) / 256)
        else:
            error = ND.Uniform(-bound, bound)
        params = LWE.Parameters(n=n, q=q, m=samples, Xs=ND.UniformMod(q), Xe=error)
        for name in args.attacks.split(","):
            if name == "bkw":
                result = LWE.coded_bkw(params)
            elif name == "arora-gb":
                result = LWE.arora_gb(params)
            elif name in ("dual-scan", "dual-small"):
                result = dual_sample_scan(params, model, small_error=(name == "dual-small"))
            else:
                result = attacks[name](params, red_cost_model=model)
            record = dict(n=n, q=q, samples=samples, g=g, symbols=symbols,
                          error="byte-difference" if args.uniform_error is None else "uniform",
                          error_bound=bound, coin_radius=args.coin_radius,
                          address_bytes=addresses, ciphertext_pair_bytes=ciphertext_pair,
                          echo_bytes=16, wire_bytes=addresses + 2 * ciphertext_pair + 16,
                          attack=name, model=name if name in ("bkw", "arora-gb") else args.sieve,
                          log2_rop=float(RR(result["rop"]).log2()) if result["rop"] != oo else "inf")
            for key in ("beta", "d", "m", "zeta", "t", "p", "eta"):
                if key in result and result[key] != oo:
                    record[key] = int(result[key])
            print(json.dumps(record, allow_nan=False), flush=True)


if __name__ == "__main__":
    main()
