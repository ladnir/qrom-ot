"""Scalar rotation heuristic for the batch's one-secret MLWE reduction.

Run serially with Sage 10.6 and lattice-estimator 1d5c3f5c on PYTHONPATH.
Arguments: prime, denominator of ternary density, ring rows per public key.
"""
import argparse
import json
import math

from estimator import LWE, ND
from estimator.reduction import ADPS16
from sage.all import QQ, RR

from estimate_echo_ot import dual_sample_scan


class UnsplitIID(ND.NoiseDistribution):
    """The pinned dual routine has zeta=0. Its iid resize path is exact there."""

    @property
    def is_sparse(self):
        return False


def zero_screen(params, density, model):
    """Scalar sensitivity: guess k zero secret coordinates, re-normalize, then run uSVP.

    For each key weight h, the favorable subset fraction is exactly
    binom(n-h,k)/binom(n,k). Charge its inverse square root for coherent
    search; divide by the binomial mass of keys of weight <=h for W/adv.
    This uses the scalar rotation heuristic and ignores polynomial overhead.
    """
    from scipy.stats import binom
    from scipy.special import gammaln
    import numpy as np

    n = params.n
    best = None
    best_equations = None
    best_equations_core = None
    # Reserve disjoint ring samples for the residual solver and its checks.
    pool = int(params.m) // 1024 * 512
    cutoff = int(binom.ppf(.99, pool, float(density)))
    for k in range(0, n-63, 8):
        d = n-k
        # Fresh scalar equations transform the residual secret to normal form.
        residual = LWE.Parameters(n=d, q=params.q, m=params.m-pool-d, Xs=params.Xe, Xe=params.Xe)
        cost = float(RR(LWE.primal_usvp(residual, red_cost_model=model)["rop"]).log2())
        h = np.arange(min(d, math.ceil(n*float(density)))+1)
        log_fraction = (gammaln(n-h+1)-gammaln(d-h+1)
                        -gammaln(n+1)+gammaln(d+1)) / math.log(2)
        work = cost - log_fraction/2
        key_mass = binom.logcdf(h,n,float(density))/math.log(2)
        total = work-key_mass
        i = np.argmin(total)
        if best is None or total[i] < best["log2_work_over_advantage"]:
            best = dict(k=k, weight=int(h[i]), log2_work=float(work[i]),
                        log2_key_mass=float(key_mass[i]), log2_work_over_advantage=float(total[i]))
        # Alternative scalar screen: condition k scalar equations on zero
        # error, eliminate k variables, and price the residual instance.
        # Assumes full rank and the generic scalar model after elimination.
        # Include 2^32 operations per try as an explicit sensitivity floor.
        lf = (gammaln(pool-cutoff+1)-gammaln(pool-cutoff-k+1) -
              gammaln(pool+1)+gammaln(pool-k+1)) / math.log(2)
        attempt = float(np.logaddexp2(cost,32))
        estimated = attempt - lf/2
        if best_equations is None or estimated < best_equations["log2_work"]:
            best_equations = dict(k=k, pool=pool, residual_bits=cost,
                                  log2_work=estimated, overhead_bits=32)
        core = cost - lf/2
        if best_equations_core is None or core < best_equations_core["log2_work"]:
            best_equations_core = dict(k=k, residual_bits=cost, log2_work=core)
    return dict(secret_coordinates=best, clean_equations=best_equations,
                clean_equations_core=best_equations_core)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("den", help="reciprocal of the nonzero probability, e.g. 5 or 16/3")
    parser.add_argument("samples", type=int)
    parser.add_argument("--attacks", default="usvp,bdd,dual-fit")
    parser.add_argument("--raw-rows", type=int, default=169,
                        help="number of raw OT rows sharing the MLWE secret")
    args = parser.parse_args()
    if args.raw_rows <= 0 or args.samples <= 0:
        parser.error("row and sample counts must be positive")
    density = QQ(1) / QQ(args.den)
    den_label = int(1/density) if (1/density).denominator()==1 else args.den
    law = ND.NoiseDistribution(mean=RR(0), stddev=RR(density).sqrt(),
                               bounds=(-1, 1), _density=density)
    if density == QQ(1)/2:
        law = ND.CenteredBinomial(1)
    count = args.raw_rows * (2 + args.samples)
    params = LWE.Parameters(n=1024, q=args.q, m=512*(count-2), Xs=law, Xe=law)
    model = ADPS16(mode="quantum")
    attacks = {"usvp": LWE.primal_usvp, "bdd": LWE.primal_bdd,
               "dual": LWE.dual, "dual-hybrid": LWE.dual_hybrid}
    for name in args.attacks.split(","):
        if name == "zero-screen":
            record = zero_screen(params, density, model)
            print(json.dumps(dict(q=args.q, density_den=den_label, ring_samples=count,
                                  scalar_samples=int(params.m), attack=name, **record)), flush=True)
            continue
        if name == "dual-fit":
            result = dual_sample_scan(params, model, small_error=True)
        elif name == "dual" and params.Xs.is_sparse:
            # At zeta=0 the reduced secret has the original iid law and the
            # guessed secret has dimension zero. No fixed-weight split is used.
            unsplit = UnsplitIID(mean=RR(0), stddev=law.stddev, bounds=(-1,1), _density=density)
            result = LWE.dual(params.updated(Xs=unsplit), red_cost_model=model)
        elif name == "gb":
            result = LWE.arora_gb(params)
        elif name == "bkw":
            result = LWE.coded_bkw(params)
        else:
            result = attacks[name](params, red_cost_model=model)
        bits = float(RR(result["rop"]).log2())
        print(json.dumps(dict(q=args.q, density_den=den_label, ring_samples=count,
                              scalar_samples=int(params.m), attack=name, log2_rop=bits)), flush=True)


if __name__ == "__main__":
    main()
