"""Regenerate the finite witnesses for EightCertTable.lean.

Run python -B output/generate-eight-certificates.py from the repository root.
This program only suggests witnesses. Lean checks every entry and inequality.
"""

import ast
from math import comb, factorial
from pathlib import Path

BASE = Path(__file__).resolve().parent
OUTPUT = BASE.parent / "lean/QromOT/Grouped/EightCertTable.lean"
BITS, UNIT, Q = 36, 2**52, 21613
SCALE = UNIT << BITS


def lower(x):
    z = SCALE + x
    for _ in range(BITS):
        z = z*z // SCALE
    return z


def upper(x):
    assert x < SCALE
    z = SCALE**2 // (SCALE-x) + 1
    for _ in range(BITS):
        z = z*z // SCALE + 1
    return z


def first(test):
    lo, hi = -1, 32*UNIT
    assert test(hi)
    while hi > lo+1:
        mid = (lo+hi) // 2
        if test(mid):
            hi = mid
        else:
            lo = mid
    return hi


def tilt(j, a):
    z = 12*j*(j-1)*a // 25 + 1
    v = upper(j*a)
    assert z < UNIT and 237*v <= 273*SCALE
    b = first(lambda i: 13*SCALE + 3*v <= 16*lower(i))
    r = first(lambda i: SCALE*UNIT <= (UNIT-z)*lower(i+z))
    return b, r


def entry(j, s, t):
    h = UNIT * (Q**2+154**2-2)*t**2 // (24*154**2*Q**2) + 1
    a = UNIT * 884*t**2 // Q**2 + 1
    bh, rh = tilt(j, h)
    bt, rt = tilt(j, a)
    g = (1024*rh+1536*rt) // (2*(j*(j-1))**2) + 1
    u = (j-1)*2*g
    walk = sum(comb(s,i)*upper((2*i-s)**2*u) for i in range(s+1))
    w = first(lambda i: walk <= 2**s * lower(i))
    z = UNIT*j*(Q*308 + (2701*308-1024)*t)*(2*s)
    x = (z//(Q*308)-j*w)//(2*s)-1024*bh-1536*bt
    assert x > 0
    return t,bh,rh,bt,rt,w,x


def fixed(j,p,k):
    u = min(4,j-k) if p else 0
    return comb(308-k,j-k-u)//comb(j-k,u)


def count(j,p,k):
    if k <= 1:
        return fixed(j,p,0)
    return sum((comb(308,h+1)-comb(104,h+1)+51*comb(104,h)) *
               comb(k-1,h-1)*fixed(j,p,k+h) for h in range(1,min(k,j-k)+1))


def tables():
    tree = ast.parse((BASE/"check-eight-list.py").read_text(encoding="utf-8"))
    return {x.targets[0].id: ast.literal_eval(x.value)
            for x in tree.body if isinstance(x,ast.Assign)
            and isinstance(x.targets[0],ast.Name)
            and x.targets[0].id in {"TILTS","LIST_CAPS","CODE_CAPS","ALL_19_CAP"}}

def render():
    table = tables()
    out = [
        "import QromOT.Grouped.EightCertCost", "",
        "/-! # Finite certificates for all decoder subset sizes",
        "", "Regenerate with output/generate-eight-certificates.py. Each proof",
        "checks the numerical witnesses in the Lean kernel. -/", "",
        "noncomputable section", "namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment.Calc",
        "set_option maxHeartbeats 8000000", "set_option maxRecDepth 4000", ""]
    for j, tilts in table["TILTS"].items():
        rows = [entry(j,s,t) for s,t in enumerate(tilts,1)]
        out.append(f"private def row{j} : ℕ → Entry")
        for s, r in enumerate(rows,1):
            out.append(f"  | {s} => ⟨" + ", ".join(map(str,r)) + "⟩")
        out.extend(["  | _ => ⟨0, 0, 0, 0, 0, 0, 0⟩", ""])
        for p in (True,False):
            if p:
                if j == 19:
                    continue
                limit = table["CODE_CAPS"][j-9]
            elif j == 19:
                limit = table["ALL_19_CAP"]
            elif 10 <= j <= 15:
                limit = table["LIST_CAPS"][j-10]
            else:
                continue
            ks, cost = [], 0
            for s,r in enumerate(rows,1):
                c,k = min((count(j,p,k),k) for k in range(s+1))
                ks.append(k)
                cost += c*(8*j)**j*SCALE*2**120 // (factorial(j)*r[0]**j*lower(r[-1])) + 1
            assert cost <= limit * 2**40, (j,p,cost/2**40,limit)
            name = ("packed" if p else "all") + str(j)
            policy = str(ks)
            out.extend([
                f"private def {name}Choice (s : ℕ) := {policy}[s-1]?.getD 0",
                f"theorem {name} : subsetMean {j} {str(p).lower()} ≤ estimate {j} {str(p).lower()} :=",
                f"  certified (f:=row{j}) (k:={name}Choice) (by decide) (by decide +kernel)", ""])
    out.extend(["end QromOT.BatchOT.Grouped.Eight.BCH.Moment.Calc", ""])
    return "\n".join(out)


if __name__ == "__main__":
    OUTPUT.write_text(render(),encoding="utf-8",newline="\n")
