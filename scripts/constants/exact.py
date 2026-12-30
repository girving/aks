"""Exact (rational) check of a candidate parameter set, and the depth constant it gives.

Usage: python3 exact.py   (edit CAND below). Mirrors the `Params` fields after dropping
`γA² ≥ 1` (replaced by `νA ≥ 9/2` and convergence at `γc = max(γ, 1/A²)`)."""
from fractions import Fraction as F
import math, sys

def check(A, g, e, nu, verbose=True):
    x = 2 * e * A
    cons = {
        'hγ_half': g <= F(1, 2), 'hε_lt': e < 1, 'hA': A > 1, 'hν': 0 < nu < 1,
        'h2εA': x * x < 1,
        'hC3': nu >= 4 * g * A + F(5) / (2 * A),
        'hC4_gt1': 2 * A * e + 1 / A <= nu,
        'hC4_eq1': (2*g*e*A + e*g/A + e/(2*A) + 2*g*e*A/(1 - x*x)
                    + 2 / (8*A**3 - 2*A) + g/A) <= g * nu,
        'hC_bound': 6 * A / (4 + 2 * g) <= 1024,
        'hleaf': F(9, 2) <= nu * A,
    }
    bad = [k for k, v in cons.items() if not v]
    if verbose and bad: print('violated:', bad)
    return not bad

def min_nu(A, g, e):
    x = 2 * e * A
    return max(4*g*A + F(5)/(2*A), 2*A*e + 1/A, F(9, 2)/A,
               (2*g*e*A + e*g/A + e/(2*A) + 2*g*e*A/(1 - x*x) + 2/(8*A**3 - 2*A) + g/A) / g)

def nsl(g):
    c = math.ceil(1 / (2 * g)); return 0 if c <= 1 else (c - 1).bit_length()

def best_ratio(nu, A, bmax):
    """Smallest a/b (b ≤ bmax) with ν^a (2A)^b ≤ 1, i.e. a/b ≥ ln(2A)/ln(1/ν)."""
    L = math.log(2 * A) / math.log(1 / nu)
    best = None
    for b in range(1, bmax + 1):
        a = math.ceil(L * b)
        while nu ** a * (2 * A) ** b > 1: a += 1
        if best is None or F(a, b) < best: best = F(a, b)
    return best, L

if __name__ == '__main__':
    H, eps0_need = 789, F(4922, 10**7)        # halver p=509, T=3, a=14, l=9
    best = None
    for g in [F(1, 256)]:
        K = nsl(g) + 1
        e = eps0_need * (K + 1)
        for A2 in range(16, 80):               # A = A2/4
            A = F(A2, 4)
            nu = min_nu(A, g, e)
            nu = F(math.ceil(nu * 10000), 10000)
            if not check(A, g, e, nu, False): continue
            L = math.log(2 * A) / math.log(1 / nu)
            if best is None or L < best[0]: best = (L, A, g, e, nu, K)
    L, A, g, e, nu, K = best
    print('A=%s γ=%s ε=%s ν=%s K=%d  L=%.4f' % (A, g, e, nu, K, L))
    check(A, g, e, nu)
    S = (K + 2) * H
    r, L = best_ratio(nu, A, 400)
    print('S =', S, ' stages ratio a/b =', r, '=%.5f' % float(r), ' C = ⌈a S / b⌉ =', math.ceil(r * S))
