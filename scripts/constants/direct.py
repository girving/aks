"""Idea 5: a (γ, ε)-separator built directly as one block network (sort, then T merges along
LPS edges), instead of a chain of halvers. Generalizing `excess_shift_le` from threshold 1/2 to
threshold γ (choose s = γ − p − (Tδ+σ) + 2εp in `sum_excess_le`) gives the condition

    (1 − γ) β^{2T} + 4ε(Tδ + σ) ≤ 4ε²γ,

the halver condition β^{2T} + 8ε(Tδ + σ) ≤ 4ε² being γ = 1/2. Rounding and pad terms are
taken from `FitCfg.hpar` and halved. Then the bag tree's stage depth is the separator depth.
"""
import math, sys
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from search import primes_1mod4, GAP

def sep_configs():
    out = []
    for p in primes_1mod4(4000):
        D = p + 1; l = math.ceil(math.log2(D)); b2 = 4 * p / D ** 2
        for T in range(1, 12):
            for a in range(3, 34):
                Jmax = 2 ** a
                Jmin = math.floor(Jmax * GAP * 0.999)
                B = 4 * T * (p + 2) / (p + 1) + 4
                s = a + l
                depth = s * (s + 1) // 2 + T * sum(min(a + i, s) for i in range(1, l + 1))
                out.append((depth, p, T, a, l, b2 ** T, B / Jmin))
    out.sort()
    return out

CFG = sep_configs()

def sep_depth(g, e):
    """Least block-separator depth with (1−γ) b2^T + ε B/(2J) ≤ 4ε²γ."""
    for depth, p, T, a, l, bT, BJ in CFG:
        if (1 - g) * bT + e * BJ / 2 <= 4 * e * e * g:
            return depth, (p, T, a, l)
    return None, None

def search():
    best = []
    for A in np.arange(3, 40, 0.0625):
        for g in np.geomspace(1e-6, 0.4, 160):
            if 6 * A / (4 + 2 * g) > 1024: continue
            for e in np.geomspace(1e-5, min(0.5 / A, 0.5), 120):
                x = 2 * e * A
                if x >= 1: continue
                nu = max(4 * g * A + 5 / (2 * A), 2 * A * e + 1 / A, 4.5 / A,
                         (2 * g * e * A + e * g / A + e / (2 * A) + 2 * g * e * A / (1 - x * x)
                          + 2 / (8 * A ** 3 - 2 * A) + g / A) / g)
                if nu >= 1: continue
                L = math.log(2 * A) / math.log(1 / nu)
                best.append((L, A, g, e, nu))
    return best

if __name__ == '__main__':
    rows = search()
    # depth depends on (γ, ε); stages on (A, γ, ε). Minimize L · S.
    res = []
    cache = {}
    for L, A, g, e, nu in rows:
        k = (g, e)
        if k not in cache: cache[k] = sep_depth(g, e)
        S, cfg = cache[k]
        if S is None: continue
        res.append((L * S, S, L, A, g, e, nu, cfg))
    res.sort()
    for r in res[:15]:
        print('C=%.0f S=%d stages=%.4f A=%g γ=%.4g ε=%.4g ν=%.4f cfg(p,T,a,l)=%s' % r)
