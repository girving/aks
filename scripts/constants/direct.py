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
_D = np.array([c[0] for c in CFG]); _BT = np.array([c[5] for c in CFG]); _BJ = np.array([c[6] for c in CFG])

def sep_depth(g, e):
    """Least block-separator depth with (1−γ) b2^T + ε B/(2J) ≤ 4ε²γ (configs sorted by depth)."""
    ok = (1 - g) * _BT + e * _BJ / 2 <= 4 * e * e * g
    if not ok.any(): return None, None
    k = int(np.argmax(ok)); c = CFG[k]
    return c[0], c[1:5]

def search():
    rows = []
    for g in np.geomspace(1e-5, 0.3, 50):
        for e in np.geomspace(1e-5, 0.3, 50):
            S, cfg = sep_depth(g, e)
            if S is None: continue
            A = np.arange(3, 60, 0.0625)
            A = A[6 * A / (4 + 2 * g) <= 1024]
            x = 2 * e * A
            nu = np.maximum.reduce([4 * g * A + 5 / (2 * A), 2 * A * e + 1 / A, 4.5 / A,
                (2 * g * e * A + e * g / A + e / (2 * A) + 2 * g * e * A / np.where(x < 1, 1 - x * x, 1)
                 + 2 / (8 * A ** 3 - 2 * A) + g / A) / g])
            ok = (x < 1) & (nu < 1)
            if not ok.any(): continue
            L = np.where(ok, np.log(2 * A) / np.log(1 / np.where(ok, nu, .5)), np.inf)
            j = int(np.argmin(L))
            rows.append((L[j] * S, S, L[j], A[j], g, e, nu[j], cfg))
    rows.sort()
    return rows

if __name__ == '__main__':
    for r in search()[:15]:
        print('C=%.0f S=%d stages=%.4f A=%g γ=%.4g ε=%.4g ν=%.4f cfg(p,T,a,l)=%s' % r)
