"""Exact parameters for the LPS block separator (`LPS.SepCfg`, `AKS/Separator/BlockFamily.lean`).

For each LPS configuration (p, T, a, l) with X₀ = 2483 and the largest Jlo allowed by the 65/64
prime gap, find γ = 1/G and ε = 1/E (exact rationals) satisfying `hpar` and `hsep`, then the least
ν for the bag-tree constraints (`exact.py`) and the best stage ratio sa/sb. Reports the configs
with the smallest depth constant ⌈(sa/sb)·depth⌉."""
from fractions import Fraction as F
import math, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from exact import check, min_nu, best_ratio

X0 = 2483

def isp(n): return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))

def depth(a, l, T): return (a + l) * (a + l + 1) // 2 + T * (l * a + l * (l + 1) // 2)

def cfg_ok(p, T, Jlo, e, g):
    B = F(4 * p, (p + 1) ** 2) ** T
    h = (p + 1) // 2
    D = (p + 1) * Jlo
    hpar = B + 4 * e * T * (p + 2) / D + 8 * e * h / D <= 4 * e * e
    gb = g * (1 - F(1, Jlo))
    hsep = (1 - gb) * B + 2 * e * T * (p + 2) / D + 4 * e * h / D + 4 * e / D <= 4 * e * e * gb
    return hpar and hsep

def clog2(n): return (n - 1).bit_length()

def configs(pmax=1200, Tmax=7):
    for p in range(5, pmax):
        if p % 4 != 1 or not isp(p): continue
        l = clog2(p + 1)
        for T in range(1, Tmax + 1):
            for a in range(8, 30):
                Jlo = 64 * X0 * 2 ** a // (65 * X0 + 64)
                S = depth(a, l, T)
                c = clog2(2 * X0 * ((p + 1) // 2) * 2 ** a + 1)
                if c * (c + 1) // 2 > S: continue
                yield p, T, a, l, Jlo, S, c

def best_for(p, T, Jlo, S, Gs, Es, As):
    best = None
    for G in Gs:
        g = F(1, G)
        for E in Es:
            e = F(1, E)
            if not cfg_ok(p, T, Jlo, e, g): continue
            for A in As:
                nu = min_nu(A, g, e)
                if nu >= 1: continue
                nu = F(math.ceil(nu * 10000), 10000)
                if nu >= 1 or not check(A, g, e, nu, False): continue
                L = math.log(2 * A) / math.log(1 / float(nu))
                if best is None or L * S < best[0]: best = (L * S, G, E, A, nu)
            break  # larger E only needs more depth; the first feasible E per G is enough
    return best

def eps_min(p, T, Jlo, g):
    """Least ε with `hpar` and `hsep` (floats): both are quadratics in ε."""
    B = (4 * p / (p + 1) ** 2) ** T
    h = (p + 1) // 2
    D = (p + 1) * Jlo
    gb = g * (1 - 1 / Jlo)
    c = (2 * T * (p + 2) + 4 * h + 4) / D
    e1 = (c + math.sqrt(c * c + 16 * gb * (1 - gb) * B)) / (8 * gb)
    c2 = (4 * T * (p + 2) + 8 * h) / D
    e2 = (c2 + math.sqrt(c2 * c2 + 16 * B)) / 8
    return max(e1, e2)

def nu_min_f(A, g, e):
    x = 2 * e * A
    if x * x >= 1: return 2
    return max(4*g*A + 5/(2*A), 2*A*e + 1/A, 4.5/A,
               (2*g*e*A + e*g/A + e/(2*A) + 2*g*e*A/(1 - x*x) + 2/(8*A**3 - 2*A) + g/A) / g)

def best_float(p, T, Jlo, S):
    """Vectorized over γ (geometric grid) and A (steps of 1/8)."""
    import numpy as np
    g = 0.5 * 0.97 ** np.arange(1, 300)[:, None]
    B = (4 * p / (p + 1) ** 2) ** T
    h = (p + 1) // 2
    D = (p + 1) * Jlo
    gb = g * (1 - 1 / Jlo)
    c = (2 * T * (p + 2) + 4 * h + 4) / D
    e = (c + np.sqrt(c * c + 16 * gb * (1 - gb) * B)) / (8 * gb)
    c2 = (4 * T * (p + 2) + 8 * h) / D
    e = np.maximum(e, (c2 + math.sqrt(c2 * c2 + 16 * B)) / 8)
    A = (np.arange(24, 600) / 8)[None, :]
    x = 2 * e * A
    with np.errstate(all='ignore'):
        nu = np.maximum.reduce([4*g*A + 5/(2*A), 2*A*e + 1/A, 4.5/A + 0*g,
            (2*g*e*A + e*g/A + e/(2*A) + 2*g*e*A/(1 - x*x) + 2/(8*A**3 - 2*A) + g/A) / g])
        nu = np.where((x * x < 1) & (e <= 0.5), nu, 2)
        v = np.where(nu < 1, S * np.log(2 * A) / np.log(1 / nu), np.inf)
    k = np.unravel_index(np.argmin(v), v.shape)
    if not np.isfinite(v[k]): return None
    return (float(v[k]), float(g[k[0], 0]), float(e[k[0], 0]), float(A[0, k[1]]), float(nu[k]))

if __name__ == '__main__':
    res = []
    for p, T, a, l, Jlo, S, c in configs():
        if S > 2500: continue
        b = best_float(p, T, Jlo, S)
        if b: res.append((b[0], p, T, a, l, Jlo, S, c, b[1:]))
    res.sort()
    for r in res[:15]:
        print('%.0f p=%d T=%d a=%d l=%d Jlo=%d S=%d c=%d  γ=%.5g ε=%.5g A=%.3f ν=%.4f' % (r[0], *r[1:8], *r[8]))

def exact_near(p, T, a, l, Gs, As, edenom=10**5, nudenom=10**4, bmax=500):
    """Exact rationals near the float optimum for one config: γ = 1/G, ε on a grid of 1/edenom,
    ν on a grid of 1/nudenom, stage ratio sa/sb with sb ≤ bmax."""
    Jlo = 64 * X0 * 2 ** a // (65 * X0 + 64)
    S = depth(a, l, T)
    out = []
    for G in Gs:
        g = F(1, G)
        e = F(math.ceil(eps_min(p, T, Jlo, float(g)) * edenom), edenom)
        while not cfg_ok(p, T, Jlo, e, g): e += F(1, edenom)
        for A in As:
            nu = min_nu(A, g, e)
            if nu >= 1: continue
            nu = F(math.ceil(nu * nudenom), nudenom)
            if nu >= 1 or not check(A, g, e, nu, False): continue
            r, _ = best_ratio(nu, A, bmax)
            out.append((math.ceil(r * S), G, e, A, nu, r))
    out.sort()
    return Jlo, S, out
