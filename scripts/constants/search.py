"""Search Seiferas parameters (γ, ε, ν, A) and LPS halver parameters for the
smallest depth constant C in `depth ≤ C · ⌈log₂ n⌉`.

Model (see docs/constants.md):
  C ≈ L · S,  L = ln(2A) / ln(1/ν)  (stages per level; Lean currently uses ⌈L⌉)
  S = (K + 2) · H(ε₀)    separator depth after the recount, K = numSepLevels(γ) + 1
  ε₀ = ε / (K + 1)       per-halver error (sepTotalLayers = K + 1)
  H(ε₀) = min over LPS configs (p, T, a, s) of s(s+1)/2 + T · Σ_{i≤l} min(a+i, s)
Constraints are the `Params` fields of AKS/Bags/Params.lean; `hA2_le` optional.
"""
import math, sys, itertools
import numpy as np

def primes_1mod4(lim):
    s = bytearray([1]) * (lim + 1); s[0] = s[1] = 0
    for i in range(2, int(lim ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [p for p in range(5, lim + 1) if s[p] and p % 4 == 1]

GAP = 64 / 65          # J_min / J_max from the 65/64 prime gap

def halver_configs():
    out = []
    for p in primes_1mod4(2000):
        D = p + 1; l = math.ceil(math.log2(D)); b2 = 4 * p / D ** 2
        for T in range(1, 16):
            for a in range(3, 30):
                for s in range(a + 1, a + l + 1):
                    Jmax = min(2 ** a, 2 ** s // D)
                    if Jmax < 2 ** (a - 1) + 1: continue      # a not tight
                    Jmin = math.floor(Jmax * GAP * 0.999)
                    if Jmin < 1: continue
                    B = 4 * T * (p + 2) / (p + 1) + 4         # pad rows ≤ (p+1)/2 - 1
                    # need b2^T + ε B / Jmin ≤ 4 ε²  → smallest ε solving the quadratic
                    c = b2 ** T; bb = B / Jmin
                    eps = (bb + math.sqrt(bb * bb + 16 * c)) / 8
                    if eps > 0.5: continue
                    depth = s * (s + 1) // 2 + T * sum(min(a + i, s) for i in range(1, l + 1))
                    # bitonic must cover sizes below the LPS threshold 2m < D·Jmax·2483·(65/64)
                    cb = math.ceil(math.log2(D * Jmax * 2483 * 65 / 64)) + 1
                    if cb * (cb + 1) // 2 > depth: continue
                    out.append((eps, depth, p, T, a, s, Jmax))
    out.sort()
    # Pareto frontier: H(ε₀) = min depth over configs with eps ≤ ε₀
    front = []; best = 10 ** 9
    for c in out:
        if c[1] < best: best = c[1]; front.append(c)
    return front

FRONT = halver_configs()
FE = np.array([c[0] for c in FRONT]); FD = np.array([c[1] for c in FRONT])

def H(eps0):
    i = np.searchsorted(FE, eps0, side='right') - 1
    return np.where(i >= 0, FD[np.maximum(i, 0)], 10 ** 9)

def nsl(g):          # numSepLevels
    c = math.ceil(1 / (2 * g))
    return 0 if c <= 1 else math.ceil(math.log2(c))

def search(needA2=True, needCbound=True):
    best = []
    for A in np.concatenate([np.arange(3, 60, 0.125), np.arange(60, 700, 1.0)]):
        if needCbound and 6 * A / 4 > 1024: continue
        for K in range(2, 30):
            # γ with numSepLevels(γ) = K-1:  2^-K ≤ γ < 2^-(K-1)  (roughly)
            gs = np.geomspace(2.0 ** -K, 2.0 ** -(K - 1) * 0.9999, 48)
            if needA2: gs = gs[gs * A * A >= 1]
            gs = gs[gs <= 0.5]
            if len(gs) == 0: continue
            es = np.geomspace(1e-6, 0.5 / A, 400)
            G, Ee = np.meshgrid(gs, es)
            x = 2 * Ee * A
            ok = x < 1
            nu = np.maximum.reduce([
                4 * G * A + 5 / (2 * A),
                2 * A * Ee + 1 / A,
                (2 * Ee * A + Ee / A + Ee / (2 * A * G) + 2 * Ee * A / np.where(ok, 1 - x * x, 1)
                 + 2 / (G * (8 * A ** 3 - 2 * A)) + 1 / A)])
            if not needA2:   # replacement for γA² ≥ 1 in the leaf-children slack: νA ≥ 9/2
                nu = np.maximum(nu, 4.5 / A)
            ok &= nu < 1
            L = np.log(2 * A) / np.log(1 / np.where(ok, nu, 0.5))
            Hs = H(Ee / (K + 1))
            S = (K + 2) * Hs
            C = np.where(ok, L * S, np.inf)
            i = np.unravel_index(np.argmin(C), C.shape)
            if np.isfinite(C[i]):
                best.append((C[i], math.ceil(L[i]) * S[i], A, K, G[i], Ee[i], nu[i], L[i], Hs[i]))
    best.sort()
    return best

if __name__ == '__main__':
    print('halver frontier (ε₀, depth, p, T, a, s, Jmax):')
    for c in FRONT[-40:]: print('  %.3g %d %s' % (c[0], c[1], c[2:]))
    print('current check: H(1/800) =', H(1 / 800))
    for flags in [(True, True), (False, True)]:
        r = search(*flags)
        r2 = sorted(r, key=lambda row: row[1])
        print('best with ⌈L⌉:', ['%.0f A=%g K=%d γ=%.3g ε=%.3g' % (x[1], x[2], x[3], x[4], x[5]) for x in r2[:3]])
        print('\nhA2_le=%s hC_bound=%s: best C (real L), C with ⌈L⌉' % flags)
        seen = set()
        for row in r[:12]:
            print('  C=%.0f  C⌈L⌉=%.0f  A=%g K=%d γ=%.3g ε=%.3g ν=%.4f L=%.3f H=%d' % row)
