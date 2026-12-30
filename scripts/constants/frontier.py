"""Print the LPS halver frontier near a given ε₀, with and without the
decoupled sort size (s < a + l) refinement."""
import sys, math
sys.path.insert(0, 'scripts/constants')
import search as S
lo, hi = float(sys.argv[1]), float(sys.argv[2])
for c in S.FRONT:
    if lo <= c[0] <= hi: print('all   %.4g %d p=%d T=%d a=%d s=%d Jmax=%d' % c)
def coupled():
    out = []
    for p in S.primes_1mod4(2000):
        D = p + 1; l = math.ceil(math.log2(D)); b2 = 4 * p / D ** 2
        for T in range(1, 16):
            for a in range(3, 30):
                Jmax = 2 ** a; Jmin = math.floor(Jmax * S.GAP * 0.999)
                B = 4 * T * (p + 2) / (p + 1) + 4; c = b2 ** T; bb = B / Jmin
                eps = (bb + math.sqrt(bb * bb + 16 * c)) / 8
                s = a + l
                out.append((eps, s * (s + 1) // 2 + T * sum(a + i for i in range(1, l + 1)), p, T, a, s, Jmax))
    out.sort(); f = []; best = 1e9
    for c in out:
        if c[1] < best: best = c[1]; f.append(c)
    return f
for c in coupled():
    if lo <= c[0] <= hi: print('s=a+l %.4g %d p=%d T=%d a=%d s=%d Jmax=%d' % c)
