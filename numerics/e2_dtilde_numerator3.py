"""E2-2c-19: 判別式条件 C1^2 < 8 A |E| の数値検証。

2 s N_u = -A D^2 + C1 D + 2 E  (D = Dtilde, A = r^2 s^2 > 0)
  C1 = 2 r^3 p + 2 sqrt2 r^2 s^3 w
  E  = r^3 (a+b) p + (r^2 s^2 (a+b)^2)/2 - 4 r^2 s^2 q^2 + 2 sqrt2 q r^3 s^3
       + s^4 (1-w^2)(r^2-(1-w^2))
E < 0 かつ C1^2 < 8 A |E| ならば、D の符号によらず 2 s N_u < 0
(下向き放物線の最大値 2E + C1^2/(4A) < 0)。
"""
import numpy as np
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from WedgeEvolution import run

for N in (200, 400):
    u, v, r, Om, W, hu, hv = run(N, 1.0, 1.0)

    def du(A):
        return (A[2:, 1:-1] - A[:-2, 1:-1]) / (2 * hu)
    def dv(A):
        return (A[1:-1, 2:] - A[1:-1, :-2]) / (2 * hv)

    ri, Omi, Wi = r[1:-1, 1:-1], Om[1:-1, 1:-1], W[1:-1, 1:-1]
    a, b = du(r), dv(r)
    p, pv = du(Om), dv(Om)
    q, qv = du(W), dv(W)
    s = np.sqrt(Omi)
    sq2 = np.sqrt(2)
    D = sq2 * s * Wi - (b - a)

    A = ri**2 * s**2
    C1 = 2 * ri**3 * p + 2 * sq2 * ri**2 * s**3 * Wi
    E = (ri**3 * (a + b) * p + (ri**2 * s**2 * (a + b)**2) / 2
         - 4 * ri**2 * s**2 * q**2 + 2 * sq2 * q * ri**3 * s**3
         + s**4 * (1 - Wi**2) * (ri**2 - (1 - Wi**2)))
    print(f'=== N={N} ===')
    print('E: min %.6f max %.6f neg frac %.5f' % (np.min(E), np.max(E), np.mean(E < 0)))
    ratio = C1**2 / (8 * A * np.abs(E))
    print('disc ratio C1^2/(8A|E|): min %.4f max %.4f mean %.4f frac<1 %.5f'
          % (np.min(ratio), np.max(ratio), np.mean(ratio), np.mean(ratio < 1)))
    ii, jj = np.unravel_index(np.argmax(ratio), ratio.shape)
    print('  ratio max location (u,v) = (%.3f, %.3f), E=%.5f C1=%.5f D=%.5f'
          % (u[1 + ii], v[1 + jj], E[ii, jj], C1[ii, jj], D[ii, jj]))
    # parabola max value 2E + C1^2/(4A) should be < 0
    pmax = 2 * E + C1**2 / (4 * A)
    print('parabola max 2E + C1^2/(4A): min %.6f max %.6f neg frac %.5f'
          % (np.min(pmax), np.max(pmax), np.mean(pmax < 0)))
    # direct: 2 s N_u from the quadratic form
    two_s_N = -A * D**2 + C1 * D + 2 * E
    print('2 s N_u (quad form): min %.6f max %.6f neg frac %.5f'
          % (np.min(two_s_N), np.max(two_s_N), np.mean(two_s_N < 0)))
    # direct N_u for comparison
    num_u = (-Wi**4 * s**3 + 2 * Wi**2 * s**3 + 2 * sq2 * Wi * ri**3 * s * (p / (2 * s))
             - 4 * q**2 * ri**2 * s + 2 * sq2 * q * ri**3 * s**2
             + 4 * ri**3 * a * (p / (2 * s)) + 2 * ri**2 * a * b * s + ri**2 * s**3 - s**3)
    print('2 s N_u (direct): min %.6f max %.6f neg frac %.5f; recon err %.2e'
          % (np.min(2 * s * num_u), np.max(2 * s * num_u), np.mean(2 * s * num_u < 0),
             np.max(np.abs(two_s_N - 2 * s * num_u))))
    # where does E become positive (if anywhere)? where does ratio exceed 1?
    if np.sum(E >= 0) > 0:
        idx = np.argwhere(E >= 0)
        print('  E>=0 count %d, locations (u,v): %s' % (len(idx), [(round(float(u[1+i]),3), round(float(v[1+j]),3)) for i, j in idx[:10]]))
    if np.sum(ratio >= 1) > 0:
        idx = np.argwhere(ratio >= 1)
        print('  ratio>=1 count %d, locations (u,v): %s' % (len(idx), [(round(float(u[1+i]),3), round(float(v[1+j]),3)) for i, j in idx[:10]]))
