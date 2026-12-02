"""E2-2c-19: Du Dtilde の分子の Dtilde-二次式の各係数の符号の数値診断。

N_u = (1/2)[ -r^2 s D^2 + sqrt2 r^2 (r(Od-Op) + 2 s^2 w) D + 2 D0 ]
  D0 = s [ r^3 Rd (Od-Op) + r^2 s^2 Rd^2 - 2 r^2 s^2 (Wd-Wp)^2
           + 2 r^3 s^2 (Wd-Wp) + s^2 (1-w^2)(r^2-(1-w^2)) ]
ここで D = Dtilde, Rd=(a+b)/(sqrt2 s), Rp=(b-a)/(sqrt2 s)=w-D/(sqrt2 s),
Od=(pv+p)/(sqrt2 s), Op=(pv-p)/(sqrt2 s), Wd=(qv+q)/(sqrt2 s), Wp=(qv-q)/(sqrt2 s)。
"""
import numpy as np
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from WedgeEvolution import run

N = 400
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

Rd = (a + b) / (sq2 * s)
Rp = (b - a) / (sq2 * s)
Od = (pv + p) / (sq2 * s)
Op = (pv - p) / (sq2 * s)
Wd = (qv + q) / (sq2 * s)
Wp = (qv - q) / (sq2 * s)
D = sq2 * s * Wi - (b - a)
z = Wd - Wp  # = sqrt2 q / s > 0

def show(name, A):
    print(f'  {name}: [{np.min(A):+.4f}, {np.max(A):+.4f}] mean {np.mean(A):+.4f} '
          f'neg frac {np.mean(A < 0):.4f} pos frac {np.mean(A > 0):.4f}')

print('--- proper variables ---')
show('Rd (r dot, <0 ?)', Rd)
show('Rp (r prime)', Rp)
show('Od - Op (= sqrt2 p/s)', Od - Op)
show('z = Wd - Wp (= sqrt2 q/s)', z)
show('r', ri)
show('z - r', z - ri)
show('r^2 - (1-w^2)', ri**2 - (1 - Wi**2))

print('--- D-polynomial coefficients (N = (1/2)(c2 D^2 + c1 D + 2 D0)) ---')
c2 = -ri**2 * s
show('c2 = -r^2 s', c2)
c1 = sq2 * ri**2 * (ri * (Od - Op) + 2 * s**2 * Wi)
show('c1 = sqrt2 r^2 (r(Od-Op) + 2 s^2 w)', c1)
show('  r(Od-Op) + 2 s^2 w', ri * (Od - Op) + 2 * s**2 * Wi)
show('  r(Od-Op)', ri * (Od - Op))
show('  2 s^2 w', 2 * s**2 * Wi)
D0 = s * (ri**3 * Rd * (Od - Op) + ri**2 * s**2 * Rd**2
          - 2 * ri**2 * s**2 * z**2 + 2 * ri**3 * s**2 * z
          + s**2 * (1 - Wi**2) * (ri**2 - (1 - Wi**2)))
show('D0', D0)
print('--- D0 pieces ---')
show('r^3 Rd (Od-Op)', ri**3 * Rd * (Od - Op))
show('r^2 s^2 Rd^2', ri**2 * s**2 * Rd**2)
show('-2 r^2 s^2 z^2 + 2 r^3 s^2 z = 2 r^2 s^2 z (r-z)', 2 * ri**2 * s**2 * z * (ri - z))
show('s^2 (1-w^2)(r^2-(1-w^2))', s**2 * (1 - Wi**2) * (ri**2 - (1 - Wi**2)))
print('--- reconstruction check ---')
N_recon = 0.5 * (c2 * D**2 + c1 * D + 2 * D0)
num_u = (-Wi**4 * s**3 + 2 * Wi**2 * s**3 + 2 * sq2 * Wi * ri**3 * s * (p / (2 * s))
         - 4 * q**2 * ri**2 * s + 2 * sq2 * q * ri**3 * s**2
         + 4 * ri**3 * a * (p / (2 * s)) + 2 * ri**2 * a * b * s + ri**2 * s**3 - s**3)
print('  max |N_recon - N_u| = %.2e' % np.max(np.abs(N_recon - num_u)))
print('  D0 sign vs D: corr(D0, D) = %.4f' % np.corrcoef(D0.ravel(), D.ravel())[0, 1])
print('  c1 sign vs D: corr(c1, D) = %.4f' % np.corrcoef(c1.ravel(), D.ravel())[0, 1])
# Where is D0 positive? near corner?
ii, jj = np.unravel_index(np.argmax(D0), D0.shape)
print('  D0 max location (u,v) = (%.3f, %.3f), D there = %.4f' % (u[1 + ii], v[1 + jj], D[ii, jj]))
ii, jj = np.unravel_index(np.argmax(c1), c1.shape)
print('  c1 max location (u,v) = (%.3f, %.3f), D there = %.4f' % (u[1 + ii], v[1 + jj], D[ii, jj]))
# c1 decomposition: is r(Od-Op) + 2 s^2 w ever positive?
print('  c1 > 0 frac = %.4f' % np.mean(c1 > 0))
# check the pair: 2 r^2 s^2 z (r-z) vs r^3 Rd (Od-Op) + r^2 s^2 Rd^2
print('  W-pair + Rd-pair: mean %.4f, neg frac %.4f' %
      (np.mean(2 * ri**2 * s**2 * z * (ri - z) + ri**3 * Rd * (Od - Op) + ri**2 * s**2 * Rd**2),
       np.mean(2 * ri**2 * s**2 * z * (ri - z) + ri**3 * Rd * (Od - Op) + ri**2 * s**2 * Rd**2 < 0)))
