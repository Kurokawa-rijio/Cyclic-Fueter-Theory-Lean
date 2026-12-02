"""E2-2c-19 (2026-11-24): Du Dtilde の分子の鋭い評価のための分解の探索。

c-17 の分子 (分母 2 r^3 s > 0, s = sqrt(Om), su = Du Om/(2s)):
  N_u = -W^4 s^3 + 2 W^2 s^3 + 2 sqrt2 W r^3 s su - 4 (DuW)^2 r^2 s
        + 2 sqrt2 DuW r^3 s^2 + 4 r^3 Du r su + 2 r^2 Du r Dv r s + r^2 s^3 - s^3
su = p/(2s) (p := Du Om) を代入した形:
  N_u = -s^3 (w^2-1)^2 + r^2 s^3 + sqrt2 w r^3 p + 2 r^3 a p/s + 2 r^2 s a b
        - 4 r^2 s q^2 + 2 sqrt2 q r^3 s^2
  (a := Du r, b := Dv r, q := Du W, w := W, p := Du Om)

検証する分解:
  D1: q についての平方完成
      -4 r^2 s q^2 + 2 sqrt2 q r^3 s^2
        = -4 r^2 s (q - r s/(2 sqrt2))^2 + (1/2) r^4 s^3
      残り R1 = r^2 s^3 + (1/2) r^4 s^3 + sqrt2 w r^3 p + 2 r^3 a p/s + 2 r^2 s a b
      R1 <= 0 か?
  D2: b を Dtilde の定義 b = a + sqrt2 s w - Dtilde で消去した形。
      2 r^2 s a b = 2 r^2 s a^2 + 2 sqrt2 r^2 s^2 w a - 2 r^2 s a Dtilde
      a についての平方完成も試す。
  D3: 和・差変数 (S = a+b, Dr = b-a = sqrt2 s w - Dtilde) による書き換え。
      2 r^2 s a b = (r^2 s/2)(S^2 - Dr^2)

フロートの桁は証明に使わない。Lean の定理が本体。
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
su = p / (2 * s)
sq2 = np.sqrt(2)

Dt = sq2 * s * Wi - (b - a)
print('Dtilde: min %.6f max %.6f neg frac %.5f' % (np.min(Dt), np.max(Dt), np.mean(Dt < 0)))
print('W range [%.4f, %.4f], r range [%.4f, %.4f], s range [%.4f, %.4f]' %
      (np.min(Wi), np.max(Wi), np.min(ri), np.max(ri), np.min(s), np.max(s)))

# full numerator, direct formula
num_u = (-Wi**4 * s**3 + 2 * Wi**2 * s**3 + 2 * sq2 * Wi * ri**3 * s * su
         - 4 * q**2 * ri**2 * s + 2 * sq2 * q * ri**3 * s**2
         + 4 * ri**3 * a * su + 2 * ri**2 * a * b * s + ri**2 * s**3 - s**3)
print('N_u: min %.6f max %.6f neg frac %.5f' % (np.min(num_u), np.max(num_u), np.mean(num_u < 0)))

def show(name, A):
    print(f'  {name}: [{np.min(A):+.4f}, {np.max(A):+.4f}] mean {np.mean(A):+.4f} '
          f'neg frac {np.mean(A < 0):.4f} pos frac {np.mean(A > 0):.4f}')

print('--- individual terms of N_u (rewritten form) ---')
show('-s^3 (w^2-1)^2', -s**3 * (Wi**2 - 1)**2)
show('r^2 s^3', ri**2 * s**3)
show('sqrt2 w r^3 p', sq2 * Wi * ri**3 * p)
show('2 r^3 a p/s', 2 * ri**3 * a * p / s)
show('2 r^2 s a b', 2 * ri**2 * s * a * b)
show('-4 r^2 s q^2', -4 * ri**2 * s * q**2)
show('2 sqrt2 q r^3 s^2', 2 * sq2 * q * ri**3 * s**2)

print('--- D1: square completion in q ---')
sq_term = -4 * ri**2 * s * (q - ri * s / (2 * sq2))**2
show('-4 r^2 s (q - rs/(2s2))^2', sq_term)
R1 = ri**2 * s**3 + 0.5 * ri**4 * s**3 + sq2 * Wi * ri**3 * p \
    + 2 * ri**3 * a * p / s + 2 * ri**2 * s * a * b
show('R1', R1)
# check identity N_u = -s^3(w^2-1)^2 + sq_term + R1
print('  D1 identity max err: %.2e' % np.max(np.abs(
    num_u - (-s**3 * (Wi**2 - 1)**2 + sq_term + R1))))
print('--- R1 terms ---')
show('r^2 s^3', ri**2 * s**3)
show('(1/2) r^4 s^3', 0.5 * ri**4 * s**3)
show('sqrt2 w r^3 p', sq2 * Wi * ri**3 * p)
show('2 r^3 a p/s', 2 * ri**3 * a * p / s)
show('2 r^2 s a b', 2 * ri**2 * s * a * b)

print('--- D2: eliminate b via Dtilde, then complete square in a ---')
# 2 r^2 s a b = 2 r^2 s a^2 + 2 sq2 r^2 s^2 w a - 2 r^2 s a Dt
# a-terms: 2 r^3 a p/s + 2 r^2 s a^2 + 2 sq2 r^2 s^2 w a
#   = 2 r^2 s [a^2 + a (r p/s^2 + sq2 s w)]
#   = 2 r^2 s (a + (r p/(2 s^2) + s w/sq2))^2 - 2 r^2 s (r p/(2 s^2) + s w/sq2)^2
shift = ri * p / (2 * s**2) + s * Wi / sq2
sq_a = 2 * ri**2 * s * (a + shift)**2
rem_a = -2 * ri**2 * s * shift**2
show('2 r^2 s (a + shift)^2', sq_a)
show('-2 r^2 s shift^2', rem_a)
R2 = (ri**2 * s**3 + 0.5 * ri**4 * s**3 + sq2 * Wi * ri**3 * p
      + rem_a - 2 * ri**2 * s * a * Dt)
show('R2 (after q-square, a-square, b-elim)', R2)
print('  D2 identity max err: %.2e' % np.max(np.abs(
    num_u - (-s**3 * (Wi**2 - 1)**2 + sq_term + sq_a + R2))))
print('--- R2 terms ---')
show('r^2 s^3', ri**2 * s**3)
show('(1/2) r^4 s^3', 0.5 * ri**4 * s**3)
show('sqrt2 w r^3 p', sq2 * Wi * ri**3 * p)
show('-2 r^2 s shift^2', rem_a)
show('-2 r^2 s a Dtilde', -2 * ri**2 * s * a * Dt)

print('--- D3: sum/difference variables ---')
S = a + b
Dr = b - a
show('S = a+b', S)
show('Dr = b-a', Dr)
print('  Dr - (sq2 s w - Dt) max err: %.2e' % np.max(np.abs(Dr - (sq2 * s * Wi - Dt))))
ab_term = 2 * ri**2 * s * a * b
ab_alt = (ri**2 * s / 2) * (S**2 - Dr**2)
print('  ab identity max err: %.2e' % np.max(np.abs(ab_term - ab_alt)))
show('(r^2 s/2) S^2', (ri**2 * s / 2) * S**2)
show('-(r^2 s/2) Dr^2', -(ri**2 * s / 2) * Dr**2)
# Dr^2 = 2 s^2 w^2 - 2 sq2 s w Dt + Dt^2
show('-(r^2 s/2)(2 s^2 w^2)', -(ri**2 * s / 2) * (2 * s**2 * Wi**2))
show('+(r^2 s/2)(2 sq2 s w Dt)', (ri**2 * s / 2) * (2 * sq2 * s * Wi * Dt))
show('-(r^2 s/2) Dt^2', -(ri**2 * s / 2) * Dt**2)

print('--- combined candidate: q-square + D3 for ab ---')
# N_u = -s^3(w^2-1)^2 + sq_term + R1, and in R1 replace 2r^2 s a b by D3 form
R1d3 = (ri**2 * s**3 + 0.5 * ri**4 * s**3 + sq2 * Wi * ri**3 * p
        + 2 * ri**3 * a * p / s + (ri**2 * s / 2) * (S**2 - Dr**2))
show('R1 (D3 form)', R1d3)
print('  identity max err: %.2e' % np.max(np.abs(R1 - R1d3)))
