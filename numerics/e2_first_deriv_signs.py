"""E2-2c-18 (2026-11-24): Dtilde の符号論のための第1微分の単調性の数値診断。

WedgeEvolution.py の発展 (N=400, u,v in [0,1]) から中心差分で
Du r, Dv r, Du Om, Dv Om, Du W, Dv W, Du r + Dv r の符号を検証し、
Dtilde = sqrt(2)*sqrt(Om)*W - (Dv r - Du r) とその有限差分の
Du Dtilde, Dv Dtilde, Duv Dtilde の符号を検証する。
さらに c-17 の Du Dtilde / Dv Dtilde の分子の各項のバランスを調べ、
符号補題だけでは符号が決まらない (項が競合する) ことを確認する。
フロートの桁は証明に使わない。Lean の定理が本体。
"""
import numpy as np
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from WedgeEvolution import run

N = 400
u, v, r, Om, W, hu, hv = run(N, 1.0, 1.0)
print('filled frac', np.isfinite(r).mean())
print('r range', np.nanmin(r), np.nanmax(r), 'Om range', np.nanmin(Om), np.nanmax(Om))

# interior grid i,j in [1,N-1]
def du(A):
    return (A[2:, 1:-1] - A[:-2, 1:-1]) / (2 * hu)
def dv(A):
    return (A[1:-1, 2:] - A[1:-1, :-2]) / (2 * hv)

ri, Omi, Wi = r[1:-1, 1:-1], Om[1:-1, 1:-1], W[1:-1, 1:-1]
ru, rv = du(r), dv(r)
Omu, Omv = du(Om), dv(Om)
Wu, Wv = du(W), dv(W)
s = np.sqrt(Omi)
su, sv = Omu / (2 * s), Omv / (2 * s)

def report(name, A, good):
    bad = np.sum(~good)
    print(f'{name}: min={np.min(A):+.6f} max={np.max(A):+.6f} '
          f'violations={bad}/{A.size}')

print('--- first-derivative sign claims (interior) ---')
report('Du r  (<0)', ru, ru < 0)
report('Dv r  (<=0)', rv, rv <= 0)
report('Du Om (<0)', Omu, Omu < 0)
report('Dv Om (<0)', Omv, Omv < 0)
report('Du W  (>0)', Wu, Wu > 0)
report('Dv W  (>=0)', Wv, Wv >= 0)
report('Du r + Dv r (<0)', ru + rv, ru + rv < 0)
print('Du r min location (u,v):', u[1 + np.unravel_index(np.argmax(ru), ru.shape)[0]],
      v[1 + np.unravel_index(np.argmax(ru), ru.shape)[1]])
print('Dv r max:', np.max(rv), ' Dv W min:', np.min(Wv))

# Dtilde and its finite differences
Dt = np.sqrt(2) * s * Wi - (rv - ru)
print('--- Dtilde ---')
print(f'Dtilde: min={np.min(Dt):+.6f} max={np.max(Dt):+.6f} '
      f'neg frac={np.mean(Dt < 0):.5f}')
# finite differences of Dt on the interior-of-interior grid (i,j in [2,N-2])
def du2(A):
    return (A[2:, 1:-1] - A[:-2, 1:-1]) / (2 * hu)
def dv2(A):
    return (A[1:-1, 2:] - A[1:-1, :-2]) / (2 * hv)
DuDt = du2(Dt)
DvDt = dv2(Dt)
DuvDt = (Dt[2:, 2:] - Dt[2:, :-2] - Dt[:-2, 2:] + Dt[:-2, :-2]) / (4 * hu * hv)
print(f'Du Dtilde (fd): min={np.min(DuDt):+.6f} max={np.max(DuDt):+.6f} '
      f'neg frac={np.mean(DuDt < 0):.5f}')
print(f'Dv Dtilde (fd): min={np.min(DvDt):+.6f} max={np.max(DvDt):+.6f} '
      f'neg frac={np.mean(DvDt < 0):.5f}')
print(f'Duv Dtilde (fd): min={np.min(DuvDt):+.6f} max={np.max(DuvDt):+.6f} '
      f'neg frac={np.mean(DuvDt < 0):.5f} '
      f'nonneg count={np.sum(DuvDt >= 0)}')

# --- term balance of the c-17 numerator formulas ---
# Du Dtilde numerator (denominator 2 r^3 s > 0):
#   -W^4 s^3 + 2 W^2 s^3 + 2 sqrt2 W r^3 s su - 4 (DuW)^2 r^2 s
#   + 2 sqrt2 DuW r^3 s^2 + 4 r^3 Du r su + 2 r^2 Du r Dv r s + r^2 s^3 - s^3
sq2 = np.sqrt(2)
terms_u = {
    '-W^4 s^3': -Wi**4 * s**3,
    '2W^2 s^3': 2 * Wi**2 * s**3,
    '2s2 W r^3 s su': 2 * sq2 * Wi * ri**3 * s * su,
    '-4(DuW)^2 r^2 s': -4 * Wu**2 * ri**2 * s,
    '2s2 DuW r^3 s^2': 2 * sq2 * Wu * ri**3 * s**2,
    '4 r^3 Du r su': 4 * ri**3 * ru * su,
    '2 r^2 Du r Dv r s': 2 * ri**2 * ru * rv * s,
    'r^2 s^3 - s^3': ri**2 * s**3 - s**3,
}
num_u = sum(terms_u.values())
print('--- Du Dtilde numerator terms (each: min, max, mean) ---')
for k, t in terms_u.items():
    print(f'  {k}: [{np.min(t):+.4f}, {np.max(t):+.4f}] mean {np.mean(t):+.4f}')
print(f'  SUM: [{np.min(num_u):+.4f}, {np.max(num_u):+.4f}] '
      f'neg frac={np.mean(num_u < 0):.5f}')
# cross-check: numerator/(2 r^3 s) vs finite-difference Du Dtilde on matching grid
DuDt_formula = num_u / (2 * ri**3 * s)
print(f'  formula vs fd Du Dtilde: max abs diff = '
      f'{np.max(np.abs(DuDt_formula[1:-1, 1:-1] - DuDt)):.2e}')

# Dv Dtilde numerator:
#   W^4 s^3 - 2 W^2 s^3 + 2 sqrt2 W r^3 s sv + 4 (DvW)^2 r^2 s
#   + 2 sqrt2 DvW r^3 s^2 - 4 r^3 Dv r sv - 2 r^2 Du r Dv r s - r^2 s^3 + s^3
terms_v = {
    'W^4 s^3': Wi**4 * s**3,
    '-2W^2 s^3': -2 * Wi**2 * s**3,
    '2s2 W r^3 s sv': 2 * sq2 * Wi * ri**3 * s * sv,
    '4(DvW)^2 r^2 s': 4 * Wv**2 * ri**2 * s,
    '2s2 DvW r^3 s^2': 2 * sq2 * Wv * ri**3 * s**2,
    '-4 r^3 Dv r sv': -4 * ri**3 * rv * sv,
    '-2 r^2 Du r Dv r s': -2 * ri**2 * ru * rv * s,
    '-r^2 s^3 + s^3': -ri**2 * s**3 + s**3,
}
num_v = sum(terms_v.values())
print('--- Dv Dtilde numerator terms (each: min, max, mean) ---')
for k, t in terms_v.items():
    print(f'  {k}: [{np.min(t):+.4f}, {np.max(t):+.4f}] mean {np.mean(t):+.4f}')
print(f'  SUM: [{np.min(num_v):+.4f}, {np.max(num_v):+.4f}] '
      f'neg frac={np.mean(num_v < 0):.5f}')
DvDt_formula = num_v / (2 * ri**3 * s)
print(f'  formula vs fd Dv Dtilde: max abs diff = '
      f'{np.max(np.abs(DvDt_formula[1:-1, 1:-1] - DvDt)):.2e}')
