/-
  II.5 の段 2c：体の上で、交換子 [e_k, e_m]v − Σ_x br_x e_x v を 1 段目の解で書いたもの（`Tw`）と、捩れの式の分子 n_i の関係。

  * `NN`：n_i を p = λ₀ − λ₁、q = λ₀ − λ₂、r = λ₁ − λ₂ で書いた短い式。`TP_i`：(p, q, r の単項式)·Tw = NN i（このファイルは i ≤ 5）。
  * 続き：`SecondStageJetTorsionB`（残りの `TP_i`、λ_j の行、`LP_0`）、
    `SecondStageJetTorsionC`（`nN_i`、`T_i`：n_i と Tw の関係、`Tl_kmv`：v = λ_j の行は 0、`L0_jet`：L0j = e₀B の短い式）。
-/
import CFT.Cartan.SecondStageJet

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K]

/-- 体の点のデータ（定義） -/
def ptK (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) : Pt K :=
  ⟨1 / 2, l0 - l1, l0 - l2, l1 - l2, (l0 - l1)⁻¹, (l0 - l2)⁻¹, (l1 - l2)⁻¹, l2, al, be, ga, et, f0, f1, f2, f3⟩

/-- 枠の構造定数 [e_k, e_m] = Σ_x br_x e_x（k < m、定義） -/
def brw (P : Pt K) : Fin 3 → Fin 3 → Fin 3 → K
  | 0, 1, 0 => P.be*P.r^2
  | 0, 1, 1 => -(P.al*P.q^2)
  | 0, 1, 2 => -(P.et*P.p^2)
  | 0, 2, 0 => -(P.ga*P.r^2)
  | 0, 2, 1 => P.et*P.q^2
  | 0, 2, 2 => P.al*P.p^2
  | 1, 2, 0 => -(P.et*P.r^2)
  | 1, 2, 1 => P.ga*P.q^2
  | 1, 2, 2 => P.be*P.p^2
  | _, _, _ => 0

/-- 交換子の行：D_k X_m v − D_m X_k v − Σ_x br_x X_x v（定義）。`brw` は k < m だけの表なので、交換子の式の意味をもつのも k < m のときだけ -/
def Tw (P : Pt K) (E : Fin 3 → Fin 4 → K) (k m : Fin 3) (v : Fin 7) : K :=
  DX P (X P k) (E k) m v - DX P (X P m) (E m) k v - ∑ x, brw P k m x * X P x v

/-- 捩れの式の分子の短い式（定義） -/
def NN (P : Pt K) (E : Fin 3 → Fin 4 → K) : Fin 12 → K
  | 0 => (-P.p^3*P.q*(P.q^2 - P.q*P.r + P.r^2))*(P.be*P.l2) + (-2*P.p^5*P.q^3*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*(P.al^2*P.be) + (P.p^3*P.q^2*(10*P.q^5 - 30*P.q^4*P.r + 51*P.q^3*P.r^2 - 50*P.q^2*P.r^3 + 21*P.q*P.r^4 - 6*P.r^5))*(P.al*P.et*P.ga) + (P.p^5*P.q*(4*P.q^2 - 3*P.q*P.r + 2*P.r^2))*(P.al*P.f3) + (-2*P.p^5*P.q*P.r^2*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2))*(P.be^3) + (-P.p^3*P.r^2*(14*P.q^5 - 25*P.q^4*P.r + 26*P.q^3*P.r^2 - 17*P.q^2*P.r^3 + 10*P.q*P.r^4 - 2*P.r^5))*(P.be*P.ga^2) + (-3*P.p^5*P.q^2*P.r^2*(P.q + P.r))*(P.be*P.et^2) + (2*P.p^3*P.q*P.r^2*(2*P.q^2 - 2*P.q*P.r + P.r^2))*(P.be*P.f2) + (-P.p^5*P.q*(P.q + P.r))*(P.be) + (P.p^3*P.r^2*(8*P.q^3 - 9*P.q^2*P.r + 6*P.q*P.r^2 - P.r^3))*(P.f1*P.ga) + (P.p^5*P.q*(5*P.q^2 - P.q*P.r + 2*P.r^2))*(P.et*P.f0) + (P.p^4*P.q*P.r)*(E 0 3) + (P.p^3*P.q*P.r^2)*(E 1 2)
  | 1 => (P.p^2*P.r*(2*P.q^2 + 3*P.q*P.r - P.r^2))*(P.ga*P.l2) + (2*P.p^6*P.r*(2*P.q + P.r)*(3*P.q - P.r))*(P.al^2*P.ga) + (-2*P.p^5*P.q^2*(2*P.q^2 + 3*P.r^2))*(P.al*P.be*P.et) + (-2*P.p^5*(7*P.q^2 - 2*P.q*P.r + 3*P.r^2))*(P.al*P.f0) + (-2*P.p^5*P.r^2*(4*P.q^2 - 2*P.q*P.r + P.r^2))*(P.be^2*P.ga) + (4*P.p^5*P.r^2)*(P.be*P.f1) + (2*P.p^2*P.r^2*(16*P.q^5 - 20*P.q^4*P.r + 16*P.q^3*P.r^2 - 4*P.q^2*P.r^3 + 5*P.q*P.r^4 - P.r^5))*(P.ga^3) + (2*P.p^5*P.q^2*P.r*(4*P.q + 5*P.r))*(P.et^2*P.ga) + (-2*P.p^2*P.r^2*(2*P.q - P.r)*(6*P.q^2 - 5*P.q*P.r + 3*P.r^2))*(P.f2*P.ga) + (P.p^3*P.r^2*(3*P.q - P.r))*(P.ga) + (-10*P.p^4*P.q^2*P.r)*(P.et*P.f3) + (2*P.p^5)*(E 0 0) + (2*P.p^3*P.r^2)*(E 2 2)
  | 2 => (P.p^2*P.r^2)*(P.et*P.l2) + (2*P.p^4*P.r^2*(3*P.q^2 + P.r^2))*(P.al^2*P.et) + (-2*P.p^4*P.q*(2*P.q^3 - 4*P.q^2*P.r - P.q*P.r^2 + 6*P.r^3))*(P.al*P.be*P.ga) + (-2*P.p^4*(2*P.q^2 + 3*P.r^2))*(P.al*P.f1) + (-2*P.p^4*P.r^4)*(P.be^2*P.et) + (-2*P.p^4*(3*P.q^2 - 2*P.q*P.r + 4*P.r^2))*(P.be*P.f0) + (2*P.p*P.r^2*(9*P.q^5 - 3*P.q^4*P.r + 5*P.q^3*P.r^2 - 3*P.q^2*P.r^3 + 9*P.q*P.r^4 - P.r^5))*(P.et*P.ga^2) + (2*P.p^2*P.r*(P.q^3 - 4*P.q^2*P.r + 2*P.q*P.r^2 - P.r^3))*(P.f3*P.ga) + (4*P.p^3*P.q^2*P.r^3)*(P.et^3) + (-2*P.p^2*P.r^2*(3*P.q^2 + 2*P.r^2))*(P.et*P.f2) + (P.p^3*P.r^2)*(P.et) + (2*P.p^4)*(E 1 0) + (-2*P.p^3*P.r)*(E 2 3)
  | 3 => (P.p^3*(4*P.q^5 - 16*P.q^4*P.r + 16*P.q^3*P.r^2 - 9*P.q^2*P.r^3 - P.q*P.r^4 + P.r^5))*(P.al*P.l2) + (2*P.p^5*P.q^2*(12*P.q^5 - 48*P.q^4*P.r + 72*P.q^3*P.r^2 - 69*P.q^2*P.r^3 + 33*P.q*P.r^4 - 10*P.r^5))*(P.al^3) + (-2*P.p^5*P.r^5*(10*P.q^2 - 9*P.q*P.r + 9*P.r^2))*(P.al*P.be^2) + (P.p^3*P.q^2*P.r^2*(14*P.q^5 - 82*P.q^4*P.r + 131*P.q^3*P.r^2 - 106*P.q^2*P.r^3 + 47*P.q*P.r^4 - 10*P.r^5))*(P.al*P.ga^2) + (P.p^4*P.q^2*P.r^2*(24*P.q^4 - 96*P.q^3*P.r + 131*P.q^2*P.r^2 - 96*P.q*P.r^3 + 21*P.r^4))*(P.al*P.et^2) + (2*P.p^3*P.q^2*P.r^3*(7*P.q^2 - 8*P.q*P.r + 6*P.r^2))*(P.al*P.f2) + (P.p^4*(4*P.q^5 - 12*P.q^4*P.r + 11*P.q^3*P.r^2 - 6*P.q^2*P.r^3 - P.r^5))*(P.al) + (P.p^3*P.r^4*(66*P.q^5 - 213*P.q^4*P.r + 258*P.q^3*P.r^2 - 183*P.q^2*P.r^3 + 54*P.q*P.r^4 - 10*P.r^5))*(P.be*P.et*P.ga) + (-P.p^4*P.r^3*(6*P.q^3 - 7*P.q^2*P.r + 5*P.q*P.r^2 + 4*P.r^3))*(P.be*P.f3) + (P.p^3*P.q^3*P.r^2*(7*P.q^2 - 6*P.q*P.r + 3*P.r^2))*(P.f0*P.ga) + (P.p^5*P.r^3*(2*P.q^2 - 13*P.q*P.r + 5*P.r^2))*(P.et*P.f1) + (P.p^3*P.q^2*P.r^3)*(E 0 2) + (-P.p^4*P.q*P.r^3)*(E 1 3)
  | 4 => (P.p^2*P.q^2*(2*P.q^2 - 2*P.q*P.r + P.r^2))*(P.et*P.l2) + (2*P.p^4*P.q^4*(6*P.q^2 - 6*P.q*P.r + 5*P.r^2))*(P.al^2*P.et) + (2*P.p^4*P.r^3*(6*P.q^3 - P.q^2*P.r - 4*P.q*P.r^2 + 2*P.r^3))*(P.al*P.be*P.ga) + (-2*P.p^4*P.r^2*(4*P.q^2 - 2*P.q*P.r + 3*P.r^2))*(P.al*P.f1) + (6*P.p^6*P.q^2*P.r^2)*(P.be^2*P.et) + (-2*P.p^4*P.r^2*(3*P.q^2 + 2*P.r^2))*(P.be*P.f0) + (2*P.p*P.q^2*P.r^2*(3*P.q^5 + 3*P.q^4*P.r + 3*P.q^3*P.r^2 + P.q^2*P.r^3 - 3*P.q*P.r^4 + 9*P.r^5))*(P.et*P.ga^2) + (-2*P.p^2*P.q*P.r^2*(P.q^3 - 2*P.q^2*P.r + 4*P.q*P.r^2 - P.r^3))*(P.f3*P.ga) + (4*P.p^3*P.q^3*P.r^2*(3*P.q^2 - 3*P.q*P.r + P.r^2))*(P.et^3) + (-2*P.p^2*P.q^2*P.r^2*(2*P.q^2 + 3*P.r^2))*(P.et*P.f2) + (P.p^3*P.q^2*(2*P.q^2 - P.r^2))*(P.et) + (2*P.p^4*P.r^2)*(E 0 1) + (-2*P.p^3*P.q*P.r^2)*(E 2 3)
  | 5 => (P.p^2*P.q*(10*P.q^4 - 28*P.q^3*P.r + 27*P.q^2*P.r^2 - 15*P.q*P.r^3 + 2*P.r^4))*(P.ga*P.l2) + (2*P.p^5*P.q^2*(30*P.q^4 - 54*P.q^3*P.r + 77*P.q^2*P.r^2 - 46*P.q*P.r^3 + 20*P.r^4))*(P.al^2*P.ga) + (2*P.p^5*P.r^4*(3*P.q^2 + 2*P.r^2))*(P.al*P.be*P.et) + (4*P.p^5*P.q^2*(6*P.q^2 - 6*P.q*P.r + 5*P.r^2))*(P.al*P.f0) + (6*P.p^6*P.q*P.r^2*(P.q^2 + P.q*P.r + 2*P.r^2))*(P.be^2*P.ga) + (10*P.p^7*P.r^2)*(P.be*P.f1) + (6*P.p^2*P.q^4*P.r^2*(P.q^3 - 7*P.q^2*P.r + 10*P.q*P.r^2 - 8*P.r^3))*(P.ga^3) + (2*P.p^5*P.q*P.r^2*(6*P.q^3 - 12*P.q^2*P.r + 19*P.q*P.r^2 - 4*P.r^3))*(P.et^2*P.ga) + (2*P.p^2*P.q^2*P.r^2*(5*P.q^3 - P.q^2*P.r - 4*P.q*P.r^2 + 4*P.r^3))*(P.f2*P.ga) + (P.p^3*P.q^2*(10*P.q^3 - 18*P.q^2*P.r + 9*P.q*P.r^2 - 3*P.r^3))*(P.ga) + (2*P.p^4*P.q*P.r^2*(12*P.q^2 - 12*P.q*P.r + 5*P.r^2))*(P.et*P.f3) + (2*P.p^5*P.r^2)*(E 1 1) + (-2*P.p^3*P.q^2*P.r^2)*(E 2 2)
  | 6 => (-P.q^2*P.r*(2*P.q^2 + P.r^2))*(P.et*P.l2) + (-2*P.p*P.q^2*P.r*(6*P.q^5 - 6*P.q^4*P.r + 5*P.q^3*P.r^2 - 3*P.q^2*P.r^3 - P.r^5))*(P.al^2*P.et) + (-2*P.p*P.q*P.r^2*(P.q + P.r)*(2*P.q^4 - 6*P.q^3*P.r + 11*P.q^2*P.r^2 - 6*P.q*P.r^3 + 2*P.r^4))*(P.al*P.be*P.ga) + (-2*P.p^2*P.q*P.r^2*(2*P.q^2 - 2*P.q*P.r + 3*P.r^2))*(P.al*P.f1) + (-2*P.p*P.q^2*P.r^3*(3*P.q^3 - 6*P.q^2*P.r + 3*P.q*P.r^2 + P.r^3))*(P.be^2*P.et) + (-2*P.p^2*P.q*P.r^2*(3*P.q^2 - 2*P.q*P.r + 2*P.r^2))*(P.be*P.f0) + (-2*P.q^2*P.r^3*(3*P.q^4 + 3*P.q^2*P.r^2 + 2*P.q*P.r^3 + P.r^4))*(P.et*P.ga^2) + (4*P.p^2*P.q^2*P.r^3)*(P.f3*P.ga) + (-12*P.p*P.q^5*P.r^3)*(P.et^3) + (2*P.q^2*P.r^3*(2*P.q^2 - P.q*P.r + 2*P.r^2))*(P.et*P.f2) + (-P.p*P.q^2*P.r*(2*P.q^2 + 2*P.q*P.r + P.r^2))*(P.et) + (-2*P.p*P.q*P.r^3)*(E 0 1) + (2*P.p*P.q^2*P.r^2)*(E 1 0)
  | 7 => (P.p*P.q*(4*P.q^3 - 4*P.q^2*P.r + 6*P.q*P.r^2 - 3*P.r^3))*(P.al*P.ga^2) + (-P.p*P.q^2*P.r^2)*(P.al*P.et^2) + (2*P.q^3 - 4*P.q^2*P.r + 5*P.q*P.r^2 - P.r^3)*(P.al*P.f2) + (P.q*P.r^2*(3*P.q^2 + P.r^2))*(P.be*P.et*P.ga) + (P.p*P.q*P.r)*(P.be*P.f3) + (4*P.q^3 - 5*P.q^2*P.r + 4*P.q*P.r^2 + P.r^3)*(P.f0*P.ga) + (2*P.p*P.q*P.r)*(P.et*P.f1) + (P.r)*(E 0 2) + (P.p)*(E 2 0)
  | 8 => (-P.q^2*P.r*(P.q^2 + 3*P.r^2))*(P.al*P.et*P.ga) + (-P.p*P.q*P.r)*(P.al*P.f3) + (-P.p*P.r*(3*P.q^3 - 6*P.q^2*P.r + 4*P.q*P.r^2 - 4*P.r^3))*(P.be*P.ga^2) + (-P.p*P.q^2*P.r^2)*(P.be*P.et^2) + (-P.q^3 + 5*P.q^2*P.r - 4*P.q*P.r^2 + 2*P.r^3)*(P.be*P.f2) + (P.q^3 + 4*P.q^2*P.r - 5*P.q*P.r^2 + 4*P.r^3)*(P.f1*P.ga) + (-2*P.p*P.q*P.r)*(P.et*P.f0) + (P.q)*(E 1 2) + (P.p)*(E 2 1)
  | 9 => (-P.q*P.r*(6*P.q^4 - 11*P.q^3*P.r + 11*P.q^2*P.r^2 - 4*P.q*P.r^3 + P.r^4))*(P.ga*P.l2) + (-P.p^2*P.q^3*P.r*(36*P.q^4 - 66*P.q^3*P.r + 94*P.q^2*P.r^2 - 62*P.q*P.r^3 + 25*P.r^4))*(P.al^2*P.ga) + (P.p^3*P.q*P.r*(P.q + P.r)*(P.q^2 + 2*P.r^2)*(2*P.q^2 + P.r^2))*(P.al*P.be*P.et) + (-P.p^2*P.q^3*P.r*(5*P.q^2 - 10*P.q*P.r + 7*P.r^2))*(P.al*P.f0) + (-3*P.p^2*P.q*P.r^3*(P.q^4 - 4*P.q^3*P.r + 8*P.q^2*P.r^2 - 8*P.q*P.r^3 + 2*P.r^4))*(P.be^2*P.ga) + (-P.p^2*P.q*P.r^3*(7*P.q^2 - 10*P.q*P.r + 5*P.r^2))*(P.be*P.f1) + (-P.q^3*P.r^3*(23*P.q^4 - 32*P.q^3*P.r + 36*P.q^2*P.r^2 - 14*P.q*P.r^3 + 5*P.r^4))*(P.ga^3) + (-P.p^2*P.q^2*P.r^2*(4*P.q^4 + 17*P.q^3*P.r - 24*P.q^2*P.r^2 + 25*P.q*P.r^3 - 4*P.r^4))*(P.et^2*P.ga) + (P.q^3*P.r^3*(7*P.q^2 - 8*P.q*P.r + 7*P.r^2))*(P.f2*P.ga) + (-P.p*P.q*P.r*(6*P.q^4 - 6*P.q^3*P.r + 2*P.q^2*P.r^2 + 2*P.q*P.r^3 - P.r^4))*(P.ga) + (P.p^2*P.q^2*P.r^2*(5*P.q^2 - 7*P.q*P.r + 5*P.r^2))*(P.et*P.f3) + (-P.p^2*P.q^3*P.r)*(E 0 0) + (-P.p^2*P.q*P.r^3)*(E 1 1)
  | 10 => (P.q^3*(10*P.q^4 - 20*P.q^3*P.r + 31*P.q^2*P.r^2 - 18*P.q*P.r^3 + 3*P.r^4))*(P.al*P.et*P.ga) + (P.q^2*(4*P.q^3 - 7*P.q^2*P.r + 5*P.q*P.r^2 - P.r^3))*(P.al*P.f3) + (-P.q*P.r^2*(10*P.q^4 - 16*P.q^3*P.r + 15*P.q^2*P.r^2 - 12*P.q*P.r^3 + 6*P.r^4))*(P.be*P.ga^2) + (P.q^3*P.r^2*(3*P.q^2 - 6*P.q*P.r + 4*P.r^2))*(P.be*P.et^2) + (P.q*P.r^2*(5*P.q^2 - 4*P.q*P.r + 2*P.r^2))*(P.be*P.f2) + (P.q*P.r^2*(7*P.q^2 - 6*P.q*P.r + 5*P.r^2))*(P.f1*P.ga) + (P.q^3*(5*P.q^2 - 6*P.q*P.r + 3*P.r^2))*(P.et*P.f0) + (P.q^2*P.r)*(E 0 3) + (-P.q*P.r^2)*(E 2 1)
  | 11 => (P.q^2*P.r*(6*P.q^4 - 12*P.q^3*P.r + 15*P.q^2*P.r^2 - 16*P.q*P.r^3 + 10*P.r^4))*(P.al*P.ga^2) + (-P.q^2*P.r^3*(4*P.q^2 - 6*P.q*P.r + 3*P.r^2))*(P.al*P.et^2) + (P.q^2*P.r*(2*P.q^2 - 4*P.q*P.r + 5*P.r^2))*(P.al*P.f2) + (-P.r^3*(3*P.q^4 - 18*P.q^3*P.r + 31*P.q^2*P.r^2 - 20*P.q*P.r^3 + 10*P.r^4))*(P.be*P.et*P.ga) + (-P.r^2*(P.q^3 - 5*P.q^2*P.r + 7*P.q*P.r^2 - 4*P.r^3))*(P.be*P.f3) + (P.q^2*P.r*(5*P.q^2 - 6*P.q*P.r + 7*P.r^2))*(P.f0*P.ga) + (P.r^3*(3*P.q^2 - 6*P.q*P.r + 5*P.r^2))*(P.et*P.f1) + (P.q*P.r^2)*(E 1 3) + (P.q^2*P.r)*(E 2 0)

/-- e₀B の短い式（定義） -/
def NL (P : Pt K) : K := (2*P.q^2*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*(P.al*P.l2) + (4*P.p^2*P.q^2*(9*P.q^4 - 23*P.q^3*P.r + 30*P.q^2*P.r^2 - 18*P.q*P.r^3 + 6*P.r^4))*(P.al^3) + (4*P.p^2*P.r*(4*P.q^5 - 12*P.q^4*P.r + 15*P.q^3*P.r^2 - 3*P.q^2*P.r^3 - 6*P.q*P.r^4 + 6*P.r^5))*(P.al*P.be^2) + (12*P.p*P.q^2*P.r^2*(5*P.q^3 - 5*P.q^2*P.r + 4*P.q*P.r^2 - 2*P.r^3))*(P.al*P.ga^2) + (4*P.p*P.q^2*P.r^2*(9*P.q^3 - 23*P.q^2*P.r + 24*P.q*P.r^2 - 6*P.r^3))*(P.al*P.et^2) + (-4*P.q^2*P.r^2*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*(P.al*P.f2) + (P.p*P.q^2*(6*P.q^2 - 15*P.q*P.r + 13*P.r^2))*(P.al) + (-4*P.q*P.r^3*(15*P.q^4 - 48*P.q^3*P.r + 52*P.q^2*P.r^2 - 33*P.q*P.r^3 + 6*P.r^4))*(P.be*P.et*P.ga) + (4*P.p*P.q*P.r^2*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2))*(P.be*P.f3) + (-4*P.p*P.q^2*P.r*(2*P.q^2 - P.q*P.r + 2*P.r^2))*(P.f0*P.ga) + (12*P.p^2*P.q*P.r^3)*(P.et*P.f1)

/-- p, q, r と逆数の関係（定義） -/
def Ok (P : Pt K) : Prop :=
  P.p = P.q - P.r ∧ P.p * P.ip = 1 ∧ P.q * P.iq = 1 ∧ P.r * P.ir = 1 ∧ 2 * P.h = 1 ∧ P.p ≠ 0 ∧ P.q ≠ 0 ∧ P.r ≠ 0

theorem upow {p q r ip iq ir : K} (h1 : p * ip = 1) (h2 : q * iq = 1) (h3 : r * ir = 1) (a b c : ℕ) :
    p ^ a * q ^ b * r ^ c * (ip ^ a * iq ^ b * ir ^ c) = 1 := by
  calc _ = (p * ip) ^ a * (q * iq) ^ b * (r * ir) ^ c := by
        simp only [mul_pow]
        ring
    _ = 1 := by rw [h1, h2, h3, one_pow, one_pow, one_pow, one_mul, one_mul]

theorem TP_0 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 5 * P.q ^ 1 * P.r ^ 0 * Tw P E 0 1 3 = NN P E 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination (((q - r)^3*q^2*(8*q^5 - 42*q^4*r + 63*q^3*r^2 - 44*q^2*r^3 + 9*q*r^4 - 6*r^5))*(al*et*ga) + ((q - r)^5*q*(4*q^2 + q*r + r^2))*(et*f0)) * u 2 0 1 + ((2*(q - r)^3*q^2*(q^5 + 6*q^4*r - 9*q^3*r^2 - 6*q^2*r^3 + 5*q*r^4 - r^5))*(al*et*ga) + ((q - r)^4*q^2*r*(q + r))*(al*f3) + (-2*(q - r)^3*q*r^2*(q^2 - q*r - r^2)*(7*q^2 - 5*q*r + r^2))*(be*ga^2) + ((q - r)^4*q^2*r^2*(q^2 + 16*q*r - 9*r^2))*(be*et^2) + (2*(q - r)^3*q^2*r^2*(2*q - 3*r))*(be*f2) + ((q - r)^3*q*r^2)*(E 1 2)) * u 2 0 0 + ((2*(q - r)^3*q^2*r^2*(q + r)*(3*q^2 + r^2))*(al*et*ga) + (-2*(q - r)^3*q*r^3*(q + r)*(4*q^2 - 2*q*r + r^2))*(be*ga^2) + (-4*(q - r)^4*q^3*r^2*(q + r))*(be*et^2) + (2*(q - r)^3*q*r^3*(q + r))*(be*f2)) * u 3 0 0 + (((q - r)^5*r^3*(9*q^2 - 6*q*r + 2*r^2))*(be*ga^2) + (4*(q - r)^4*q^2*r^2*(3*q^2 - 6*q*r + 4*r^2))*(be*et^2) + ((q - r)^3*r^2*(8*q^3 - 9*q^2*r + 6*q*r^2 - r^3))*(f1*ga)) * u 2 1 0 + ((-2*(q - r)^5*q^3*(6*q^2 - 6*q*r + 5*r^2))*(al^2*be)) * u 0 0 2 + ((2*(q - r)^4*q*(2*q^3 - 4*q^2*r + 2*q*r^2 - r^3))*(al*f3) + (-4*(q - r)^4*q^2*r^2*(3*q^2 - 3*q*r + r^2))*(be*et^2) + ((q - r)^4*q*r)*(E 0 3)) * u 1 0 0 + ((-2*(q - r)^3*q*(2*q^2 - 2*q*r + r^2))*(be*l2) + (-2*(q - r)^4*q*(2*q^2 - r^2))*(be)) * h * u 2 0 2 + ((-(q - r)^3*q*(2*q^2 - 2*q*r + r^2))*(be*l2) + (-(q - r)^4*q*(2*q^2 - r^2))*(be)) * hh + ((-2*(q - r)^3*q*r*(q + r))*(be*l2) + (-2*(q - r)^4*q*r*(q + r))*(be)) * h * u 3 0 0 + ((-(q - r)^3*q*r*(q + r))*(be*l2) + (-(q - r)^4*q*r*(q + r))*(be)) * hh + ((2*(q - r)^3*q*(q^2 + r^2))*(be*l2) + (2*(q - r)^4*q*(q^2 + q*r + r^2))*(be)) * h * u 2 0 0 + (((q - r)^3*q*(q^2 + r^2))*(be*l2) + ((q - r)^4*q*(q^2 + q*r + r^2))*(be)) * hh

theorem TP_1 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    2 * P.p ^ 5 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 2 3 = NN P E 1 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((4*(q - r)^2*q*r^3*(q + r)*(4*q^2 - 2*q*r + r^2))*(ga^3) + (8*(q - r)^3*q^3*r^2*(q + r))*(et^2*ga) + (-4*(q - r)^2*q*r^3*(q + r))*(f2*ga)) * u 3 0 0 + ((2*(q - r)^3*r^2*(16*q^4 - 12*q^3*r - 2*q*r^3 + r^4))*(ga^3) + (2*(q - r)^3*q^2*r*(4*q^3 - 7*q^2*r - 10*q*r^2 + 5*r^3))*(et^2*ga) + (-6*(q - r)^3*r^2*(4*q^2 - 2*q*r + r^2))*(f2*ga) + (-8*(q - r)^4*q^2*r)*(et*f3) + (2*(q - r)^3*r^2)*(E 2 2)) * u 2 0 0 + ((4*(q - r)^2*q*r*(q + r))*(ga*l2) + (4*(q - r)^3*q*r*(q + r))*(ga)) * h * u 3 0 0 + ((2*(q - r)^2*q*r*(q + r))*(ga*l2) + (2*(q - r)^3*q*r*(q + r))*(ga)) * hh + ((2*(q - r)^3*r^2)*(ga*l2) + (-2*(q - r)^3*r*(2*q^2 - q*r + r^2))*(ga)) * h * u 2 0 0 + (((q - r)^3*r^2)*(ga*l2) + (-(q - r)^3*r*(2*q^2 - q*r + r^2))*(ga)) * hh + ((-2*(q - r)^4*q^2*r)*(et*f3)) * u 1 0 0

theorem TP_2 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    2 * P.p ^ 4 * P.q ^ 0 * P.r ^ 0 * Tw P E 1 2 3 = NN P E 2 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((4*(q - r)*q*r^3*(q + r)*(3*q^2 + r^2))*(et*ga^2)) * u 3 0 0 + ((2*(q - r)^2*r^2*(9*q^4 - q^2*r^2 - 6*q*r^3 + r^4))*(et*ga^2) + (-2*(q - r)^2*r^2*(2*q^2 - q*r + r^2))*(f3*ga) + (4*(q - r)^3*q^2*r^3)*(et^3) + (-2*(q - r)^2*r^2*(3*q^2 + 2*r^2))*(et*f2)) * u 2 0 0 + ((2*(q - r)^4*q*r)*(f3*ga) + (-2*(q - r)^3*r)*(E 2 3)) * u 1 0 0 + ((2*(q - r)^2*r^2)*(et*l2) + (2*(q - r)^3*r^2)*(et)) * h * u 2 0 0 + (((q - r)^2*r^2)*(et*l2) + ((q - r)^3*r^2)*(et)) * hh

theorem TP_3 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 5 * P.q ^ 0 * P.r ^ 3 * Tw P E 0 1 4 = NN P E 3 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-2*(q - r)^3*q^2*r^3*(4*q^2 - 2*q*r + r^2)*(6*q^2 - 6*q*r + 5*r^2))*(al*ga^2) + (-4*(q - r)^4*q^4*r^2*(6*q^2 - 6*q*r + 5*r^2))*(al*et^2) + (2*(q - r)^3*q^2*r^3*(6*q^2 - 6*q*r + 5*r^2))*(al*f2)) * u 2 0 2 + ((2*(q - r)^6*q^3*(2*q - r)*(6*q^2 - 6*q*r + 5*r^2))*(al^3)) * u 0 0 3 + ((-6*(q - r)^3*q^5*r^3*(q + r))*(al*ga^2) + (2*(q - r)^3*q^3*r^3*(q + r))*(al*f2) + (-2*(q - r)^3*q^2*r^4*(q + r)*(q^2 + 3*r^2))*(be*et*ga)) * u 3 0 0 + (((q - r)^3*q^3*r^2*(14*q^4 - 22*q^3*r + 29*q^2*r^2 - 12*q*r^3 + 15*r^4))*(al*ga^2) + ((q - r)^3*q^3*r^2*(7*q^2 - 6*q*r + 3*r^2))*(f0*ga)) * u 2 0 1 + ((3*(q - r)^3*q*r^4*(q^2 + 3*r^2)*(2*q^2 - 3*q*r + 2*r^2))*(be*et*ga) + ((q - r)^4*q*r^3*(q^2 + 3*r^2))*(et*f1)) * u 2 1 0 + ((-4*(q - r)^5*q^2*r*(9*q^4 - 19*q^3*r + 24*q^2*r^2 - 14*q*r^3 + 5*r^4))*(al^3) + (2*(q - r)^5*q^2*r^3*(6*q^2 - 6*q*r + 5*r^2))*(al*be^2)) * u 0 0 2 + ((-6*(q - r)^3*q^4*r^3*(q^2 - 6*q*r + 3*r^2))*(al*ga^2) + (-(q - r)^4*q^2*r^3*(6*q^3 + q^2*r - 4*q*r^2 + 5*r^3))*(al*et^2) + (-2*(q - r)^3*q^2*r^4*(3*q - r))*(al*f2) + (2*(q - r)^3*r^4*(q^5 - 17*q^4*r + 20*q^3*r^2 - 9*q^2*r^3 - 6*q*r^4 - r^5))*(be*et*ga) + (-(q - r)^4*q*r^4*(q + r))*(be*f3) + ((q - r)^3*q^2*r^3)*(E 0 2)) * u 2 0 0 + ((4*(q - r)^4*q^2*r^2*(3*q^2 - 3*q*r + r^2)*(4*q^2 - 6*q*r + 3*r^2))*(al*et^2)) * u 1 0 1 + ((-2*(q - r)^3*q*r*(q + r)*(2*q^2 - 2*q*r + r^2))*(al*l2) + (-2*(q - r)^4*q*r*(q + r)*(2*q^2 - r^2))*(al)) * h * u 3 0 2 + ((-(q - r)^3*q*r*(q + r)*(2*q^2 - 2*q*r + r^2))*(al*l2) + (-(q - r)^4*q*r*(q + r)*(2*q^2 - r^2))*(al)) * hh + ((2*(q - r)^4*q*(2*q - r)*(2*q^2 - 2*q*r + r^2))*(al*l2) + (2*(q - r)^5*q*(2*q - r)*(2*q^2 - r^2))*(al)) * h * u 2 0 3 + (((q - r)^4*q*(2*q - r)*(2*q^2 - 2*q*r + r^2))*(al*l2) + ((q - r)^5*q*(2*q - r)*(2*q^2 - r^2))*(al)) * hh + ((4*(q - r)^4*r^4*(3*q^2 - 3*q*r + r^2)*(5*q^2 - 4*q*r + 2*r^2))*(be*et*ga) + (-4*(q - r)^4*r^4*(3*q^2 - 3*q*r + r^2))*(et*f1)) * u 1 1 0 + ((2*(q - r)^4*q^2*r^3*(3*q^3 + 14*q^2*r - 20*q*r^2 + 7*r^3))*(al*et^2) + (-2*(q - r)^4*r^3*(3*q^3 - 4*q^2*r + 2*q*r^2 + 2*r^3))*(be*f3) + (-(q - r)^4*q*r^3)*(E 1 3)) * u 1 0 0 + ((-2*(q - r)^3*r*(4*q^4 - 6*q^3*r + 5*q^2*r^2 + q*r^3 - r^4))*(al*l2) + (-2*(q - r)^4*r*(4*q^4 - 13*q^3*r + 10*q^2*r^2 + r^4))*(al)) * h * u 2 0 2 + ((-(q - r)^3*r*(4*q^4 - 6*q^3*r + 5*q^2*r^2 + q*r^3 - r^4))*(al*l2) + (-(q - r)^4*r*(4*q^4 - 13*q^3*r + 10*q^2*r^2 + r^4))*(al)) * hh

theorem TP_4 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    2 * P.p ^ 4 * P.q ^ 0 * P.r ^ 2 * Tw P E 0 2 4 = NN P E 4 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((4*(q - r)*q^3*r^3*(q + r)*(q^2 + 3*r^2))*(et*ga^2)) * u 3 0 0 + ((2*(q - r)^4*q^4*(6*q^2 - 6*q*r + 5*r^2))*(al^2*et)) * u 0 0 2 + ((2*(q - r)^2*q^2*r^2*(3*q^4 + 4*q^3*r + 5*q^2*r^2 - 9*r^4))*(et*ga^2) + (-2*(q - r)^2*q^2*r^2*(q^2 - q*r + 2*r^2))*(f3*ga) + (-2*(q - r)^2*q^2*r^2*(2*q^2 + 3*r^2))*(et*f2)) * u 2 0 0 + ((2*(q - r)^4*q*r^3)*(f3*ga) + (4*(q - r)^3*q^3*r^2*(3*q^2 - 3*q*r + r^2))*(et^3) + (-2*(q - r)^3*q*r^2)*(E 2 3)) * u 1 0 0 + ((2*(q - r)^2*q^2*(2*q^2 - 2*q*r + r^2))*(et*l2) + (2*(q - r)^3*q^2*(2*q^2 - r^2))*(et)) * h * u 2 0 2 + (((q - r)^2*q^2*(2*q^2 - 2*q*r + r^2))*(et*l2) + ((q - r)^3*q^2*(2*q^2 - r^2))*(et)) * hh

theorem TP_5 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    2 * P.p ^ 5 * P.q ^ 0 * P.r ^ 2 * Tw P E 1 2 4 = NN P E 5 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((4*(q - r)^5*q^3*(2*q - r)*(6*q^2 - 6*q*r + 5*r^2))*(al^2*ga)) * u 0 0 3 + ((-12*(q - r)^2*q^5*r^3*(q + r))*(ga^3) + (4*(q - r)^2*q^3*r^3*(q + r))*(f2*ga)) * u 3 0 0 + ((2*(q - r)^5*q^2*(6*q^4 - 18*q^3*r + 45*q^2*r^2 - 36*q*r^3 + 20*r^4))*(al^2*ga) + (4*(q - r)^5*q^2*(6*q^2 - 6*q*r + 5*r^2))*(al*f0)) * u 0 0 2 + ((6*(q - r)^3*q^4*r^2*(q^2 - 4*q*r + 8*r^2))*(ga^3) + (-2*(q - r)^4*q^2*r^3*(2*q + r)*(3*q + r))*(et^2*ga) + (2*(q - r)^3*q^2*r^2*(5*q^2 + 2*q*r - 4*r^2))*(f2*ga) + (-2*(q - r)^3*q^2*r^2)*(E 2 2)) * u 2 0 0 + ((-4*(q - r)^2*q*r*(q + r)*(2*q^2 - 2*q*r + r^2))*(ga*l2) + (-4*(q - r)^3*q*r*(q + r)*(2*q^2 - r^2))*(ga)) * h * u 3 0 2 + ((-2*(q - r)^2*q*r*(q + r)*(2*q^2 - 2*q*r + r^2))*(ga*l2) + (-2*(q - r)^3*q*r*(q + r)*(2*q^2 - r^2))*(ga)) * hh + ((4*(q - r)^3*q*(2*q - r)*(2*q^2 - 2*q*r + r^2))*(ga*l2) + (4*(q - r)^4*q*(2*q - r)*(2*q^2 - r^2))*(ga)) * h * u 2 0 3 + ((2*(q - r)^3*q*(2*q - r)*(2*q^2 - 2*q*r + r^2))*(ga*l2) + (2*(q - r)^4*q*(2*q - r)*(2*q^2 - r^2))*(ga)) * hh + ((4*(q - r)^4*q*r^2*(3*q^4 - 6*q^3*r + 18*q^2*r^2 - 11*q*r^3 + 2*r^4))*(et^2*ga) + (2*(q - r)^4*q*r^2*(12*q^2 - 12*q*r + 5*r^2))*(et*f3)) * u 1 0 0 + ((2*(q - r)^3*q*(2*q^3 - 2*q^2*r + 5*q*r^2 - 2*r^3))*(ga*l2) + (2*(q - r)^3*q^2*(2*q^3 - 2*q^2*r + 13*q*r^2 - 11*r^3))*(ga)) * h * u 2 0 2 + (((q - r)^3*q*(2*q^3 - 2*q^2*r + 5*q*r^2 - 2*r^3))*(ga*l2) + ((q - r)^3*q^2*(2*q^3 - 2*q^2*r + 13*q*r^2 - 11*r^3))*(ga)) * hh

end CFT.Cartan.Jet
