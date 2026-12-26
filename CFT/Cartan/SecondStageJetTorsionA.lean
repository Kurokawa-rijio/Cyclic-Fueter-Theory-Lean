/-
  II.5 の段 2c（α、λ）：体の上で、交換子 [e_k, e_m]v − Σ_x br_x e_x v を 1 段目の解で書いたものは、
  捩れの式の分子 n_i を p, q, r の単項式で割ったものに等しい。
-/
import CFT.Cartan.SecondStageJet

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K] [CharZero K]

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

/-- 交換子の行：D_k X_m v − D_m X_k v − Σ_x br_x X_x v（定義） -/
def Tw (P : Pt K) (E : Fin 3 → Fin 4 → K) (k m : Fin 3) (v : Fin 7) : K :=
  DX P (X P k) (E k) m v - DX P (X P m) (E m) k v - ∑ x, brw P k m x * X P x v

theorem Tl_010 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 0 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_011 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 1 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_012 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 2 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_020 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 0 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_021 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 1 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_022 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 2 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_120 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 0 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_121 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 1 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

theorem Tl_122 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 2 = 0 := by
  simp only [Tw, DX, X, brw, ptK, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 0 -/
theorem T_0 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n0 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l1) ^ 5 * (l0 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 3 := by
  simp only [Tw, DX, X, brw, ptK, n0, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 1 -/
theorem T_1 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n1 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 5 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 3 := by
  simp only [Tw, DX, X, brw, ptK, n1, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 2 -/
theorem T_2 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n2 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 4 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 3 := by
  simp only [Tw, DX, X, brw, ptK, n2, Fin.sum_univ_three]
  field_simp
  ring

end CFT.Cartan.Jet
