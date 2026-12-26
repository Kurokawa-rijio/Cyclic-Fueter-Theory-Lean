/-
  II.5 の段 2c（γ、η）：体の上で、交換子 [e_k, e_m]v − Σ_x br_x e_x v を 1 段目の解で書いたものは、
  捩れの式の分子 n_i を p, q, r の単項式で割ったものに等しい。
-/
import CFT.Cartan.SecondStageJetTorsionA

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K] [CharZero K]

/-- 捩れの行 6 -/
theorem T_6 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n6 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l2) ^ 2 * (l1 - l2) ^ 3 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 5 := by
  simp only [Tw, DX, X, brw, ptK, n6, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 7 -/
theorem T_7 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n7 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l1 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 5 := by
  simp only [Tw, DX, X, brw, ptK, n7, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 8 -/
theorem T_8 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n8 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 5 := by
  simp only [Tw, DX, X, brw, ptK, n8, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 9 -/
theorem T_9 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n9 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l1) ^ 2 * (l0 - l2) ^ 2 * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 6 := by
  simp only [Tw, DX, X, brw, ptK, n9, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 10 -/
theorem T_10 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n10 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l2) ^ 2 * (l1 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 6 := by
  simp only [Tw, DX, X, brw, ptK, n10, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 11 -/
theorem T_11 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n11 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l2) * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 6 := by
  simp only [Tw, DX, X, brw, ptK, n11, Fin.sum_univ_three]
  field_simp
  ring

end CFT.Cartan.Jet
