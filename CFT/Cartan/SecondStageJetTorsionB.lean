/-
  II.5 の段 2c（β）：体の上で、交換子 [e_k, e_m]v − Σ_x br_x e_x v を 1 段目の解で書いたものは、
  捩れの式の分子 n_i を p, q, r の単項式で割ったものに等しい。
-/
import CFT.Cartan.SecondStageJetTorsionA

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K] [CharZero K]

/-- 捩れの行 3 -/
theorem T_3 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n3 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l1) ^ 5 * (l1 - l2) ^ 3 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 4 := by
  simp only [Tw, DX, X, brw, ptK, n3, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 4 -/
theorem T_4 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n4 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 4 * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 4 := by
  simp only [Tw, DX, X, brw, ptK, n4, Fin.sum_univ_three]
  field_simp
  ring

/-- 捩れの行 5 -/
theorem T_5 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n5 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 5 * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 4 := by
  simp only [Tw, DX, X, brw, ptK, n5, Fin.sum_univ_three]
  field_simp
  ring

end CFT.Cartan.Jet
