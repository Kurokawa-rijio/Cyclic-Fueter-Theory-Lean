/-
  II.5 の段 2c（まとめ）：n_i = (p, q, r の単項式)·Tw と、L0j = e₀B。
-/
import CFT.Cartan.SecondStageJetTorsionB

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K]

theorem nN_0 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n0 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 := by
  simp only [NN, ptK, n0]
  ring

theorem nN_1 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n1 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 := by
  simp only [NN, ptK, n1]
  ring

theorem nN_2 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n2 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 2 := by
  simp only [NN, ptK, n2]
  ring

theorem nN_3 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n3 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 3 := by
  simp only [NN, ptK, n3]
  ring

theorem nN_4 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n4 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 4 := by
  simp only [NN, ptK, n4]
  ring

theorem nN_5 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n5 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 5 := by
  simp only [NN, ptK, n5]
  ring

theorem nN_6 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n6 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 6 := by
  simp only [NN, ptK, n6]
  ring

theorem nN_7 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n7 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 7 := by
  simp only [NN, ptK, n7]
  ring

theorem nN_8 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n8 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 8 := by
  simp only [NN, ptK, n8]
  ring

theorem nN_9 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n9 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 9 := by
  simp only [NN, ptK, n9]
  ring

theorem nN_10 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n10 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 10 := by
  simp only [NN, ptK, n10]
  ring

theorem nN_11 [Algebra ℚ K] (l0 l1 l2 al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) :
    n11 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = NN (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 11 := by
  simp only [NN, ptK, n11]
  ring

theorem ok_ptK [CharZero K] {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    Ok (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) :=
  ⟨by simp only [ptK]; ring, mul_inv_cancel₀ hp, mul_inv_cancel₀ hq, mul_inv_cancel₀ hr, mul_one_div_cancel two_ne_zero, hp, hq, hr⟩

variable [CharZero K] [Algebra ℚ K]

/-- 捩れの行 0 -/
theorem T_0 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n0 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l1) ^ 5 * (l0 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 3 := by
  rw [nN_0, ← TP_0 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 1 -/
theorem T_1 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n1 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 5 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 3 := by
  rw [nN_1, ← TP_1 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 2 -/
theorem T_2 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n2 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 4 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 3 := by
  rw [nN_2, ← TP_2 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 3 -/
theorem T_3 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n3 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l1) ^ 5 * (l1 - l2) ^ 3 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 4 := by
  rw [nN_3, ← TP_3 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 4 -/
theorem T_4 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n4 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 4 * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 4 := by
  rw [nN_4, ← TP_4 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 5 -/
theorem T_5 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n5 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l1) ^ 5 * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 4 := by
  rw [nN_5, ← TP_5 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 6 -/
theorem T_6 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n6 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = 2 * (l0 - l2) ^ 2 * (l1 - l2) ^ 3 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 5 := by
  rw [nN_6, ← TP_6 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 7 -/
theorem T_7 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n7 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l1 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 5 := by
  rw [nN_7, ← TP_7 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 8 -/
theorem T_8 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n8 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 5 := by
  rw [nN_8, ← TP_8 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 9 -/
theorem T_9 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n9 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l1) ^ 2 * (l0 - l2) ^ 2 * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 6 := by
  rw [nN_9, ← TP_9 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 10 -/
theorem T_10 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n10 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l2) ^ 2 * (l1 - l2) * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 6 := by
  rw [nN_10, ← TP_10 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

/-- 捩れの行 11 -/
theorem T_11 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    n11 l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = (l0 - l2) * (l1 - l2) ^ 2 * Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 6 := by
  rw [nN_11, ← TP_11 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E]
  simp only [ptK, pow_zero, pow_one, mul_one, one_mul]

theorem Tl_010 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 0 = 0 := by
  have h := TlP_010 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_011 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 1 = 0 := by
  have h := TlP_011 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_012 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 1 2 = 0 := by
  have h := TlP_012 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_020 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 0 = 0 := by
  have h := TlP_020 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_021 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 1 = 0 := by
  have h := TlP_021 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_022 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 0 2 2 = 0 := by
  have h := TlP_022 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_120 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 0 = 0 := by
  have h := TlP_120 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_121 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 1 = 0 := by
  have h := TlP_121 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem Tl_122 {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) : Tw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) E 1 2 2 = 0 := by
  have h := TlP_122 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  exact h

theorem L0_jet {l0 l1 l2 : K} (al be ga et f0 f1 f2 f3 : K) (E : Fin 3 → Fin 4 → K) (hp : l0 - l1 ≠ 0) (hq : l0 - l2 ≠ 0) (hr : l1 - l2 ≠ 0) :
    L0j l0 l1 l2 al be ga et f0 f1 f2 f3 (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3) = Lw (ptK l0 l1 l2 al be ga et f0 f1 f2 f3) 0 := by
  have h := LP_0 (ok_ptK al be ga et f0 f1 f2 f3 hp hq hr) E
  simp only [pow_zero, one_mul] at h
  rw [h]
  simp only [L0j, NL, ptK]
  ring

end CFT.Cartan.Jet
