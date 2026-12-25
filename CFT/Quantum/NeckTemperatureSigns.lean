import Mathlib
import CFT.Foundations.HypothesisType

/-!
# 首の観測者の加速度と温度：温度があるのは A² + B² − C² ≥ 0 のときだけ

`neck_temperature_acceleration_classification` は実数の温度 T を仮定に置くので、A² + B² − C² < 0 の枝が空になる
（(2πT)² = I/(ℓ²N²) < 0）。ここでは温度を仮定せず、この枝では温度が存在しないことを結論にする。
-/

namespace CFT.NeckTemperatureSigns

/-- 補題（中）：加速度の 2 乗は 1/ℓ² + I/(ℓ²N²) -/
theorem accel_sq {φ l I N : ℝ} (hl : l ≠ 0) (hN : N ≠ 0) (hN2 : N ^ 2 = φ ^ 2 / l ^ 2 - I) :
    (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 = 1 / l ^ 2 + I / (l ^ 2 * N ^ 2) := by
  have h : φ ^ 2 = l ^ 2 * (N ^ 2 + I) := by
    rw [hN2]; field_simp <;> ring
  rw [mul_div_assoc, div_self (pow_ne_zero 2 hN), mul_one, div_pow, h]
  field_simp <;> ring

/-- 定理（中）：Δ = A² + B² − C² の符号で、加速度は 1/ℓ より大きい・等しい・小さい。
    温度 (2πT)² = I/(ℓ²N²) は加速度の 2 乗 − 1/ℓ² に等しく、Δ < 0 では実数の温度はない -/
theorem neck_temperature_signs {φ P Q A B C l φt φz c I N : ℝ} (hl : l ≠ 0) (hc : c ≠ 0) (hN : N ≠ 0)
    (hinv : φ ^ 2 - (-P ^ 2 + Q ^ 2) = A ^ 2 + B ^ 2 - C ^ 2) (hP : P = l * φt) (hQ : Q = l * φz / c)
    (hI : I = (A ^ 2 + B ^ 2 - C ^ 2) / l ^ 2) (hN2 : N ^ 2 = φ ^ 2 / l ^ 2 - I) :
    φ ^ 2 - I * l ^ 2 = -l ^ 2 * (-(φz / c) ^ 2 + c ^ 2 * (-φt / c) ^ 2) ∧
    (∀ T : ℝ, (2 * Real.pi * T) ^ 2 = I / l ^ 2 / (φ ^ 2 / l ^ 2 - I) →
      (2 * Real.pi * T) ^ 2 = (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 - 1 / l ^ 2) ∧
    (0 < A ^ 2 + B ^ 2 - C ^ 2 → 1 / l ^ 2 < (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2) ∧
    (A ^ 2 + B ^ 2 - C ^ 2 = 0 → (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 = 1 / l ^ 2) ∧
    (A ^ 2 + B ^ 2 - C ^ 2 < 0 → (φ / (l ^ 2 * N)) ^ 2 * N ^ 2 / N ^ 2 < 1 / l ^ 2 ∧
      ¬ ∃ T : ℝ, (2 * Real.pi * T) ^ 2 = I / l ^ 2 / (φ ^ 2 / l ^ 2 - I)) := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hN2p : 0 < N ^ 2 := by positivity
  have ha := accel_sq hl hN hN2
  have hIl : I * l ^ 2 = A ^ 2 + B ^ 2 - C ^ 2 := by rw [hI]; exact div_mul_cancel₀ _ hl2.ne'
  have hT : I / l ^ 2 / (φ ^ 2 / l ^ 2 - I) = I / (l ^ 2 * N ^ 2) := by rw [← hN2, div_div]
  refine ⟨?_, fun T h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e : c ^ 2 * (-φt / c) ^ 2 = φt ^ 2 := by field_simp <;> ring
    have e2 : Q ^ 2 = l ^ 2 * (φz / c) ^ 2 := by rw [hQ]; ring
    have e3 : P ^ 2 = l ^ 2 * φt ^ 2 := by rw [hP]; ring
    rw [hIl, e, ← hinv, e2, e3]; ring
  · rw [h, hT, ha]; ring
  · have : 0 < I := by rw [hI]; positivity
    have : 0 < I / (l ^ 2 * N ^ 2) := by positivity
    rw [ha]; linarith
  · rw [ha, hI, h]; simp
  · have h1 : I < 0 := by rw [hI]; exact div_neg_of_neg_of_pos h hl2
    have h2 : I / (l ^ 2 * N ^ 2) < 0 := div_neg_of_neg_of_pos h1 (by positivity)
    refine ⟨by rw [ha]; linarith, ?_⟩
    rintro ⟨T, hT'⟩
    rw [hT] at hT'
    have := sq_nonneg (2 * Real.pi * T)
    linarith

/-- 定理（中）：五つの枝のどれにも例がある（ℓ = c = 1） -/
theorem signs_nonempty : hyp% neck_temperature_signs := by
  have hp := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨5 / 4, 0, 3 / 4, 1, 0, 0, 1, 0, 3 / 4, 1, 1, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨5 / 4, 0, 3 / 4, 1, 0, 0, 1, 0, 3 / 4, 1, 1, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, 2 / (3 * Real.pi), by field_simp <;> ring, trivial⟩
  · exact ⟨5 / 4, 0, 3 / 4, 1, 0, 0, 1, 0, 3 / 4, 1, 1, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨3 / 4, 0, 5 / 4, 0, 0, 1, 1, 0, 5 / 4, 1, -1, 5 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

end CFT.NeckTemperatureSigns
