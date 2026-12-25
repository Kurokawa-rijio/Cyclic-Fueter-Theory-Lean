import Mathlib
import CFT.Foundations.HypothesisType

/-!
# 首（円柱）の族：2ℓ² < R² では時間の向きに静的な解がない

`headline_cylinder_family` は実数の k があると仮定した上で「2ℓ² < R² なら k² は (2ℓ² − R²)/R⁴ にならない」と述べるので、
その枝の仮定はみたされない。ここでは k を仮定しない。
-/

namespace CFT.CylinderNoStatic

/-- 定理（中）：2ℓ² < R² なら、どの Λ についても円柱の方程式をみたす実数の k はない -/
theorem no_static_cylinder {R l : ℝ} (hR : R ≠ 0) (h : 2 * l ^ 2 < R ^ 2) :
    ¬ ∃ L k : ℝ, 0 = 1 - R ^ 2 * (l ^ 2 / R ^ 4 + L) ∧ k ^ 2 = l ^ 2 / R ^ 4 - L := by
  rintro ⟨L, k, h1, h2⟩
  have hR2 : 0 < R ^ 2 := by positivity
  have hL : L = 1 / R ^ 2 - l ^ 2 / R ^ 4 := by
    have : R ^ 2 * (l ^ 2 / R ^ 4 + L) = R ^ 2 * (1 / R ^ 2) := by
      rw [mul_one_div_cancel hR2.ne']; linarith
    have := mul_left_cancel₀ hR2.ne' this
    linarith
  have h3 : k ^ 2 = (2 * l ^ 2 - R ^ 2) / R ^ 4 := by
    rw [h2, hL]; field_simp <;> ring
  have h4 : (2 * l ^ 2 - R ^ 2) / R ^ 4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have := sq_nonneg k
  linarith

/-- 定理（軽）：仮定をみたす例（ℓ = 1、R = 2） -/
theorem no_static_nonempty : hyp% no_static_cylinder :=
  ⟨2, 1, by norm_num, by norm_num, trivial⟩

/-- 定理（中）：円柱の方程式から出る族の全体。実数の k（静的な時間の向き）を先に仮定しない。
    Λ の形、上限 1/(4ℓ²) と等号 R = √2ℓ、Λ = 0 なら R = ℓ、k² の形と符号、
    そして実数の k があるのは R² ≤ 2ℓ² のときに限ること -/
theorem cylinder_family {R L l : ℝ} (hR : R ≠ 0) (hl : l ≠ 0) (h1 : 0 = 1 - R ^ 2 * (l ^ 2 / R ^ 4 + L)) :
    L = 1 / R ^ 2 - l ^ 2 / R ^ 4 ∧
    L ≤ 1 / (4 * l ^ 2) ∧
    (L = 1 / (4 * l ^ 2) ↔ R ^ 2 = 2 * l ^ 2) ∧
    (0 < R → 0 < l → L = 1 / (4 * l ^ 2) → R = √2 * l) ∧
    (0 < R → 0 < l → L = 0 → R = l) ∧
    (∀ k : ℝ, k ^ 2 = l ^ 2 / R ^ 4 - L →
      k ^ 2 = (2 * l ^ 2 - R ^ 2) / R ^ 4 ∧ (0 < k ^ 2 ↔ R ^ 2 < 2 * l ^ 2) ∧ (k ^ 2 = 0 ↔ R ^ 2 = 2 * l ^ 2)) ∧
    ((∃ k : ℝ, k ^ 2 = l ^ 2 / R ^ 4 - L) ↔ R ^ 2 ≤ 2 * l ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hl2 : 0 < l ^ 2 := by positivity
  have hR4 : 0 < R ^ 4 := by positivity
  have hL : L = 1 / R ^ 2 - l ^ 2 / R ^ 4 := by
    have : R ^ 2 * (l ^ 2 / R ^ 4 + L) = R ^ 2 * (1 / R ^ 2) := by
      rw [mul_one_div_cancel hR2.ne']; linarith
    have := mul_left_cancel₀ hR2.ne' this
    linarith
  have hk : l ^ 2 / R ^ 4 - L = (2 * l ^ 2 - R ^ 2) / R ^ 4 := by
    rw [hL]; field_simp <;> ring
  have hdiff : 1 / (4 * l ^ 2) - L = l ^ 2 * (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 := by
    rw [hL]; field_simp <;> ring
  have hiff : L = 1 / (4 * l ^ 2) ↔ R ^ 2 = 2 * l ^ 2 := by
    constructor
    · intro h
      have h0 : l ^ 2 * (1 / R ^ 2 - 1 / (2 * l ^ 2)) ^ 2 = 0 := by rw [← hdiff]; linarith
      have hX := pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h0).resolve_left hl2.ne')
      have e : (R ^ 2)⁻¹ = (2 * l ^ 2)⁻¹ := by rw [← one_div, ← one_div]; linarith
      exact inv_injective e
    · intro h
      have hX : 1 / R ^ 2 - 1 / (2 * l ^ 2) = 0 := by rw [h, sub_self]
      rw [hX] at hdiff
      linarith
  refine ⟨hL, ?_, hiff, fun hR' hl' h => ?_, fun hR' hl' h => ?_, fun k h => ⟨by rw [h, hk], ?_, ?_⟩, ?_, fun h => ?_⟩
  · have := mul_nonneg hl2.le (sq_nonneg (1 / R ^ 2 - 1 / (2 * l ^ 2)))
    linarith
  · have h2 := hiff.mp h
    have h3 : R = √(2 * l ^ 2) := by rw [← h2, Real.sqrt_sq hR'.le]
    rw [h3, Real.sqrt_mul (by norm_num), Real.sqrt_sq hl'.le]
  · rw [h] at h1
    have h2 : R ^ 2 * (l ^ 2 / R ^ 4 + 0) = l ^ 2 / R ^ 2 := by field_simp <;> ring
    rw [h2] at h1
    have h3 : l ^ 2 = R ^ 2 := (div_eq_one_iff_eq hR2.ne').mp (by linarith)
    have h4 : R = √(l ^ 2) := by rw [h3, Real.sqrt_sq hR'.le]
    rw [h4, Real.sqrt_sq hl'.le]
  · rw [h, hk]
    constructor
    · intro h5
      by_contra h6
      have := div_nonpos_of_nonpos_of_nonneg (show 2 * l ^ 2 - R ^ 2 ≤ 0 by linarith) hR4.le
      linarith
    · intro h5
      exact div_pos (by linarith) hR4
  · rw [h, hk]
    constructor
    · intro h5
      have := (div_eq_zero_iff.mp h5).resolve_right hR4.ne'
      linarith
    · intro h5
      rw [h5, sub_self, zero_div]
  · rintro ⟨k, h⟩
    by_contra h6
    have h7 := div_neg_of_neg_of_pos (show 2 * l ^ 2 - R ^ 2 < 0 by linarith) hR4
    have := sq_nonneg k
    linarith
  · refine ⟨√(l ^ 2 / R ^ 4 - L), Real.sq_sqrt ?_⟩
    rw [hk]
    exact div_nonneg (by linarith) hR4.le

/-- 定理（中）：どの枝にも例がある（R = ℓ = 1 の首と、R = √2 の上限） -/
theorem cylinder_family_nonempty : hyp% cylinder_family := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : √(2 : ℝ) ^ 4 = 4 := by
    rw [show √(2 : ℝ) ^ 4 = (√(2 : ℝ) ^ 2) ^ 2 by ring, h2]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨1, 0, 1, one_ne_zero, one_ne_zero, by norm_num, trivial⟩
  · exact ⟨√2, 1 / 4, 1, (Real.sqrt_pos.mpr (by norm_num)).ne', one_ne_zero, by rw [h2, h4]; norm_num,
      Real.sqrt_pos.mpr (by norm_num), one_pos, by norm_num, trivial⟩
  · exact ⟨1, 0, 1, one_ne_zero, one_ne_zero, by norm_num, one_pos, one_pos, rfl, trivial⟩
  · exact ⟨1, 0, 1, one_ne_zero, one_ne_zero, by norm_num, 1, by norm_num, trivial⟩

end CFT.CylinderNoStatic
