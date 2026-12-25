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

end CFT.CylinderNoStatic
