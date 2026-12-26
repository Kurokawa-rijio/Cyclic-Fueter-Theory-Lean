/-
  厳密な解の、半直線の部分（VI.8-B の道具）。

  s = re^τ の多項式を掛けても、|x| ≤ X で一様に Ke^{−τ} 以下（`ray_dom`・`coef_norm`）。微分と積分の交換に使う。
-/
import CFT.Quantum.CoherentRayBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay

namespace CFT.Coherent

open Complex MeasureTheory Set Filter

variable {ε r ν : ℝ}

theorem rz_deriv (r τ : ℝ) : HasDerivAt (rz r) (rz r τ) τ := by
  have h := ((Real.hasDerivAt_exp τ).const_mul r).neg.ofReal_comp
  exact h

theorem rw_deriv (ν τ : ℝ) : HasDerivAt (rw' ν) (-ν * rw' ν τ) τ := by
  have h0 : HasDerivAt (fun τ : ℝ => Real.exp (-(ν * τ))) (Real.exp (-(ν * τ)) * -(ν * 1)) τ := ((hasDerivAt_id τ).const_mul ν).neg.exp
  refine h0.ofReal_comp.congr_deriv ?_
  unfold rw'
  push_cast
  ring

theorem rz_cont (r : ℝ) : Continuous (rz r) := continuous_iff_continuousAt.2 fun τ => (rz_deriv r τ).continuousAt
theorem rw_cont (ν : ℝ) : Continuous (rw' ν) := continuous_iff_continuousAt.2 fun τ => (rw_deriv ν τ).continuousAt

theorem rz_norm (hr : 0 < r) (τ : ℝ) : ‖rz r τ‖ = r * Real.exp τ := by
  unfold rz
  rw [norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]

attribute [local irreducible] ck rw' rz

/-- 補題（中）：多項式 g（|g| ≤ M(1 + s²)）を掛けても、|x| ≤ X で一様に Ke^{−τ} 以下 -/
theorem ray_dom (hε : 0 < ε) (hr : 0 < r) (ν X M : ℝ) (hM : 0 ≤ M) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : ℂ) (τ x : ℝ), 0 ≤ τ → |x| ≤ X →
    ‖g‖ ≤ M * (1 + (r * Real.exp τ) ^ 2) → ‖g * ck ε (rz r τ) x * rw' ν τ‖ ≤ K * Real.exp (-τ) := by
  obtain ⟨K, hK, h⟩ := ray_bound hε hr ν X
  refine ⟨M * K, by positivity, fun g τ x hτ hx hg => ?_⟩
  rw [norm_mul, norm_mul]
  calc ‖g‖ * ‖ck ε (rz r τ) x‖ * ‖rw' ν τ‖ ≤ M * (1 + (r * Real.exp τ) ^ 2) * ‖ck ε (rz r τ) x‖ * ‖rw' ν τ‖ := by gcongr
    _ = M * ((1 + (r * Real.exp τ) ^ 2) * ‖ck ε (rz r τ) x‖ * ‖rw' ν τ‖) := by ring
    _ ≤ M * (K * Real.exp (-τ)) := mul_le_mul_of_nonneg_left (h τ x hτ hx) hM
    _ = _ := by ring

/-- 補題（軽）：|(2ζ − x)/ε| の評価 -/
theorem lin_norm (hε : 0 < ε) (hr : 0 < r) {X τ x : ℝ} (hx : |x| ≤ X) :
    ‖(2 * rz r τ - x) / (ε : ℂ)‖ ≤ (1 + X) / ε * (1 + r * Real.exp τ) * 2 := by
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  have hs : 0 < r * Real.exp τ := by positivity
  rw [norm_div, norm_real, Real.norm_of_nonneg hε.le, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hε.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, rz_norm hr, norm_real, Real.norm_eq_abs]
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this]
  nlinarith [mul_nonneg hX hs.le]

/-- 補題（中）：∂_xa、∂_x²a の係数の評価 -/
theorem coef_norm (hε : 0 < ε) (hr : 0 < r) (X : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ τ x : ℝ, |x| ≤ X →
    ‖(1 : ℂ)‖ ≤ M * (1 + (r * Real.exp τ) ^ 2) ∧ ‖(2 * rz r τ - x) / (ε : ℂ)‖ ≤ M * (1 + (r * Real.exp τ) ^ 2) ∧
    ‖((2 * rz r τ - x) / (ε : ℂ)) ^ 2 - 1 / ε‖ ≤ M * (1 + (r * Real.exp τ) ^ 2) := by
  set L := (1 + |X|) / ε * 2
  have hL : 0 ≤ L := by positivity
  refine ⟨1 + 2 * L + 2 * L ^ 2 + 1 / ε, by positivity, fun τ x hx => ?_⟩
  have h := lin_norm hε hr (τ := τ) (hx.trans (le_abs_self X))
  set s := r * Real.exp τ
  have hs : 0 < s := by positivity
  have h' : ‖(2 * rz r τ - x) / (ε : ℂ)‖ ≤ L * (1 + s) := h.trans (le_of_eq (by simp only [L]; ring))
  have he : 0 < 1 / ε := by positivity
  have s1 : 1 + s ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_nonneg (s - 1)]
  have s2 : (1 + s) ^ 2 ≤ 2 * (1 + s ^ 2) := by nlinarith [sq_nonneg (s - 1)]
  have s3 : 1 ≤ 1 + s ^ 2 := by nlinarith
  have q1 := mul_le_mul_of_nonneg_left s1 hL
  have q2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg L)
  have q3 : 1 / ε ≤ 1 / ε * (1 + s ^ 2) := le_mul_of_one_le_right he.le s3
  have p1 : 0 ≤ L * (1 + s ^ 2) := by positivity
  have p2 : 0 ≤ L ^ 2 * (1 + s ^ 2) := by positivity
  have p3 : 0 ≤ 1 / ε * (1 + s ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_one]
    linarith
  · linarith
  · refine (norm_sub_le _ _).trans ?_
    have hn : ‖(1 : ℂ) / (ε : ℂ)‖ = 1 / ε := by rw [norm_div, norm_one, norm_real, Real.norm_of_nonneg hε.le]
    rw [norm_pow, hn]
    have h2 := pow_le_pow_left (norm_nonneg _) h' 2
    rw [mul_pow] at h2
    linarith

end CFT.Coherent
