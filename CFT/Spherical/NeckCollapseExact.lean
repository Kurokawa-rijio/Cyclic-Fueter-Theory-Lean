import CFT.Spherical.NeckThroatCollapse
import CFT.Foundations.HypothesisType

/-!
# 首の崩壊：r が 0 に届くこと（方程式は r > 0 のところだけで仮定する）

`collapse_before_half_period` は、方程式が半周期の終わりまで成り立つと仮定する。r → 0 で r″ ≤ −1/(2r) となり
r′ が発散するので、この仮定は r = 0 の点でみたされない。ここでは方程式と W の下限を r > 0 の点だけで仮定する。
例は厳密解 r = √(1 − τ²)、W²r² = (1 + ℓ²)/2。
-/

open Real Set

namespace CFT.NeckCollapseExact

/-- 定理（中）：r が連続で、r > 0 の点で方程式 r″ = acc と κ ≤ W²r²（ℓ² ≤ 2κ）をみたし、r(τ₁) = r₁ > 0、r′(τ₁) = 0 なら、
    r は半周期 π r₁/2 までに 0 に届く -/
theorem collapse_reaches_zero (r rp W : ℝ → ℝ) (l κ τ₁ r₁ : ℝ) (hr₁ : 0 < r₁)
    (hc : ContinuousOn r (Icc τ₁ (τ₁ + π * r₁ / 2)))
    (h1 : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2), 0 < r τ → HasDerivAt r (rp τ) τ)
    (h2 : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2), 0 < r τ →
      HasDerivAt rp (CFT.Z9.acc l (r τ) (rp τ) (W τ)) τ)
    (hk : l ^ 2 ≤ 2 * κ)
    (hW : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2), 0 < r τ → κ ≤ W τ ^ 2 * r τ ^ 2)
    (h0 : rp τ₁ = 0) (hr : r τ₁ = r₁) :
    ∃ T, τ₁ < T ∧ T ≤ τ₁ + π * r₁ / 2 ∧ r T = 0 := by
  by_contra hne
  push_neg at hne
  have hlen : 0 < π * r₁ / 2 := by positivity
  have hpos : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2), 0 < r τ := by
    intro τ hτ
    by_contra hle
    push_neg at hle
    have hsub : Icc τ₁ τ ⊆ Icc τ₁ (τ₁ + π * r₁ / 2) := Icc_subset_Icc_right hτ.2
    have hmem : (0 : ℝ) ∈ Icc (r τ) (r τ₁) := ⟨hle, by rw [hr]; exact hr₁.le⟩
    obtain ⟨T, hT, hT0⟩ := intermediate_value_Icc' hτ.1 (hc.mono hsub) hmem
    rcases eq_or_lt_of_le hT.1 with h | h
    · rw [← h, hr] at hT0
      exact hr₁.ne' hT0
    · exact hne T h (hT.2.trans hτ.2) hT0
  have := CFT.Z9.z9_collapse r rp W l κ τ₁ (τ₁ + π * r₁ / 2) r₁ (by linarith) hpos
    (fun τ hτ => h1 τ hτ (hpos τ hτ)) (fun τ hτ => h2 τ hτ (hpos τ hτ)) hk
    (fun τ hτ => hW τ hτ (hpos τ hτ)) h0 hr
  linarith

/-- 補題（軽）：厳密解の加速度 -/
theorem acc_exact {s τ l w : ℝ} (hs0 : s ≠ 0) (hs : s ^ 2 = 1 - τ ^ 2) (hw : w ^ 2 = (1 + l ^ 2) / 2) :
    CFT.Z9.acc l s (-τ / s) (w / s) = -1 / s ^ 3 := by
  have h : CFT.Z9.acc l s (-τ / s) (w / s) = -(τ ^ 2 + s ^ 2 - l ^ 2 + 2 * w ^ 2) / (2 * s ^ 3) := by
    unfold CFT.Z9.acc
    field_simp
    ring
  rw [h, show τ ^ 2 + s ^ 2 - l ^ 2 + 2 * w ^ 2 = 2 by rw [hs, hw]; ring]
  field_simp <;> ring

/-- 補題（軽）：r = √(1 − τ²) の微分 -/
theorem r_deriv {τ : ℝ} (h : 0 < 1 - τ ^ 2) :
    HasDerivAt (fun τ => √(1 - τ ^ 2)) (-τ / √(1 - τ ^ 2)) τ := by
  have hs := Real.sqrt_pos.mpr h
  refine (((hasDerivAt_pow 2 τ).const_sub 1).sqrt h.ne').congr_deriv ?_
  field_simp <;> ring

/-- 補題（中）：厳密解の r′ の微分は加速度 -/
theorem rp_deriv {τ l w : ℝ} (h : 0 < 1 - τ ^ 2) (hw : w ^ 2 = (1 + l ^ 2) / 2) :
    HasDerivAt (fun τ => -τ / √(1 - τ ^ 2))
      (CFT.Z9.acc l (√(1 - τ ^ 2)) (-τ / √(1 - τ ^ 2)) (w / √(1 - τ ^ 2))) τ := by
  have hs := Real.sqrt_pos.mpr h
  have hsq : √(1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt h.le
  rw [acc_exact hs.ne' hsq hw]
  refine ((hasDerivAt_id τ).neg.div (r_deriv h) hs.ne').congr_deriv ?_
  generalize √(1 - τ ^ 2) = s at *
  have h3 : (-1 * s - -id τ * (-τ / s)) / s ^ 2 = -(s ^ 2 + τ ^ 2) / s ^ 3 := by
    simp only [id]
    field_simp <;> ring
  have h4 : s ^ 2 + τ ^ 2 = 1 := by rw [hsq]; ring
  rw [h4] at h3
  simpa using h3

/-- 補題（軽）：W²r² は一定で (1 + ℓ²)/2 -/
theorem wr_sq {τ l w : ℝ} (h : 0 < 1 - τ ^ 2) (hw : w ^ 2 = (1 + l ^ 2) / 2) :
    (w / √(1 - τ ^ 2)) ^ 2 * √(1 - τ ^ 2) ^ 2 = (1 + l ^ 2) / 2 := by
  have hs := (Real.sqrt_pos.mpr h).ne'
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs), hw]

/-- 定理（中）：`collapse_reaches_zero` の仮定をみたす例。r = √(1 − τ²)、ℓ = 1、W = 1/r。τ = 1 でつぶれる -/
theorem collapse_nonempty : hyp% collapse_reaches_zero := by
  have hw : (1 : ℝ) ^ 2 = (1 + (1 : ℝ) ^ 2) / 2 := by norm_num
  have hp : ∀ τ : ℝ, 0 < √(1 - τ ^ 2) → 0 < 1 - τ ^ 2 := fun τ h => Real.sqrt_pos.mp h
  refine ⟨fun τ => √(1 - τ ^ 2), fun τ => -τ / √(1 - τ ^ 2), fun τ => 1 / √(1 - τ ^ 2), 1, 1 / 2, 0, 1,
    one_pos, ?_, fun τ _ h => r_deriv (hp τ h), fun τ _ h => rp_deriv (hp τ h) hw, by norm_num,
    fun τ _ h => ?_, by simp, by simp, trivial⟩
  · exact (by fun_prop : Continuous fun τ : ℝ => √(1 - τ ^ 2)).continuousOn
  · have := wr_sq (l := 1) (hp τ h) hw
    beta_reduce
    rw [this]; norm_num

/-- 定理（中）：`r_lt` の仮定をみたす例（同じ解の 0 ≤ τ ≤ 1/2 の部分） -/
theorem r_lt_nonempty : hyp% CFT.Z9.r_lt := by
  have hw : (1 : ℝ) ^ 2 = (1 + (1 : ℝ) ^ 2) / 2 := by norm_num
  have hp : ∀ τ ∈ Icc (0 : ℝ) (1 / 2), 0 < 1 - τ ^ 2 := fun τ h => by nlinarith [h.1, h.2]
  refine ⟨fun τ => √(1 - τ ^ 2), fun τ => -τ / √(1 - τ ^ 2), fun τ => 1 / √(1 - τ ^ 2), 1, 1 / 2, 0, 1 / 2, 1,
    fun τ h => Real.sqrt_pos.mpr (hp τ h), fun τ h => r_deriv (hp τ h), fun τ h => rp_deriv (hp τ h) hw,
    by norm_num, fun τ h => ?_, by simp, by simp, 1 / 2, by norm_num, trivial⟩
  have := wr_sq (l := 1) (hp τ h) hw
  beta_reduce
  rw [this]; norm_num

end CFT.NeckCollapseExact
