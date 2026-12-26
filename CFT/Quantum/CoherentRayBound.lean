/-
  厳密な解の、半直線の部分の評価（VI.8-B の道具）。

  s = re^τ（τ ≥ 0）として、核 a(−s; x)e^{−ντ} は τ → ∞ で急に小さくなる：
  |x| ≤ X なら (1 + s²)|a(−s; x)|e^{−ντ} ≤ Ke^{−τ}（`ray_bound`）。
-/
import CFT.Quantum.CoherentCircle

namespace CFT.Coherent

open Complex MeasureTheory Set

/-- 半直線の上の点 −re^τ（定義） -/
noncomputable def rz (r τ : ℝ) : ℂ := ((-(r * Real.exp τ) : ℝ) : ℂ)

/-- 重み e^{−ντ}（定義） -/
noncomputable def rw' (ν τ : ℝ) : ℂ := ((Real.exp (-(ν * τ)) : ℝ) : ℂ)

/-- 補題（軽）：Aτ ≤ A²/(8c) + ce^{2τ}（τ ≥ 0） -/
theorem lin_le_exp {A c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) : A * τ ≤ A ^ 2 / (8 * c) + c * Real.exp τ ^ 2 := by
  have h1 : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
  have h2 : (1 + τ) ^ 2 ≤ Real.exp τ ^ 2 := pow_le_pow_left (by linarith) h1 2
  have h2' : 2 * τ ^ 2 ≤ Real.exp τ ^ 2 := by
    have q := Real.quadratic_le_exp_of_nonneg hτ
    have q2 : (1 + τ + τ ^ 2 / 2) ^ 2 ≤ Real.exp τ ^ 2 := pow_le_pow_left (by positivity) q 2
    nlinarith [sq_nonneg (τ ^ 2 / 2), mul_nonneg hτ (sq_nonneg τ), sq_nonneg (τ - 1)]
  have h3 := mul_le_mul_of_nonneg_left h2' hc.le
  have h4 : A * τ ≤ A ^ 2 / (8 * c) + c * (2 * τ ^ 2) := by
    have e : A ^ 2 / (8 * c) + c * (2 * τ ^ 2) - A * τ = (A - 4 * c * τ) ^ 2 / (8 * c) := by field_simp; ring
    have : 0 ≤ (A - 4 * c * τ) ^ 2 / (8 * c) := by positivity
    linarith
  linarith

theorem ray_abs (ε r τ x : ℝ) : ‖ck ε (rz r τ) x‖ = Real.exp ((-x ^ 2 / 2 - 2 * x * (r * Real.exp τ) - (r * Real.exp τ) ^ 2) / ε) := by
  rw [ck_abs]
  unfold rz
  rw [ofReal_re, ofReal_im]
  congr 1
  ring

theorem rw_abs (ν τ : ℝ) : ‖rw' ν τ‖ = Real.exp (-(ν * τ)) := by
  unfold rw'
  rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- 定理（中・主）：|x| ≤ X なら (1 + s²)|a(−s; x)|e^{−ντ} ≤ Ke^{−τ}、s = re^τ -/
theorem ray_bound {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (ν X : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ x : ℝ, 0 ≤ τ → |x| ≤ X →
    (1 + (r * Real.exp τ) ^ 2) * ‖ck ε (rz r τ) x‖ * ‖rw' ν τ‖ ≤ K * Real.exp (-τ) := by
  set c := r ^ 2 / (4 * ε)
  have hc : 0 < c := by positivity
  set B := (1 - ν) ^ 2 / (8 * c)
  refine ⟨(1 + 4 * ε) * Real.exp (2 * X ^ 2 / ε + B), by positivity, fun τ x hτ hx => ?_⟩
  set s := r * Real.exp τ
  have hs : 0 < s := by positivity
  have h1 : (-x ^ 2 / 2 - 2 * x * s - s ^ 2) / ε ≤ 2 * X ^ 2 / ε - s ^ 2 / (2 * ε) := by
    have k : -x ^ 2 / 2 - 2 * x * s - s ^ 2 ≤ 2 * X ^ 2 - s ^ 2 / 2 := by
      have hx2 : x ^ 2 ≤ X ^ 2 := by rw [← _root_.sq_abs x]; exact pow_le_pow_left (abs_nonneg _) hx 2
      nlinarith [sq_nonneg (s + 2 * x), sq_nonneg x]
    have e : 2 * X ^ 2 / ε - s ^ 2 / (2 * ε) = (2 * X ^ 2 - s ^ 2 / 2) / ε := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right k hε.le
  have h2 : 1 + s ^ 2 ≤ (1 + 4 * ε) * Real.exp (s ^ 2 / (4 * ε)) := by
    have k := Real.add_one_le_exp (s ^ 2 / (4 * ε))
    have k0 : 0 ≤ s ^ 2 / (4 * ε) := by positivity
    have e : s ^ 2 = 4 * ε * (s ^ 2 / (4 * ε)) := by field_simp
    have k1 : (1 : ℝ) ≤ Real.exp (s ^ 2 / (4 * ε)) := by linarith
    calc 1 + s ^ 2 = 1 + 4 * ε * (s ^ 2 / (4 * ε)) := by rw [← e]
      _ ≤ Real.exp (s ^ 2 / (4 * ε)) + 4 * ε * Real.exp (s ^ 2 / (4 * ε)) := add_le_add k1 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = _ := by ring
  have h3 : (1 - ν) * τ ≤ B + s ^ 2 / (4 * ε) := by
    have := lin_le_exp (A := 1 - ν) hc hτ
    have e : c * Real.exp τ ^ 2 = s ^ 2 / (4 * ε) := by simp only [c, s]; ring
    rwa [e] at this
  rw [ray_abs, rw_abs]
  calc (1 + s ^ 2) * Real.exp ((-x ^ 2 / 2 - 2 * x * s - s ^ 2) / ε) * Real.exp (-(ν * τ))
      ≤ (1 + 4 * ε) * Real.exp (s ^ 2 / (4 * ε)) * Real.exp (2 * X ^ 2 / ε - s ^ 2 / (2 * ε)) * Real.exp (-(ν * τ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul h2 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
    _ = (1 + 4 * ε) * Real.exp (s ^ 2 / (4 * ε) + (2 * X ^ 2 / ε - s ^ 2 / (2 * ε)) + -(ν * τ)) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (1 + 4 * ε) * Real.exp (2 * X ^ 2 / ε + B + -τ) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have e : s ^ 2 / (2 * ε) = s ^ 2 / (4 * ε) + s ^ 2 / (4 * ε) := by field_simp; ring
        rw [e]
        linarith
    _ = _ := by rw [Real.exp_add]; ring

end CFT.Coherent
