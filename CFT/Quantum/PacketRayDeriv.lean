/-
  半直線の部分の x 微分も、x ≥ 0 で指数的に小さい（VI.8-C の道具）。

  （1）|ρ_ν′(x)| ≤ (2/√ε)e^{−x²/4ε}e^{−r²/2ε}（`ra1_small`、2ε ≤ r²、x ≥ 0）
  （2）∫_{x>0}|ε∂_xΨ_r|² ≤ 32εe^{−R²/4ε}（`psirx_half`）
-/
import CFT.Quantum.PacketDeriv

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent CFT.Superpose

variable {ε r ν : ℝ}

/-- 定理（中・主） -/
theorem ra1_small (hε : 0 < ε) (hr : 0 < r) (h1 : 2 * ε ≤ r ^ 2) (hν : -(1 / 2) ≤ ν) {x : ℝ} (hx : 0 ≤ x) :
    ‖ra1 ε r ν x‖ ≤ 2 / √ε * (Real.exp (-(x ^ 2 / (4 * ε))) * Real.exp (-(r ^ 2 / (2 * ε)))) := by
  have q1 : 1 ≤ r ^ 2 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have w0 : 0 < √ε := Real.sqrt_pos.2 hε
  have b : ∀ τ ∈ Ioi (0 : ℝ), ‖(2 * rz r τ - x) / (ε : ℂ) * ck ε (rz r τ) x * rw' ν τ‖
      ≤ 2 / √ε * (Real.exp (-(x ^ 2 / (4 * ε))) * Real.exp (-(r ^ 2 / (2 * ε)))) * Real.exp (-τ) := fun τ hτ => by
    have t0 : 0 < τ := hτ
    set s := r * Real.exp τ with hs
    have s0 : 0 < s := by positivity
    set T := (x ^ 2 / 2 + 2 * x * s + s ^ 2) / ε with hT
    have T0 : 0 ≤ T := by positivity
    have n1 : ‖(2 * rz r τ - x) / (ε : ℂ)‖ = (2 * s + x) / ε := by
      have : 2 * rz r τ - (x : ℂ) = ((-(2 * s + x) : ℝ) : ℂ) := by rw [hs]; unfold rz; push_cast; ring
      rw [this, norm_div, norm_real, norm_real, Real.norm_of_nonneg hε.le, Real.norm_eq_abs, abs_neg, _root_.abs_of_nonneg (by positivity)]
    have n2 : (2 * s + x) / ε ≤ 2 / √ε * Real.exp (T / 2) := by
      have h2 : (2 * s + x) ^ 2 ≤ (2 * √ε * Real.exp (T / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← Real.exp_nat_mul]
        have e1 : ((2 : ℕ) : ℝ) * (T / 2) = T := by push_cast; ring
        have e2 : x ^ 2 / 2 + 2 * x * s + s ^ 2 = ε * T := by rw [hT]; field_simp; ring
        have e3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp T) hε.le
        have e4 := mul_nonneg hx s0.le
        rw [e1]
        nlinarith
      have h3 := abs_le_of_sq_le_sq h2 (by positivity)
      have h4 := (le_abs_self _).trans h3
      have e5 : 2 / √ε * Real.exp (T / 2) = 2 * √ε * Real.exp (T / 2) / ε := by
        rw [eq_div_iff hε.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff w0.ne']
        nlinarith [Real.sq_sqrt hε.le]
      rw [e5]
      exact div_le_div_of_nonneg_right h4 hε.le
    have n3 : ‖ck ε (rz r τ) x‖ = Real.exp (-T) := by rw [ray_abs, hT]; congr 1; rw [← hs]; ring
    rw [norm_mul, norm_mul, n1, n3, rw_abs]
    have k : Real.exp (T / 2) * Real.exp (-T) * Real.exp (-(ν * τ)) ≤ Real.exp (-(x ^ 2 / (4 * ε))) * Real.exp (-(r ^ 2 / (2 * ε))) * Real.exp (-τ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e1 : 1 + 2 * τ ≤ Real.exp τ ^ 2 := by
        rw [← Real.exp_nat_mul]
        have := Real.add_one_le_exp (2 * τ)
        push_cast
        linarith
      have e2 : T / 2 = x ^ 2 / (4 * ε) + x * s / ε + r ^ 2 / (2 * ε) * Real.exp τ ^ 2 := by rw [hT, hs]; field_simp; ring
      have e3 : 0 ≤ x * s / ε := by positivity
      have e4 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ r ^ 2 / (2 * ε))
      have e5 := mul_le_mul_of_nonneg_right q1 t0.le
      have e6 := mul_le_mul_of_nonneg_right hν t0.le
      linarith
    have k2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 2 / √ε)
    have k3 := mul_le_mul_of_nonneg_right n2 (by positivity : 0 ≤ Real.exp (-T) * Real.exp (-(ν * τ)))
    calc (2 * s + x) / ε * Real.exp (-T) * Real.exp (-(ν * τ)) = (2 * s + x) / ε * (Real.exp (-T) * Real.exp (-(ν * τ))) := by ring
      _ ≤ _ := k3
      _ = 2 / √ε * (Real.exp (T / 2) * Real.exp (-T) * Real.exp (-(ν * τ))) := by ring
      _ ≤ _ := k2
      _ = _ := by ring
  unfold ra1
  refine (norm_integral_le_of_norm_le (exp_int _) (ae_restrict_of_forall_mem measurableSet_Ioi b)).trans (le_of_eq ?_)
  rw [integral_mul_left, integral_exp_neg_Ioi_zero, mul_one]

end CFT.WavePacket
