/-
  H1 ホログラフィー・第2段 (a) (H1-2a) (2026-11-22 夜間):
  Schwarzian への W モードの物質としての結合 — 熱円上の二点関数の辞書

  命題帳 H1-2: 物質との結合、H3 との接続。
  Schwarzian 理論では、次元 Δ の物質 primary の熱円 (周長 β_T) 上の
  二点関数は (MSY 2016 §3 の標準形; 1 次元 CFT の熱二点関数)
    G_Δ(β_T, τ) = (π / (β_T sin(πτ/β_T)))^{2Δ},   0 < τ < β_T
  H3-1 の W モードは m²ℓ² = -1 で BF 限界を破り、実の次元をもたず
  Δ₊ = 1/2 + i√3/2 (Δ(Δ-1) = -1, CFT.H3.h3_dim_plus) をもつ。
  この段では、その複素次元を Schwarzian の物質として入れたときの
  二点関数の辞書を Lean で形式化する:
  * 2Δ = 1 + i√3 のため |G| = π/(β_T sin(πτ/β_T)) (包絡線は 1/τ 型)、
    位相は √3 log(π/(β_T sin(πτ/β_T)))。
  * 中点 τ = β_T/2 では G = (π/β_T)^{2Δ}、|G| = π/β_T。
  * 零温度極限 β_T → ∞ では A(β_T) → 1/τ、|G| → 1/τ、
    G → τ^{-2Δ} (G₀)。すなわち熱二点関数は零温度の二点関数に帰着する。
  * 零温度の二点関数は log τ について周期 2π/√3 の対数周期性をもつ
    (G₀(τ e^{2π/√3}) = e^{-2π/√3} G₀(τ))。虚部 √3/2 が log 周期の
    振動を与え、実部 1/2 が 1/τ の包絡線を与える。
  * 注意: これは Schwarzian 側の物質の辞書であり、W モードの非線形の
    凝縮の終点 (H3-2) や振幅 e^{-ΔS} 自体 (QG7c-3) にはまだ進まない。
    β_T (逆温度) と QG5 の β (結合定数) は別物 (H1-1 の注意どおり)。
  sympy で照合済み (/tmp/h1_2_check.py)。
  定理 22 件、定義 4 件。
-/
import CFT.Quantum.H3WModeCondensation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

namespace CFT.H1

open scoped Topology

variable {βT τ : ℝ}

/-- W モードの複素スケーリング次元 Δ₊ = 1/2 + i√3/2 (H3-1)。 -/
noncomputable def h1WDim : ℂ := 1 / 2 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2

/-- 熱円上の二点関数の実の因子 A(β_T, τ) = Real.pi/(β_T sin(Real.piτ/β_T))。 -/
noncomputable def h1TwoPointFactor (βT τ : ℝ) : ℝ := Real.pi / (βT * Real.sin (Real.pi * τ / βT))

/-- 熱円上の Schwarzian 物質二点関数 G_Δ(β_T, τ) = A^{2Δ}。 -/
noncomputable def h1TwoPoint (Δ : ℂ) (βT τ : ℝ) : ℂ :=
  ((h1TwoPointFactor βT τ : ℝ) : ℂ) ^ (2 * Δ)

/-- 零温度の二点関数 G₀(τ) = τ^{-2Δ}。 -/
noncomputable def h1ZeroTempTwoPoint (Δ : ℂ) (τ : ℝ) : ℂ := ((τ : ℂ) ^ (-2 * Δ))

/-- Δ₊ の実部は 1/2。 -/
theorem h1_wdim_re : h1WDim.re = 1 / 2 := by
  have h : h1WDim = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    unfold h1WDim; push_cast; ring
  rw [h]; simp

/-- Δ₊ の虚部は √3/2。 -/
theorem h1_wdim_im : h1WDim.im = Real.sqrt 3 / 2 := by
  have h : h1WDim = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    unfold h1WDim; push_cast; ring
  rw [h]; simp

/-- Δ₊ は Δ(Δ-1) = -1 を満たす (H3-1 の h3_dim_plus)。 -/
theorem h1_wdim_eq : h1WDim * (h1WDim - 1) = -1 := by
  unfold h1WDim; exact CFT.H3.h3_dim_plus

/-- 2Δ₊ = 1 + i√3。 -/
theorem h1_wdim_two : 2 * h1WDim = 1 + Complex.I * (Real.sqrt 3 : ℂ) := by
  unfold h1WDim; push_cast; ring

/-- 正の実数の複素冪の極形式。 -/
theorem h1_cpow_polar (x : ℝ) (hx : 0 < x) (w : ℂ) :
    ((x : ℂ) ^ w) = ((x ^ w.re : ℝ) : ℂ) * Complex.exp (↑(Real.log x) * ↑w.im * Complex.I) := by
  have hlog : Complex.log (x : ℂ) = ↑(Real.log x) := (Complex.ofReal_log hx.le).symm
  have hexp : (↑(Real.log x) : ℂ) * w
      = ↑(Real.log x * w.re) + ↑(Real.log x) * ↑w.im * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), hlog, hexp, Complex.exp_add,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hx]

/-- 0 < τ < β_T では A(β_T, τ) > 0。 -/
theorem h1_twoPointFactor_pos (hβ : 0 < βT) (hτ0 : 0 < τ) (hτβ : τ < βT) :
    0 < h1TwoPointFactor βT τ := by
  have hsin : 0 < Real.sin (Real.pi * τ / βT) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hτ0) hβ)
      (by rw [div_lt_iff₀ hβ]; exact mul_lt_mul_of_pos_left hτβ Real.pi_pos)
  unfold h1TwoPointFactor
  exact div_pos Real.pi_pos (mul_pos hβ hsin)

/-- Re Δ = 1/2 なら |G| = A (包絡線)。 -/
theorem h1_twopoint_abs (Δ : ℂ) (hΔ : Δ.re = 1 / 2) (hβ : 0 < βT) (hτ0 : 0 < τ)
    (hτβ : τ < βT) :
    Complex.abs (h1TwoPoint Δ βT τ) = h1TwoPointFactor βT τ := by
  have hA : 0 < h1TwoPointFactor βT τ := h1_twoPointFactor_pos hβ hτ0 hτβ
  have h2re : (2 * Δ).re = 1 := by
    have h1 : (2 * Δ).re = 2 * Δ.re := by
      rw [Complex.mul_re]; simp
    rw [h1, hΔ]; norm_num
  unfold h1TwoPoint
  rw [Complex.abs_cpow_of_ne_zero (by exact_mod_cast hA.ne'),
    Complex.abs_ofReal, abs_of_pos hA, Complex.arg_ofReal_of_nonneg hA.le,
    h2re, zero_mul, Real.exp_zero, div_one, Real.rpow_one]

/-- 二点関数の極形式。 -/
theorem h1_twopoint_polar (Δ : ℂ) (hβ : 0 < βT) (hτ0 : 0 < τ) (hτβ : τ < βT) :
    h1TwoPoint Δ βT τ =
      ((h1TwoPointFactor βT τ ^ (2 * Δ).re : ℝ) : ℂ) *
        Complex.exp (↑(Real.log (h1TwoPointFactor βT τ)) * ↑(2 * Δ).im * Complex.I) := by
  have hA : 0 < h1TwoPointFactor βT τ := h1_twoPointFactor_pos hβ hτ0 hτβ
  unfold h1TwoPoint
  rw [h1_cpow_polar _ hA]

/-- W 次元での極形式: G = A · exp(i√3 log A)。 -/
theorem h1_twopoint_polar_wdim (hβ : 0 < βT) (hτ0 : 0 < τ) (hτβ : τ < βT) :
    h1TwoPoint h1WDim βT τ =
      ((h1TwoPointFactor βT τ : ℝ) : ℂ) *
        Complex.exp (↑(Real.log (h1TwoPointFactor βT τ)) * Real.sqrt 3 * Complex.I) := by
  have h2re : (2 * h1WDim).re = 1 := by
    have h1 : (2 * h1WDim).re = 2 * h1WDim.re := by
      rw [Complex.mul_re]; simp
    rw [h1, h1_wdim_re]; norm_num
  have h2im : (2 * h1WDim).im = Real.sqrt 3 := by
    have h1 : (2 * h1WDim).im = 2 * h1WDim.im := by
      rw [Complex.mul_im]; simp
    rw [h1, h1_wdim_im]; ring
  rw [h1_twopoint_polar h1WDim hβ hτ0 hτβ, h2re, h2im, Real.rpow_one]

/-- W 次元では |G| = A。 -/
theorem h1_twopoint_abs_wdim (hβ : 0 < βT) (hτ0 : 0 < τ) (hτβ : τ < βT) :
    Complex.abs (h1TwoPoint h1WDim βT τ) = h1TwoPointFactor βT τ :=
  h1_twopoint_abs h1WDim h1_wdim_re hβ hτ0 hτβ

/-- 中点 τ = β_T/2 では A = Real.pi/β_T。 -/
theorem h1_twoPointFactor_midpoint (hβ : 0 < βT) :
    h1TwoPointFactor βT (βT / 2) = Real.pi / βT := by
  have hβ' : βT ≠ 0 := hβ.ne'
  have hsin : Real.sin (Real.pi * (βT / 2) / βT) = 1 := by
    have h1 : Real.pi * (βT / 2) / βT = Real.pi / 2 := by
      rw [div_eq_iff hβ']
      ring
    rw [h1, Real.sin_pi_div_two]
  unfold h1TwoPointFactor
  rw [hsin, mul_one]

/-- 中点での二点関数。 -/
theorem h1_twopoint_midpoint (Δ : ℂ) (hβ : 0 < βT) :
    h1TwoPoint Δ βT (βT / 2) = ((Real.pi / βT : ℝ) : ℂ) ^ (2 * Δ) := by
  unfold h1TwoPoint
  rw [h1_twoPointFactor_midpoint hβ]

/-- 中点では |G| = Real.pi/β_T。 -/
theorem h1_twopoint_midpoint_abs_wdim (hβ : 0 < βT) :
    Complex.abs (h1TwoPoint h1WDim βT (βT / 2)) = Real.pi / βT := by
  rw [h1_twopoint_midpoint h1WDim hβ]
  have hA : 0 < Real.pi / βT := div_pos Real.pi_pos hβ
  have h2re : (2 * h1WDim).re = 1 := by
    have h1 : (2 * h1WDim).re = 2 * h1WDim.re := by
      rw [Complex.mul_re]; simp
    rw [h1, h1_wdim_re]; norm_num
  rw [Complex.abs_cpow_of_ne_zero (by exact_mod_cast hA.ne'),
    Complex.abs_ofReal, abs_of_pos hA, Complex.arg_ofReal_of_nonneg hA.le,
    h2re, zero_mul, Real.exp_zero, div_one, Real.rpow_one]

/-- -2Δ₊ の実部は -1。 -/
theorem h1_neg_two_wdim_re : (-2 * h1WDim).re = -1 := by
  have h1 : (-2 * h1WDim).re = -2 * h1WDim.re := by
    rw [Complex.mul_re]; simp
  rw [h1, h1_wdim_re]; norm_num

/-- -2Δ₊ の虚部は -√3。 -/
theorem h1_neg_two_wdim_im : (-2 * h1WDim).im = -Real.sqrt 3 := by
  have h1 : (-2 * h1WDim).im = -2 * h1WDim.im := by
    rw [Complex.mul_im]; simp
  rw [h1, h1_wdim_im]; ring

/-- Re Δ = 1/2 なら |G₀(τ)| = 1/τ。 -/
theorem h1_zerotemp_abs (Δ : ℂ) (hΔ : Δ.re = 1 / 2) (hτ : 0 < τ) :
    Complex.abs (h1ZeroTempTwoPoint Δ τ) = 1 / τ := by
  have h2re : (-2 * Δ).re = -1 := by
    have h1 : (-2 * Δ).re = -2 * Δ.re := by
      rw [Complex.mul_re]; simp
    rw [h1, hΔ]; norm_num
  unfold h1ZeroTempTwoPoint
  rw [Complex.abs_cpow_of_ne_zero (by exact_mod_cast hτ.ne'),
    Complex.abs_ofReal, abs_of_pos hτ, Complex.arg_ofReal_of_nonneg hτ.le,
    h2re, zero_mul, Real.exp_zero, div_one, Real.rpow_neg_one, inv_eq_one_div]

/-- 零温度の二点関数の極形式。 -/
theorem h1_zerotemp_polar (Δ : ℂ) (hτ : 0 < τ) :
    h1ZeroTempTwoPoint Δ τ =
      ((τ ^ (-2 * Δ).re : ℝ) : ℂ) *
        Complex.exp (↑(Real.log τ) * ↑(-2 * Δ).im * Complex.I) := by
  unfold h1ZeroTempTwoPoint
  rw [h1_cpow_polar τ hτ]

/-- 零温度の二点関数の対数周期性: log τ について周期 2Real.pi/√3。 -/
theorem h1_zerotemp_log_periodic (hτ : 0 < τ) :
    h1ZeroTempTwoPoint h1WDim (τ * Real.exp (2 * Real.pi / Real.sqrt 3)) =
      Real.exp (-(2 * Real.pi / Real.sqrt 3)) * h1ZeroTempTwoPoint h1WDim τ := by
  set s : ℝ := 2 * Real.pi / Real.sqrt 3 with hs
  have hτ' : 0 < τ * Real.exp s := mul_pos hτ (Real.exp_pos s)
  have hsq : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hlog : Real.log (τ * Real.exp s) = Real.log τ + s := by
    rw [Real.log_mul hτ.ne' (Real.exp_pos s).ne', Real.log_exp]
  have hpow : (τ * Real.exp s) ^ (-1 : ℝ) = τ⁻¹ * Real.exp (-s) := by
    rw [Real.mul_rpow hτ.le (Real.exp_pos s).le, Real.rpow_neg_one, Real.rpow_neg_one,
      ← Real.exp_neg]
  have hsI : (↑s * ↑(-Real.sqrt 3) * Complex.I : ℂ) = -(2 * ↑Real.pi * Complex.I) := by
    rw [hs, ← Complex.ofReal_mul]
    rw [show (2 * Real.pi / Real.sqrt 3) * (-Real.sqrt 3) = -(2 * Real.pi) by
      rw [mul_neg, div_mul_cancel₀ (2 * Real.pi) hsq]]
    push_cast
    ring
  rw [h1_zerotemp_polar h1WDim hτ', h1_zerotemp_polar h1WDim hτ,
    h1_neg_two_wdim_re, h1_neg_two_wdim_im, hpow, hlog, Real.rpow_neg_one,
    Complex.ofReal_mul, Complex.ofReal_exp]
  have hexp : Complex.exp (↑(Real.log τ + s) * ↑(-Real.sqrt 3) * Complex.I)
      = Complex.exp (↑(Real.log τ) * ↑(-Real.sqrt 3) * Complex.I) := by
    have h1 : (↑(Real.log τ + s) * ↑(-Real.sqrt 3) * Complex.I : ℂ)
        = ↑(Real.log τ) * ↑(-Real.sqrt 3) * Complex.I + (-(2 * ↑Real.pi * Complex.I)) := by
      have hsplit : (↑(Real.log τ + s) * ↑(-Real.sqrt 3) * Complex.I : ℂ)
          = ↑(Real.log τ) * ↑(-Real.sqrt 3) * Complex.I
            + (↑s * ↑(-Real.sqrt 3) * Complex.I) := by
        push_cast
        ring
      rw [hsplit, hsI]
    rw [h1, Complex.exp_add]
    have h2 : Complex.exp (-(2 * ↑Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    rw [h2, mul_one]
  rw [hexp]
  ring

/-- A(β_T, τ) → 1/τ (β_T → ∞)。 -/
theorem h1_twoPointFactor_tendsto (hτ : 0 < τ) :
    Filter.Tendsto (fun βT => h1TwoPointFactor βT τ) Filter.atTop (𝓝 (1 / τ)) := by
  have hsin : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin (0 : ℝ)).tendsto_slope_zero_right
    rw [Real.sin_zero, Real.cos_zero] at h
    have heq : (fun t : ℝ => t⁻¹ • (Real.sin (0 + t) - 0)) = fun x => Real.sin x / x := by
      funext t
      rw [zero_add, sub_zero, smul_eq_mul, div_eq_inv_mul, mul_comm]
    rw [heq] at h
    exact h
  have hu : Filter.Tendsto (fun βT : ℝ => Real.pi * τ / βT) Filter.atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h1 : Filter.Tendsto (fun βT : ℝ => βT⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero
      have h2 := h1.mul_const (Real.pi * τ)
      simpa [div_eq_inv_mul, mul_comm] using h2
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with βT hβT
      exact div_pos (mul_pos Real.pi_pos hτ) hβT
  have hR : Filter.Tendsto (fun βT : ℝ => Real.sin (Real.pi * τ / βT) / (Real.pi * τ / βT))
      Filter.atTop (𝓝 1) := hsin.comp hu
  have hEq : (fun βT => h1TwoPointFactor βT τ) =ᶠ[Filter.atTop]
      (fun βT => (1 / τ) / (Real.sin (Real.pi * τ / βT) / (Real.pi * τ / βT))) := by
    filter_upwards [Filter.eventually_gt_atTop τ] with βT hβT
    have hβT0 : 0 < βT := lt_trans hτ hβT
    have hsinpos : 0 < Real.sin (Real.pi * τ / βT) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos hτ) hβT0)
        (by rw [div_lt_iff₀ hβT0]; exact mul_lt_mul_of_pos_left hβT Real.pi_pos)
    have h1 : Real.sin (Real.pi * τ / βT) ≠ 0 := hsinpos.ne'
    have h2 : Real.pi * τ / βT ≠ 0 := (div_pos (mul_pos Real.pi_pos hτ) hβT0).ne'
    have h3 : βT ≠ 0 := hβT0.ne'
    have h4 : τ ≠ 0 := hτ.ne'
    unfold h1TwoPointFactor
    field_simp
    ring_nf
    exact Or.inl trivial
  have hlim : Filter.Tendsto
      (fun βT => (1 / τ) / (Real.sin (Real.pi * τ / βT) / (Real.pi * τ / βT)))
      Filter.atTop (𝓝 (1 / τ)) := by
    have h : Filter.Tendsto
        (fun βT => (1 / τ) / (Real.sin (Real.pi * τ / βT) / (Real.pi * τ / βT)))
        Filter.atTop (𝓝 ((1 / τ) / 1)) :=
      Filter.Tendsto.div tendsto_const_nhds hR one_ne_zero
    simpa using h
  exact hlim.congr' hEq.symm

/-- |G| → 1/τ (β_T → ∞)。 -/
theorem h1_twopoint_tendsto_abs (hτ : 0 < τ) :
    Filter.Tendsto (fun βT => Complex.abs (h1TwoPoint h1WDim βT τ)) Filter.atTop (𝓝 (1 / τ)) := by
  have hEq : (fun βT => Complex.abs (h1TwoPoint h1WDim βT τ)) =ᶠ[Filter.atTop]
      (fun βT => h1TwoPointFactor βT τ) := by
    filter_upwards [Filter.eventually_gt_atTop τ] with βT hβT
    exact h1_twopoint_abs_wdim (lt_trans hτ hβT) hτ hβT
  exact (h1_twoPointFactor_tendsto hτ).congr' hEq.symm

/-- 零温度極限: G(β_T) → G₀(τ) (β_T → ∞)。 -/
theorem h1_twopoint_tendsto (hτ : 0 < τ) :
    Filter.Tendsto (fun βT => h1TwoPoint h1WDim βT τ) Filter.atTop
      (𝓝 (h1ZeroTempTwoPoint h1WDim τ)) := by
  have hA : Filter.Tendsto (fun βT => h1TwoPointFactor βT τ) Filter.atTop (𝓝 (1 / τ)) :=
    h1_twoPointFactor_tendsto hτ
  have hlogA : Filter.Tendsto (fun βT => Real.log (h1TwoPointFactor βT τ)) Filter.atTop
      (𝓝 (Real.log (1 / τ))) :=
    (Real.continuousAt_log (div_ne_zero one_ne_zero hτ.ne')).tendsto.comp hA
  have hEq : (fun βT => h1TwoPoint h1WDim βT τ) =ᶠ[Filter.atTop]
      (fun βT => ((h1TwoPointFactor βT τ : ℝ) : ℂ) *
        Complex.exp (↑(Real.log (h1TwoPointFactor βT τ)) * Real.sqrt 3 * Complex.I)) := by
    filter_upwards [Filter.eventually_gt_atTop τ] with βT hβT
    exact h1_twopoint_polar_wdim (lt_trans hτ hβT) hτ hβT
  have hlim : Filter.Tendsto
      (fun βT => ((h1TwoPointFactor βT τ : ℝ) : ℂ) *
        Complex.exp (↑(Real.log (h1TwoPointFactor βT τ)) * Real.sqrt 3 * Complex.I))
      Filter.atTop
      (𝓝 (((1 / τ : ℝ) : ℂ) *
        Complex.exp (↑(Real.log (1 / τ)) * Real.sqrt 3 * Complex.I))) := by
    apply Filter.Tendsto.mul
    · exact (Complex.continuous_ofReal.tendsto (1 / τ)).comp hA
    · have h1 := (Complex.continuous_ofReal.tendsto _).comp hlogA
      have h2 := h1.mul_const (↑(Real.sqrt 3))
      exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const Complex.I)
  have hG0 : (((1 / τ : ℝ) : ℂ) *
        Complex.exp (↑(Real.log (1 / τ)) * Real.sqrt 3 * Complex.I))
      = h1ZeroTempTwoPoint h1WDim τ := by
    unfold h1ZeroTempTwoPoint
    rw [h1_cpow_polar τ hτ, h1_neg_two_wdim_re, h1_neg_two_wdim_im, Real.rpow_neg_one]
    have e1 : ((1 / τ : ℝ) : ℂ) = ((τ⁻¹ : ℝ) : ℂ) := by
      rw [← inv_eq_one_div]
    have e2 : (↑(Real.log (1 / τ)) * ↑(Real.sqrt 3) * Complex.I : ℂ)
        = (↑(Real.log τ) * ↑(-Real.sqrt 3) * Complex.I) := by
      rw [one_div, Real.log_inv, Complex.ofReal_neg]
      push_cast
      ring
    rw [e1, e2]
  rw [hG0] at hlim
  exact hlim.congr' hEq.symm

/-- まとめ。 -/
theorem h1_matter_coupling_summary (hβ : 0 < βT) (hτ0 : 0 < τ) (hτβ : τ < βT) :
    Complex.abs (h1TwoPoint h1WDim βT τ) = h1TwoPointFactor βT τ ∧
    h1TwoPoint h1WDim βT (βT / 2) = ((Real.pi / βT : ℝ) : ℂ) ^ (2 * h1WDim) ∧
    Complex.abs (h1ZeroTempTwoPoint h1WDim τ) = 1 / τ := by
  exact ⟨h1_twopoint_abs_wdim hβ hτ0 hτβ, h1_twopoint_midpoint h1WDim hβ,
    h1_zerotemp_abs h1WDim h1_wdim_re hτ0⟩

end CFT.H1
