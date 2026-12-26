/-
  調和振動子のコヒーレント状態の核（VI.8-B の道具）。

  a(ζ; x) = exp((−x²/2 + 2xζ − ζ²)/ε)。h_x = −ε²∂_x² + x² について h_x a = ε(2ζ∂_ζ + 1)a（`kernel_eq`）。
  ζ = re^{−iη} のとき |a|² は x = 2r cos η を中心とする幅 √ε の Gauss 関数（`kernel_circle`）。
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace CFT.Coherent

open Complex

/-- 核 a(ζ; x) = exp((−x²/2 + 2xζ − ζ²)/ε)（定義） -/
noncomputable def ck (ε : ℝ) (z : ℂ) (x : ℝ) : ℂ := cexp ((-((x : ℂ) * x) / 2 + 2 * x * z - z * z) / ε)

/-- ∂_xa = ((2ζ − x)/ε)a（定義） -/
noncomputable def ck1 (ε : ℝ) (z : ℂ) (x : ℝ) : ℂ := (2 * z - x) / ε * ck ε z x

/-- ∂_x²a = ((2ζ − x)²/ε² − 1/ε)a（定義） -/
noncomputable def ck2 (ε : ℝ) (z : ℂ) (x : ℝ) : ℂ := (((2 * z - x) / ε) ^ 2 - 1 / ε) * ck ε z x

variable {ε : ℝ}

theorem ck_deriv (hε : ε ≠ 0) (z : ℂ) (x : ℝ) : HasDerivAt (ck ε z) (ck1 ε z x) x := by
  have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := ofRealCLM.hasDerivAt
  have h := ((((h0.mul h0).neg.div_const 2).add ((h0.const_mul 2).mul_const z)).sub_const (z * z)).div_const (ε : ℂ) |>.cexp
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  refine h.congr_deriv ?_
  unfold ck1 ck
  rw [mul_comm]
  congr 1
  push_cast
  field_simp
  ring

theorem ck1_deriv (hε : ε ≠ 0) (z : ℂ) (x : ℝ) : HasDerivAt (ck1 ε z) (ck2 ε z x) x := by
  have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := ofRealCLM.hasDerivAt
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  refine (((h0.const_sub (2 * z)).div_const (ε : ℂ)).mul (ck_deriv hε z x)).congr_deriv ?_
  unfold ck2 ck1
  field_simp
  ring

/-- ζ についての微分：曲線 ζ(s) に沿って ∂_sa = ((2x − 2ζ)ζ′/ε)a -/
theorem ck_curve {ζ : ℝ → ℂ} {ζ' : ℂ} {s : ℝ} (h : HasDerivAt ζ ζ' s) (x : ℝ) :
    HasDerivAt (fun s => ck ε (ζ s) x) ((2 * x - 2 * ζ s) * ζ' / ε * ck ε (ζ s) x) s := by
  have h1 := (((h.const_mul (2 * (x : ℂ))).const_add (-((x : ℂ) * x) / 2)).sub (h.mul h)).div_const (ε : ℂ) |>.cexp
  refine h1.congr_deriv ?_
  unfold ck
  rw [mul_comm]
  congr 1
  push_cast
  ring

/-- 定理（中）：h_xa = ε(2ζ∂_ζ + 1)a -/
theorem kernel_eq (hε : ε ≠ 0) (z : ℂ) (x : ℝ) :
    -(ε : ℂ) ^ 2 * ck2 ε z x + (x : ℂ) ^ 2 * ck ε z x = ε * (2 * z * ((2 * x - 2 * z) / ε) + 1) * ck ε z x := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  unfold ck2
  field_simp
  ring

/-- 円の上の点 ζ = re^{−iη}（定義） -/
noncomputable def zc (r η : ℝ) : ℂ := r * cexp (-(η * I))

theorem zc_deriv (r η : ℝ) : HasDerivAt (zc r) (-I * zc r η) η := by
  have h0 : HasDerivAt (fun η : ℝ => (η : ℂ)) 1 η := ofRealCLM.hasDerivAt
  refine (((h0.mul_const I).neg.cexp).const_mul (r : ℂ)).congr_deriv ?_
  unfold zc
  ring

theorem zc_re (r η : ℝ) : (zc r η).re = r * Real.cos η := by
  have : zc r η = r * cexp ((-η : ℝ) * I) := by unfold zc; congr 2; push_cast; ring
  rw [this, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg]

theorem zc_im (r η : ℝ) : (zc r η).im = -(r * Real.sin η) := by
  have : zc r η = r * cexp ((-η : ℝ) * I) := by unfold zc; congr 2; push_cast; ring
  rw [this, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]

theorem ck_abs (ε : ℝ) (z : ℂ) (x : ℝ) : ‖ck ε z x‖ = Real.exp ((-x ^ 2 / 2 + 2 * x * z.re - (z.re ^ 2 - z.im ^ 2)) / ε) := by
  unfold ck
  rw [norm_eq_abs, abs_exp]
  congr 1
  rw [div_ofReal_re]
  congr 1
  simp [sq]

/-- 定理（中）：円の上の核の大きさ。|a| = e^{r²/ε}·exp(−(x − 2r cos η)²/(2ε)) -/
theorem kernel_circle (ε r η x : ℝ) : ‖ck ε (zc r η) x‖ = Real.exp (r ^ 2 / ε) * Real.exp (-(x - 2 * r * Real.cos η) ^ 2 / (2 * ε)) := by
  rw [ck_abs, zc_re, zc_im, ← Real.exp_add]
  congr 1
  have h := Real.sin_sq_add_cos_sq η
  have e : -x ^ 2 / 2 + 2 * x * (r * Real.cos η) - ((r * Real.cos η) ^ 2 - (-(r * Real.sin η)) ^ 2)
      = r ^ 2 + -(x - 2 * r * Real.cos η) ^ 2 / 2 := by linear_combination r ^ 2 * h
  rw [e, add_div, div_div]

end CFT.Coherent
