/-
Q3:水素原子 ― 第42段(波束上の期待値としての古典対応・第11段:
⟨r̂⟩ の等方閉形のための erf の定義と基本恒等式)

⟨r⟩ の等方閉形(Q3-41、sympy で照合済み)
  ⟨r⟩ = √(2/π)·σ·e^{-a²/(2σ²)} + ((a²+σ²)/a)·erf(a/(σ√2))
には誤差関数 erf が要るが、このツリーの Mathlib (Lean 4.15.0) には
erf が無い(確認済み)。そこで erf をガウス積分として定義し、
⟨r⟩ の導出に要る基本恒等式を整えるのが本段。
  erf x := 2/√π · ∫ t in 0..x, exp(-t²)
  (1) erf 0 = 0、erf は奇関数、微分は 2/√π·exp(-x²)
  (2) ∫ t in 0..x, exp(-t²/2) = √(π/2)·erf(x/√2)
  (3) ∫ t in 0..x, t²·exp(-t²/2) = √(π/2)·erf(x/√2) - x·exp(-x²/2)
  (4) erf x → 1 (x → ∞)
(2)(3) は sympy で差 0 を確認(/tmp/q3_42_sympy.py)。⟨r⟩ 閉形の
数値再照合も 4 点で 30 桁一致(同スクリプト)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): 球座標での Fubini と動径積分への
組立て(⟨r⟩ そのものの Lean 形式化)は次段以降。異方的な場合の ⟨r⟩ は
初等閉形を持たない。作用素ノルムでの一様な極限も未形式化。
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open Real
open MeasureTheory
open Filter
open scoped Topology Interval

namespace CFT.Q3

/-- 誤差関数をガウス積分として定義する。 -/
noncomputable def q3Erf (x : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

theorem q3_exp_neg_sq_continuous :
    Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by
  fun_prop

theorem q3_exp_neg_sq_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume a b :=
  q3_exp_neg_sq_continuous.intervalIntegrable a b

/-- erf 0 = 0 -/
theorem q3_erf_zero : q3Erf 0 = 0 := by
  simp [q3Erf]

/-- erf は奇関数 -/
theorem q3_erf_neg (x : ℝ) : q3Erf (-x) = -q3Erf x := by
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (f := fun t => Real.exp (-t ^ 2))
  simp only [neg_sq, neg_zero] at h1
  unfold q3Erf
  rw [intervalIntegral.integral_symm, ← h1]
  ring

/-- erf の微分 -/
theorem q3_erf_hasDerivAt (x : ℝ) :
    HasDerivAt q3Erf (2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) x := by
  have hcont : ContinuousAt (fun t : ℝ => Real.exp (-t ^ 2)) x :=
    q3_exp_neg_sq_continuous.continuousAt
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => Real.exp (-t ^ 2)) (𝓝 x) volume :=
    q3_exp_neg_sq_continuous.stronglyMeasurableAtFilter volume (𝓝 x)
  have h := intervalIntegral.integral_hasDerivAt_right
    (q3_exp_neg_sq_intervalIntegrable 0 x) hmeas hcont
  exact h.const_mul (2 / Real.sqrt Real.pi)

/-- erf の導関数 -/
theorem q3_erf_deriv (x : ℝ) :
    deriv q3Erf x = 2 / Real.sqrt Real.pi * Real.exp (-x ^ 2) :=
  (q3_erf_hasDerivAt x).deriv

/-- erf は連続 -/
theorem q3_erf_continuous : Continuous q3Erf :=
  continuous_iff_continuousAt.mpr fun x => (q3_erf_hasDerivAt x).continuousAt

/-- √(π/2)·(2/√π)·(1/√2) = 1 : (2)(3) の微分計算で使う係数 -/
theorem q3_sqrt_pi_two_coeff :
    Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) * (1 / Real.sqrt 2) = 1 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi' : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi
  have h2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [Real.sqrt_div hpi.le 2]
  field_simp
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination (-Real.sqrt Real.pi) * hsq2

/-- √(π/2)·erf(t/√2) の微分は exp(-t²/2) -/
theorem q3_erf_scaled_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u => Real.sqrt (Real.pi / 2) * q3Erf (u / Real.sqrt 2))
      (Real.exp (-t ^ 2 / 2)) t := by
  have hcomp : HasDerivAt (q3Erf ∘ fun u => u / Real.sqrt 2)
      ((2 / Real.sqrt Real.pi * Real.exp (-(t / Real.sqrt 2) ^ 2)) * (1 / Real.sqrt 2)) t :=
    (q3_erf_hasDerivAt (t / Real.sqrt 2)).comp t ((hasDerivAt_id t).div_const (Real.sqrt 2))
  simp only [Function.comp_def] at hcomp
  have hval : Real.sqrt (Real.pi / 2) *
      ((2 / Real.sqrt Real.pi * Real.exp (-(t / Real.sqrt 2) ^ 2)) * (1 / Real.sqrt 2))
      = Real.exp (-t ^ 2 / 2) := by
    have hpow : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow]
    have hcoef : Real.sqrt (Real.pi / 2) *
        ((2 / Real.sqrt Real.pi * Real.exp (-(t ^ 2 / 2))) * (1 / Real.sqrt 2))
        = (Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) * (1 / Real.sqrt 2)) *
          Real.exp (-(t ^ 2 / 2)) := by ring
    rw [hcoef, q3_sqrt_pi_two_coeff, one_mul]
    congr 1
    ring
  exact (hcomp.const_mul _).congr_deriv hval

/-- (2) ガウス半積分を erf で表す -/
theorem q3_gauss_half_integral (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)
      = Real.sqrt (Real.pi / 2) * q3Erf (x / Real.sqrt 2) := by
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2))).intervalIntegrable 0 x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => q3_erf_scaled_hasDerivAt t) hint
  rw [h]
  simp [q3_erf_zero]

/-- (3) t² ガウス積分を erf で表す -/
theorem q3_gauss_sq_integral (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t ^ 2 * Real.exp (-t ^ 2 / 2)
      = Real.sqrt (Real.pi / 2) * q3Erf (x / Real.sqrt 2)
        - x * Real.exp (-x ^ 2 / 2) := by
  have hF : ∀ t : ℝ, HasDerivAt
      (fun u => Real.sqrt (Real.pi / 2) * q3Erf (u / Real.sqrt 2)
        - u * Real.exp (-u ^ 2 / 2))
      (t ^ 2 * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have h2 : HasDerivAt (fun u => u * Real.exp (-u ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) - t ^ 2 * Real.exp (-t ^ 2 / 2)) t := by
      have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / 2))
          (Real.exp (-t ^ 2 / 2) * (-t)) t := by
        have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
          have h := ((hasDerivAt_pow 2 t).neg.div_const (2 : ℝ))
          convert h using 1
          ring
        exact hinner.exp
      have hmul := (hasDerivAt_id t).mul hexp
      convert hmul using 1
      simp only [id_eq]
      ring
    have hsub := (q3_erf_scaled_hasDerivAt t).sub h2
    convert hsub using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2)) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2))).intervalIntegrable 0 x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hint
  rw [h]
  simp [q3_erf_zero]

/-- ガウス関数は可積分 -/
theorem q3_exp_neg_sq_integrable :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)

/-- ガウス関数の全積分は √π -/
theorem q3_gauss_integral : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
  have h := integral_gaussian (1 : ℝ)
  simpa using h

/-- 半直線上のガウス積分は √π/2 (偶関数なので半分) -/
theorem q3_gauss_half_line :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
  have h := integral_comp_abs (f := fun x => Real.exp (-x ^ 2))
  simp only [sq_abs] at h
  rw [q3_gauss_integral] at h
  linarith

/-- (4) erf x → 1 (x → ∞) -/
theorem q3_erf_tendsto_one : Tendsto q3Erf atTop (𝓝 1) := by
  have hIntOn : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Set.Ioi 0) :=
    q3_exp_neg_sq_integrable.integrableOn
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hIntOn tendsto_id
  have h2 := hlim.const_mul (2 / Real.sqrt Real.pi)
  rw [q3_gauss_half_line] at h2
  have hval : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [hval] at h2
  exact h2

end CFT.Q3
