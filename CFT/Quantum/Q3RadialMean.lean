/-
Q3:水素原子 ― 第43段(波束上の期待値としての古典対応・第13段:
⟨r̂⟩ の等方閉形の動径組立て)

等方的な場合 σ₀=σ₁=σ₂=σ, a = |x₀| について、3次元ガウス波束の密度は
  (2πσ²)^(-3/2) exp(-|x-x₀|²/(2σ²)).
x₀ 方向を z 軸に取り y = x - x₀, r = |y|, θ を x₀ と y のなす角とすると
|x|² = a² + r² + 2ar cos θ で、角積分は
  ∫ θ in 0..π, sin θ √(a²+r²+2ar cos θ) = ((a+r)³ - |a-r|³)/(3ar).
r < a では 2a + 2r²/(3a), r > a では 2r + 2a²/(3r) となり、動径積分は
  I₁ + I₂ = 2σ⁴ e^{-a²/(2σ²)} + 2σ³√(π/2)·((a²+σ²)/a)·erf(a/(σ√2)).
前因子 (2πσ²)^(-3/2)·2π を掛けると Q3-41 の閉形
  ⟨r⟩ = √(2/π)·σ·e^{-a²/(2σ²)} + ((a²+σ²)/a)·erf(a/(σ√2))
になる。t 変数の動径モーメント J₄・K₁・K₃ も族として整えた。
球座標での Fubini (3次元期待値と動径積分の接続) は次段以降。
sympy による照合 (/tmp/q3_43_sympy.py): 角積分・分割・動径モーメント・
組立ては記号差 0、数値照合は 5 点で 30 桁一致。
フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3Erf
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real
open MeasureTheory
open Filter
open scoped Topology Interval

namespace CFT.Q3

/-- θ ∈ (0, π) では cos θ > -1 なので w = a²+r²+2ar cos θ > 0 -/
theorem q3_angular_w_pos {a r θ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ := by
  have hcos : -1 < Real.cos θ := by
    have h := Real.strictAntiOn_cos
      (show θ ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hθ.1.le, hθ.2.le⟩)
      (show Real.pi ∈ Set.Icc (0 : ℝ) Real.pi from ⟨Real.pi_pos.le, le_refl _⟩)
      hθ.2
    rw [Real.cos_pi] at h
    exact h
  have hpos : (0 : ℝ) < 2 * a * r * (Real.cos θ + 1) := by
    apply mul_pos (by positivity)
    linarith
  nlinarith [sq_nonneg (a - r), hpos]

/-- 角積分の原始関数 F(θ) = -(w·√w)/(3ar) の微分 -/
theorem q3_angular_antideriv_hasDerivAt {a r θ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    HasDerivAt
      (fun θ => -((a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) / (3 * a * r))
      (Real.sin θ * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) θ := by
  have hwpos := q3_angular_w_pos ha hr hθ
  have hwne : a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ ≠ 0 := ne_of_gt hwpos
  have hsqrt_ne : Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hwpos
  have hsq : (Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) ^ 2
      = a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ := Real.sq_sqrt hwpos.le
  have hw : HasDerivAt (fun θ => a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
      (-2 * a * r * Real.sin θ) θ := by
    have h1 : HasDerivAt (fun θ => 2 * a * r * Real.cos θ)
        (2 * a * r * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul (2 * a * r)
    have h2 := (hasDerivAt_const θ (a ^ 2 + r ^ 2)).add h1
    convert h2 using 1
    ring
  have hsqrt : HasDerivAt
      (fun θ => Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
      ((-2 * a * r * Real.sin θ)
        / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))) θ := by
    have h := (Real.hasDerivAt_sqrt hwne).comp θ hw
    have h' : HasDerivAt (fun θ => Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
        ((1 / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
          * (-2 * a * r * Real.sin θ)) θ := h
    convert h' using 1
    field_simp
  have hmul := hw.mul hsqrt
  have key : (-2 * a * r * Real.sin θ)
        * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        + (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          * ((-2 * a * r * Real.sin θ)
            / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
      = -3 * a * r * Real.sin θ
        * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
    have h1 : (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          * ((-2 * a * r * Real.sin θ)
            / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
        = (-2 * a * r * Real.sin θ)
          * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 2 := by
      have h2 : (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
            / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
            = Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 2 := by
        rw [div_eq_div_iff (mul_ne_zero two_ne_zero hsqrt_ne) (by norm_num : (2 : ℝ) ≠ 0)]
        have h3 : Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
              * (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
              = 2 * (Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) ^ 2 := by
          ring
        rw [h3, hsq]
        ring
      calc (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
              * ((-2 * a * r * Real.sin θ)
                / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
            = (-2 * a * r * Real.sin θ)
              * ((a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
                / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))) := by
            ring
        _ = (-2 * a * r * Real.sin θ)
              * (Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 2) := by
            rw [h2]
        _ = (-2 * a * r * Real.sin θ)
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 2 := by
            ring
    linear_combination h1
  have hF := hmul.const_mul (-1 / (3 * a * r))
  convert hF using 1
  · ext θ
    ring
  · rw [key]
    field_simp
    ring

/-- 角積分: ∫ θ in 0..π, sin θ √(a²+r²+2ar cos θ) = ((a+r)³-|a-r|³)/(3ar) -/
theorem q3_angular_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
      = ((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r) := by
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt
      (fun θ => -((a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) / (3 * a * r))
      (Real.sin θ * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) θ :=
    fun θ hθ => q3_angular_antideriv_hasDerivAt ha hr hθ
  have hcont : ContinuousOn
      (fun θ => -((a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) / (3 * a * r))
      (Set.Icc 0 Real.pi) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun θ => Real.sin θ * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hcont
    hderiv hint
  rw [h]
  have hw0 : a ^ 2 + r ^ 2 + 2 * a * r * Real.cos 0 = (a + r) ^ 2 := by
    simp [Real.cos_zero]
    ring
  have hwpi : a ^ 2 + r ^ 2 + 2 * a * r * Real.cos Real.pi = (a - r) ^ 2 := by
    simp [Real.cos_pi]
    ring
  have habs : (a - r) ^ 2 * |a - r| = |a - r| ^ 3 := by
    rw [← sq_abs (a - r)]
    ring
  simp only [hwpi, hw0, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ a + r by positivity)]
  rw [habs]
  field_simp
  ring

/-- r < a のとき角因子は 2a + 2r²/(3a) -/
theorem q3_angular_split_lt {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : r < a) :
    ((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r) = 2 * a + 2 * r ^ 2 / (3 * a) := by
  rw [abs_of_pos (by linarith : (0 : ℝ) < a - r)]
  field_simp
  ring

/-- a < r のとき角因子は 2r + 2a²/(3r) -/
theorem q3_angular_split_gt {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a < r) :
    ((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r) = 2 * r + 2 * a ^ 2 / (3 * r) := by
  rw [abs_of_neg (by linarith : a - r < 0)]
  field_simp
  ring

/-- √(π/2)·σ³·erf(r/(σ√2)) の微分は σ²·exp(-r²/(2σ²)) -/
theorem q3_erf_scaled_sigma_hasDerivAt {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun u => σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (u / (σ * Real.sqrt 2)))
      (σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
  have hcomp : HasDerivAt (q3Erf ∘ fun u => u / (σ * Real.sqrt 2))
      ((2 / Real.sqrt Real.pi * Real.exp (-(t / (σ * Real.sqrt 2)) ^ 2))
        * (1 / (σ * Real.sqrt 2))) t :=
    (q3_erf_hasDerivAt (t / (σ * Real.sqrt 2))).comp t
      ((hasDerivAt_id' t).div_const (σ * Real.sqrt 2))
  simp only [Function.comp_def] at hcomp
  have hval : σ ^ 3 * Real.sqrt (Real.pi / 2) *
      ((2 / Real.sqrt Real.pi * Real.exp (-(t / (σ * Real.sqrt 2)) ^ 2))
        * (1 / (σ * Real.sqrt 2)))
      = σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
    have hpow : (t / (σ * Real.sqrt 2)) ^ 2 = t ^ 2 / (2 * σ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hpow]
    have hcoef : σ ^ 3 * Real.sqrt (Real.pi / 2) *
        ((2 / Real.sqrt Real.pi * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
          * (1 / (σ * Real.sqrt 2)))
        = (Real.sqrt (Real.pi / 2) * (2 / Real.sqrt Real.pi) * (1 / Real.sqrt 2)) *
          σ ^ 2 * Real.exp (-(t ^ 2 / (2 * σ ^ 2))) := by
      field_simp
      ring
    rw [hcoef, q3_sqrt_pi_two_coeff, one_mul, neg_div]
  exact (hcomp.const_mul _).congr_deriv hval

/-- ∫ r in 0..a, r²·exp(-r²/(2σ²)) -/
theorem q3_radial_r2_integral {a σ : ℝ} (hσ : 0 < σ) :
    ∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
      = -σ ^ 2 * a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2)) := by
  have hF : ∀ t : ℝ, HasDerivAt
      (fun u => -σ ^ 2 * u * Real.exp (-u ^ 2 / (2 * σ ^ 2))
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (u / (σ * Real.sqrt 2)))
      (t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
    intro t
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-t ^ 2 / (2 * σ ^ 2)) * (-t / σ ^ 2)) t := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
        have h := ((hasDerivAt_pow 2 t).neg.div_const (2 * σ ^ 2))
        convert h using 1
        field_simp
        ring
      exact hinner.exp
    have h1 : HasDerivAt (fun u => -σ ^ 2 * u * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
          - σ ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
      have hmul := (hasDerivAt_id' t).mul hexp
      have hmul2 := hmul.const_mul (-σ ^ 2)
      convert hmul2 using 1
      · funext u
        ring
      · field_simp
        ring
    have h2 := q3_erf_scaled_sigma_hasDerivAt hσ t
    have hsum := h1.add h2
    convert hsum using 1
    ring
  have hint : IntervalIntegrable
      (fun r => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) volume 0 a :=
    (by fun_prop : Continuous (fun r => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))).intervalIntegrable
      0 a
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hint
  rw [h]
  show -σ ^ 2 * a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
      - (-σ ^ 2 * (0 : ℝ) * Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2))
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf ((0 : ℝ) / (σ * Real.sqrt 2)))
      = -σ ^ 2 * a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
  simp [q3_erf_zero]

/-- ∫ r in 0..a, r⁴·exp(-r²/(2σ²)) -/
theorem q3_radial_r4_integral {a σ : ℝ} (hσ : 0 < σ) :
    ∫ r in (0 : ℝ)..a, r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
      = -σ ^ 2 * a ^ 3 * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        - 3 * σ ^ 4 * a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + 3 * σ ^ 5 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2)) := by
  have hF : ∀ t : ℝ, HasDerivAt
      (fun u => -σ ^ 2 * u ^ 3 * Real.exp (-u ^ 2 / (2 * σ ^ 2))
        + (-3 * σ ^ 4 * u * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        + 3 * σ ^ 2 * (σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (u / (σ * Real.sqrt 2))))
      (t ^ 4 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
    intro t
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-t ^ 2 / (2 * σ ^ 2)) * (-t / σ ^ 2)) t := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
        have h := ((hasDerivAt_pow 2 t).neg.div_const (2 * σ ^ 2))
        convert h using 1
        field_simp
        ring
      exact hinner.exp
    have h1 : HasDerivAt (fun u => -σ ^ 2 * u ^ 3 * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (t ^ 4 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
          - 3 * σ ^ 2 * t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
      have hmul := (hasDerivAt_pow 3 t).mul hexp
      have hmul2 := hmul.const_mul (-σ ^ 2)
      convert hmul2 using 1
      · ext u
        ring
      · field_simp
        ring
    have h2 : HasDerivAt (fun u => -3 * σ ^ 4 * u * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (3 * σ ^ 2 * t ^ 2 * Real.exp (-t ^ 2 / (2 * σ ^ 2))
          - 3 * σ ^ 4 * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
      have hmul := (hasDerivAt_id' t).mul hexp
      have hmul2 := hmul.const_mul (-3 * σ ^ 4)
      convert hmul2 using 1
      · funext u
        ring
      · field_simp
        ring
    have h3 := (q3_erf_scaled_sigma_hasDerivAt hσ t).const_mul (3 * σ ^ 2)
    have hsum := (h1.add h2).add h3
    convert hsum using 1
    ring
  have hint : IntervalIntegrable
      (fun r => r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) volume 0 a :=
    (by fun_prop : Continuous (fun r => r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))).intervalIntegrable
      0 a
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hint
  rw [h]
  show -σ ^ 2 * a ^ 3 * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + (-3 * σ ^ 4 * a * Real.exp (-a ^ 2 / (2 * σ ^ 2)))
        + 3 * σ ^ 2 * (σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2)))
      - (-σ ^ 2 * (0 : ℝ) ^ 3 * Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2))
        + (-3 * σ ^ 4 * (0 : ℝ) * Real.exp (-(0 : ℝ) ^ 2 / (2 * σ ^ 2)))
        + 3 * σ ^ 2 * (σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf ((0 : ℝ) / (σ * Real.sqrt 2))))
      = -σ ^ 2 * a ^ 3 * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        - 3 * σ ^ 4 * a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + 3 * σ ^ 5 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
  simp [q3_erf_zero]
  ring

/-- 内側の動径積分 I₁ -/
theorem q3_radial_inner_integral {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
        * (2 * a + 2 * r ^ 2 / (3 * a))
      = Real.exp (-a ^ 2 / (2 * σ ^ 2)) * (-(8 / 3) * a ^ 2 * σ ^ 2 - 2 * σ ^ 4)
        + Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
          * (2 * σ ^ 3 * (a + σ ^ 2 / a)) := by
  have hfun : (fun r => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
        * (2 * a + 2 * r ^ 2 / (3 * a)))
      = fun r => 2 * a * (r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        + (2 / (3 * a)) * (r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
    funext r
    ring
  have hint1 : IntervalIntegrable
      (fun r => 2 * a * (r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) volume 0 a :=
    ((by fun_prop : Continuous (fun r => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))).intervalIntegrable
      0 a).const_mul _
  have hint2 : IntervalIntegrable
      (fun r => (2 / (3 * a)) * (r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) volume 0 a :=
    ((by fun_prop : Continuous (fun r => r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))).intervalIntegrable
      0 a).const_mul _
  rw [hfun, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    q3_radial_r2_integral hσ, q3_radial_r4_integral hσ]
  field_simp
  ring

/-- (u²+c)·exp(-u²/b) → 0 (u → ∞): 尾部積分の極限で使う -/
theorem q3_tendsto_sq_mul_exp_neg {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Tendsto (fun u : ℝ => (u ^ 2 + c) * Real.exp (-u ^ 2 / b)) atTop (𝓝 0) := by
  have htop : Tendsto (fun u : ℝ => u ^ 2 / b) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const hb
  have hA : Tendsto (fun u : ℝ => (u ^ 2 / b) * Real.exp (-(u ^ 2 / b))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp htop
    simpa using h
  have hB : Tendsto (fun u : ℝ => Real.exp (-(u ^ 2 / b))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp htop)
    refine h.congr' (by filter_upwards with u; simp only [Function.comp_def, neg_div])
  have hC : Tendsto
      (fun u : ℝ => b * ((u ^ 2 / b) * Real.exp (-(u ^ 2 / b)))
        + c * Real.exp (-(u ^ 2 / b))) atTop (𝓝 0) := by
    have h := (hA.const_mul b).add (hB.const_mul c)
    simpa using h
  apply hC.congr'
  filter_upwards with u
  field_simp
  ring

/-- exp(-u²/b) → 0 (u → ∞) -/
theorem q3_tendsto_exp_neg_sq {b : ℝ} (hb : 0 < b) :
    Tendsto (fun u : ℝ => Real.exp (-u ^ 2 / b)) atTop (𝓝 0) := by
  have htop : Tendsto (fun u : ℝ => u ^ 2 / b) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_div_const hb
  have h := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp htop)
  refine h.congr' (by filter_upwards with u; simp only [Function.comp_def, neg_div])

/-- 外側の動径積分 I₂ -/
theorem q3_radial_tail_integral {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
        * (2 * r + 2 * a ^ 2 / (3 * r))
      = 2 * σ ^ 2 * (4 * a ^ 2 / 3 + 2 * σ ^ 2)
        * Real.exp (-a ^ 2 / (2 * σ ^ 2)) := by
  have hG : ∀ r ∈ Set.Ici a, HasDerivAt
      (fun u => -2 * σ ^ 2 * ((u ^ 2 + (2 * σ ^ 2 + a ^ 2 / 3))
        * Real.exp (-u ^ 2 / (2 * σ ^ 2))))
      (r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (2 * r + 2 * a ^ 2 / (3 * r))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_of_lt_of_le ha hr
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (-r / σ ^ 2)) r := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / (2 * σ ^ 2)) (-r / σ ^ 2) r := by
        have h := ((hasDerivAt_pow 2 r).neg.div_const (2 * σ ^ 2))
        convert h using 1
        field_simp
        ring
      exact hinner.exp
    have hmul : HasDerivAt
        (fun u => (u ^ 2 + (2 * σ ^ 2 + a ^ 2 / 3)) * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        ((2 * r) * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          + (r ^ 2 + (2 * σ ^ 2 + a ^ 2 / 3))
            * (Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (-r / σ ^ 2))) r := by
      have hpoly : HasDerivAt (fun u => u ^ 2 + (2 * σ ^ 2 + a ^ 2 / 3)) (2 * r) r := by
        have h := ((hasDerivAt_pow 2 r).add_const (2 * σ ^ 2 + a ^ 2 / 3))
        convert h using 1
        simp
      exact hpoly.mul hexp
    have hG' := hmul.const_mul (-2 * σ ^ 2)
    convert hG' using 1
    field_simp
    ring
  have hlim : Tendsto
      (fun u => -2 * σ ^ 2 * ((u ^ 2 + (2 * σ ^ 2 + a ^ 2 / 3))
        * Real.exp (-u ^ 2 / (2 * σ ^ 2)))) atTop (𝓝 0) := by
    have h := (q3_tendsto_sq_mul_exp_neg (by positivity : (0 : ℝ) < 2 * σ ^ 2)
      (2 * σ ^ 2 + a ^ 2 / 3)).const_mul (-2 * σ ^ 2)
    simpa using h
  have hnonneg : ∀ r ∈ Set.Ioi a,
      0 ≤ r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (2 * r + 2 * a ^ 2 / (3 * r)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans ha hr
    positivity
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hG hnonneg hlim
  rw [h]
  show (0 : ℝ) - -2 * σ ^ 2 * ((a ^ 2 + (2 * σ ^ 2 + a ^ 2 / 3))
        * Real.exp (-a ^ 2 / (2 * σ ^ 2)))
      = 2 * σ ^ 2 * (4 * a ^ 2 / 3 + 2 * σ ^ 2) * Real.exp (-a ^ 2 / (2 * σ ^ 2))
  ring

/-- J₄: ∫ t in 0..x, t⁴·exp(-t²/2) -/
theorem q3_radial_t4_integral (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t ^ 4 * Real.exp (-t ^ 2 / 2)
      = 3 * Real.sqrt (Real.pi / 2) * q3Erf (x / Real.sqrt 2)
        - (x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2) := by
  have hF : ∀ t : ℝ, HasDerivAt
      (fun u => 3 * Real.sqrt (Real.pi / 2) * q3Erf (u / Real.sqrt 2)
        - (u ^ 3 + 3 * u) * Real.exp (-u ^ 2 / 2))
      (t ^ 4 * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
        have h := ((hasDerivAt_pow 2 t).neg.div_const (2 : ℝ))
        convert h using 1
        ring
      exact hinner.exp
    have h1 : HasDerivAt (fun u => (u ^ 3 + 3 * u) * Real.exp (-u ^ 2 / 2))
        ((3 * t ^ 2 + 3) * Real.exp (-t ^ 2 / 2)
          + (t ^ 3 + 3 * t) * (Real.exp (-t ^ 2 / 2) * (-t))) t := by
      have hpoly : HasDerivAt (fun u => u ^ 3 + 3 * u) (3 * t ^ 2 + 3) t := by
        have h := ((hasDerivAt_pow 3 t).add ((hasDerivAt_id' t).const_mul 3))
        convert h using 1
        ring_nf
      exact hpoly.mul hexp
    have h2 := (q3_erf_scaled_hasDerivAt t).const_mul 3
    have hsub := h2.sub h1
    convert hsub using 1
    · ext u
      ring
    · ring
  have hint : IntervalIntegrable (fun t => t ^ 4 * Real.exp (-t ^ 2 / 2)) volume 0 x :=
    (by fun_prop : Continuous (fun t => t ^ 4 * Real.exp (-t ^ 2 / 2))).intervalIntegrable 0 x
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hint
  rw [h]
  show 3 * Real.sqrt (Real.pi / 2) * q3Erf (x / Real.sqrt 2)
        - (x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2)
      - (3 * Real.sqrt (Real.pi / 2) * q3Erf ((0 : ℝ) / Real.sqrt 2)
        - ((0 : ℝ) ^ 3 + 3 * (0 : ℝ)) * Real.exp (-(0 : ℝ) ^ 2 / 2))
      = 3 * Real.sqrt (Real.pi / 2) * q3Erf (x / Real.sqrt 2)
        - (x ^ 3 + 3 * x) * Real.exp (-x ^ 2 / 2)
  simp [q3_erf_zero]

/-- K₁: ∫ t in Ioi x, t·exp(-t²/2) = exp(-x²/2) -/
theorem q3_radial_t_tail {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t * Real.exp (-t ^ 2 / 2) = Real.exp (-x ^ 2 / 2) := by
  have hG : ∀ t ∈ Set.Ici x, HasDerivAt (fun u => -Real.exp (-u ^ 2 / 2))
      (t * Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
        have h := ((hasDerivAt_pow 2 t).neg.div_const (2 : ℝ))
        convert h using 1
        ring
      exact hinner.exp
    have h := hexp.neg
    convert h using 1
    ring
  have hlim : Tendsto (fun u => -Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
    have h := (q3_tendsto_exp_neg_sq (by norm_num : (0 : ℝ) < 2)).neg
    simpa using h
  have hnonneg : ∀ t ∈ Set.Ioi x, 0 ≤ t * Real.exp (-t ^ 2 / 2) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_trans hx ht.le
    positivity
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hG hnonneg hlim
  rw [h]
  simp

/-- K₃: ∫ t in Ioi x, t³·exp(-t²/2) = (x²+2)·exp(-x²/2) -/
theorem q3_radial_t3_tail {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t ^ 3 * Real.exp (-t ^ 2 / 2)
      = (x ^ 2 + 2) * Real.exp (-x ^ 2 / 2) := by
  have hG : ∀ t ∈ Set.Ici x, HasDerivAt
      (fun u => -((u ^ 2 + 2) * Real.exp (-u ^ 2 / 2)))
      (t ^ 3 * Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
        have h := ((hasDerivAt_pow 2 t).neg.div_const (2 : ℝ))
        convert h using 1
        ring
      exact hinner.exp
    have hmul : HasDerivAt (fun u => (u ^ 2 + 2) * Real.exp (-u ^ 2 / 2))
        ((2 * t) * Real.exp (-t ^ 2 / 2)
          + (t ^ 2 + 2) * (Real.exp (-t ^ 2 / 2) * (-t))) t := by
      have hpoly : HasDerivAt (fun u => u ^ 2 + 2) (2 * t) t := by
        have h := ((hasDerivAt_pow 2 t).add_const (2 : ℝ))
        convert h using 1
        simp
      exact hpoly.mul hexp
    have h := hmul.neg
    convert h using 1
    ring
  have hlim : Tendsto (fun u => -((u ^ 2 + 2) * Real.exp (-u ^ 2 / 2))) atTop (𝓝 0) := by
    have h := (q3_tendsto_sq_mul_exp_neg (by norm_num : (0 : ℝ) < 2) (2 : ℝ)).neg
    simpa using h
  have hnonneg : ∀ t ∈ Set.Ioi x, 0 ≤ t ^ 3 * Real.exp (-t ^ 2 / 2) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_trans hx ht.le
    positivity
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hG hnonneg hlim
  rw [h]
  show (0 : ℝ) - -((x ^ 2 + 2) * Real.exp (-x ^ 2 / 2))
      = (x ^ 2 + 2) * Real.exp (-x ^ 2 / 2)
  ring

/-- 前因子: (2πσ²)^(-3/2)·(2π)·σ³ = 1/√(2π) -/
theorem q3_radial_prefactor {σ : ℝ} (hσ : 0 < σ) :
    (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * σ ^ 3
      = 1 / Real.sqrt (2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have key : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
      = (2 * Real.pi) ^ (-3 / 2 : ℝ) * σ ^ (-3 : ℝ) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (by positivity : (0 : ℝ) ≤ σ ^ 2)]
    congr 1
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    norm_num
  rw [key]
  have hσ3 : σ ^ (-3 : ℝ) * σ ^ 3 = 1 := by
    rw [← Real.rpow_natCast σ 3, ← Real.rpow_add hσ]
    norm_num
  have hpi : (2 * Real.pi) ^ (-3 / 2 : ℝ) * (2 * Real.pi) = 1 / Real.sqrt (2 * Real.pi) := by
    have h1 : (2 * Real.pi) ^ ((-3 / 2 : ℝ) + 1)
        = (2 * Real.pi) ^ (-3 / 2 : ℝ) * (2 * Real.pi) ^ (1 : ℝ) :=
      Real.rpow_add h2pi _ _
    rw [Real.rpow_one] at h1
    have h2 : (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h2] at h1
    rw [← h1, Real.rpow_neg h2pi.le, Real.sqrt_eq_rpow, inv_eq_one_div]
  calc (2 * Real.pi) ^ (-3 / 2 : ℝ) * σ ^ (-3 : ℝ) * (2 * Real.pi) * σ ^ 3
      = ((2 * Real.pi) ^ (-3 / 2 : ℝ) * (2 * Real.pi)) * (σ ^ (-3 : ℝ) * σ ^ 3) := by
        ring
    _ = (1 / Real.sqrt (2 * Real.pi)) * 1 := by rw [hpi, hσ3]
    _ = 1 / Real.sqrt (2 * Real.pi) := by ring

/-- 主定理: 等方的な場合の ⟨r⟩ の動径積分は erf 閉形になる -/
theorem q3_radial_mean_isotropic {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) *
      ((∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          * (2 * a + 2 * r ^ 2 / (3 * a)))
        + ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          * (2 * r + 2 * a ^ 2 / (3 * r)))
      = Real.sqrt (2 / Real.pi) * σ * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + ((a ^ 2 + σ ^ 2) / a) * q3Erf (a / (σ * Real.sqrt 2)) := by
  rw [q3_radial_inner_integral ha hσ, q3_radial_tail_integral ha hσ]
  have hsum : Real.exp (-a ^ 2 / (2 * σ ^ 2)) * (-(8 / 3) * a ^ 2 * σ ^ 2 - 2 * σ ^ 4)
        + Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
          * (2 * σ ^ 3 * (a + σ ^ 2 / a))
        + 2 * σ ^ 2 * (4 * a ^ 2 / 3 + 2 * σ ^ 2) * Real.exp (-a ^ 2 / (2 * σ ^ 2))
      = 2 * σ ^ 4 * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + 2 * σ ^ 3 * Real.sqrt (Real.pi / 2) * ((a ^ 2 + σ ^ 2) / a)
          * q3Erf (a / (σ * Real.sqrt 2)) := by
    field_simp
    ring
  rw [hsum]
  have hpref := q3_radial_prefactor hσ
  have hc1 : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4)
      = Real.sqrt (2 / Real.pi) * σ := by
    have hstep : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4)
        = ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * σ ^ 3) * (2 * σ) := by
      ring
    rw [hstep, hpref]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linear_combination (-σ * Real.sqrt Real.pi) * h2
  have hc2 : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi)
        * (2 * σ ^ 3 * Real.sqrt (Real.pi / 2)) = 1 := by
    have hstep : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi)
          * (2 * σ ^ 3 * Real.sqrt (Real.pi / 2))
        = ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * σ ^ 3)
          * (2 * Real.sqrt (Real.pi / 2)) := by
      ring
    rw [hstep, hpref]
    rw [Real.sqrt_div Real.pi_pos.le 2,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linear_combination (-Real.sqrt Real.pi) * h2
  have hdist : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) *
      (2 * σ ^ 4 * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + 2 * σ ^ 3 * Real.sqrt (Real.pi / 2) * ((a ^ 2 + σ ^ 2) / a)
          * q3Erf (a / (σ * Real.sqrt 2)))
      = ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4))
          * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi)
          * (2 * σ ^ 3 * Real.sqrt (Real.pi / 2)))
          * (((a ^ 2 + σ ^ 2) / a) * q3Erf (a / (σ * Real.sqrt 2))) := by
    ring
  rw [hdist, hc1, hc2, one_mul]

end CFT.Q3
