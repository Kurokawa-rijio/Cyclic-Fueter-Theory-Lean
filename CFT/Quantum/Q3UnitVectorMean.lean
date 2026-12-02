/-
Q3:水素原子 ― 第47段(波束上の期待値としての古典対応・第14段:
⟨r̂⟩ の単位ベクトル期待値 ⟨x/r⟩ の等方閉形・1次元核)

等方的な場合 σ₀=σ₁=σ₂=σ, a = |x₀| について、3次元ガウス波束の
単位ベクトル期待値 ⟨x̂⟩ = ∫ (x/|x|)·密度 dx は、x₀ 方向を z 軸に
取ると第 3 成分だけが残り
  ⟨x₂/r⟩ = g(a, σ)
    = (1-σ²/a²)·erf(a/(σ√2)) + √(2/π)·(σ/a)·e^{-a²/(2σ²)}.
角積分は (r cosθ + a)/√(a²+r²+2ar cosθ) の形で、
  ∫ θ in 0..π, sin θ·(r cosθ+a)/√w
    = ((r²-a²)|a-r| - |a-r|³/3 - ((r²-a²)(a+r) - (a+r)³/3))/(2a²r),
r < a では 2 - 2r²/(3a²)、a < r では 4a/(3r) となる。
動径積分は I₁ + I₂ = 2σ⁴/a·e + 2σ³√(π/2)·(1-σ²/a²)·erf。
前因子 (2πσ²)^(-3/2)·2π を掛けると g(a,σ) になる。
3次元期待値への接続(球座標の変更変数+Fubini)と
⟨A'⟩ = ⟨sym⟩ - ⟨r̂⟩ の組立ては次段以降。
sympy による照合 (/tmp/q3_47_sympy.py): 角積分の原始関数・分割・
動径組立ては記号差 0、3次元直接積分との数値照合は 5 点で 30 桁一致。
フロートの桁は証明に使わず、Lean の定理が本体。

注意: 被積分関数 sinθ·(r cosθ+a)/√w は a = r, θ = π で 0/0 形に
なるが、|r cosθ + a| ≤ √w より |被積分関数| ≤ |sinθ| であり、
その点では sinθ₀ = 0 なので連続に延長できる。区間可積分性は
この評価からの大域連続性で取る。
-/
import CFT.Quantum.Q3RadialMean
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real
open MeasureTheory
open Filter
open scoped Topology Interval

namespace CFT.Q3

/-- g(a, σ): 等方的な場合の ⟨x̂⟩ の大きさ -/
noncomputable def q3UnitG (a σ : ℝ) : ℝ :=
  (1 - σ ^ 2 / a ^ 2) * q3Erf (a / (σ * Real.sqrt 2))
    + Real.sqrt (2 / Real.pi) * (σ / a) * Real.exp (-a ^ 2 / (2 * σ ^ 2))

/-- w = a²+r²+2ar cosθ の平方和表示 -/
theorem q3_unit_w_sq {a r θ : ℝ} :
    a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ
      = (r * Real.cos θ + a) ^ 2 + (r * Real.sin θ) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  linear_combination (-(r ^ 2)) * h

/-- θ 積分の被積分関数の大域連続性 (|被積分関数| ≤ |sinθ| による) -/
theorem q3_unit_integrand_continuous {a r : ℝ} (_ha : 0 < a) (hr : 0 < r) :
    Continuous (fun θ => Real.sin θ * (r * Real.cos θ + a)
      / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) := by
  have hw_nonneg : ∀ θ : ℝ, 0 ≤ a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ := by
    intro θ
    rw [q3_unit_w_sq]
    positivity
  have hbound : ∀ θ : ℝ, |Real.sin θ * (r * Real.cos θ + a)
        / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)| ≤ |Real.sin θ| := by
    intro θ
    have hle_sq : (r * Real.cos θ + a) ^ 2
        ≤ a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ := by
      rw [q3_unit_w_sq]
      linarith [sq_nonneg (r * Real.sin θ)]
    by_cases hw0 : a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ = 0
    · have hnum : r * Real.cos θ + a = 0 := by
        rw [hw0] at hle_sq
        have hzero : (r * Real.cos θ + a) ^ 2 = 0 :=
          le_antisymm hle_sq (sq_nonneg _)
        exact sq_eq_zero_iff.mp hzero
      simp [hnum]
    · have hwpos : 0 < a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ :=
        lt_of_le_of_ne (hw_nonneg θ) (Ne.symm hw0)
      have hle : |r * Real.cos θ + a|
          ≤ Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hle_sq
      have hdiv : |r * Real.cos θ + a|
            / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr hwpos)]
        exact hle
      rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
      calc |Real.sin θ| * (|r * Real.cos θ + a|
              / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
          ≤ |Real.sin θ| * 1 :=
            mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
        _ = |Real.sin θ| := mul_one _
  refine continuous_iff_continuousAt.mpr fun θ₀ => ?_
  by_cases hw0 : a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ₀ = 0
  · -- 悪い点: w = 0 なら a = r かつ cosθ₀ = -1 なので sinθ₀ = 0、関数は 0
    have hsin0 : Real.sin θ₀ = 0 := by
      have hsum : (r * Real.cos θ₀ + a) ^ 2 + (r * Real.sin θ₀) ^ 2 = 0 := by
        rw [← q3_unit_w_sq]
        exact hw0
      have h2 : (r * Real.sin θ₀) ^ 2 = 0 := by
        have h1 : 0 ≤ (r * Real.cos θ₀ + a) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ (r * Real.sin θ₀) ^ 2 := sq_nonneg _
        linarith
      have h4 : r * Real.sin θ₀ = 0 := sq_eq_zero_iff.mp h2
      exact (mul_eq_zero.mp h4).resolve_left (ne_of_gt hr)
    have hf0 : Real.sin θ₀ * (r * Real.cos θ₀ + a)
          / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ₀) = 0 := by
      simp [hsin0]
    have hlim : Tendsto
        (fun θ => |Real.sin θ * (r * Real.cos θ + a)
          / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)|)
        (𝓝 θ₀) (𝓝 0) := by
      apply squeeze_zero (fun θ => abs_nonneg _) hbound
      have hsinlim : Tendsto (fun θ => |Real.sin θ|) (𝓝 θ₀) (𝓝 |Real.sin θ₀|) :=
        (Real.continuous_sin.tendsto θ₀).abs
      rwa [hsin0, abs_zero] at hsinlim
    rw [continuousAt_def, hf0]
    have hlim' : Tendsto (fun θ => ‖Real.sin θ * (r * Real.cos θ + a)
          / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)‖)
        (𝓝 θ₀) (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim'
  · -- 良い点: 分母が 0 でないので合成で連続
    have hwpos : 0 < a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ₀ :=
      lt_of_le_of_ne (hw_nonneg θ₀) (Ne.symm hw0)
    have hsqrt_ne : Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ₀) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr hwpos
    have hnum : ContinuousAt (fun θ => Real.sin θ * (r * Real.cos θ + a)) θ₀ := by
      fun_prop
    have hden : ContinuousAt
        (fun θ => Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) θ₀ := by
      fun_prop
    exact hnum.div hden hsqrt_ne

/-- 角積分の原始関数: F(θ) = ((r²-a²)√w - w√w/3)/(2a²r) の微分 -/
theorem q3_unit_angular_antideriv_hasDerivAt {a r θ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    HasDerivAt
      (fun θ => ((r ^ 2 - a ^ 2) * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        - (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 3) / (2 * a ^ 2 * r))
      (Real.sin θ * (r * Real.cos θ + a)
        / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) θ := by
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
  have hA := hsqrt.const_mul (r ^ 2 - a ^ 2)
  have hB := hw.mul hsqrt
  have hG := hA.sub (hB.const_mul (1 / 3))
  have hF := hG.const_mul (1 / (2 * a ^ 2 * r))
  convert hF using 1
  · ext θ
    ring
  · -- 微分の恒等式: 両辺に √w を掛けて整理する
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hr0 : r ≠ 0 := ne_of_gt hr
    have key : (1 / (2 * a ^ 2 * r)) * ((r ^ 2 - a ^ 2)
          * ((-2 * a * r * Real.sin θ)
            / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
          - (1 / 3) * ((-2 * a * r * Real.sin θ)
            * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
            + (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
              * ((-2 * a * r * Real.sin θ)
                / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))))
        = Real.sin θ * (r * Real.cos θ + a)
          / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
      rw [eq_div_iff hsqrt_ne]
      have h1 : ((-2 * a * r * Real.sin θ)
            / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
            * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          = -a * r * Real.sin θ := by
        field_simp
        ring
      have h2 : ((-2 * a * r * Real.sin θ)
            * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
            * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          = (-2 * a * r * Real.sin θ)
            * (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
        calc ((-2 * a * r * Real.sin θ)
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
            = (-2 * a * r * Real.sin θ)
              * (Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
                * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) :=
              mul_assoc _ _ _
          _ = (-2 * a * r * Real.sin θ)
              * (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
            rw [Real.mul_self_sqrt hwpos.le]
      have hdist : (1 / (2 * a ^ 2 * r)) * ((r ^ 2 - a ^ 2)
            * ((-2 * a * r * Real.sin θ)
              / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
            - (1 / 3) * ((-2 * a * r * Real.sin θ)
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
              + (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
                * ((-2 * a * r * Real.sin θ)
                  / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))))
            * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          = (1 / (2 * a ^ 2 * r)) * ((r ^ 2 - a ^ 2)
            * (((-2 * a * r * Real.sin θ)
              / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
            - (1 / 3) * (((-2 * a * r * Real.sin θ)
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
              * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
              + (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
                * (((-2 * a * r * Real.sin θ)
                  / (2 * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))
                  * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)))) := by
        ring
      rw [hdist, h1, h2]
      field_simp
      ring
    exact key.symm

/-- 角積分: ∫ θ in 0..π, sinθ·(r cosθ+a)/√w -/
theorem q3_unit_angular_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * (r * Real.cos θ + a)
          / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
      = ((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
          - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r) := by
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt
      (fun θ => ((r ^ 2 - a ^ 2) * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        - (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 3) / (2 * a ^ 2 * r))
      (Real.sin θ * (r * Real.cos θ + a)
        / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)) θ :=
    fun θ hθ => q3_unit_angular_antideriv_hasDerivAt ha hr hθ
  have hcont : ContinuousOn
      (fun θ => ((r ^ 2 - a ^ 2) * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
        - (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ)
          * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) / 3) / (2 * a ^ 2 * r))
      (Set.Icc 0 Real.pi) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun θ => Real.sin θ * (r * Real.cos θ + a)
        / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ))
      volume 0 Real.pi :=
    (q3_unit_integrand_continuous ha hr).intervalIntegrable 0 Real.pi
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

/-- r < a のとき角因子は 2 - 2r²/(3a²) -/
theorem q3_unit_angular_split_lt {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : r < a) :
    ((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
      - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)
      = 2 - 2 * r ^ 2 / (3 * a ^ 2) := by
  rw [abs_of_pos (by linarith : (0 : ℝ) < a - r)]
  field_simp
  ring

/-- a < r のとき角因子は 4a/(3r) -/
theorem q3_unit_angular_split_gt {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : a < r) :
    ((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
      - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)
      = 4 * a / (3 * r) := by
  rw [abs_of_neg (by linarith : a - r < 0)]
  field_simp
  ring

/-- ∫ r in Ioi a, r·exp(-r²/(2σ²)) = σ²·exp(-a²/(2σ²)) -/
theorem q3_unit_radial_r_tail {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ r in Set.Ioi a, r * Real.exp (-r ^ 2 / (2 * σ ^ 2))
      = σ ^ 2 * Real.exp (-a ^ 2 / (2 * σ ^ 2)) := by
  have hG : ∀ r ∈ Set.Ici a, HasDerivAt
      (fun u => -σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
      (r * Real.exp (-r ^ 2 / (2 * σ ^ 2))) r := by
    intro r hr
    have hexp : HasDerivAt (fun u => Real.exp (-u ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (-r / σ ^ 2)) r := by
      have hinner : HasDerivAt (fun u : ℝ => -u ^ 2 / (2 * σ ^ 2)) (-r / σ ^ 2) r := by
        have h := ((hasDerivAt_pow 2 r).neg.div_const (2 * σ ^ 2))
        convert h using 1
        field_simp
        ring
      exact hinner.exp
    have hG' := hexp.const_mul (-σ ^ 2)
    convert hG' using 1
    field_simp
    ring
  have hlim : Tendsto (fun u => -σ ^ 2 * Real.exp (-u ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
    have h := (q3_tendsto_exp_neg_sq (show (0 : ℝ) < 2 * σ ^ 2 by positivity)).const_mul
      (-σ ^ 2)
    simpa using h
  have hnonneg : ∀ r ∈ Set.Ioi a, 0 ≤ r * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans ha hr
    positivity
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hG hnonneg hlim
  rw [h]
  ring

/-- 内側の動径積分 I₁ -/
theorem q3_unit_radial_inner {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (2 - 2 * r ^ 2 / (3 * a ^ 2))
      = Real.exp (-a ^ 2 / (2 * σ ^ 2)) * (-(4 / 3) * σ ^ 2 * a + 2 * σ ^ 4 / a)
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
          * (2 - 2 * σ ^ 2 / a ^ 2) := by
  have hfun : (fun r => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (2 - 2 * r ^ 2 / (3 * a ^ 2)))
      = fun r => 2 * (r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        + (-(2 / (3 * a ^ 2))) * (r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
    funext r
    ring
  have hint1 : IntervalIntegrable
      (fun r => 2 * (r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) volume 0 a :=
    ((by fun_prop : Continuous (fun r => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))).intervalIntegrable
      0 a).const_mul _
  have hint2 : IntervalIntegrable
      (fun r => (-(2 / (3 * a ^ 2))) * (r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))) volume 0 a :=
    ((by fun_prop : Continuous (fun r => r ^ 4 * Real.exp (-r ^ 2 / (2 * σ ^ 2)))).intervalIntegrable
      0 a).const_mul _
  rw [hfun, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    q3_radial_r2_integral hσ, q3_radial_r4_integral hσ]
  field_simp
  ring

/-- 外側の動径積分 I₂ -/
theorem q3_unit_radial_tail {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (4 * a / (3 * r))
      = (4 * a / 3) * σ ^ 2 * Real.exp (-a ^ 2 / (2 * σ ^ 2)) := by
  have hcongr : ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (4 * a / (3 * r))
      = ∫ r in Set.Ioi a, (4 * a / 3) * (r * Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans ha hr
    field_simp
    ring
  rw [hcongr]
  have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioi a))
    (4 * a / 3) (fun r : ℝ => r * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, q3_unit_radial_r_tail ha hσ]
  ring

/-- 主定理: 等方的な場合の ⟨x̂⟩ の動径積分は g(a, σ) になる -/
theorem q3_unit_mean_radial {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) *
      ((∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (2 - 2 * r ^ 2 / (3 * a ^ 2)))
        + ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (4 * a / (3 * r)))
      = q3UnitG a σ := by
  rw [q3_unit_radial_inner ha hσ, q3_unit_radial_tail ha hσ]
  have hsum : Real.exp (-a ^ 2 / (2 * σ ^ 2)) * (-(4 / 3) * σ ^ 2 * a + 2 * σ ^ 4 / a)
        + σ ^ 3 * Real.sqrt (Real.pi / 2) * q3Erf (a / (σ * Real.sqrt 2))
          * (2 - 2 * σ ^ 2 / a ^ 2)
        + (4 * a / 3) * σ ^ 2 * Real.exp (-a ^ 2 / (2 * σ ^ 2))
      = 2 * σ ^ 4 / a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + 2 * σ ^ 3 * Real.sqrt (Real.pi / 2) * (1 - σ ^ 2 / a ^ 2)
          * q3Erf (a / (σ * Real.sqrt 2)) := by
    field_simp
    ring
  rw [hsum]
  have hpref := q3_radial_prefactor hσ
  have hc1 : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4 / a)
      = Real.sqrt (2 / Real.pi) * (σ / a) := by
    have h43 : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4)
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
    have hdiv : (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4 / a)
        = ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4)) / a := by
      field_simp
    rw [hdiv, h43]
    ring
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
      (2 * σ ^ 4 / a * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + 2 * σ ^ 3 * Real.sqrt (Real.pi / 2) * (1 - σ ^ 2 / a ^ 2)
          * q3Erf (a / (σ * Real.sqrt 2)))
      = ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi) * (2 * σ ^ 4 / a))
          * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * (2 * Real.pi)
          * (2 * σ ^ 3 * Real.sqrt (Real.pi / 2)))
          * ((1 - σ ^ 2 / a ^ 2) * q3Erf (a / (σ * Real.sqrt 2))) := by
    ring
  rw [hdist, hc1, hc2, one_mul]
  unfold q3UnitG
  ring

end CFT.Q3
