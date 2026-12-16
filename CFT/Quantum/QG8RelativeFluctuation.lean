/-
  QG8 古典極限・相対ゆらぎ : QG8-L6.1 / L6.2 / L6.4 の Lean 化

  命題帳 QG8 (条件4・古典極限): 期待値の一致 (QG8-L4) だけでは古典極限は
  完成しない。 点検により、本当の中身は相対ゆらぎ
  Δ(a²)/⟨a²⟩ = σ/ε → 0 にあることが判明した。
  このモジュールはガウス波束の二次モーメント ⟨E²⟩ = ε² + σ² (L6.4) から
  分散 Var(E) = σ² (L6.1) を出し、a² = c·Ĥ_YM (c = ℓ²cos²θ) の線形性から
  Δ(a²)/⟨a²⟩ = σ/ε (L6.2) を導く。
  核心はガウス二次モーメント ∫ x²·exp(−b x²) dx = √(π/b)/(2b) で、
  原始関数 −(x/(2b))·exp(−b x²) による半直線上の微積分基本定理と
  偶関数性から出す。σ/ε → 0 のレジーム選択 (L6.3) は判断待ちのため残る。
  sympy による照合: 二次モーメントの閉形式 (半直線・全直線とも差 0)、
  ε = 1・σ = 0.25 での ⟨E²⟩ = 1.0625・Var = 0.0625・比 0.25。
-/
import CFT.Quantum.QG8Expectation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real
open MeasureTheory
open Filter
open Topology

namespace CFT.QG8

/-- ガウス二次モーメント (半直線): ∫ x in Ioi 0, x²·exp(−b x²) = √(π/b)/(4b) -/
theorem qg8_gaussian_second_moment_Ioi (b : ℝ) (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)
      = Real.sqrt (Real.pi / b) / (4 * b) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  -- 原始関数 F(y) = −(1/(2b))·(y·exp(−b y²)) の微分
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun y => -(1 / (2 * b)) * (y * Real.exp (-b * y ^ 2)))
      (x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2)) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).const_mul (-b)).exp.mul (hasDerivAt_id' x)).const_mul
      (-(1 / (2 * b)))
    convert h using 1
    · funext y
      ring
    · rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      field_simp
      ring
  -- 原始関数は 0 に収束する: y·exp(−b y²) → 0
  have hmain : Tendsto (fun y : ℝ => y * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => y * Real.exp (-b * y)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun y : ℝ => (b * y) ^ 1 * Real.exp (-(b * y))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hb)
      have heq : (fun y : ℝ => y * Real.exp (-b * y))
          = fun y => (1 / b) * ((b * y) ^ 1 * Real.exp (-(b * y))) := by
        funext y
        have hby : -(b * y) = -b * y := by ring
        rw [pow_one, hby, ← mul_assoc, ← mul_assoc (1 / b) b y,
          one_div_mul_cancel hb0, one_mul]
      rw [heq]
      simpa using hcomp.const_mul (1 / b)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact mul_nonneg hy (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (show (0 : ℝ) < y by linarith))
      apply Real.exp_le_exp.mpr
      have hy2 : y ≤ y ^ 2 := by nlinarith [hy]
      have hnn : 0 ≤ b * (y ^ 2 - y) := mul_nonneg hb.le (sub_nonneg.mpr hy2)
      linarith [hnn]
  have htend : Tendsto (fun y : ℝ => -(1 / (2 * b)) * (y * Real.exp (-b * y ^ 2)))
      atTop (𝓝 0) := by
    simpa using hmain.const_mul (-(1 / (2 * b)))
  -- 被積分関数の可積分性
  have hint1 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
    have h : Integrable (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-b * x ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < 2 by norm_num)
    have h2 : IntegrableOn (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-b * x ^ 2))
        (Set.Ioi (0 : ℝ)) := h.integrableOn
    simpa only [Real.rpow_two] using h2
  have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have hint' : IntegrableOn
      (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)
        - (1 / (2 * b)) * Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    hint1.sub (hint2.const_mul _)
  -- 微積分基本定理 (半直線): ∫ F' = 0 − F 0 = 0
  have hFTC : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)
      - (1 / (2 * b)) * Real.exp (-b * x ^ 2)) = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (f := fun y => -(1 / (2 * b)) * (y * Real.exp (-b * y ^ 2)))
      (f' := fun x => x ^ 2 * Real.exp (-b * x ^ 2)
        - (1 / (2 * b)) * Real.exp (-b * x ^ 2))
      (m := 0) hderiv hint' htend
    simpa using h
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)
      - (1 / (2 * b)) * Real.exp (-b * x ^ 2))
      = (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2))
        - (1 / (2 * b)) * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2)) := by
    rw [MeasureTheory.integral_sub hint1 (hint2.const_mul (1 / (2 * b))),
      MeasureTheory.integral_mul_left (1 / (2 * b))
        (fun x : ℝ => Real.exp (-b * x ^ 2))]
  have heq : (1 / (2 * b)) * (Real.sqrt (Real.pi / b) / 2)
      = Real.sqrt (Real.pi / b) / (4 * b) := by
    rw [div_mul_div_comm, one_mul, show (2 : ℝ) * b * 2 = 4 * b by ring]
  rw [hsplit, integral_gaussian_Ioi, heq] at hFTC
  linarith

/-- ガウス二次モーメント (全直線): ∫ x²·exp(−b x²) dx = √(π/b)/(2b) -/
theorem qg8_gaussian_second_moment (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hIoi := qg8_gaussian_second_moment_Ioi b hb
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2))
      + (∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2))
      = ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) := by
    have hf : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
      have h := integrable_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < 2 by norm_num)
      simpa only [Real.rpow_two] using h
    have h := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
    rwa [Set.compl_Ioi] at h
  have hIic : (∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2))
      = ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2))
    have hfun : (fun x : ℝ => (-x) ^ 2 * Real.exp (-b * (-x) ^ 2))
        = fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2) := by
      funext x
      rw [neg_sq]
    rw [hfun] at h
    simpa using h.symm
  rw [← hsplit, hIic, hIoi]
  ring

/-- 中心化ガウス密度の二次モーメント: ∫ x²·(2πσ²)^(-1/2)·exp(−x²/(2σ²)) dx = σ² -/
theorem qg8_centered_second_moment (σ : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-x ^ 2 / (2 * σ ^ 2))) = σ ^ 2 := by
  have hσ0 : σ ≠ 0 := ne_of_gt hσ
  have hpos : (0 : ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  set C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) with hC
  set b : ℝ := 1 / (2 * σ ^ 2) with hbdef
  have hCgauss : C * Real.sqrt (Real.pi / b) = 1 := by
    have hpb : Real.pi / b = 2 * Real.pi * σ ^ 2 := by
      rw [hbdef]
      field_simp
      ring
    rw [hpb, hC, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
    rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
  have hfun : (fun x : ℝ => x ^ 2 * (C * Real.exp (-x ^ 2 / (2 * σ ^ 2))))
      = fun x => C * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
    funext x
    have h2 : -x ^ 2 / (2 * σ ^ 2) = -b * x ^ 2 := by
      rw [hbdef, neg_mul, one_div_mul_eq_div, neg_div]
    rw [h2]
    ring
  rw [hfun, MeasureTheory.integral_mul_left, qg8_gaussian_second_moment b hb]
  have hb2 : (2 : ℝ) * b = 1 / σ ^ 2 := by
    rw [hbdef]
    field_simp
  have h1 : C * (Real.sqrt (Real.pi / b) / (2 * b)) = σ ^ 2 := by
    rw [← mul_div_assoc, hCgauss, hb2, one_div_one_div]
  exact h1

/-- ガウス密度の二次モーメント: ⟨E²⟩ = ε² + σ² (QG8-L6.4) -/
theorem qg8_density_second_moment (σ ε : ℝ) (hσ : 0 < σ) :
    ∫ E : ℝ, E ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))) = ε ^ 2 + σ ^ 2 := by
  have hpos : (0 : ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  set C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) with hC
  set b : ℝ := 1 / (2 * σ ^ 2) with hbdef
  have hshift : (∫ E : ℝ, E ^ 2 * (C * Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
      = ∫ x : ℝ, (x + ε) ^ 2 * (C * Real.exp (-b * x ^ 2)) := by
    have hfun : (fun E : ℝ => E ^ 2 * (C * Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
        = fun E => ((E - ε) + ε) ^ 2 * (C * Real.exp (-b * (E - ε) ^ 2)) := by
      funext E
      have hexp : -(E - ε) ^ 2 / (2 * σ ^ 2) = -b * (E - ε) ^ 2 := by
        rw [hbdef, neg_mul, one_div_mul_eq_div, neg_div]
      rw [hexp, sub_add_cancel]
    rw [hfun]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ => (y + ε) ^ 2 * (C * Real.exp (-b * y ^ 2))) ε
  have hIntSq : Integrable (fun x : ℝ => x ^ 2 * (C * Real.exp (-b * x ^ 2))) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq hb
      (show (-1 : ℝ) < 2 by norm_num)).mul_const C
    have hfun : (fun x : ℝ => (x ^ (2 : ℝ) * Real.exp (-b * x ^ 2)) * C)
        = fun x => x ^ 2 * (C * Real.exp (-b * x ^ 2)) := by
      funext x
      rw [Real.rpow_two]
      ring
    rwa [hfun] at h
  have hIntOdd : Integrable (fun x : ℝ => x * (C * Real.exp (-b * x ^ 2))) := by
    have h := (integrable_mul_exp_neg_mul_sq hb).mul_const C
    have hfun : (fun x : ℝ => (x * Real.exp (-b * x ^ 2)) * C)
        = fun x => x * (C * Real.exp (-b * x ^ 2)) := by
      funext x
      ring
    rwa [hfun] at h
  have hIntEven : Integrable (fun x : ℝ => ε ^ 2 * (C * Real.exp (-b * x ^ 2))) :=
    ((integrable_exp_neg_mul_sq hb).const_mul C).const_mul (ε ^ 2)
  have hsplit : (∫ x : ℝ, (x + ε) ^ 2 * (C * Real.exp (-b * x ^ 2)))
      = (∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2)))
        + (∫ x : ℝ, (2 * ε) * (x * (C * Real.exp (-b * x ^ 2))))
        + (∫ x : ℝ, ε ^ 2 * (C * Real.exp (-b * x ^ 2))) := by
    have hfun : (fun x : ℝ => (x + ε) ^ 2 * (C * Real.exp (-b * x ^ 2)))
        = fun x => (x ^ 2 * (C * Real.exp (-b * x ^ 2)))
          + ((2 * ε) * (x * (C * Real.exp (-b * x ^ 2))))
          + (ε ^ 2 * (C * Real.exp (-b * x ^ 2))) := by
      funext x
      ring
    have h1 : (∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2))
          + (2 * ε) * (x * (C * Real.exp (-b * x ^ 2))))
        = (∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2)))
          + (∫ x : ℝ, (2 * ε) * (x * (C * Real.exp (-b * x ^ 2)))) :=
      MeasureTheory.integral_add hIntSq (hIntOdd.const_mul (2 * ε))
    have h2 : (∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2))
          + (2 * ε) * (x * (C * Real.exp (-b * x ^ 2)))
          + ε ^ 2 * (C * Real.exp (-b * x ^ 2)))
        = (∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2))
            + (2 * ε) * (x * (C * Real.exp (-b * x ^ 2))))
          + (∫ x : ℝ, ε ^ 2 * (C * Real.exp (-b * x ^ 2))) :=
      MeasureTheory.integral_add (hIntSq.add (hIntOdd.const_mul (2 * ε))) hIntEven
    rw [hfun, h2, h1]
  have hsq : (∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2))) = σ ^ 2 := by
    have hexp2 : (fun x : ℝ => x ^ 2 * (C * Real.exp (-b * x ^ 2)))
        = fun x => x ^ 2 * (C * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
      funext x
      have h2 : -b * x ^ 2 = -x ^ 2 / (2 * σ ^ 2) := by
        rw [hbdef, neg_mul, one_div_mul_eq_div, neg_div]
      rw [h2]
    rw [hexp2]
    exact qg8_centered_second_moment σ hσ
  have hodd : (∫ x : ℝ, (2 * ε) * (x * (C * Real.exp (-b * x ^ 2)))) = 0 := by
    rw [MeasureTheory.integral_mul_left]
    have hfun : (fun x : ℝ => x * (C * Real.exp (-b * x ^ 2)))
        = fun x => C * (x * Real.exp (-b * x ^ 2)) := by
      funext x
      ring
    rw [hfun]
    have hsmul : (∫ x : ℝ, C * (x * Real.exp (-b * x ^ 2)))
        = C * ∫ x : ℝ, x * Real.exp (-b * x ^ 2) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (C)
        (fun x : ℝ => x * Real.exp (-b * x ^ 2))
    rw [hsmul, qg8_gaussian_first_moment_odd b hb, mul_zero, mul_zero]
  have heven : (∫ x : ℝ, ε ^ 2 * (C * Real.exp (-b * x ^ 2))) = ε ^ 2 := by
    have hCgauss : C * Real.sqrt (Real.pi / b) = 1 := by
      have hpb : Real.pi / b = 2 * Real.pi * σ ^ 2 := by
        rw [hbdef]
        field_simp
        ring
      rw [hpb, hC, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
      rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
    have hfun : (fun x : ℝ => ε ^ 2 * (C * Real.exp (-b * x ^ 2)))
        = fun x => (ε ^ 2 * C) * Real.exp (-b * x ^ 2) := by
      funext x
      ring
    rw [hfun]
    have hsmul : (∫ x : ℝ, (ε ^ 2 * C) * Real.exp (-b * x ^ 2))
        = (ε ^ 2 * C) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (ε ^ 2 * C)
        (fun x : ℝ => Real.exp (-b * x ^ 2))
    rw [hsmul, integral_gaussian, mul_assoc, hCgauss, mul_one]
  rw [hshift, hsplit, hsq, hodd, heven]
  ring

/-- ガウス密度の分散: Var(E) = σ² (QG8-L6.1 の Lean 形) -/
theorem qg8_density_variance (σ ε : ℝ) (hσ : 0 < σ) :
    ∫ E : ℝ, (E - ε) ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))) = σ ^ 2 := by
  have hpos : (0 : ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
  set C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) with hC
  set b : ℝ := 1 / (2 * σ ^ 2) with hbdef
  have hshift : (∫ E : ℝ, (E - ε) ^ 2 * (C * Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
      = ∫ x : ℝ, x ^ 2 * (C * Real.exp (-b * x ^ 2)) := by
    have hfun : (fun E : ℝ => (E - ε) ^ 2 * (C * Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
        = fun E => ((E - ε)) ^ 2 * (C * Real.exp (-b * (E - ε) ^ 2)) := by
      funext E
      have hexp : -(E - ε) ^ 2 / (2 * σ ^ 2) = -b * (E - ε) ^ 2 := by
        rw [hbdef, neg_mul, one_div_mul_eq_div, neg_div]
      rw [hexp]
    rw [hfun]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ => y ^ 2 * (C * Real.exp (-b * y ^ 2))) ε
  have hexp2 : (fun x : ℝ => x ^ 2 * (C * Real.exp (-b * x ^ 2)))
      = fun x => x ^ 2 * (C * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
    funext x
    have h2 : -b * x ^ 2 = -x ^ 2 / (2 * σ ^ 2) := by
      rw [hbdef, neg_mul, one_div_mul_eq_div, neg_div]
    rw [h2]
  rw [hshift, hexp2]
  exact qg8_centered_second_moment σ hσ

/-- ⟨a²⟩ = c·ε (a² = c·Ĥ_YM の線形性。QG8-L5 の内容を積分で) -/
theorem qg8_asq_expectation (σ ε c : ℝ) (hσ : 0 < σ) :
    ∫ E : ℝ, (c * E) * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))) = c * ε := by
  have hfun : (fun E : ℝ => (c * E) * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
      Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
      = fun E => c * (E * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)))) := by
    funext E
    ring
  rw [hfun, MeasureTheory.integral_mul_left, qg8_density_first_moment σ ε hσ]

/-- Var(a²) = c²·σ² (QG8-L6.2 の分散の段) -/
theorem qg8_asq_variance (σ ε c : ℝ) (hσ : 0 < σ) :
    ∫ E : ℝ, (c * E - c * ε) ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))) = c ^ 2 * σ ^ 2 := by
  have hfun : (fun E : ℝ => (c * E - c * ε) ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
      Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
      = fun E => c ^ 2 * ((E - ε) ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)))) := by
    funext E
    ring
  rw [hfun, MeasureTheory.integral_mul_left, qg8_density_variance σ ε hσ]

/-- 相対ゆらぎ Δ(a²)/⟨a²⟩ = σ/ε (QG8-L6.2 の主定理) -/
theorem qg8_relative_fluctuation (σ ε c : ℝ) (hσ : 0 < σ) (hε : 0 < ε) (hc : 0 < c) :
    Real.sqrt (∫ E : ℝ, (c * E - c * ε) ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
      / (∫ E : ℝ, (c * E) * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)))) = σ / ε := by
  rw [qg8_asq_variance σ ε c hσ, qg8_asq_expectation σ ε c hσ]
  have hcs : (0 : ℝ) ≤ c * σ := mul_nonneg hc.le hσ.le
  have hsqrt : Real.sqrt (c ^ 2 * σ ^ 2) = c * σ := by
    rw [← mul_pow, Real.sqrt_sq hcs]
  rw [hsqrt, mul_div_mul_left σ ε hc.ne']

end CFT.QG8
