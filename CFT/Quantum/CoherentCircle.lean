/-
  厳密な解の、円の部分（VI.8-B の道具）。

  c(x) = ∫_{−π}^{π} a(re^{−iη}; x)e^{iνη}dη。2 回微分でき、(h_x − (2ν + 1)ε)c = −4ε sin(πν)·a(−r; x)（`circle_eq`）。
  右辺は積分の端の項。
-/
import CFT.Quantum.CoherentKernel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus

namespace CFT.Coherent

open Complex MeasureTheory Set

/-- 補題（中）：有界な区間の上の積分と x の微分の交換 -/
theorem param_deriv {F F' : ℝ → ℝ → ℂ} {a b : ℝ} (hd : ∀ x s, HasDerivAt (fun x => F x s) (F' x s) x)
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F')) (x : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, F x s) (∫ s in a..b, F' x s) x := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hF'.continuousOn
  have c1 : ∀ y, Continuous (F y) := fun y => hF.comp (continuous_const.prod_mk continuous_id)
  have c2 : ∀ y, Continuous (F' y) := fun y => hF'.comp (continuous_const.prod_mk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun y => (c1 y).aestronglyMeasurable) ((c1 x).intervalIntegrable _ _) (c2 x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s hs y hy => hC (y, s) ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (Filter.Eventually.of_forall fun s _ y _ => hd y s)).2

variable {ε r ν : ℝ}

theorem zc_cont (r : ℝ) : Continuous (zc r) := continuous_iff_continuousAt.2 fun η => (zc_deriv r η).continuousAt

theorem ck_cont (ε : ℝ) : Continuous fun p : ℂ × ℝ => ck ε p.1 p.2 := by unfold ck; fun_prop

/-- 重み e^{iνη}（定義） -/
noncomputable def ph (ν η : ℝ) : ℂ := cexp (ν * η * I)

theorem ph_deriv (ν η : ℝ) : HasDerivAt (ph ν) (ν * I * ph ν η) η := by
  have h0 : HasDerivAt (fun η : ℝ => (η : ℂ)) 1 η := ofRealCLM.hasDerivAt
  refine (((h0.const_mul (ν : ℂ)).mul_const I).cexp).congr_deriv ?_
  unfold ph
  ring

theorem ph_cont (ν : ℝ) : Continuous (ph ν) := continuous_iff_continuousAt.2 fun η => (ph_deriv ν η).continuousAt

/-- 円の部分とその微分（定義） -/
noncomputable def ci (ε r ν x : ℝ) : ℂ := ∫ η in (-Real.pi)..Real.pi, ck ε (zc r η) x * ph ν η
noncomputable def ci1 (ε r ν x : ℝ) : ℂ := ∫ η in (-Real.pi)..Real.pi, ck1 ε (zc r η) x * ph ν η
noncomputable def ci2 (ε r ν x : ℝ) : ℂ := ∫ η in (-Real.pi)..Real.pi, ck2 ε (zc r η) x * ph ν η

theorem zc_pi (r : ℝ) : zc r Real.pi = -r ∧ zc r (-Real.pi) = -r := by
  unfold zc
  constructor
  · rw [exp_neg, exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  · rw [ofReal_neg, neg_mul, neg_neg, exp_pi_mul_I, mul_neg, mul_one]

theorem ph_pi (ν : ℝ) : ph ν Real.pi - ph ν (-Real.pi) = 2 * I * Real.sin (Real.pi * ν) := by
  have e1 : ph ν Real.pi = cexp ((Real.pi * ν : ℝ) * I) := by unfold ph; congr 1; push_cast; ring
  have e2 : ph ν (-Real.pi) = cexp (-((Real.pi * ν : ℝ) : ℂ) * I) := by unfold ph; congr 1; push_cast; ring
  have h := two_sin ((Real.pi * ν : ℝ) : ℂ)
  rw [e1, e2, ofReal_sin]
  linear_combination -I * h + (cexp ((Real.pi * ν : ℝ) * I) - cexp (-((Real.pi * ν : ℝ) : ℂ) * I)) * I_mul_I

theorem hz_cont (r : ℝ) : Continuous fun p : ℝ × ℝ => zc r p.2 := (zc_cont r).comp continuous_snd
theorem hp_cont (ν : ℝ) : Continuous fun p : ℝ × ℝ => ph ν p.2 := (ph_cont ν).comp continuous_snd
theorem hx_cont : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := continuous_ofReal.comp continuous_fst

attribute [local irreducible] ck ph zc

theorem hk_cont (ε r : ℝ) : Continuous fun p : ℝ × ℝ => ck ε (zc r p.2) p.1 := by
  have h : Continuous fun p : ℝ × ℝ => (zc r p.2, p.1) := (hz_cont r).prod_mk continuous_fst
  exact (ck_cont ε).comp h

theorem cont0 (ε r ν : ℝ) : Continuous (Function.uncurry fun x η : ℝ => ck ε (zc r η) x * ph ν η) := by
  show Continuous fun p : ℝ × ℝ => ck ε (zc r p.2) p.1 * ph ν p.2
  exact (hk_cont ε r).mul (hp_cont ν)

theorem lin_cont (ε r : ℝ) : Continuous fun p : ℝ × ℝ => (2 * zc r p.2 - (p.1 : ℂ)) / (ε : ℂ) :=
  ((continuous_const.mul (hz_cont r)).sub hx_cont).div_const _

theorem cont1 (ε r ν : ℝ) : Continuous (Function.uncurry fun x η : ℝ => ck1 ε (zc r η) x * ph ν η) := by
  show Continuous fun p : ℝ × ℝ => (2 * zc r p.2 - (p.1 : ℂ)) / (ε : ℂ) * ck ε (zc r p.2) p.1 * ph ν p.2
  exact ((lin_cont ε r).mul (hk_cont ε r)).mul (hp_cont ν)

theorem cont2 (ε r ν : ℝ) : Continuous (Function.uncurry fun x η : ℝ => ck2 ε (zc r η) x * ph ν η) := by
  show Continuous fun p : ℝ × ℝ => (((2 * zc r p.2 - (p.1 : ℂ)) / (ε : ℂ)) ^ 2 - 1 / (ε : ℂ)) * ck ε (zc r p.2) p.1 * ph ν p.2
  exact ((((lin_cont ε r).pow 2).sub continuous_const).mul (hk_cont ε r)).mul (hp_cont ν)

theorem ci_deriv (hε : ε ≠ 0) (x : ℝ) : HasDerivAt (ci ε r ν) (ci1 ε r ν x) x :=
  param_deriv (fun x η => (ck_deriv hε (zc r η) x).mul_const _) (cont0 ε r ν) (cont1 ε r ν) x

theorem ci1_deriv (hε : ε ≠ 0) (x : ℝ) : HasDerivAt (ci1 ε r ν) (ci2 ε r ν x) x :=
  param_deriv (fun x η => (ck1_deriv hε (zc r η) x).mul_const _) (cont1 ε r ν) (cont2 ε r ν) x

/-- 定理（中・主）：(h_x − (2ν + 1)ε)c = −4ε sin(πν)a(−r; x) -/
theorem circle_eq (hε : ε ≠ 0) (x : ℝ) :
    -(ε : ℂ) ^ 2 * ci2 ε r ν x + ((x : ℂ) ^ 2 - (2 * ν + 1) * ε) * ci ε r ν x = -4 * ε * Real.sin (Real.pi * ν) * ck ε (-r) x := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  have hd : ∀ η : ℝ, HasDerivAt (fun η => ck ε (zc r η) x * ph ν η)
      ((2 * x - 2 * zc r η) * (-I * zc r η) / ε * ck ε (zc r η) x * ph ν η + ck ε (zc r η) x * (ν * I * ph ν η)) η :=
    fun η => by
      have h1 := ck_curve (ε := ε) (zc_deriv r η) x
      exact h1.mul (ph_deriv ν η)
  have hc : Continuous fun η : ℝ => (2 * x - 2 * zc r η) * (-I * zc r η) / ε * ck ε (zc r η) x * ph ν η + ck ε (zc r η) x * (ν * I * ph ν η) := by
    have hz := zc_cont r
    have hk : Continuous fun η : ℝ => ck ε (zc r η) x := (ck_cont ε).comp (hz.prod_mk continuous_const)
    have hp := ph_cont ν
    fun_prop
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ => hd η) (hc.intervalIntegrable (-Real.pi) Real.pi)
  rw [(zc_pi r).1, (zc_pi r).2, ← mul_sub, ph_pi] at ft
  have i0 : IntervalIntegrable (fun η => ck ε (zc r η) x * ph ν η) volume (-Real.pi) Real.pi :=
    ((cont0 ε r ν).comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun η => ck2 ε (zc r η) x * ph ν η) volume (-Real.pi) Real.pi :=
    ((cont2 ε r ν).comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _
  unfold ci2 ci
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i2.const_mul _) (i0.const_mul _)]
  have e : ∀ η : ℝ, -(ε : ℂ) ^ 2 * (ck2 ε (zc r η) x * ph ν η) + ((x : ℂ) ^ 2 - (2 * ν + 1) * ε) * (ck ε (zc r η) x * ph ν η)
      = 2 * ε * I * ((2 * x - 2 * zc r η) * (-I * zc r η) / ε * ck ε (zc r η) x * ph ν η + ck ε (zc r η) x * (ν * I * ph ν η)) := fun η => by
    have k := kernel_eq hε (zc r η) x
    have k2 : (ε : ℂ) * (2 * zc r η * ((2 * x - 2 * zc r η) / ε) + 1) = 2 * zc r η * (2 * x - 2 * zc r η) + ε := by field_simp
    rw [k2] at k
    obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (2 * x - 2 * zc r η) * zc r η / ε := ⟨_, rfl⟩
    have hq2 : (ε : ℂ) * q = (2 * x - 2 * zc r η) * zc r η := by rw [hq]; field_simp
    have hr : (2 * x - 2 * zc r η) * (-I * zc r η) / ε = -I * q := by rw [hq]; ring
    rw [hr]
    linear_combination ph ν η * k - (-2 * ε * q + 2 * ε * ν) * ck ε (zc r η) x * ph ν η * I_mul_I - 2 * ck ε (zc r η) x * ph ν η * hq2
  rw [intervalIntegral.integral_congr fun η _ => e η, intervalIntegral.integral_const_mul, ft]
  linear_combination 4 * (ε : ℂ) * Real.sin (Real.pi * ν) * ck ε (-r) x * I_mul_I

end CFT.Coherent
