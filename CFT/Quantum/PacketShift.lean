/-
  位相空間の一点に集まった波束と、その平行移動（VI.8-B の道具）。

  `Loc C ε K x0 P w w1`：w′ = w1、‖w‖ ≤ 1、∫(x − x0)²|w|² ≤ Kε、∫|εw′ − iPw|² ≤ Kε。
  定理（`Loc.shift`）：∫|w(x + εy) − e^{iPy}w(x)|²dx ≤ y²Kε。つまり εy だけの平行移動は、ほぼ位相 e^{iPy} の掛け算。
-/
import CFT.Foundations.PacketSuperposition
import CFT.Quantum.ModulatedBounds
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex

/-- 位相空間の点 (x0, P) に集まった波束（定義） -/
structure Loc (C ε K x0 P : ℝ) (w w1 : ℝ → ℂ) : Prop where
  C0 : 0 ≤ C
  d : ∀ x, HasDerivAt w (w1 x) x
  c1 : Continuous w1
  b0 : ∀ x, ‖w x‖ ≤ C * Real.exp (-|x|)
  b1 : ∀ x, ‖w1 x‖ ≤ C * Real.exp (-|x|)
  m0 : ∫ x, ‖w x‖ ^ 2 ≤ 1
  m1 : ∫ x, (x - x0) ^ 2 * ‖w x‖ ^ 2 ≤ K * ε
  m2 : ∫ x, ‖ε * w1 x - I * P * w x‖ ^ 2 ≤ K * ε

variable {C ε K x0 P : ℝ} {w w1 : ℝ → ℂ}

theorem Loc.cont (h : Loc C ε K x0 P w w1) : Continuous w := continuous_iff_continuousAt.2 fun x => (h.d x).continuousAt

/-- 補題（軽）：連続で e^{−|x|} の 2 乗で押さえられれば可積分 -/
theorem sq_int {F : ℝ → ℂ} (hF : Continuous F) {A : ℝ} (hA : 0 ≤ A) (h : ∀ x, ‖F x‖ ≤ A * Real.exp (-|x|)) : Integrable fun x => ‖F x‖ ^ 2 := by
  refine Integrable.mono' (CFT.ModEnergy.exp_abs_int.const_mul (A ^ 2)) (hF.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have e1 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg x])
  have e0 := Real.exp_pos (-|x|)
  rw [Real.norm_eq_abs, _root_.abs_of_nonneg (sq_nonneg _)]
  calc ‖F x‖ ^ 2 ≤ (A * Real.exp (-|x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    _ = A ^ 2 * (Real.exp (-|x|) * Real.exp (-|x|)) := by ring
    _ ≤ A ^ 2 * (Real.exp (-|x|) * 1) := by gcongr
    _ = _ := by ring

/-- 余り D = εw′ − iPw（定義） -/
noncomputable def Dd (ε P : ℝ) (w w1 : ℝ → ℂ) (x : ℝ) : ℂ := ε * w1 x - I * P * w x

theorem Loc.Dc (h : Loc C ε K x0 P w w1) : Continuous (Dd ε P w w1) := by
  have := h.cont
  have := h.c1
  unfold Dd
  fun_prop

theorem Loc.Db (h : Loc C ε K x0 P w w1) (x : ℝ) : ‖Dd ε P w w1 x‖ ≤ (|ε| + |P|) * C * Real.exp (-|x|) := by
  unfold Dd
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left (h.b1 x) (abs_nonneg ε)
  have h2 := mul_le_mul_of_nonneg_left (h.b0 x) (abs_nonneg P)
  linarith

/-- 補題（中）：‖∫₀¹g‖² ≤ ∫₀¹‖g‖² -/
theorem unit_cs {g : ℝ → ℂ} (hg : Continuous g) : ‖∫ t in (0 : ℝ)..1, g t‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖g t‖ ^ 2 := by
  have k := CFT.Superpose.cs_real (μ := volume.restrict (Ioc (0 : ℝ) 1)) (F := fun _ => 1) (G := fun t => ‖g t‖)
    (continuous_const.integrableOn_Ioc) ((continuous_const.mul hg.norm).integrableOn_Ioc) ((hg.norm.pow 2).integrableOn_Ioc)
  have e1 : ∫ _t in Ioc (0 : ℝ) 1, (1 : ℝ) ^ 2 = 1 := by simp
  rw [e1, one_mul] at k
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) k
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [one_mul] using norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) 1)) g

/-- 補題（中）：平行移動の差の公式 -/
theorem Loc.ftc (h : Loc C ε K x0 P w w1) (y x : ℝ) :
    ‖w (x + ε * y) - cexp (I * (P * y : ℝ)) * w x‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, y ^ 2 * ‖Dd ε P w w1 (x + t * (ε * y))‖ ^ 2 := by
  have hD := h.Dc
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(I * P * y) * t) * w (x + t * (ε * y))) (y * (cexp (-(I * P * y) * t) * Dd ε P w w1 (x + t * (ε * y)))) t := fun t => by
    have a1 : HasDerivAt (fun t : ℝ => -(I * P * y) * (t : ℂ)) (-(I * P * y) * 1) t := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _
    have a2 : HasDerivAt (fun t : ℝ => x + t * (ε * y)) (1 * (ε * y)) t := ((hasDerivAt_id t).mul_const _).const_add x
    have a3 : HasDerivAt (fun t : ℝ => w (x + t * (ε * y))) _ t := (h.d _).scomp t a2
    refine (a1.cexp.mul a3).congr_deriv ?_
    unfold Dd
    rw [real_smul]
    push_cast
    ring
  have hc : Continuous fun t : ℝ => (y : ℂ) * (cexp (-(I * P * y) * t) * Dd ε P w w1 (x + t * (ε * y))) := by fun_prop
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  have nE : ∀ t : ℝ, ‖cexp (-(I * P * y) * t)‖ = 1 := fun t => by
    rw [Complex.norm_eq_abs, show -(I * P * y) * (t : ℂ) = ((-(P * y * t) : ℝ) : ℂ) * I by push_cast; ring, abs_exp_ofReal_mul_I]
  have e : w (x + ε * y) - cexp (I * (P * y : ℝ)) * w x
      = cexp (I * (P * y : ℝ)) * ∫ t in (0 : ℝ)..1, (y : ℂ) * (cexp (-(I * P * y) * t) * Dd ε P w w1 (x + t * (ε * y))) := by
    rw [ft, mul_sub, ← mul_assoc, ← Complex.exp_add]
    have z : I * ((P * y : ℝ) : ℂ) + -(I * P * y) * ((1 : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [z, Complex.exp_zero, one_mul, one_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_mul, add_zero]
  have n1 : ‖cexp (I * (P * y : ℝ))‖ = 1 := by rw [Complex.norm_eq_abs, mul_comm, abs_exp_ofReal_mul_I]
  rw [e, norm_mul, n1, one_mul]
  refine (unit_cs hc).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ‖(y : ℂ) * (cexp (-(I * P * y) * t) * Dd ε P w w1 (x + t * (ε * y)))‖ ^ 2 = _
  rw [norm_mul, norm_mul, nE, one_mul, mul_pow, norm_real, Real.norm_eq_abs, _root_.sq_abs]

end CFT.WavePacket
