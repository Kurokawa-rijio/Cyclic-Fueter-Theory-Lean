/-
  IX.29 の段 3：H = (−∂_x² + e^x)/(2C) の固有関数。

  K_k(ν, z) = ∫₀^∞ cosh(t)^k e^{−z cosh t} cos(νt) dt（`KI`、z > 0。k = 0 は変形 Bessel 関数 K_{iν}(z) の積分表示）。
  * ∂_z K_k = −K_{k+1}（`KI_deriv`）、z²K₂ − zK₁ = (z² − ν²)K₀（`bessel`、(e^{−z cosh t})″ を部分積分）。
  * ψ_s(x) = K₀(2s, 2e^{x/2}) は ψ″ = (e^x − s²)ψ をみたす（`psi_eq`）。だから Hψ_s = (s²/2C)ψ_s。
  * |ψ_s(x)| ≤ M e^{−2e^{x/2}}（x ≥ 0）：x → +∞ で二重指数で小さい（`psi_decay`）。
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace CFT.SchwEigen

open MeasureTheory Set Real Filter Topology

/-- cosh(t)^k e^{−a cosh t} ≤ B e^{−t} の B（定義） -/
noncomputable def bd (k : ℕ) (a : ℝ) : ℝ := 2 * ((k + 1).factorial : ℝ) / a ^ (k + 1)

theorem dom {a : ℝ} (ha : 0 < a) (k : ℕ) (t : ℝ) : cosh t ^ k * rexp (-a * cosh t) ≤ bd k a * rexp (-t) := by
  have c0 := Real.cosh_pos t
  have h1 : rexp t ≤ 2 * cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  have fa : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (a * cosh t) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ rexp (a * cosh t) :=
    Real.pow_div_factorial_le_exp _ (mul_pos ha c0).le _
  rw [div_le_iff₀ fa, mul_pow] at h2
  have ap : 0 < a ^ (k + 1) := pow_pos ha _
  have e1 : rexp (-a * cosh t) * rexp (a * cosh t) = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have e2 : rexp (-t) * rexp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : cosh t ^ (k + 1) * rexp (-a * cosh t) ≤ ((k + 1).factorial : ℝ) / a ^ (k + 1) := by
    rw [le_div_iff₀ ap]
    calc cosh t ^ (k + 1) * rexp (-a * cosh t) * a ^ (k + 1)
        = (a ^ (k + 1) * cosh t ^ (k + 1)) * rexp (-a * cosh t) := by ring
      _ ≤ (rexp (a * cosh t) * ((k + 1).factorial : ℝ)) * rexp (-a * cosh t) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = ((k + 1).factorial : ℝ) := by linear_combination ((k + 1).factorial : ℝ) * e1
  have w : 0 ≤ cosh t ^ k * rexp (-a * cosh t) * rexp (-t) := by positivity
  calc cosh t ^ k * rexp (-a * cosh t) = cosh t ^ k * rexp (-a * cosh t) * rexp (-t) * rexp t := by
        linear_combination -(cosh t ^ k * rexp (-a * cosh t)) * e2
    _ ≤ cosh t ^ k * rexp (-a * cosh t) * rexp (-t) * (2 * cosh t) := mul_le_mul_of_nonneg_left h1 w
    _ = 2 * (cosh t ^ (k + 1) * rexp (-a * cosh t)) * rexp (-t) := by ring
    _ ≤ 2 * (((k + 1).factorial : ℝ) / a ^ (k + 1)) * rexp (-t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = bd k a * rexp (-t) := by
        unfold bd
        ring

theorem exp_int : IntegrableOn (fun t : ℝ => rexp (-t)) (Ioi 0) := by
  by_contra n
  have h := integral_exp_neg_Ioi_zero
  rw [integral_undef n] at h
  exact zero_ne_one h

/-- 被積分関数（定義） -/
noncomputable def ker (k : ℕ) (ν z t : ℝ) : ℝ := cosh t ^ k * rexp (-z * cosh t) * cos (ν * t)

theorem ker_cont (k : ℕ) (ν z : ℝ) : Continuous (ker k ν z) := by
  unfold ker
  exact ((Real.continuous_cosh.pow k).mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem ker_le {a z : ℝ} (ha : 0 < a) (hz : a ≤ z) (k : ℕ) (ν t : ℝ) : ‖ker k ν z t‖ ≤ bd k a * rexp (-t) := by
  have c0 := Real.cosh_pos t
  unfold ker
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < cosh t ^ k * rexp (-z * cosh t))]
  calc cosh t ^ k * rexp (-z * cosh t) * |cos (ν * t)| ≤ cosh t ^ k * rexp (-z * cosh t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ ≤ cosh t ^ k * rexp (-a * cosh t) := by
        rw [mul_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith
    _ ≤ bd k a * rexp (-t) := dom ha k t

theorem ker_int {z : ℝ} (hz : 0 < z) (k : ℕ) (ν : ℝ) : IntegrableOn (ker k ν z) (Ioi 0) :=
  (exp_int.const_mul (bd k z)).mono' (ker_cont k ν z).aestronglyMeasurable (Eventually.of_forall fun t => ker_le hz le_rfl k ν t)

/-- K_k(ν, z)（定義） -/
noncomputable def KI (k : ℕ) (ν z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), ker k ν z t

/-- 種類：定理。∂_z K_k = −K_{k+1} -/
theorem KI_deriv {z : ℝ} (hz : 0 < z) (k : ℕ) (ν : ℝ) : HasDerivAt (KI k ν) (-KI (k + 1) ν z) z := by
  have h2 : 0 < z / 2 := by linarith
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun z t => ker k ν z t)
    (F' := fun z t => -ker (k + 1) ν z t) (x₀ := z) (bound := fun t => bd (k + 1) (z / 2) * rexp (-t)) h2
    (Eventually.of_forall fun y => (ker_cont k ν y).aestronglyMeasurable) (ker_int hz k ν)
    (ker_cont (k + 1) ν z).neg.aestronglyMeasurable
    (Eventually.of_forall fun t y hy => by
      rw [norm_neg]
      refine ker_le h2 ?_ (k + 1) ν t
      have := (abs_lt.mp (by simpa [Real.dist_eq] using hy : |y - z| < z / 2)).1
      linarith)
    (exp_int.const_mul _)
    (Eventually.of_forall fun t y _ => by
      have d : HasDerivAt (fun y : ℝ => rexp (-y * cosh t)) (rexp (-y * cosh t) * (-1 * cosh t)) y :=
        (((hasDerivAt_id y).neg).mul_const (cosh t)).exp
      refine ((d.const_mul (cosh t ^ k)).mul_const (cos (ν * t))).congr_deriv ?_
      show _ = -(cosh t ^ (k + 1) * rexp (-y * cosh t) * cos (ν * t))
      rw [pow_succ]
      ring)).2
  rw [integral_neg] at key
  exact key

/-- 種類：定理（変形 Bessel 方程式）。z²K₂ − zK₁ = (z² − ν²)K₀ -/
theorem bessel {z : ℝ} (hz : 0 < z) (ν : ℝ) : z ^ 2 * KI 2 ν z - z * KI 1 ν z = (z ^ 2 - ν ^ 2) * KI 0 ν z := by
  have d : ∀ t : ℝ, HasDerivAt (fun t => -z * sinh t * rexp (-z * cosh t) * cos (ν * t) + ν * (rexp (-z * cosh t) * sin (ν * t)))
      (z ^ 2 * ker 2 ν z t - z * ker 1 ν z t - (z ^ 2 - ν ^ 2) * ker 0 ν z t) t := fun t => by
    have e : HasDerivAt (fun t => rexp (-z * cosh t)) (rexp (-z * cosh t) * (-z * sinh t)) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-z)).exp
    have l : HasDerivAt (fun t => ν * t) ν t := by simpa using (hasDerivAt_id t).const_mul ν
    refine ((((Real.hasDerivAt_sinh t).const_mul (-z)).mul e).mul l.cos |>.add ((e.mul l.sin).const_mul ν)).congr_deriv ?_
    unfold ker
    linear_combination z ^ 2 * rexp (-z * cosh t) * cos (ν * t) * (Real.sinh_sq t)
  have lim : Tendsto (fun t => -z * sinh t * rexp (-z * cosh t) * cos (ν * t) + ν * (rexp (-z * cosh t) * sin (ν * t))) atTop (𝓝 0) := by
    have g : Tendsto (fun t => (z * bd 1 z + |ν| * bd 0 z) * rexp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (z * bd 1 z + |ν| * bd 0 z)
    refine squeeze_zero_norm (fun t => ?_) g
    have ep := Real.exp_pos (-z * cosh t)
    have sc : |sinh t| ≤ cosh t := by
      rw [abs_le]
      constructor <;> rw [Real.sinh_eq, Real.cosh_eq] <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
    have b1 := dom hz 1 t
    have b0 := dom hz 0 t
    rw [pow_one] at b1
    rw [pow_zero, one_mul] at b0
    have n1 : ‖-z * sinh t * rexp (-z * cosh t) * cos (ν * t)‖ ≤ z * (bd 1 z * rexp (-t)) := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hz, abs_of_pos ep]
      calc z * |sinh t| * rexp (-z * cosh t) * |cos (ν * t)| ≤ z * |sinh t| * rexp (-z * cosh t) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
        _ = z * (|sinh t| * rexp (-z * cosh t)) := by ring
        _ ≤ z * (cosh t * rexp (-z * cosh t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sc ep.le) hz.le
        _ ≤ z * (bd 1 z * rexp (-t)) := mul_le_mul_of_nonneg_left b1 hz.le
    have n2 : ‖ν * (rexp (-z * cosh t) * sin (ν * t))‖ ≤ |ν| * (bd 0 z * rexp (-t)) := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ep]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ν)
      calc rexp (-z * cosh t) * |sin (ν * t)| ≤ rexp (-z * cosh t) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) ep.le
        _ ≤ bd 0 z * rexp (-t) := by rw [mul_one]; exact b0
    calc _ ≤ z * (bd 1 z * rexp (-t)) + |ν| * (bd 0 z * rexp (-t)) := (norm_add_le _ _).trans (add_le_add n1 n2)
      _ = (z * bd 1 z + |ν| * bd 0 z) * rexp (-t) := by ring
  have i2 := (ker_int hz 2 ν).const_mul (z ^ 2)
  have i1 := (ker_int hz 1 ν).const_mul z
  have i0 := (ker_int hz 0 ν).const_mul (z ^ 2 - ν ^ 2)
  have i21 : Integrable (fun t => z ^ 2 * ker 2 ν z t - z * ker 1 ν z t) (volume.restrict (Ioi 0)) := i2.sub i1
  have v := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => d t) (i21.sub i0) lim
  have s : ∫ t in Ioi (0 : ℝ), (z ^ 2 * ker 2 ν z t - z * ker 1 ν z t - (z ^ 2 - ν ^ 2) * ker 0 ν z t)
      = z ^ 2 * KI 2 ν z - z * KI 1 ν z - (z ^ 2 - ν ^ 2) * KI 0 ν z := by
    rw [integral_sub i21 i0, integral_sub i2 i1, integral_mul_left, integral_mul_left, integral_mul_left]
    rfl
  rw [s] at v
  simp only [Real.sinh_zero, mul_zero, zero_mul, Real.sin_zero, add_zero, sub_zero] at v
  linarith

/-- 固有関数（定義）：ψ_s(x) = K_{2is}(2e^{x/2}) -/
noncomputable def psi (s x : ℝ) : ℝ := KI 0 (2 * s) (2 * rexp (x / 2))

/-- ψ_s の 1 階の微分（定義） -/
noncomputable def psi1 (s x : ℝ) : ℝ := -KI 1 (2 * s) (2 * rexp (x / 2)) * rexp (x / 2)

theorem arg_deriv (x : ℝ) : HasDerivAt (fun x => 2 * rexp (x / 2)) (rexp (x / 2)) x := by
  refine ((((hasDerivAt_id x).div_const 2).exp).const_mul 2).congr_deriv ?_
  simp only [id_eq]
  ring

theorem psi_deriv (s x : ℝ) : HasDerivAt (psi s) (psi1 s x) x :=
  (KI_deriv (by positivity : 0 < 2 * rexp (x / 2)) 0 (2 * s)).comp x (arg_deriv x)

/-- 種類：定理。ψ_s″ = (e^x − s²)ψ_s -/
theorem psi_eq (s x : ℝ) : HasDerivAt (psi1 s) ((rexp x - s ^ 2) * psi s x) x := by
  have z0 : 0 < 2 * rexp (x / 2) := by positivity
  have h := ((KI_deriv z0 1 (2 * s)).comp x (arg_deriv x)).neg.mul ((hasDerivAt_id x).div_const 2).exp
  refine h.congr_deriv ?_
  have b := bessel z0 (2 * s)
  have e : rexp x = rexp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold psi
  simp only [id_eq, Function.comp_apply]
  rw [e]
  linear_combination b / 4

/-- 種類：定理。Hψ_s = (s²/(2C))ψ_s、H = (−∂_x² + e^x)/(2C) -/
theorem psi_eigen (C s x : ℝ) : (-deriv (deriv (psi s)) x + rexp x * psi s x) / (2 * C) = s ^ 2 / (2 * C) * psi s x := by
  rw [show deriv (psi s) = psi1 s from funext fun x => (psi_deriv s x).deriv, (psi_eq s x).deriv]
  ring

/-- 種類：定理。x ≥ 0 で |ψ_s(x)| ≤ M e^{−2e^{x/2}}、M は s によらない -/
theorem psi_decay : ∃ M : ℝ, 0 < M ∧ ∀ s x : ℝ, 0 ≤ x → |psi s x| ≤ M * rexp (-(2 * rexp (x / 2))) := by
  refine ⟨rexp 1 * bd 0 1, by unfold bd; positivity, fun s x hx => ?_⟩
  have z1 : 1 ≤ 2 * rexp (x / 2) := by linarith [Real.one_le_exp (by linarith : 0 ≤ x / 2)]
  set z := 2 * rexp (x / 2)
  have p : ∀ t, ‖ker 0 (2 * s) z t‖ ≤ rexp 1 * bd 0 1 * rexp (-z) * rexp (-t) := fun t => by
    have b := dom one_pos 0 t
    rw [pow_zero, one_mul] at b
    have ch := Real.one_le_cosh t
    unfold ker
    rw [pow_zero, one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc rexp (-z * cosh t) * |cos (2 * s * t)| ≤ rexp (-z * cosh t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ ≤ rexp (1 + -z) * rexp (-1 * cosh t) := by
          rw [mul_one, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          nlinarith
      _ ≤ rexp (1 + -z) * (bd 0 1 * rexp (-t)) := mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
      _ = rexp 1 * bd 0 1 * rexp (-z) * rexp (-t) := by
          rw [Real.exp_add]
          ring
  have n := norm_integral_le_of_norm_le (exp_int.const_mul (rexp 1 * bd 0 1 * rexp (-z))) (Eventually.of_forall p)
  rw [integral_mul_left, integral_exp_neg_Ioi_zero, mul_one] at n
  exact n

end CFT.SchwEigen
