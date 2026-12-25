/-
  IX.29 の段 4：固有関数 ψ_s の x → −∞ での振幅。

  * 部分積分 ν K_{iν}(z) = ∫₀^∞ z sinh t e^{−z cosh t} sin(νt) dt（`parts`）。
  * z = 2e^{x/2}、t = τ − x/2 とおくと、被積分関数は e^τ e^{−e^τ} でおさえられ、x → −∞ で
    ∫ e^τ e^{−e^τ} sin(ν(τ − x/2)) dτ = Im(e^{−iνx/2} Γ(1 + iν)) に近づく（優収束定理）。
  * ψ_s(x) − Re(Γ(2is) e^{−isx}) → 0（`psi_asymptotic`、s ≠ 0）。
  * |Γ(iν)|² = π/(ν sinh πν)（`gamma_sq`）。だから振幅の 2 乗の逆数は 2s sinh(2πs)/π（`amplitude_inv`）。
-/
import CFT.Quantum.SchwarzianEigenfunction
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace CFT.SchwEigen

open MeasureTheory Set Real Filter Topology

/-! ### 部分積分 -/

/-- 部分積分のあとの被積分関数（定義） -/
noncomputable def kp (ν z t : ℝ) : ℝ := z * sinh t * rexp (-z * cosh t) * sin (ν * t)

theorem sinh_le (t : ℝ) : |sinh t| ≤ cosh t := by
  rw [abs_le]
  constructor <;> rw [Real.sinh_eq, Real.cosh_eq] <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]

theorem kp_cont (ν z : ℝ) : Continuous (kp ν z) := by
  unfold kp
  exact ((continuous_const.mul Real.continuous_sinh).mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))

theorem kp_int {z : ℝ} (hz : 0 < z) (ν : ℝ) : IntegrableOn (kp ν z) (Ioi 0) := by
  refine (exp_int.const_mul (z * bd 1 z)).mono' (kp_cont ν z).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have ep := Real.exp_pos (-z * cosh t)
  have b1 := dom hz 1 t
  rw [pow_one] at b1
  unfold kp
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hz, abs_of_pos ep]
  calc z * |sinh t| * rexp (-z * cosh t) * |sin (ν * t)| ≤ z * |sinh t| * rexp (-z * cosh t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = z * (|sinh t| * rexp (-z * cosh t)) := by ring
    _ ≤ z * (cosh t * rexp (-z * cosh t)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sinh_le t) ep.le) hz.le
    _ ≤ z * (bd 1 z * rexp (-t)) := mul_le_mul_of_nonneg_left b1 hz.le
    _ = z * bd 1 z * rexp (-t) := by ring

theorem parts {z : ℝ} (hz : 0 < z) (ν : ℝ) : ν * KI 0 ν z = ∫ t in Ioi (0 : ℝ), kp ν z t := by
  have d : ∀ t : ℝ, HasDerivAt (fun t => rexp (-z * cosh t) * sin (ν * t)) (ν * ker 0 ν z t - kp ν z t) t := fun t => by
    have e : HasDerivAt (fun t => rexp (-z * cosh t)) (rexp (-z * cosh t) * (-z * sinh t)) t :=
      ((Real.hasDerivAt_cosh t).const_mul (-z)).exp
    have l : HasDerivAt (fun t => ν * t) ν t := by simpa using (hasDerivAt_id t).const_mul ν
    refine (e.mul l.sin).congr_deriv ?_
    unfold ker kp
    ring
  have lim : Tendsto (fun t => rexp (-z * cosh t) * sin (ν * t)) atTop (𝓝 0) := by
    have g : Tendsto (fun t => bd 0 z * rexp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (bd 0 z)
    refine squeeze_zero_norm (fun t => ?_) g
    have b0 := dom hz 0 t
    rw [pow_zero, one_mul] at b0
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc rexp (-z * cosh t) * |sin (ν * t)| ≤ rexp (-z * cosh t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ ≤ bd 0 z * rexp (-t) := by rw [mul_one]; exact b0
  have i0 := (ker_int hz 0 ν).const_mul ν
  have v := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => d t) (i0.sub (kp_int hz ν)) lim
  rw [integral_sub i0 (kp_int hz ν), integral_mul_left] at v
  simp only [mul_zero, Real.sin_zero, sub_zero] at v
  exact sub_eq_zero.mp v

/-! ### Γ 関数の直線上の積分 -/

/-- 重み e^τ e^{−e^τ}（定義） -/
noncomputable def wt (τ : ℝ) : ℝ := rexp τ * rexp (-rexp τ)

theorem wt_pos (τ : ℝ) : 0 < wt τ := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem wt_cont : Continuous wt := Real.continuous_exp.mul (Real.continuous_exp.comp Real.continuous_exp.neg)

theorem wt_int : Integrable wt := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn (fun u : ℝ => rexp (-u))).mp (by
      rw [image_univ, Real.range_exp]
      exact exp_int)
  rw [integrableOn_univ] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  show |rexp x| • rexp (-rexp x) = wt x
  rw [abs_of_pos (Real.exp_pos x), smul_eq_mul]
  rfl

theorem gamma_line (ν : ℝ) : Complex.Gamma (1 + ν * Complex.I) = ∫ τ : ℝ, (wt τ : ℂ) * Complex.exp ((ν * τ : ℝ) * Complex.I) := by
  have re1 : 0 < (1 + (ν : ℂ) * Complex.I).re := by simp
  rw [Complex.Gamma_eq_integral re1]
  unfold Complex.GammaIntegral
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun u : ℝ => ((rexp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (1 + (ν : ℂ) * Complex.I - 1))
  rw [image_univ, Real.range_exp, setIntegral_univ] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show |rexp x| • (((rexp (-rexp x) : ℝ) : ℂ) * ((rexp x : ℝ) : ℂ) ^ (1 + (ν : ℂ) * Complex.I - 1)) = _
  have n0 : ((rexp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, Complex.cpow_def_of_ne_zero n0, ← Complex.ofReal_log (Real.exp_pos x).le,
    Real.log_exp, ← mul_assoc, ← Complex.ofReal_mul]
  show ((wt x : ℝ) : ℂ) * _ = _
  congr 2
  push_cast
  ring

theorem line_int (ν a : ℝ) : Integrable fun τ : ℝ => wt τ * sin (ν * (τ - a)) := by
  refine wt_int.mono' (wt_cont.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (wt_pos τ)]
  exact mul_le_of_le_one_right (wt_pos τ).le (Real.abs_sin_le_one _)

theorem line_sin (ν a : ℝ) : ∫ τ : ℝ, wt τ * sin (ν * (τ - a))
    = (Complex.exp ((-(ν * a) : ℝ) * Complex.I) * Complex.Gamma (1 + ν * Complex.I)).im := by
  have ci : Integrable fun τ : ℝ => Complex.exp ((-(ν * a) : ℝ) * Complex.I) * ((wt τ : ℂ) * Complex.exp ((ν * τ : ℝ) * Complex.I)) := by
    refine Integrable.const_mul ?_ _
    refine wt_int.mono' ((Complex.continuous_ofReal.comp wt_cont).mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))).aestronglyMeasurable
      (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (wt_pos τ)]
  rw [gamma_line, ← integral_mul_left]
  have h : ∫ τ : ℝ, (Complex.exp ((-(ν * a) : ℝ) * Complex.I) * ((wt τ : ℂ) * Complex.exp ((ν * τ : ℝ) * Complex.I))).im
      = (∫ τ : ℝ, Complex.exp ((-(ν * a) : ℝ) * Complex.I) * ((wt τ : ℂ) * Complex.exp ((ν * τ : ℝ) * Complex.I))).im := integral_im ci
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  show wt τ * sin (ν * (τ - a)) = (Complex.exp ((-(ν * a) : ℝ) * Complex.I) * ((wt τ : ℂ) * Complex.exp ((ν * τ : ℝ) * Complex.I))).im
  have e : Complex.exp ((-(ν * a) : ℝ) * Complex.I) * ((wt τ : ℂ) * Complex.exp ((ν * τ : ℝ) * Complex.I))
      = (wt τ : ℂ) * Complex.exp ((ν * (τ - a) : ℝ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-! ### x → −∞ の極限 -/

/-- ずらした被積分関数（定義） -/
noncomputable def sh (x τ : ℝ) : ℝ := (Ioi (x / 2)).indicator (fun τ => (rexp τ - rexp (x - τ)) * rexp (-(rexp τ + rexp (x - τ)))) τ

theorem shift_form (ν x : ℝ) : ν * KI 0 ν (2 * rexp (x / 2)) = ∫ τ : ℝ, sh x τ * sin (ν * (τ - x / 2)) := by
  rw [parts (by positivity) ν, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Ioi (0 : ℝ)).indicator (kp ν (2 * rexp (x / 2)))) (x / 2)]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  show (Ioi (0 : ℝ)).indicator (kp ν (2 * rexp (x / 2))) (τ - x / 2) = sh x τ * sin (ν * (τ - x / 2))
  unfold sh
  by_cases h : x / 2 < τ
  · rw [indicator_of_mem (show τ - x / 2 ∈ Ioi (0 : ℝ) from sub_pos.mpr h), indicator_of_mem (show τ ∈ Ioi (x / 2) from h)]
    have a : rexp (x / 2) * rexp (τ - x / 2) = rexp τ := by
      rw [← Real.exp_add]
      congr 1
      ring
    have b : rexp (x / 2) * rexp (-(τ - x / 2)) = rexp (x - τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have s : 2 * rexp (x / 2) * sinh (τ - x / 2) = rexp τ - rexp (x - τ) := by
      rw [Real.sinh_eq, ← a, ← b]
      ring
    have c : -(2 * rexp (x / 2)) * cosh (τ - x / 2) = -(rexp τ + rexp (x - τ)) := by
      rw [Real.cosh_eq, ← a, ← b]
      ring
    unfold kp
    rw [s, c]
  · rw [indicator_of_not_mem (show τ - x / 2 ∉ Ioi (0 : ℝ) from fun k => h (sub_pos.mp k)),
      indicator_of_not_mem (show τ ∉ Ioi (x / 2) from h), zero_mul]

theorem sh_meas (x : ℝ) : Measurable (sh x) := by
  unfold sh
  exact Measurable.indicator (((Real.continuous_exp.sub (Real.continuous_exp.comp (continuous_const.sub continuous_id))).mul
    (Real.continuous_exp.comp (Real.continuous_exp.add (Real.continuous_exp.comp (continuous_const.sub continuous_id))).neg)).measurable)
    measurableSet_Ioi

theorem sh_bound (x τ : ℝ) : 0 ≤ sh x τ ∧ sh x τ ≤ wt τ := by
  unfold sh
  by_cases h : x / 2 < τ
  · rw [indicator_of_mem (show τ ∈ Ioi (x / 2) from h)]
    have p := Real.exp_pos (x - τ)
    have o : rexp (x - τ) ≤ rexp τ := Real.exp_le_exp.mpr (by linarith)
    have q : rexp (-(rexp τ + rexp (x - τ))) ≤ rexp (-rexp τ) := Real.exp_le_exp.mpr (by linarith)
    exact ⟨mul_nonneg (by linarith) (Real.exp_pos _).le,
      mul_le_mul (by linarith) q (Real.exp_pos _).le (Real.exp_pos _).le⟩
  · rw [indicator_of_not_mem (show τ ∉ Ioi (x / 2) from h)]
    exact ⟨le_rfl, (wt_pos τ).le⟩

theorem sh_lim (τ : ℝ) : Tendsto (fun x => sh x τ) atBot (𝓝 (wt τ)) := by
  have e : Tendsto (fun x : ℝ => rexp (x - τ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atBot (-τ) tendsto_id)
  have g : Tendsto (fun x : ℝ => (rexp τ - rexp (x - τ)) * rexp (-(rexp τ + rexp (x - τ)))) atBot
      (𝓝 ((rexp τ - 0) * rexp (-(rexp τ + 0)))) :=
    (tendsto_const_nhds.sub e).mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add e).neg)
  rw [sub_zero, add_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_lt_atBot (2 * τ)] with x hx
  have m : τ ∈ Ioi (x / 2) := by
    show x / 2 < τ
    linarith
  unfold sh
  rw [indicator_of_mem m]

theorem nu_limit (ν : ℝ) : Tendsto (fun x => ν * KI 0 ν (2 * rexp (x / 2)) - ∫ τ : ℝ, wt τ * sin (ν * (τ - x / 2))) atBot (𝓝 0) := by
  have m : ∀ x, AEStronglyMeasurable (fun τ => (sh x τ - wt τ) * sin (ν * (τ - x / 2))) volume := fun x =>
    (((sh_meas x).sub wt_cont.measurable).mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable
  have h : Tendsto (fun x => ∫ τ : ℝ, (sh x τ - wt τ) * sin (ν * (τ - x / 2))) atBot (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence wt (Eventually.of_forall m) (Eventually.of_forall fun x =>
      Eventually.of_forall fun τ => ?_) wt_int (Eventually.of_forall fun τ => ?_)
    · obtain ⟨b0, b1⟩ := sh_bound x τ
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have c : |sh x τ - wt τ| ≤ wt τ := by
        rw [abs_le]
        constructor <;> linarith
      calc |sh x τ - wt τ| * |sin (ν * (τ - x / 2))| ≤ wt τ * 1 :=
            mul_le_mul c (Real.abs_sin_le_one _) (abs_nonneg _) (wt_pos τ).le
        _ = wt τ := mul_one _
    · have k : Tendsto (fun x => |sh x τ - wt τ|) atBot (𝓝 0) := by
        have := ((sh_lim τ).sub_const (wt τ)).abs
        rwa [sub_self, abs_zero] at this
      refine squeeze_zero_norm (fun x => ?_) k
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [integral_zero] at h
  refine h.congr fun x => ?_
  have s1 : Integrable fun τ => sh x τ * sin (ν * (τ - x / 2)) := by
    refine wt_int.mono' ((sh_meas x).mul (Real.continuous_sin.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    obtain ⟨b0, b1⟩ := sh_bound x τ
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg b0]
    exact (mul_le_of_le_one_right b0 (Real.abs_sin_le_one _)).trans b1
  rw [shift_form, ← integral_sub s1 (line_int ν (x / 2))]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  show (sh x τ - wt τ) * sin (ν * (τ - x / 2)) = sh x τ * sin (ν * (τ - x / 2)) - wt τ * sin (ν * (τ - x / 2))
  ring

/-- 種類：定理（重）。s ≠ 0 のとき、x → −∞ で ψ_s(x) − Re(Γ(2is) e^{−isx}) → 0 -/
theorem psi_asymptotic {s : ℝ} (hs : s ≠ 0) : Tendsto (fun x => psi s x
    - (Complex.Gamma ((2 * s : ℝ) * Complex.I) * Complex.exp ((-(s * x) : ℝ) * Complex.I)).re) atBot (𝓝 0) := by
  have n0 : (2 * s : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hs
  have h := (nu_limit (2 * s)).const_mul (2 * s)⁻¹
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  have i0 : ((2 * s : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr n0) Complex.I_ne_zero
  have g : Complex.Gamma (1 + (2 * s : ℝ) * Complex.I) = ((2 * s : ℝ) * Complex.I) * Complex.Gamma ((2 * s : ℝ) * Complex.I) := by
    rw [add_comm, Complex.Gamma_add_one _ i0]
  have e : (Complex.exp ((-(2 * s * (x / 2)) : ℝ) * Complex.I) * Complex.Gamma (1 + (2 * s : ℝ) * Complex.I)).im
      = 2 * s * (Complex.Gamma ((2 * s : ℝ) * Complex.I) * Complex.exp ((-(s * x) : ℝ) * Complex.I)).re := by
    rw [g, show -(2 * s * (x / 2)) = -(s * x) by ring]
    generalize Complex.Gamma ((2 * s : ℝ) * Complex.I) = A
    generalize Complex.exp ((-(s * x) : ℝ) * Complex.I) = B
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [line_sin, e, mul_sub, inv_mul_cancel_left₀ n0, inv_mul_cancel_left₀ n0]
  rfl

/-- 種類：定理。|Γ(iν)|² = π/(ν sinh πν) -/
theorem gamma_sq {ν : ℝ} (hν : ν ≠ 0) : Complex.normSq (Complex.Gamma (ν * Complex.I)) = π / (ν * sinh (π * ν)) := by
  have sh0 : sinh (π * ν) ≠ 0 := fun h => mul_ne_zero Real.pi_ne_zero hν (Real.sinh_eq_zero.mp h)
  have i0 : (-((ν : ℂ) * Complex.I)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hν) Complex.I_ne_zero)
  have r := Complex.Gamma_mul_Gamma_one_sub ((ν : ℂ) * Complex.I)
  have c : (starRingEnd ℂ) (Complex.Gamma (ν * Complex.I)) = Complex.Gamma (-((ν : ℂ) * Complex.I)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have s : Complex.sin ((π : ℂ) * ((ν : ℂ) * Complex.I)) = ((sinh (π * ν) : ℝ) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sin_mul_I, Complex.ofReal_sinh, Complex.ofReal_mul]
  rw [show 1 - (ν : ℂ) * Complex.I = -((ν : ℂ) * Complex.I) + 1 by ring, Complex.Gamma_add_one _ i0, ← c, s] at r
  have m := Complex.mul_conj (Complex.Gamma (ν * Complex.I))
  have sc : ((sinh (π * ν) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sh0
  rw [eq_div_iff (mul_ne_zero sc Complex.I_ne_zero)] at r
  have q : ((Complex.normSq (Complex.Gamma (ν * Complex.I)) * (ν * sinh (π * ν)) : ℝ) : ℂ) = (π : ℝ) := by
    push_cast
    push_cast at r
    rw [← m]
    linear_combination r + (ν : ℂ) * Complex.sinh (π * ν) * (Complex.Gamma (ν * Complex.I)
      * (starRingEnd ℂ) (Complex.Gamma (ν * Complex.I))) * Complex.I_sq
  rw [eq_div_iff (mul_ne_zero hν sh0)]
  exact Complex.ofReal_injective q

/-- 種類：定理。1/|Γ(2is)|² = 2s sinh(2πs)/π -/
theorem amplitude_inv {s : ℝ} (hs : s ≠ 0) :
    1 / Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I)) = 2 * s * sinh (2 * π * s) / π := by
  rw [gamma_sq (mul_ne_zero two_ne_zero hs), one_div_div, show π * (2 * s) = 2 * π * s by ring]

end CFT.SchwEigen
