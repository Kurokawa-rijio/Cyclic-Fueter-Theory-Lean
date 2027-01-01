/-
XV.13: exact local normalization for tilted slices.
The local integral, finite counterterm, chiral algebra, and finite-height
transport consequences are proved here. The continuum Green-function
convergence, Fredholm differentiability on actual sewn surfaces, and quantum
constraint closure are NOT assumed as global axioms or asserted here.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace CFT.XV13GeometryNormalization

open Real Set Filter Topology MeasureTheory intervalIntegral

/-! ## Tilted chiral algebra -/

/-- det M = 1, with the actual complex off-diagonal entries. -/
theorem metric_det (b : ℂ) :
    (1 : ℂ) * (1 - b ^ 2) - (Complex.I * b) ^ 2 = 1 := by
  have hi := Complex.I_sq
  calc
    _ = 1 - b ^ 2 - Complex.I ^ 2 * b ^ 2 := by ring
    _ = 1 := by rw [hi]; ring

/-- Exact vertical shape-variation contraction: the mixed chiral term cancels. -/
theorem vertical_contraction (b f g : ℂ) :
    ((1 - b) * f + (1 + b) * g) ^ 2 -
      (1 - b ^ 2) * (-Complex.I * f + Complex.I * g) ^ 2 =
      2 * (1 - b) * f ^ 2 + 2 * (1 + b) * g ^ 2 := by
  calc
    _ = ((1 - b) * f + (1 + b) * g) ^ 2 -
      (1 - b ^ 2) * (Complex.I ^ 2 * (g - f) ^ 2) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Flux on a horizontal seam, in the same unscaled x-coordinate. -/
theorem horizontal_flux (b f g : ℂ) :
    Complex.I * b * ((1 - b) * f + (1 + b) * g) +
      (1 - b ^ 2) * (-Complex.I * f + Complex.I * g) =
      -Complex.I * ((1 - b) * f) + Complex.I * ((1 + b) * g) := by ring

/-- The complex matrix is coercive for Re b in (-1,1):
    completion of squares in the real-part matrix. -/
theorem real_part_square (u v x t : ℝ) :
    x ^ 2 - 2 * v * x * t + (1 - u ^ 2 + v ^ 2) * t ^ 2 =
      (x - v * t) ^ 2 + (1 - u ^ 2) * t ^ 2 := by ring

theorem real_part_positive {u v x t : ℝ} (hu : |u| < 1)
    (hn : x ≠ 0 ∨ t ≠ 0) :
    0 < x ^ 2 - 2 * v * x * t + (1 - u ^ 2 + v ^ 2) * t ^ 2 := by
  rw [real_part_square]
  have hu' := abs_lt.mp hu
  have h : 0 < 1 - u ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hu'.2) (by linarith : 0 < 1 + u)]
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using sq_pos_of_ne_zero (hn.resolve_right (by simp))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h (sq_pos_of_ne_zero ht))

/-- The height stress conservation law at a regular time: differentiation
    under the integral is justified by a local uniform bound, and the
    spatial derivative is the edge flux. No differentiation-interchange
    or vanishing energy derivative is assumed. -/
theorem stress_conservation_at (a y τ ε M : ℝ) (hε : 0 < ε)
    (S D : ℝ → ℝ → ℂ) (P : ℝ → ℂ)
    (hS : ∀ t, Continuous (S t)) (hD : Continuous (D τ))
    (hbound : ∀ x ∈ uIcc a y, ∀ t ∈ Metric.ball τ ε, ‖D t x‖ ≤ M)
    (hderiv : ∀ x ∈ uIcc a y, ∀ t ∈ Metric.ball τ ε,
      HasDerivAt (fun t => S t x) (D t x) t)
    (hflux : ∀ x ∈ uIcc a y, HasDerivAt P (D τ x) x)
    (hedges : P y = P a) :
    HasDerivAt (fun t => ∫ x in a..y, S t x) 0 τ := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := y) (bound := fun _ => M) hε
    (Filter.Eventually.of_forall fun t => (hS t).aestronglyMeasurable)
    ((hS τ).intervalIntegrable a y) hD.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx => hbound x (uIoc_subset_uIcc hx))
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun x hx => hderiv x (uIoc_subset_uIcc hx))
  have hz : (∫ x in a..y, D τ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hflux (hD.intervalIntegrable a y),
      hedges, sub_self]
  simpa only [hz] using h.2

/-- Integrating a conserved stress against a central height deformation gives
    exactly the stress (with the negative variational sign). -/
theorem central_height_variation (a y : ℝ) (E : ℂ) (η η' : ℝ → ℝ)
    (hη : ∀ t ∈ uIcc a y, HasDerivAt η (η' t) t)
    (hη' : Continuous η') (ha : η a = 0) (hy : η y = 1) :
    -(∫ t in a..y, η' t • E) = -E := by
  rw [intervalIntegral.integral_smul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hη (hη'.intervalIntegrable a y),
    ha, hy, sub_zero, one_smul]

/-! ## Actual local finite integral -/

noncomputable def rationalKernel (c x : ℝ) : ℝ :=
  1 / ((x ^ 2 + c ^ 2) * (1 + x ^ 2))

noncomputable def primitive (c x : ℝ) : ℝ :=
  if c = 1 then (arctan x + x / (1 + x ^ 2)) / 2
  else (arctan x - arctan (x / c) / c) / (c ^ 2 - 1)

theorem primitive_zero (c : ℝ) : primitive c 0 = 0 := by
  unfold primitive
  split <;> simp

theorem primitive_deriv {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (primitive c) (rationalKernel c x) x := by
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  by_cases e : c = 1
  · subst c
    rw [show primitive 1 = (fun x : ℝ => (arctan x + x / (1 + x ^ 2)) / 2) by funext x; simp [primitive]]
    unfold rationalKernel
    have h := ((hasDerivAt_arctan x).add
      ((hasDerivAt_id x).div ((hasDerivAt_pow 2 x).const_add 1) h1)).div_const 2
    refine h.congr_deriv ?_
    simp only [id, Nat.reduceSub, pow_one, Nat.cast_ofNat, one_pow]
    field_simp
    <;> ring
  · rw [show primitive c = (fun x : ℝ => (arctan x - arctan (x / c) / c) / (c ^ 2 - 1)) by funext x; simp [primitive, e]]
    unfold rationalKernel
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hc2 : c ^ 2 - 1 ≠ 0 := by
      intro z
      have hh : (c - 1) * (c + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with h | h
      · exact e (by linarith)
      · linarith
    have hd := ((hasDerivAt_arctan (x / c)).comp x ((hasDerivAt_id x).div_const c)).div_const c
    have h := ((hasDerivAt_arctan x).sub hd).div_const (c ^ 2 - 1)
    refine h.congr_deriv ?_
    have h2 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have h3 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc0, hc2, h1, h2, h3]
    <;> ring

theorem primitive_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (primitive c) atTop (𝓝 (π / (2 * c * (c + 1)))) := by
  have ha : Tendsto arctan atTop (𝓝 (π / 2)) :=
    tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  by_cases e : c = 1
  · subst c
    rw [show primitive 1 = (fun x : ℝ => (arctan x + x / (1 + x ^ 2)) / 2) by funext x; simp [primitive]]
    have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hq : Tendsto (fun x : ℝ => x / (1 + x ^ 2)) atTop (𝓝 0) := by
      have hd : Tendsto (fun x : ℝ => 1 + (x⁻¹)^2) atTop (𝓝 (1 : ℝ)) := by
        simpa using (h0.pow 2).const_add 1
      have he := h0.div hd (by norm_num : (1 : ℝ) ≠ 0)
      refine (by simpa using he : Tendsto (fun x : ℝ => x⁻¹ / (1 + (x⁻¹)^2)) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [ne_of_gt hx]
      <;> ring
    convert (ha.add hq).div_const 2 using 1 <;> ring
  · rw [show primitive c = (fun x : ℝ => (arctan x - arctan (x / c) / c) / (c ^ 2 - 1)) by funext x; simp [primitive, e]]
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hscale : Tendsto (fun x : ℝ => x / c) atTop atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_id.atTop_mul_const (inv_pos.mpr hc) :
          Tendsto (fun x : ℝ => x * c⁻¹) atTop atTop)
    have ht := ((ha.sub ((ha.comp hscale).div_const c)).div_const (c ^ 2 - 1))
    have hc2 : c ^ 2 - 1 ≠ 0 := by
      intro z
      have hh : (c - 1) * (c + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with h | h
      · exact e (by linarith)
      · linarith
    have hc3 : c + 1 ≠ 0 := by positivity
    convert ht using 1
    congr 1
    field_simp [hc0, hc2, hc3]
    <;> ring

/-- The exact positive improper integral, including the exceptional c=1 case. -/
theorem rational_integral {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioi (0 : ℝ), rationalKernel c x) = π / (2 * c * (c + 1)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ => primitive_deriv hc x)
    (fun x _ => by unfold rationalKernel; positivity) (primitive_limit hc),
    primitive_zero, sub_zero]

/-- The real part of the local complex pole, before the horizontal integral. -/
noncomputable def poleReal (c t x : ℝ) : ℝ :=
  ((c * x) ^ 2 - t ^ 2) / (((c * x) ^ 2 + t ^ 2) ^ 2)

theorem pole_primitive {c t x : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x => -x / ((c * x) ^ 2 + t ^ 2)) (poleReal c t x) x := by
  have hp : (c * x) ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_id x).neg.div
    ((((hasDerivAt_id x).const_mul c).pow 2).add_const (t ^ 2)) hp
  refine h.congr_deriv ?_
  unfold poleReal
  field_simp [hp]
  <;> ring

/-- Real radial integrand after integrating in x. -/
noncomputable def radialKernel (c t : ℝ) : ℝ :=
  √(1 - t ^ 2) / (c ^ 2 * (1 - t ^ 2) + t ^ 2)

/-- The algebraic substitution t = x / sqrt(1+x²), with its actual Jacobian. -/
theorem radial_substitution {c : ℝ} (hc : 0 < c) (x : ℝ) :
    radialKernel c (x / √(1 + x ^ 2)) * (1 / (√(1 + x ^ 2)) ^ 3) =
      rationalKernel c x := by
  have h : 0 < 1 + x ^ 2 := by positivity
  have hs := sqrt_pos.mpr h
  have hs2 := sq_sqrt h.le
  have harg : 1 - (x / √(1 + x ^ 2)) ^ 2 = (√(1 + x ^ 2))⁻¹ ^ 2 := by
    field_simp [ne_of_gt hs]
    <;> nlinarith [hs2]
  unfold radialKernel rationalKernel
  rw [harg, sqrt_sq (inv_nonneg.mpr hs.le)]
  have hcq : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  have hden : c ^ 2 * (√(1 + x ^ 2))⁻¹ ^ 2 + (x / √(1 + x ^ 2)) ^ 2 ≠ 0 := by
    positivity
  field_simp [ne_of_gt hs, hcq, hden, ne_of_gt h]
  generalize he : √(1 + x ^ 2) = s at *
  rw [← hs2]
  ring

/-- The substitution has the claimed derivative. -/
theorem substitution_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => x / √(1 + x ^ 2))
      (1 / (√(1 + x ^ 2)) ^ 3) x := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs := sqrt_pos.mpr hp
  have h := (hasDerivAt_id x).div (((hasDerivAt_pow 2 x).const_add 1).sqrt hp.ne') hs.ne'
  refine h.congr_deriv ?_
  simp only [id, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have hs2 := sq_sqrt hp.le
  field_simp [hs.ne']
  generalize he : √(1 + x ^ 2) = s at *
  rw [← hs2]
  linear_combination (2 * s ^ 3) * hs2

theorem radial_continuous {c : ℝ} (hc : 0 < c) :
    ContinuousOn (radialKernel c) (Icc 0 1) := by
  unfold radialKernel
  apply (continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).continuousOn.div
    ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
      (continuous_id.pow 2)).continuousOn
  intro t ht
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  by_cases hz : t = 0
  · subst t; simp [hc.ne']
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg c) ht2) (sq_pos_of_ne_zero hz)).ne'

theorem substitution_mem {x : ℝ} (hx : 0 ≤ x) :
    x / √(1 + x ^ 2) ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs := sqrt_pos.mpr hp
  have he := sq_sqrt hp.le
  refine ⟨div_nonneg hx hs.le, (div_le_iff₀ hs).mpr ?_⟩
  rw [one_mul]
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x + √(1 + x ^ 2) by positivity)]

theorem substitution_limit :
    Tendsto (fun x : ℝ => x / √(1 + x ^ 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun x : ℝ => 1 + (x⁻¹)^2) atTop (𝓝 (1 : ℝ)) := by
    simpa using (h0.pow 2).const_add 1
  have h2 : Tendsto (fun x : ℝ => 1 / √(1 + (x⁻¹)^2)) atTop (𝓝 1) := by
    have hd : Tendsto (fun x : ℝ => √(1 + (x⁻¹)^2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_sqrt.tendsto 1).comp h1
    simpa [one_div] using hd.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h3 : 1 + (x⁻¹)^2 = (1 + x ^ 2) / x ^ 2 := by field_simp [hx.ne']; ring
  rw [h3, sqrt_div (by positivity : 0 ≤ 1 + x ^ 2), sqrt_sq hx.le]
  have hs : √(1 + x ^ 2) ≠ 0 := by positivity
  field_simp [hx.ne', hs]

/-- The full one-dimensional radial integral, proved by change of variables at
    finite cutoff and then a rigorous improper-integral limit. -/
theorem radial_integral {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, radialKernel c t) = π / (2 * c * (c + 1)) := by
  have hcont := radial_continuous hc
  have hint : IntervalIntegrable (radialKernel c) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont
  have he : ∀ r : ℝ, 0 ≤ r →
      (∫ x in (0 : ℝ)..r, rationalKernel c x) =
      ∫ t in (0 : ℝ)..(r / √(1 + r ^ 2)), radialKernel c t := by
    intro r hr
    have hs : (fun x : ℝ => x / √(1 + x ^ 2)) '' uIcc 0 r ⊆ Icc 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [uIcc_of_le hr] at hx
      exact substitution_mem hx.1
    have h := intervalIntegral.integral_comp_mul_deriv'
      (fun x _ => substitution_deriv x) (by
        have h : Continuous (fun x : ℝ => √(1 + x ^ 2)) :=
          continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
        exact (continuous_const.div (h.pow 3) (fun x => pow_ne_zero 3
          (sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)).ne')).continuousOn :
        ContinuousOn (fun x : ℝ => 1 / (√(1 + x ^ 2)) ^ 3) (uIcc 0 r))
      (hcont.mono hs)
    simp only [zero_div] at h
    rw [← h]
    exact integral_congr fun x _ => (radial_substitution hc x).symm
  have hinf : IntegrableOn (rationalKernel c) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ => primitive_deriv hc x) (fun x _ => by unfold rationalKernel; positivity)
      (primitive_limit hc)
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hinf tendsto_id
  have hprim := continuousOn_primitive_interval' hint
    (show (0 : ℝ) ∈ uIcc 0 1 by simp)
  have hprim1 : ContinuousWithinAt (fun r => ∫ t in (0 : ℝ)..r, radialKernel c t)
      (Icc 0 1) 1 := by
    rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hprim 1 (by simp)
  have hlim2 := Filter.Tendsto.comp hprim1
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun x : ℝ => x / √(1 + x ^ 2)) substitution_limit
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact substitution_mem hx))
  have hEq : (fun r : ℝ => ∫ x in (0 : ℝ)..r, rationalKernel c x) =ᶠ[atTop]
      (fun r : ℝ => ∫ t in (0 : ℝ)..(r / √(1 + r ^ 2)), radialKernel c t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun r hr => he r hr
  have hh := tendsto_nhds_unique (hlim1.congr' hEq) hlim2
  rw [rational_integral hc] at hh
  exact hh.symm

/-- The integrand really is the real part of the complex squared pole. -/
theorem complex_pole_re (c t x : ℝ) (ht : t ≠ 0) :
    (((((c * x : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹) ^ 2).re =
      poleReal c t x := by
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, add_zero,
    zero_add, sub_zero, zero_sub, Complex.normSq_apply]
  unfold poleReal
  have hn : (c * x)^2 + t^2 ≠ 0 := by positivity
  have hd : c*x*(c*x) + (-t)*(-t) = (c*x)^2+t^2 := by ring
  rw [hd]
  field_simp [hn]
  <;> ring

theorem pole_primitive_limit {c t : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => -x / ((c * x) ^ 2 + t ^ 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun x : ℝ => c ^ 2 + t ^ 2 * (x⁻¹)^2) atTop (𝓝 (c ^ 2)) := by
    simpa using ((h0.pow 2).const_mul (t ^ 2)).const_add (c ^ 2)
  have h2 : Tendsto (fun x : ℝ => -(x⁻¹) / (c ^ 2 + t ^ 2 * (x⁻¹)^2)) atTop (𝓝 0) := by
    simpa using h0.neg.div h1 (by positivity : c ^ 2 ≠ 0)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hn : (c * x)^2 + t^2 ≠ 0 := by positivity
  have hm : c^2 + t^2 * (x⁻¹)^2 ≠ 0 := by positivity
  field_simp [hx.ne', hn, hm]
  <;> ring

/-- Inner improper integral, with both its integrability and endpoint value. -/
theorem pole_integral {c t a : ℝ} (hc : 0 < c) (ht : 0 < t) (ha : 0 ≤ a) :
    (∫ x in Ioi a, poleReal c t x) = a / ((c * a)^2 + t^2) := by
  let A := a + t / c + 1
  have hA : a ≤ A := by dsimp [A]; linarith [div_pos ht hc]
  have hpos : ∀ x ∈ Ioi A, 0 ≤ poleReal c t x := by
    intro x hx
    have hcx : t ≤ c * x := by
      have hxx : t / c ≤ x := by dsimp [A] at hx; linarith [hx.out]
      exact (div_le_iff₀ hc).mp hxx |>.trans_eq (mul_comm x c)
    have hsum : 0 ≤ c*x+t := by linarith
    have hsq : t^2 ≤ (c*x)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcx) hsum]
    unfold poleReal
    exact div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  have htail : IntegrableOn (poleReal c t) (Ioi A) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => pole_primitive ht.ne') hpos
      (pole_primitive_limit hc)
  have hcont : Continuous (poleReal c t) := by
    unfold poleReal
    exact (((continuous_const.mul continuous_id).pow 2).sub continuous_const).div
      ((((continuous_const.mul continuous_id).pow 2).add continuous_const).pow 2)
      (fun x => by positivity)
  have hfinite : IntegrableOn (poleReal c t) (Ioc a A) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hset : Ioc a A ∪ Ioi A = Ioi a := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact hA.trans_lt h
    · intro h
      rcases le_or_gt x A with hx | hx
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr hx
  have hint : IntegrableOn (poleReal c t) (Ioi a) := by
    rw [← hset, integrableOn_union]
    exact ⟨hfinite, htail⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => pole_primitive ht.ne') hint (pole_primitive_limit hc)]
  ring

/-- The original radial extra region, not just the rational substitution. -/
theorem radial_double_integral {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, ∫ x in Ioi (√(1 - t^2)), poleReal c t x) =
      π / (2 * c * (c + 1)) := by
  rw [← radial_integral hc]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t ht
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have h0 : 0 < t := ht.1
  have h1 : t ≤ 1 := ht.2
  have h2 : 0 ≤ 1 - t^2 := by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)]
  rw [pole_integral hc h0 (sqrt_nonneg _)]
  unfold radialKernel
  rw [mul_pow, sq_sqrt h2]

/-- The exact complex double integral used by the physical radial cutoff. -/
theorem complex_radial_integral {c : ℝ} (hc : 0 < c) :
    (∫ t in (0 : ℝ)..1, ∫ x in Ioi (√(1 - t^2)),
      (((((c * x : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹)^2).re) =
      π / (2 * c * (c + 1)) := by
  rw [← radial_double_integral hc]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t ht
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x => complex_pole_re c t x ht.1.ne'

/-! ## Single-hole midline model -/

/-- Real branch of the uniformizing map z=A(u-2 log|u|-1/u). -/
noncomputable def holeMap (A u : ℝ) : ℝ :=
  A * (u - 2 * log u - 1 / u)

noncomputable def holeD1 (A u : ℝ) : ℝ := A * (u - 1)^2 / u^2
noncomputable def holeD2 (A u : ℝ) : ℝ := A * (2/u^2 - 2/u^3)
noncomputable def holeD3 (A u : ℝ) : ℝ := A * (-4/u^3 + 6/u^4)

theorem hole_map_d1 (A : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (holeMap A) (holeD1 A u) u := by
  have h := (((hasDerivAt_id u).sub ((hasDerivAt_log hu).const_mul 2)).sub
    ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu)).const_mul A
  refine h.congr_deriv ?_
  unfold holeD1
  field_simp [hu]
  <;> ring

theorem hole_map_d2 (A : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (holeD1 A) (holeD2 A u) u := by
  have h := (((hasDerivAt_id u).sub_const 1).pow 2).const_mul A |>.div
    (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)
  refine h.congr_deriv ?_
  unfold holeD2
  simp only [id, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hu]
  <;> ring

theorem hole_map_d3 (A : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (holeD2 A) (holeD3 A u) u := by
  have h := (((hasDerivAt_const u (2 : ℝ)).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu)).sub
    ((hasDerivAt_const u (2 : ℝ)).div (hasDerivAt_pow 3 u) (pow_ne_zero 3 hu))).const_mul A
  refine h.congr_deriv ?_
  unfold holeD3
  norm_num
  field_simp [hu]
  <;> ring
  <;> simp

/-- Schwarzian of the actual three derivatives. -/
theorem hole_schwarzian {A u : ℝ} (hA : A ≠ 0) (hu : u < 0) :
    holeD3 A u / holeD1 A u - (3/2 : ℝ) * (holeD2 A u / holeD1 A u)^2 =
      -4 / (u * (u - 1)^2) := by
  have h0 : u ≠ 0 := ne_of_lt hu
  have h1 : u - 1 ≠ 0 := by linarith
  unfold holeD1 holeD2 holeD3
  field_simp [hA, h0, h1]
  <;> ring

/-- Schwarzian stress times dz/du, after the inverse-map rule. -/
theorem hole_stress_density {A u : ℝ} (hA : A ≠ 0) (hu : u < 0) :
    (holeD3 A u / holeD1 A u - (3/2 : ℝ) * (holeD2 A u / holeD1 A u)^2) /
      (24 * π * holeD1 A u) = -u / (6 * π * A * (u - 1)^4) := by
  rw [hole_schwarzian hA hu]
  unfold holeD1
  have h0 : u ≠ 0 := ne_of_lt hu
  have h1 : u - 1 ≠ 0 := by linarith
  field_simp [hA, h0, h1, pi_ne_zero]
  <;> ring

/-- v=1-u, u<-1. The exact remaining integral of the Schwarzian density. -/
theorem hole_midline_integral :
    (∫ v in Ioi (2 : ℝ), (v - 1) / v^4) = 1/12 := by
  have hd : ∀ v ∈ Ici (2 : ℝ), HasDerivAt
      (fun v : ℝ => -(1/(2*v^2)) + 1/(3*v^3)) ((v-1)/v^4) v := by
    intro v hv
    have hv0 : v ≠ 0 := by linarith [hv.out]
    have h := ((hasDerivAt_const v (1 : ℝ)).div ((hasDerivAt_pow 2 v).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv0))).neg.add
      ((hasDerivAt_const v (1 : ℝ)).div ((hasDerivAt_pow 3 v).const_mul 3)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hv0)))
    refine h.congr_deriv ?_
    norm_num
    field_simp [hv0]
    <;> ring
  have h0 : Tendsto (fun v : ℝ => v⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun v : ℝ => -(1/(2*v^2)) + 1/(3*v^3)) atTop (𝓝 0) := by
    have h := ((h0.pow 2).div_const 2).neg.add ((h0.pow 3).div_const 3)
    convert h using 1
    · funext v; ring_nf
    · norm_num
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun v hv => div_nonneg (by linarith [hv.out]) (by positivity)) hlim]
  norm_num

noncomputable def singleHoleEnergy (w : ℝ) : ℝ :=
  2 * (1 / (6 * π * (w/(4*π)))) *
    (∫ v in Ioi (2 : ℝ), (v-1)/v^4)

theorem single_hole_energy {w : ℝ} (hw : 0 < w) :
    singleHoleEnergy w = 1/(9*w) := by
  rw [singleHoleEnergy, hole_midline_integral]
  field_simp [hw.ne', pi_ne_zero]
  <;> ring

/-- Local wedge Schwarzian coefficient for the 3π corner, exponent 1/3. -/
theorem wedge_coefficient :
    -(1 - (1/3 : ℝ)^2) / (48 * π) = -1/(54*π) := by ring

/-! ## Counterterm and finite-height transport -/

noncomputable def cornerWeight : ℝ := -1 / (54 * π)
noncomputable def horizontalPart (c : ℝ) : ℝ := 1 / (18 * c)
noncomputable def radialPart (c : ℝ) : ℝ :=
  horizontalPart c + 2 * cornerWeight * (∫ t in (0 : ℝ)..1, radialKernel c t)

/-- Horizontal finite part obtained from the single-hole midline value. -/
theorem horizontal_part_from_midline {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    horizontalPart c = w / (2*c) * singleHoleEnergy w := by
  rw [horizontalPart, single_hole_energy hw]
  field_simp [hc.ne', hw.ne']
  <;> ring

/-- The physical radial prescription equals the finite part defined above. -/
theorem radial_part_from_complex {c : ℝ} (hc : 0 < c) :
    radialPart c = horizontalPart c + 2 * cornerWeight *
      (∫ t in (0 : ℝ)..1, ∫ x in Ioi (√(1 - t^2)),
        (((((c * x : ℝ) : ℂ) - Complex.I * (t : ℂ))⁻¹)^2).re) := by
  rw [radialPart, radial_integral hc, complex_radial_integral hc]

/-- Derived from the integral, not defined to equal the desired rational expression. -/
theorem radial_part {c : ℝ} (hc : 0 < c) :
    radialPart c = 1 / (27 * c) + 1 / (54 * (c + 1)) := by
  rw [radialPart, radial_integral hc, horizontalPart, cornerWeight]
  have hp := Real.pi_ne_zero
  have h1 : c ≠ 0 := ne_of_gt hc
  have h2 : c + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

noncomputable def counterterm (b : ℝ) : ℝ :=
  log (1 - b ^ 2) / 27 + log (1 - b ^ 2 / 4) / 54

theorem counterterm_zero : counterterm 0 = 0 := by simp [counterterm]

theorem counterterm_even (b : ℝ) : counterterm (-b) = counterterm b := by
  simp [counterterm]

theorem counterterm_deriv {b : ℝ} (hb : |b| < 1) :
    HasDerivAt counterterm
      (radialPart (1 + b) - radialPart (1 - b)) b := by
  have h := abs_lt.mp hb
  have h1 : 0 < 1 - b ^ 2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < 1 + b)]
  have h2 : 0 < 1 - b ^ 2 / 4 := by linarith
  have h3 : 0 < 1 + b := by linarith
  have h4 : 0 < 1 - b := by linarith
  rw [radial_part h3, radial_part h4]
  have A := ((hasDerivAt_pow 2 b).const_sub 1).log (ne_of_gt h1)
  have B := (((hasDerivAt_pow 2 b).div_const 4).const_sub 1).log (ne_of_gt h2)
  unfold counterterm
  refine ((A.div_const 27).add (B.div_const 54)).congr_deriv ?_
  have ha : 2 + b ≠ 0 := by linarith
  have hb' : 2 - b ≠ 0 := by linarith
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  have h5 : 4 - b ^ 2 ≠ 0 := by linarith
  have he : (1 - b ^ 2 / 4) = (4 - b ^ 2) / 4 := by ring
  rw [he]
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3, ne_of_gt h4, ha, hb', h5]
  <;> ring

/-- The endpoint correction for a nonconstant slice b(x). -/
theorem endpoint_deriv {b : ℝ → ℝ} {p bp : ℝ}
    (hb : |b p| < 1) (hd : HasDerivAt b bp p) :
    HasDerivAt (counterterm ∘ b)
      (bp * (radialPart (1 + b p) - radialPart (1 - b p))) p := by
  simpa [mul_comm] using (counterterm_deriv hb).comp p hd

/-- Reference ND strip energy and endpoint derivatives.  The numerical ND
    stress coefficient is an input from the strip model, not a theorem
    about the spectrum of a continuum Green operator. -/
noncomputable def referenceHeight (a y : ℝ) : ℝ := -π / (48 * (y-a))

theorem reference_endpoint_a {a y : ℝ} (h : a < y) :
    HasDerivAt (fun a => referenceHeight a y) (-π/(48*(y-a)^2)) a := by
  have hd := (hasDerivAt_const a (-π)).div
    (((hasDerivAt_id a).const_sub y).const_mul 48)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.ne'))
  refine hd.congr_deriv ?_
  field_simp [sub_ne_zero.mpr h.ne']
  <;> ring

theorem reference_endpoint_y {a y : ℝ} (h : a < y) :
    HasDerivAt (referenceHeight a) (π/(48*(y-a)^2)) y := by
  have hd := (hasDerivAt_const y (-π)).div
    (((hasDerivAt_id y).sub_const a).const_mul 48)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.ne'))
  refine hd.congr_deriv ?_
  field_simp [sub_ne_zero.mpr h.ne']
  <;> ring

/-- Geometric log normalizing factor from the actual subtracted height integral. -/
noncomputable def geometryLog (E : ℝ → ℝ) (w : ℝ) : ℝ :=
  -(∫ u in (0 : ℝ)..w, E u - 2/(9*u))

/-- The thin-width normalization follows from local integrability of the
    subtracted energy; the Green-function estimate proving that integrability
    on the physical surface remains an explicit analytical obligation. -/
theorem geometry_log_limit (E : ℝ → ℝ) {W : ℝ} (hW : 0 < W)
    (hint : IntervalIntegrable (fun u => E u - 2/(9*u)) volume 0 W) :
    Tendsto (geometryLog E) (𝓝[>] 0) (𝓝 0) := by
  have hprim := continuousOn_primitive_interval' hint
    (show (0 : ℝ) ∈ uIcc 0 W by simp)
  have hcont : ContinuousWithinAt
      (fun w => ∫ u in (0 : ℝ)..w, E u - 2/(9*u)) (Icc 0 W) 0 := by
    rw [← uIcc_of_le hW.le]
    exact hprim 0 (by simp)
  have hid : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝[Icc 0 W] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT hW] with w hw; exact ⟨hw.1.le, hw.2.le⟩)
  have hh := Filter.Tendsto.comp hcont hid
  simpa [geometryLog, Function.comp_def] using hh.neg

theorem geometry_exp_limit (E : ℝ → ℝ) {W : ℝ} (hW : 0 < W)
    (hint : IntervalIntegrable (fun u => E u - 2/(9*u)) volume 0 W) :
    Tendsto (fun w => exp (geometryLog E w)) (𝓝[>] 0) (𝓝 1) := by
  simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp (geometry_log_limit E hW hint)

/-- Conditional continuum bridge. The assumptions are finite-height transport and
    an independently established zero-height endpoint limit, not the desired
    normalization formula. The theorem does not assert those PDE hypotheses. -/
theorem normalization_transport {P : Type*}
    (shape geom : P → ℝ → ℝ) (F : P → ℝ) (p q : P) (w : ℝ)
    (htransport : ∀ᶠ v : ℝ in 𝓝[>] 0,
      (shape p w - shape q w) - (geom p w - geom q w) =
        (shape p v - shape q v) - (geom p v - geom q v))
    (hshape : Tendsto (fun v => shape p v - shape q v) (𝓝[>] 0) (𝓝 (F p - F q)))
    (hgeomP : Tendsto (geom p) (𝓝[>] 0) (𝓝 0))
    (hgeomQ : Tendsto (geom q) (𝓝[>] 0) (𝓝 0)) :
    shape p w - shape q w = geom p w - geom q w + (F p - F q) := by
  have hlim : Tendsto (fun v => (shape p v - shape q v) - (geom p v - geom q v))
      (𝓝[>] 0) (𝓝 (F p - F q)) := by
    simpa using hshape.sub (hgeomP.sub hgeomQ)
  have hc : Tendsto (fun _ : ℝ => (shape p w - shape q w) - (geom p w - geom q w))
      (𝓝[>] 0) (𝓝 ((shape p w - shape q w) - (geom p w - geom q w))) := tendsto_const_nhds
  have hh := tendsto_nhds_unique hc (hlim.congr' (htransport.mono fun _ h => h.symm))
  linarith

/-- Exponentiation yields the actual positive multiplicative normalization factor. -/
theorem normalization_factor {P : Type*}
    (shape geom : P → ℝ) (F : P → ℝ) (q : P)
    (h : ∀ p, shape p - shape q = geom p - geom q + (F p - F q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, exp (shape p) = C * exp (F p) * exp (geom p) := by
  refine ⟨exp (shape q - geom q - F q), exp_pos _, ?_⟩
  intro p
  rw [← exp_add, ← exp_add]
  congr 1
  linarith [h p]

end CFT.XV13GeometryNormalization
