import CFT.Foundations.HypothesisType
import CFT.Quantum.ConformalTraceKey
import CFT.Quantum.TolmanEhrenfestComponentForm
import CFT.Quantum.XISignEqualityClassification
import CFT.Quantum.XV9KIXV23XV29Assembly
import CFT.Spherical.SliceIntervalForms
import CFT.Spherical.XV24ShapePolarizationAssembly
import CFT.Spherical.XV25XV26ValidRange
import CFT.Spherical.XV28HeadlineAssembly
import CFT.Spherical.XV28ThermoAssembly
import CFT.Unification.AttractorEntropyAssembly
import CFT.Unification.NonemptyHandF
import CFT.Unification.SelfDualPhaseClassification
import CFT.Unification.XV12XV13XV15FunctionBridges
import CFT.Unification.XV15HeadlineAssembly
import CFT.Unification.XV16HeadlineAssembly
import CFT.VII1MagneticYMThooftAssembly
import CFT.XIII3EtaAssembly

/-!
# 台帳の本文に名前のある定理の仮定をみたす例（Tolman の温度・XI〜XV の組立て・エントロピー関数、手で作るもの）
-/

namespace CFT.NonemptyTextHandD

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000

/-! ### 部品 -/

theorem frE : (0 : ℝ) ^ 2 + 1 = 8 * Real.pi * 1 / 3 * (3 / (8 * Real.pi)) * 1 ^ 2 := by
  have := Real.pi_ne_zero
  field_simp <;> ring
theorem h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
theorem th (t : ℝ) (h1 : -1 < t) (h2 : t < 1) : t / 1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [div_one]
  exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
theorem tc (t : ℝ) (h1 : -1 < t) (h2 : t < 1) : Real.cos (t / 1) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo (th t h1 h2)).ne'

theorem p11 : ((0, 1) : ℝ × ℝ) ∈ CFT.DAlembert.strip := ⟨one_pos, CFT.HypothesisType.one_lt_pi⟩

theorem dh (u : ℝ) : HasDerivAt (fun u : ℝ => (u - 1) * (u - 2)) (2 * u - 3) u :=
  (((hasDerivAt_id' u).sub_const 1).mul ((hasDerivAt_id' u).sub_const 2)).congr_deriv (by ring)

/-! Schwarzschild の時間対称な切り口（Einstein–Rosen の橋、2M = 1）：r = 1 + x²、Λ = 2√(1 + x²) -/
noncomputable def q (x : ℝ) : ℝ := √(1 + x ^ 2)
theorem q_pos (x : ℝ) : 0 < q x := Real.sqrt_pos.2 (by positivity)
theorem q_sq (x : ℝ) : 1 + x ^ 2 = q x ^ 2 := (Real.sq_sqrt (by positivity)).symm
theorem erH (x q : ℝ) (hq : 0 < q) (h : 1 + x ^ 2 = q ^ 2) :
    -0 * 0 / (1 + x ^ 2) + 2 * q * 0 ^ 2 / (2 * (1 + x ^ 2) ^ 2) + (1 + x ^ 2) * 2 / (2 * q)
      - (1 + x ^ 2) * (2 * x) * (2 * x / q) / (2 * q) ^ 2 + (2 * x) ^ 2 / (2 * (2 * q)) - 2 * q / 2
      + (0 ^ 2 / (4 * 1 ^ 2 * (2 * q)) + 1 ^ 2 * 0 ^ 2 / (2 * q) + 1 ^ 2 * (2 * q) * (1 - 1 ^ 2) ^ 2 / (2 * (1 + x ^ 2) ^ 2))
      = 0 := by
  have h0 := hq.ne'
  rw [h]
  have e1 : q ^ 2 * 2 / (2 * q) = q := by field_simp <;> ring
  have e2 : q ^ 2 * (2 * x) * (2 * x / q) / (2 * q) ^ 2 = x ^ 2 / q := by field_simp <;> ring
  have e3 : (2 * x) ^ 2 / (2 * (2 * q)) = x ^ 2 / q := by field_simp <;> ring
  rw [e1, e2, e3]
  ring
theorem erM (x q : ℝ) (hq : 0 < q) (h : 1 + x ^ 2 = q ^ 2) :
    (1 / 2 : ℝ) = 0 ^ 2 / (2 * (1 + x ^ 2)) + (1 + x ^ 2) / 2 * (1 - (2 * x) ^ 2 / (2 * q) ^ 2) := by
  have h0 := hq.ne'
  have hx : (2 * x) ^ 2 = 4 * (q ^ 2 - 1) := by rw [← h]; ring
  rw [hx, h]
  field_simp <;> ring
theorem erD (x q : ℝ) (hq : 0 < q) (h : 1 + x ^ 2 = q ^ 2) :
    (0 : ℝ) = 0 * 0 / (1 + x ^ 2) - 0 ^ 2 * (2 * x) / (2 * (1 + x ^ 2) ^ 2) + 2 * x / 2 * (1 - (2 * x) ^ 2 / (2 * q) ^ 2)
      - (1 + x ^ 2) * (2 * x) * 2 / (2 * q) ^ 2 + (1 + x ^ 2) * (2 * x) ^ 2 * (2 * x / q) / (2 * q) ^ 3 := by
  have h0 := hq.ne'
  have hx : (2 * x) ^ 2 = 4 * (q ^ 2 - 1) := by rw [← h]; ring
  rw [hx, h]
  have e1 : 2 * x / 2 * (1 - 4 * (q ^ 2 - 1) / (2 * q) ^ 2) = x / q ^ 2 := by field_simp <;> ring
  have e2 : q ^ 2 * (2 * x) * 2 / (2 * q) ^ 2 = x := by field_simp <;> ring
  have e3 : q ^ 2 * (4 * (q ^ 2 - 1)) * (2 * x / q) / (2 * q) ^ 3 = x - x / q ^ 2 := by field_simp <;> ring
  rw [e1, e2, e3]
  ring

/-! JT：半球（z について積分した φ ∈ [0, 2π]）、R = 2 -/
theorem jtR : ∫ _ : ℝ, (2 : ℝ) ∂(MeasureTheory.volume.restrict (Set.Icc 0 (2 * Real.pi))) = 4 * Real.pi := by
  rw [MeasureTheory.integral_const, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring
theorem jtd : HasDerivAt (fun W : ℝ => W * (1 - W ^ 2)) 1 0 :=
  ((hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1)).congr_deriv (by norm_num)

/-! 弦の作用のエントロピー関数の臨界点 -/
def EOM (p q v1 v2 e w : ℝ) : Prop :=
  HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 x w) 0 e
    ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q x v2 e w) 0 v1
    ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 x e w) 0 v2
    ∧ HasDerivAt (fun x => CFT.StringAttractor.entropyD p q v1 v2 e x) 0 w
theorem eom1 : EOM 1 1 2 2 1 1 :=
  (CFT.attractor_entropy_assembly EOM (fun _ _ _ _ _ _ _ _ _ => Iff.rfl) 1 1 2 2 1 1 one_pos one_pos two_pos two_pos one_pos
    _ rfl).1.2 ⟨by norm_num, by norm_num, rfl, by norm_num⟩

/-! 首の質量の関数（一定） -/
theorem massD : Differentiable ℝ (CFT.XV12XV13XV15Bridges.massFunction (fun _ => 1) (fun _ => 0) (fun _ => 1) fun _ => 0) := by
  show Differentiable ℝ (fun _ : ℝ => (0 : ℝ) ^ 2 / (2 * 1) + 1 / 2 * (1 - 0 ^ 2 / 1 ^ 2))
  exact differentiable_const _
theorem massd (x : ℝ) : deriv (CFT.XV12XV13XV15Bridges.massFunction (fun _ => 1) (fun _ => 0) (fun _ => 1) fun _ => 0) x
    = 0 / 1 * CFT.XV12CanonicalMass.matterHamiltonianJet 1 1 0 0 0 1 + 0 / (1 * 1) * (0 * 0) := by
  show deriv (fun _ : ℝ => (0 : ℝ) ^ 2 / (2 * 1) + 1 / 2 * (1 - 0 ^ 2 / 1 ^ 2)) x = _
  rw [deriv_const]
  norm_num

/-! ### 例 -/

theorem nv_SelfDualPhaseClassification_xii3_friedmann_iff_selfdual : hyp% CFT.SelfDualPhaseClassification.xii3_friedmann_iff_selfdual := by
  nonvac_split
  · exact ⟨1, 3 / (8 * Real.pi), 1, 0, one_pos, one_ne_zero, frE, trivial⟩

theorem nv_SelfDualPhaseClassification_xii4_extrinsic_evolution_sign : hyp% CFT.SelfDualPhaseClassification.xii4_extrinsic_evolution_sign := by
  nonvac_split
  · exact ⟨1, 1 / 2, one_pos, tc _ (by norm_num) (by norm_num), th _ (by norm_num) (by norm_num), by norm_num, trivial⟩
  · exact ⟨1, -(1 / 2), one_pos, tc _ (by norm_num) (by norm_num), th _ (by norm_num) (by norm_num), by norm_num, trivial⟩

theorem nv_SliceInterval_flat_interval : hyp% CFT.SliceInterval.flat_interval := by
  nonvac_split
  · exact ⟨0, 1, fun s => s, fun _ => 1, fun s _ => hasDerivAt_id' s, fun _ _ => hasDerivAt_const _ _, 1 / 2, h12, 1 / 2, h12, trivial⟩

theorem nv_SliceInterval_s3_interval : hyp% CFT.SliceInterval.s3_interval := by
  nonvac_split
  · exact ⟨1, 0, 1, one_ne_zero, Real.sin, Real.cos, fun s _ => Real.hasDerivAt_sin s,
    fun s _ => (Real.hasDerivAt_cos s).congr_deriv (by ring), 1 / 2, h12, 1 / 2, h12, trivial⟩

theorem nv_TolmanEhrenfest_neck_tolman_existence_uniqueness : hyp% CFT.TolmanEhrenfest.neck_tolman_existence_uniqueness := by
  nonvac_split
  · exact ⟨1, 1, -1, 1, fun y => 1 / Real.cosh (y / 1), fun y => -(1 * Real.sinh (y / 1) / (1 * Real.cosh (y / 1) ^ 2)), one_ne_zero, one_ne_zero,
    ⟨by norm_num, by norm_num⟩, fun x _ => (CFT.TolmanEhrenfest.neck_temperature_existence 1 1 1 x one_ne_zero).1, fun x _ => div_ne_zero one_ne_zero (Real.cosh_pos _).ne', 
    fun x _ => (CFT.TolmanEhrenfest.neck_temperature_existence 1 1 1 x one_ne_zero).2,
    0, ⟨by norm_num, by norm_num⟩, trivial⟩
  · exact ⟨1, 1, -1, 1, fun y => 1 / Real.cosh (y / 1), fun y => -(1 * Real.sinh (y / 1) / (1 * Real.cosh (y / 1) ^ 2)), one_ne_zero, one_ne_zero,
    ⟨by norm_num, by norm_num⟩, fun x _ => (CFT.TolmanEhrenfest.neck_temperature_existence 1 1 1 x one_ne_zero).1, fun x _ => div_ne_zero one_ne_zero (Real.cosh_pos _).ne', 
    fun x _ => (CFT.TolmanEhrenfest.neck_temperature_existence 1 1 1 x one_ne_zero).2,
    0, trivial⟩

theorem nv_TraceKey_trace_equation_at : hyp% CFT.TraceKey.trace_equation_at := by
  nonvac_split
  · exact ⟨1, CFT.NonemptyHandF.sO, CFT.TraceKey.ricOmega CFT.NonemptyHandF.sO (0, 1) 1, 0, 1, 1, one_pos, CFT.HypothesisType.one_lt_pi,
    CFT.HypothesisType.sin_one_pos.ne', CFT.NonemptyHandF.sO_ne _ p11,
    CFT.NonemptyHandF.sO_traceless (0, 1) p11 1 CFT.HypothesisType.sin_one_pos.ne', trivial⟩

theorem nv_VII1Assembly_magnetic_ym_thooft_assembly : hyp% CFT.VII1Assembly.magnetic_ym_thooft_assembly := by
  nonvac_split
  · exact ⟨ℚ, inferInstance, inferInstance, 1 / 2, 1, 1 / 2, by norm_num, fun _ => 0, 1, fun _ => ![0, 0, 1], ![0, 0, 1],
    by simp [CFT.Thooft.dot], trivial⟩
  · exact ⟨ℚ, inferInstance, inferInstance, 1 / 2, 1, 1 / 2, by norm_num, fun _ => 0, 1, fun _ => ![0, 0, 1], ![0, 0, 1],
    by simp [CFT.Thooft.dot], 0, 0, trivial⟩
  · exact ⟨ℚ, inferInstance, inferInstance, 1 / 2, 1, 1 / 2, by norm_num, fun _ => 0, 1, fun _ => ![0, 0, 1], ![0, 0, 1],
    by simp [CFT.Thooft.dot], 0,
    fun i => by fin_cases i <;> simp [CFT.Thooft.Dcov, CFT.Thooft.cross], 0, trivial⟩

theorem nv_XIII3EtaAssembly_xiii3_eta_component_full : hyp% CFT.XIII3EtaAssembly.xiii3_eta_component_full := by
  nonvac_split
  · exact ⟨1 / (4 * Real.pi), 1, 1, one_ne_zero, fun η => 3 * ((1 * Real.cos η) ^ 2 + (-(1 * Real.sin η)) ^ 2), fun _ => 3 / (2 * 1 ^ 2),
    fun u => (1 / Real.sin u) ^ 2 + (-(1 * Real.cos u) / Real.sin u ^ 2) ^ 2, fun u => 1 / (2 * 1 ^ 2 * Real.sin u ^ 4),
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, 0, trivial⟩
  · exact ⟨1 / (4 * Real.pi), 1, 1, one_ne_zero, fun η => 3 * ((1 * Real.cos η) ^ 2 + (-(1 * Real.sin η)) ^ 2), fun _ => 3 / (2 * 1 ^ 2),
    fun u => (1 / Real.sin u) ^ 2 + (-(1 * Real.cos u) / Real.sin u ^ 2) ^ 2, fun u => 1 / (2 * 1 ^ 2 * Real.sin u ^ 4),
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, 1, CFT.HypothesisType.sin_one_pos.ne', trivial⟩
  · exact ⟨1 / (4 * Real.pi), 1, 1, one_ne_zero, fun η => 3 * ((1 * Real.cos η) ^ 2 + (-(1 * Real.sin η)) ^ 2), fun _ => 3 / (2 * 1 ^ 2),
    fun u => (1 / Real.sin u) ^ 2 + (-(1 * Real.cos u) / Real.sin u ^ 2) ^ 2, fun u => 1 / (2 * 1 ^ 2 * Real.sin u ^ 4),
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, trivial⟩

theorem nv_XISignEquality_xi2_extremal_mass_sign_classification : hyp% CFT.XISignEquality.xi2_extremal_mass_sign_classification := by
  nonvac_split
  · exact ⟨√(1 / 2), -1 / 10, 1, one_pos, Real.sqrt_pos.2 (by norm_num), by rw [Real.sq_sqrt (by norm_num)]; norm_num, by norm_num, trivial⟩

theorem nv_XISignEquality_xi4_bf_bound_equality_minimizer : hyp% CFT.XISignEquality.xi4_bf_bound_equality_minimizer := by
  nonvac_split
  · exact ⟨1, √(3 / 4), 1, 1, 2, by rw [one_mul, Real.sq_sqrt (by norm_num)]; norm_num, by norm_num, one_pos, by linarith [Real.pi_gt_three],
    fun u => (u - 1) * (u - 2), fun u => 2 * u - 3, dh, (continuous_const.mul continuous_id).sub continuous_const,
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const), by norm_num, by norm_num, trivial⟩

theorem nv_XISignEquality_xi4_potential_minimum_classification : hyp% CFT.XISignEquality.xi4_potential_minimum_classification := by
  nonvac_split
  · exact ⟨1, 1, 1, 1, one_ne_zero, one_ne_zero, by norm_num, 0, rfl, trivial⟩

theorem nv_XV12XV13XV15Bridges_xv12_deriv_massFunction_eq_of_constraints : hyp% CFT.XV12XV13XV15Bridges.xv12_deriv_massFunction_eq_of_constraints := by
  nonvac_split
  · exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 1,
    fun _ => one_ne_zero, fun _ => one_ne_zero, fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _,
    fun _ => by norm_num [CFT.XV12CanonicalMass.gravHamiltonianJet, CFT.XV12CanonicalMass.matterHamiltonianJet],
    fun _ => by norm_num [CFT.XV12CanonicalMass.momentumConstraintJet], 0, trivial⟩

theorem nv_XV12XV13XV15Bridges_xv12_massFunction_integral_eq_sub : hyp% CFT.XV12XV13XV15Bridges.xv12_massFunction_integral_eq_sub := by
  nonvac_split
  · exact ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 1, 0, 1, massD, massd,
    by beta_reduce; exact continuous_const.intervalIntegrable _ _, trivial⟩

theorem nv_XV15Headline_xv15_headline_assembly : hyp% CFT.XV15Headline.xv15_headline_assembly := by
  nonvac_split
  all_goals refine ⟨fun _ => 1, fun u => 3 - u, fun _ => -1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, 1, differentiable_const _,
    fun u => (deriv_const u _).trans (by norm_num), fun _ => by norm_num, fun _ => rfl,
    fun _ => 1 / 2, fun x => 1 + x ^ 2, fun x => 2 * x, fun _ => 2, fun x => 2 * q x, fun x => 2 * x / q x, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 1, fun _ => 0, fun x => by beta_reduce; positivity, fun x => mul_ne_zero two_ne_zero (q_pos x).ne', fun _ => by norm_num,
    fun _ => rfl, fun _ => rfl, fun x => erH x _ (q_pos x) (q_sq x), fun x => by beta_reduce; ring, differentiable_const _,
    fun x => erM x _ (q_pos x) (q_sq x), fun x => (deriv_const x _).trans (erD x _ (q_pos x) (q_sq x)),
    fun _ => 1, fun u => 1 - 1 ^ 2 / (2 * (1 + u ^ 2)), fun u => 1 + u ^ 2, fun u => 2 * u, fun _ => 1, fun _ => 1, fun u => by beta_reduce; positivity,
    differentiable_const _, fun u => (sub_add_cancel _ _).symm, fun u => (deriv_const u _).trans (by beta_reduce; ring), ?_⟩
  · exact ⟨0, trivial⟩
  · exact ⟨0, 0, trivial⟩

theorem nv_XV16Headline_xv16_headline_assembly : hyp% CFT.XV16Headline.xv16_headline_assembly := by
  nonvac_split
  · exact ⟨ℝ, inferInstance, MeasureTheory.volume.restrict (Set.Icc 0 (2 * Real.pi)), fun _ => 2, fun _ => 1, 1, 1, 0, -1, -1, 0,
    one_ne_zero, one_ne_zero, fun _ => by norm_num, by beta_reduce; exact MeasureTheory.integrable_const _,
    by beta_reduce; exact MeasureTheory.integrable_const _, by beta_reduce; exact MeasureTheory.integrable_const _, jtR, by norm_num,
    by rw [jtd.deriv], 0, trivial⟩
  · exact ⟨ℝ, inferInstance, MeasureTheory.volume.restrict (Set.Icc 0 (2 * Real.pi)), fun _ => 2, fun _ => 1, 1, 1, 0, -1, -1, 0,
    one_ne_zero, one_ne_zero, fun _ => by norm_num, by beta_reduce; exact MeasureTheory.integrable_const _,
    by beta_reduce; exact MeasureTheory.integrable_const _, by beta_reduce; exact MeasureTheory.integrable_const _, jtR, by norm_num,
    by rw [jtd.deriv], trivial⟩

theorem nv_XV24Assembly_xv24_focusing_sign_and_equality : hyp% CFT.XV24Assembly.xv24_focusing_sign_and_equality := by
  nonvac_split
  · exact ⟨1, -1, -1, 0, 0, 1, 0, 0, 1, one_pos, one_ne_zero, by norm_num, trivial⟩

theorem nv_XV24Assembly_xv24_shape_parametrization_shear_trace : hyp% CFT.XV24Assembly.xv24_shape_parametrization_shear_trace := by
  nonvac_split
  · exact ⟨2, 1, 1, 1, 1, by norm_num, one_pos, by norm_num, trivial⟩

theorem nv_XV2526_xv25_headline_assembly : hyp% CFT.XV2526.xv25_headline_assembly := by
  nonvac_split
  · exact ⟨1, 1, 0, 0, 0, 0, 0, 0, 1, 1, one_pos, one_ne_zero, one_pos, by norm_num, trivial⟩

theorem nv_XV28Assembly_xv28_second_law_strict_iff : hyp% CFT.XV28Assembly.xv28_second_law_strict_iff := by
  nonvac_split
  · exact ⟨1, -1, -1, 1, by norm_num, by norm_num, one_pos, trivial⟩

theorem nv_XV28Headline_xv28_headline_assembly : hyp% CFT.XV28Headline.xv28_headline_assembly := by
  nonvac_split
  · exact ⟨fun x => 2 * (2 / 2) * (x - 1), 2, 2 * Real.pi, 1, -1, -1, 1, 1, 1, by norm_num, one_ne_zero, rfl, by ring, zero_le_one, by norm_num,
    by norm_num, zero_le_one, trivial⟩

theorem nv_XV9KIXV23XV29Assembly_xv23_conservation_constraint_propagation : hyp% CFT.XV9KIXV23XV29Assembly.xv23_conservation_constraint_propagation := by
  nonvac_split
  · exact ⟨1, 0, 0, 0, 0, 0, 2, 1, -2, 0, 0, 0, 1, one_ne_zero, two_ne_zero, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 
    1 / 2, -2, 1, 1 / 2, 0, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 0, 0, 0, 0, 0, 2, 1, -2, 0, 0, 0, 1, one_ne_zero, two_ne_zero, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 
    1 / 2, -2, 1, 1 / 2, 0, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _, fun _ => by norm_num, 0, trivial⟩
  · exact ⟨1, 0, 0, 0, 0, 0, 2, 1, -2, 0, 0, 0, 1, one_ne_zero, two_ne_zero, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_XV9KIXV23XV29Assembly_xv9k_ks_minisuperspace : hyp% CFT.XV9KIXV23XV29Assembly.xv9k_ks_minisuperspace := by
  nonvac_split
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, 0, 0, trivial⟩
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, fun x => x, trivial⟩
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, one_ne_zero, by norm_num, trivial⟩
  · exact ⟨1, 2, -1 / 2, 1, 1, 0, 1 / 2, 1, 1, 1, by norm_num, one_ne_zero, one_pos, by norm_num, by norm_num, 1, trivial⟩

theorem nv_attractor_entropy_assembly : hyp% CFT.attractor_entropy_assembly := by
  nonvac_split
  · exact ⟨EOM, fun _ _ _ _ _ _ _ _ _ => Iff.rfl, 1, 1, 2, 2, 1, 1, one_pos, one_pos, two_pos, two_pos, one_pos, _, rfl, trivial⟩
  · exact ⟨EOM, fun _ _ _ _ _ _ _ _ _ => Iff.rfl, 1, 1, 2, 2, 1, 1, one_pos, one_pos, two_pos, two_pos, one_pos, _, rfl, eom1, trivial⟩
  · exact ⟨EOM, fun _ _ _ _ _ _ _ _ _ => Iff.rfl, 1, 1, 2, 2, 1, 1, one_pos, one_pos, two_pos, two_pos, one_pos, _, rfl, eom1, 1, one_pos, trivial⟩
  · exact ⟨EOM, fun _ _ _ _ _ _ _ _ _ => Iff.rfl, 1, 1, 2, 2, 1, 1, one_pos, one_pos, two_pos, two_pos, one_pos, _, rfl, 1, 1, 1, 1, one_pos, one_pos, one_pos, trivial⟩

end CFT.NonemptyTextHandD
