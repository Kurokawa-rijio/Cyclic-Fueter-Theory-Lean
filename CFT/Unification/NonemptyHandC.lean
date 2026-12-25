import CFT.Foundations.ClaimAssembly
import CFT.Foundations.GaugeConnectionSU2LeviCivita
import CFT.Foundations.HeadlineAssemblyClock
import CFT.Foundations.HypothesisType
import CFT.Foundations.SmoothFunctionDerivations
import CFT.Foundations.SpecialRelativityLaws
import CFT.Foundations.TrigFunctionField
import CFT.Geometry.StrongClaimRangeAssembly
import CFT.Junction.RealFunctionClosings
import CFT.Junction.RootJunctionJump
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Quantum.CapLinearizedEquations
import CFT.Quantum.EntropyTemperatureMagneticAction
import CFT.Quantum.JTFromReduction
import CFT.Quantum.JuttnerMaxwell
import CFT.Quantum.MagneticCanonicalWeights
import CFT.Quantum.MagneticChargeThermo
import CFT.Quantum.MagneticPhaseSelection
import CFT.Quantum.NeckDensityPhaseDegreeAssembly
import CFT.Quantum.NeckGeometricOptics
import CFT.Quantum.NeckOpticsRays
import CFT.Quantum.NeckWModeDimensionAssembly
import CFT.Quantum.ReducedNeckAssembly
import CFT.Quantum.TolmanEhrenfestDerivation
import CFT.Quantum.TwistDiracReduction
import CFT.Quantum.TwistDumbbellExample
import CFT.Quantum.TwistZeroModes
import CFT.Quantum.TwistZeroModesGlobal
import CFT.Spherical.FourDimensionalMatch
import CFT.Unification.BridgeNeckTemperature
import CFT.Unification.BridgeTwistDirac
import CFT.Unification.ClaimAssemblyX
import CFT.Unification.ClaimAssemblyX10B13
import CFT.Unification.ColorChargeAssembly
import CFT.Unification.MaxwellFromAction
import CFT.Unification.MaxwellGaussAmpereSmooth
import CFT.Unification.MaxwellStressConservationSmooth
import CFT.Unification.NoetherWkbNeck
import CFT.Unification.PerfectFluidSmooth
import CFT.Unification.RelativisticFluidMHD
import CFT.Unification.SphereConformalCurvature
import CFT.Unification.SphereHarmonics
import CFT.Unification.SphereShapeCurvatureHeadline
import CFT.Unification.SphereShapeHeadline
import CFT.Unification.SphereShapeVariation

/-!
# 台帳の「完」の定理の仮定をみたす例（IX・X、手で選んだ値）
-/

namespace CFT.NonemptyHandC

set_option maxHeartbeats 0

/-! ### 共通の部品 -/

/-- E_j の有理関数の体（定義） -/
abbrev K := FractionRing CFT.TrigField.P

theorem dWpot : (-1 : ℝ) = -deriv (fun W : ℝ => W * (1 - W ^ 2)) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).mul ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1)
  have h2 : deriv (fun W : ℝ => W * (1 - W ^ 2)) 0 = _ := h.deriv
  rw [h2]; norm_num

theorem mg1 : 4 * Real.pi * (49 / 120) * ((1 / 5 - (1 / 7) ^ 2 / (1 / 5)) / (4 * Real.pi * (1 / 5) ^ 2)) = 1 := by
  have := Real.pi_ne_zero
  field_simp <;> ring
theorem mg2 : (1 / 5 - (1 / 7) ^ 2 / (1 / 5)) / (4 * Real.pi * (1 / 5) ^ 2)
    = (1 / 3 - (1 / 7) ^ 2 / (1 / 3)) / (4 * Real.pi * (1 / 3) ^ 2) := by
  have := Real.pi_pos
  rw [div_eq_div_iff (by positivity) (by positivity)]; ring

theorem qt : 6 * √3 * Real.pi * 1 * (1 / 100) < 1 := by
  have h : √3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have h2 : √3 * Real.pi < 2 * 4 := mul_lt_mul'' h Real.pi_lt_four (Real.sqrt_nonneg 3) Real.pi_pos.le
  nlinarith

theorem flowP : CFT.PhaseSelection.Flow 1 fun _ => 1 := by
  intro t _; nvc
theorem flowM : CFT.PhaseSelection.Flow 1 fun _ => -1 := by
  intro t _; nvc
theorem flowZ : CFT.PhaseSelection.Flow 1 fun _ => 0 := by
  intro t _; nvc

theorem jet (c x : ℝ) : CFT.NeckOptics.Jet2 (fun _ => c) (fun _ => 0) 0 x :=
  ⟨Filter.Eventually.of_forall fun _ => hasDerivAt_const _ _, hasDerivAt_const _ _⟩
theorem ray0 : CFT.NeckOptics.IsRay 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) Set.univ := by
  intro y _
  refine ⟨by simp, ?_, ?_⟩ <;>
    (simp [CFT.NeckOptics.ham, CFT.NeckOptics.ip, CFT.NeckOptics.dT, CFT.NeckOptics.dZ, CFT.NeckOptics.Sw]
     try exact hasDerivAt_const _ _)

/-- S³ の上の点と接ベクトル（定義） -/
noncomputable def om : CFT.SphereVar.V 4 := EuclideanSpace.single 0 1
noncomputable def v1 : CFT.SphereVar.V 4 := EuclideanSpace.single 1 1
theorem om1 : ‖om‖ = 1 := by simp [om]
noncomputable def onb : OrthonormalBasis (Fin 3) ℝ ↥(Submodule.span ℝ {om})ᗮ :=
  (stdOrthonormalBasis ℝ ↥(Submodule.span ℝ {om})ᗮ).reindex (finCongr (CFT.SphereVar.finrank_perp om1))
theorem ip0 : CFT.SphereVar.ip om v1 = 0 := by simp [CFT.SphereVar.ip, om, v1]
/-- 1 次の調和多項式 x₀（定義） -/
noncomputable def f1 : CFT.SphereVar.V 4 → ℝ := CFT.SphereVar.ip om
theorem h1 : CFT.SphereVar.Harm 1 f1 := (CFT.SphereVar.harm1_iff f1).2 ⟨om, rfl⟩
theorem f1c : ContDiff ℝ 3 f1 := (innerSL ℝ om).contDiff
theorem f1om : f1 om ≠ 0 := by
  have : f1 om = ‖om‖ ^ 2 := real_inner_self_eq_norm_sq om
  rw [this, om1]; norm_num
/-- 対称で跡 0 の行列（定義） -/
def sA : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
theorem sA_sym : sA.transpose = sA := by ext i j; fin_cases i <;> fin_cases j <;> simp [sA]
theorem sA_tr : sA.trace = 0 := by simp [sA, Matrix.trace, Fin.sum_univ_four]
/-- S⁹ の上の 2 次の調和多項式 x₀x₁（定義） -/
def tA : Matrix (Fin 10) (Fin 10) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
theorem tA_tr : tA.trace = 0 :=
  Finset.sum_eq_zero fun i _ => if_neg (by rintro ⟨h, h'⟩; rw [h] at h'; exact absurd h' (by decide))
noncomputable def fq : CFT.SphereVar.V 10 → ℝ := CFT.SphereVar.quad tA
theorem fq_mem : fq ∈ CFT.SphereVar.harm2 10 := (CFT.SphereVar.mem_harm2 fq).2 (CFT.SphereVar.harm_quad tA_tr)

theorem mF : ContDiffOn ℝ 2 (CFT.CapLinear.modeF 1 1 1) CFT.CapLinear.capDom := by
  obtain ⟨h1, -, -⟩ := CFT.CapLinear.mode_partials 1 1 1
  exact h1.contDiffOn
theorem mW : ContDiffOn ℝ 2 (CFT.CapLinear.modeW 1 1) CFT.CapLinear.capDom := by
  obtain ⟨-, h2, -⟩ := CFT.CapLinear.mode_partials 1 1 1
  exact h2.contDiffOn
theorem cdom : ((0, 1) : ℝ × ℝ) ∈ CFT.CapLinear.capDom :=
  ⟨⟨by linarith [Real.pi_pos], by positivity⟩, one_pos, CFT.HypothesisType.one_lt_pi⟩

/-- 帽子の角 χ = 2 arctan s（定義） -/
noncomputable def capPf (s : ℝ) : ℝ := 2 * Real.arctan s
theorem capI {s : ℝ} (hs : 0 < s) : capPf s ∈ Set.Ioo 0 Real.pi := by
  have h1 : 0 < Real.arctan s := by
    have := Real.arctan_strictMono hs
    rwa [Real.arctan_zero] at this
  have h2 := Real.arctan_lt_pi_div_two s
  exact ⟨by unfold capPf; linarith, by unfold capPf; linarith⟩
theorem capR {s : ℝ} (hs : 0 < s) : Real.sin (capPf s) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (capI hs).1 (capI hs).2).ne'
theorem capP {s : ℝ} (hs : 0 < s) : HasDerivAt capPf (Real.sin (capPf s) / s) s := by
  have h : Real.sin (capPf s) / s = 2 * (1 / (1 + s ^ 2)) := by
    have hp : 0 < 1 + s ^ 2 := by positivity
    have hq : √(1 + s ^ 2) * √(1 + s ^ 2) = 1 + s ^ 2 := Real.mul_self_sqrt hp.le
    have hr := (Real.sqrt_pos.mpr hp).ne'
    unfold capPf
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    rw [show 2 * (s / √(1 + s ^ 2)) * (1 / √(1 + s ^ 2)) = 2 * s / (√(1 + s ^ 2) * √(1 + s ^ 2)) by field_simp, hq]
    field_simp <;> ring
  rw [h]
  exact (Real.hasDerivAt_arctan s).const_mul 2
theorem capS (ρ : ℝ) (h : ρ ∈ Set.Ioo 0 Real.pi) : ∃ s, 0 < s ∧ capPf s = ρ := by
  refine ⟨Real.tan (ρ / 2), Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.1]) (by linarith [h.2]), ?_⟩
  unfold capPf
  rw [Real.arctan_tan (by linarith [h.1, Real.pi_pos]) (by linarith [h.2])]; ring
theorem nrp : 0 < CFT.TwistDirac.nr ![1, 0, 0] := by
  unfold CFT.TwistDirac.nr
  exact Real.sqrt_pos.mpr (by norm_num [CFT.FrameDirac.rr])

/-! ### 例 -/

theorem nv_S2M_full_4d_iff_alpha : hyp% CFT.S2M.full_4d_iff_alpha := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, by simp, by simp, by simp, by simp, trivial⟩

theorem nv_S2M_palais_free : hyp% CFT.S2M.palais_free := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, by simp, by simp, by simp, by simp, one_ne_zero, trivial⟩

theorem nv_JT_reduction_identity : hyp% CFT.JT.reduction_identity := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 1, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, CFT.TrigField.neck_sphD K, trivial⟩

theorem nv_ReducedNeckAssembly_spherical_reduction_density : hyp% CFT.ReducedNeckAssembly.spherical_reduction_density := by
  haveI := CFT.TrigField.charZeroK K
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 1, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, 1, 2, 1, CFT.TrigField.neck_sphD K, one_ne_zero, one_ne_zero, two_ne_zero, by norm_num, trivial⟩

theorem nv_SmoothBridge_maxwell_gauss_ampere_smooth : hyp% CFT.SmoothBridge.maxwell_gauss_ampere_smooth := by
  exact ⟨0, 0, fun ν => by simp [CFT.MaxwellCommRing.FuC, CFT.MaxwellCommRing.FC], trivial⟩

theorem nv_SmoothBridge_stress_conserved_smooth : hyp% CFT.SmoothBridge.stress_conserved_smooth := by
  exact ⟨0, fun α => by simp [CFT.MaxwellCommRing.FC], 0, trivial⟩

theorem nv_SpecialRel_mass_shell : hyp% CFT.SpecialRel.mass_shell := by
  exact ⟨ℝ, inferInstance, 1, 5 / 4, 3 / 4, 0, 0, by norm_num, trivial⟩

theorem nv_Classical_mass_shell : hyp% CFT.Classical.mass_shell := by
  exact ⟨1, 5 / 4, 3 / 4, 0, 0, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_JT_neck_exact : hyp% CFT.JT.neck_exact := by
  exact ⟨1, 1, -2, by norm_num, by norm_num, by norm_num [CFT.JT.U], by norm_num, trivial⟩

theorem nv_ThermoAssembly_ground_entropy_from_area_law : hyp% CFT.ThermoAssembly.ground_entropy_from_area_law := by
  have hp := Real.pi_ne_zero
  exact ⟨1 / Real.pi, 2, 1, Real.pi / 2, 4 * Real.pi, by positivity, by positivity, by norm_num, by field_simp <;> ring,
    by field_simp, by field_simp <;> ring, trivial⟩

theorem nv_NeckWModeAssembly_neck_w_mode_mass_dimension : hyp% CFT.NeckWModeAssembly.neck_w_mode_mass_dimension := by
  nonvac_split
  · exact ⟨-1, 1, -1, by norm_num, by rw [dWpot], trivial⟩
  · exact ⟨-1, 1, -1, by norm_num, by rw [dWpot], 1, trivial⟩
  · exact ⟨-1, 1, -1, by norm_num, by rw [dWpot], 1, by norm_num, trivial⟩

theorem nv_Fluid_fluid_euler : hyp% CFT.Fluid.fluid_euler := by
  exact ⟨ℝ, inferInstance, fun _ => 0, inferInstance, 1, 1, ![1, 0, 0, 0], by intro ν; fin_cases ν <;> simp [CFT.Fluid.divT, Fin.sum_univ_four], by simp, 0, trivial⟩

theorem nv_SmoothBridge_fluid_energy_smooth : hyp% CFT.SmoothBridge.fluid_energy_smooth := by
  exact ⟨1, 0, ![1, 0, 0, 0], by intro ν; fin_cases ν <;> simp [CFT.Fluid.divT, Fin.sum_univ_four], by simp, trivial⟩

theorem nv_SmoothBridge_fluid_euler_smooth : hyp% CFT.SmoothBridge.fluid_euler_smooth := by
  exact ⟨1, 0, ![1, 0, 0, 0], by intro ν; fin_cases ν <;> simp [CFT.Fluid.divT, Fin.sum_univ_four], by simp, 0, trivial⟩

theorem nv_SmoothBridge_kelvin_smooth : hyp% CFT.SmoothBridge.kelvin_smooth := by
  exact ⟨4, 0, 1, fun ν => by simp [CFT.Fluid.iuOm, CFT.Fluid.om], 0, 0, trivial⟩

theorem nv_SmoothBridge_flux_freezing_smooth : hyp% CFT.SmoothBridge.flux_freezing_smooth := by
  exact ⟨4, 0, 1, fun ν => by simp [CFT.Fluid.iuOm, CFT.Fluid.om], 0, 0, trivial⟩

theorem nv_FixThermo_magnetic_action : hyp% CFT.FixThermo.magnetic_action := by
  exact ⟨4 * Real.pi * (49 / 120), 1 / 5, 1 / 7, by norm_num, mg1, trivial⟩

theorem nv_ThermoAssembly_magnetic_euclidean_action : hyp% CFT.ThermoAssembly.magnetic_euclidean_action := by
  exact ⟨4 * Real.pi * (49 / 120), 1 / 5, 1 / 7, by norm_num, mg1, trivial⟩

theorem nv_MagneticCanonical_magnetic_action_eq_beta_free_energy : hyp% CFT.MagneticCanonical.magnetic_action_eq_beta_free_energy := by
  exact ⟨4 * Real.pi * (49 / 120), 1 / 5, 1 / 7, by norm_num, mg1, trivial⟩

theorem nv_Thermo_tolman : hyp% CFT.Thermo.tolman := by
  exact ⟨1, 1, 1, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_TolmanEhrenfest_neck_tolman_temperature_of_conservation : hyp% CFT.TolmanEhrenfest.neck_tolman_temperature_of_conservation := by
  refine ⟨1, 1, 0, 1, fun x => (Real.cosh x)⁻¹, fun x => -Real.sinh x / Real.cosh x ^ 2,
    fun x => 4 * 1 / 3 * (Real.cosh x)⁻¹ ^ 3 * (-Real.sinh x / Real.cosh x ^ 2), by norm_num, by norm_num,
    fun x _ => (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne', fun x _ => inv_ne_zero (Real.cosh_pos x).ne',
    fun x _ => rfl, fun x _ => ?_, 1 / 2, by norm_num, 1 / 3, by norm_num, trivial⟩
  have h := (Real.cosh_pos x).ne'
  beta_reduce
  rw [div_one]
  field_simp <;> ring

theorem nv_Juttner_ix27_headline : hyp% CFT.Juttner.ix27_headline := by
  nonvac_split
  · exact ⟨1, by norm_num, 0, fun _ => 1, 1, MeasureTheory.aestronglyMeasurable_const, by intro q; simp, trivial⟩

theorem nv_Assembly_fdt_coth : hyp% CFT.Assembly.fdt_coth := by
  have h1 : CFT.FixThermo.hω ![0, 1] 1 (fun _ _ => 1) 1 = 1 := by
    norm_num [CFT.FixThermo.hω, Fin.sum_univ_two]
  have h2 : CFT.FixThermo.gω ![0, 1] 1 (fun _ _ => 1) 1 = Real.exp (-1) := by
    norm_num [CFT.FixThermo.gω, Fin.sum_univ_two]
  have h3 : Real.exp (-1) < 1 := (Real.exp_strictMono (show (-1 : ℝ) < 0 by norm_num)).trans_eq Real.exp_zero
  exact ⟨2, ![0, 1], 1, fun _ _ => 1, 1, by rw [h1, h2]; exact (sub_pos.mpr h3).ne',
    (Real.sinh_pos_iff.mpr (by norm_num)).ne', by rw [h1]; exact one_ne_zero,
    by rw [one_mul]; exact (sub_pos.mpr h3).ne', trivial⟩

theorem nv_FixThermo_small_branch_preferred : hyp% CFT.FixThermo.small_branch_preferred := by
  exact ⟨1 / 5, 1 / 3, 1 / 7, by norm_num, by norm_num, by norm_num, mg2, trivial⟩

theorem nv_IXAssembly_ix33_small_branch_preferred_and_stable : hyp% CFT.IXAssembly.ix33_small_branch_preferred_and_stable := by
  exact ⟨1 / 5, 1 / 3, 1 / 7, by norm_num, by norm_num, by norm_num, mg2, trivial⟩

theorem nv_MagneticCanonical_ix33_canonical_and_condensation : hyp% CFT.MagneticCanonical.ix33_canonical_and_condensation := by
  nonvac_split
  · exact ⟨1 / 5, 1 / 3, 1 / 7, 4 * Real.pi * (49 / 120), 1, by norm_num, by norm_num, by norm_num, mg2, by positivity, mg1, by norm_num, trivial⟩
  · exact ⟨1 / 5, 1 / 3, 1 / 7, 4 * Real.pi * (49 / 120), 1, by norm_num, by norm_num, by norm_num, mg2, by positivity, mg1, by norm_num, 1, trivial⟩
  · exact ⟨1 / 5, 1 / 3, 1 / 7, 4 * Real.pi * (49 / 120), 1, by norm_num, by norm_num, by norm_num, mg2, by positivity, mg1, by norm_num, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem nv_PhaseSelection_ix33_headline : hyp% CFT.PhaseSelection.ix33_headline := by
  nonvac_split
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, 1, 1, 0, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, by norm_num, 1, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, by norm_num, fun _ => 1, flowP, 1, by norm_num, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, by norm_num, fun _ => 1, flowP, by norm_num, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, by norm_num, fun _ => -1, flowM, by norm_num, trivial⟩
  · exact ⟨1, 1 / 100, by norm_num, by norm_num, qt, 1, by norm_num, fun _ => 0, flowZ, rfl, 1, by norm_num, trivial⟩

theorem nv_NeckOptics_x2_full : hyp% CFT.NeckOptics.x2_full := by
  nonvac_split
  · exact ⟨1, one_pos, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0, 0, by simp, jet 1 0, jet 0 0, jet 1 0, jet 0 0, 1, trivial⟩
  · exact ⟨1, one_pos, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0, 0, by simp, jet 1 0, jet 0 0, jet 1 0, jet 0 0, trivial⟩
  · exact ⟨1, one_pos, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0, 0, by simp, jet 1 0, jet 0 0, jet 1 0, jet 0 0, one_ne_zero, trivial⟩
  · exact ⟨1, one_pos, 1, by norm_num, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, fun _ => 0, fun _ => 0, Set.univ, isOpen_univ, ray0, 0, Set.mem_univ _, trivial⟩

theorem nv_NeckOptics_wkb_expansion : hyp% CFT.NeckOptics.wkb_expansion := by
  exact ⟨1, 1, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0, 0, by simp, jet 1 0, jet 0 0, jet 1 0, jet 0 0, trivial⟩

theorem nv_NeckOptics_wkb_iff : hyp% CFT.NeckOptics.wkb_iff := by
  exact ⟨1, fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, 0, 0, 0, 0, 0, 0, by simp, jet 1 0, jet 0 0, jet 1 0, jet 0 0, one_ne_zero, trivial⟩

theorem nv_NeckOptics_ray_laws : hyp% CFT.NeckOptics.ray_laws := by
  exact ⟨1, 1, one_ne_zero, by norm_num, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, fun _ => 0, fun _ => 0, Set.univ, isOpen_univ, ray0, 0, Set.mem_univ _, trivial⟩

theorem nv_GaugeConnectionSU2LC_gauge_field_connection_su2_levi_civita : hyp% CFT.GaugeConnectionSU2LC.gauge_field_connection_su2_levi_civita := by
  nonvac_split
  · exact ⟨Fin 2, 2, 0, 0, by simp, by simp, by simp, 1, by simp, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp,
      0, 0, by simp, by simp, 0, 0, 0, 0, 1, 1, 0, 0, by simp, by simp, trivial⟩
  · exact ⟨Fin 2, 2, 0, 0, by simp, by simp, by simp, 1, by simp, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp,
      0, 0, by simp, by simp, 0, 0, 0, 0, 1, 1, 0, 0, by simp, by simp, 0, 0, 0, trivial⟩
  · exact ⟨Fin 2, 2, 0, 0, by simp, by simp, by simp, 1, by simp, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp,
      0, 0, by simp, by simp, 0, 0, 0, 0, 1, 1, 0, 0, by simp, by simp, 0, 0, 0, 0, trivial⟩
  · exact ⟨Fin 2, 2, 0, 0, by simp, by simp, by simp, 1, by simp, 0, 0, by simp, by simp, by simp, by simp, by simp, by simp,
      0, 0, by simp, by simp, 0, 0, 0, 0, 1, 1, 0, 0, by simp, by simp, 0, 0, trivial⟩

theorem nv_FixUnify_cap_ms_mass : hyp% CFT.FixUnify.cap_ms_mass := by
  have hp := Real.pi_ne_zero
  exact ⟨1, 0, 3 / (8 * Real.pi), 1, by field_simp, trivial⟩

theorem nv_FixUnify_witten_Ftr : hyp% CFT.FixUnify.witten_Ftr := by
  exact ⟨Fin 2, inferInstance, 1, 1, 1, 1, 0, trivial⟩

theorem nv_FixUnify_color_charge_vanishes : hyp% CFT.FixUnify.color_charge_vanishes := by
  exact ⟨Fin 2, inferInstance, 1, 1, trivial⟩

theorem nv_ClaimAssemblyX_color_charge_jump_zero : hyp% CFT.ClaimAssemblyX.color_charge_jump_zero := by
  exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, by norm_num, trivial⟩

theorem nv_ColorChargeAssembly_color_charge_conserved_at_junction : hyp% CFT.ColorChargeAssembly.color_charge_conserved_at_junction := by
  nonvac_split
  · exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, 1, 1, 1, 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, 0,
      0, 0, 0, 0, by simp, by simp, by simp, by simp, by nvc, by nvc, by nvc, by nvc, 0, 0, 1, 1, by simp, by simp, trivial⟩
  · exact ⟨Fin 2, Fin 2, inferInstance, inferInstance, 1, 1, 1, 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, 0,
      0, 0, 0, 0, by simp, by simp, by simp, by simp, by nvc, by nvc, by nvc, by nvc, 0, 0, 1, 1, by simp, by simp, 0, trivial⟩

theorem nv_RR_rr_ms_constraint : hyp% CFT.RR.rr_ms_constraint := by
  have hp := Real.pi_ne_zero
  exact ⟨1, 1, 0, -1, 6 / (16 * Real.pi), by norm_num, by norm_num, by field_simp <;> ring, trivial⟩

theorem nv_ClaimAssemblyX_closed_density_total_zero : hyp% CFT.ClaimAssemblyX.closed_density_total_zero := by
  have hp := Real.pi_ne_zero
  refine ⟨Real.sin, Real.cos, fun x => -Real.sin x, fun _ => 6 / (16 * Real.pi), 1, Real.pi, Real.hasDerivAt_sin,
    Real.hasDerivAt_cos, by fun_prop, Real.sin_zero, Real.sin_pi, one_ne_zero, fun x hx => ?_, fun x hx => ?_, trivial⟩
  · have h : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by have := Real.sin_sq_add_cos_sq x; linarith
    rw [h]
    field_simp <;> ring
  · have h : 1 - Real.cos x * Real.cos x = 0 := by
      have := Real.sin_sq_add_cos_sq x
      rw [hx] at this; nlinarith
    rw [h, mul_zero]

theorem nv_Assembly_x9_common_gaussian_clock : hyp% CFT.Assembly.x9_common_gaussian_clock := by
  exact ⟨1, 0, 0, 0, 0, Real.pi / 2, 0, 0, 0, one_pos, by simp, by simp, by simp, by simp, by simp, by simp, trivial⟩

theorem nv_SphereVar_x10b_curvature_headline : hyp% CFT.SphereVar.x10b_curvature_headline := by
  obtain ⟨b, hb⟩ := CFT.SphereVar.exists_frame om1
  nonvac_split
  · exact ⟨3, le_rfl, om, b, hb, trivial⟩
  · exact ⟨3, le_rfl, fun _ => 1, contDiff_const, fun _ _ => one_pos, om, b, hb, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, om, v1, v1, om1, ip0, ip0, 1, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, om, v1, v1, om1, ip0, ip0, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, 1, om, b, 0, 0, 0, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, le_rfl, trivial⟩

theorem nv_SphereVar_x10b_curvature_S9 : hyp% CFT.SphereVar.x10b_curvature_S9 := by
  nonvac_split
  · exact ⟨fq, fq_mem, trivial⟩
  · exact ⟨fq, fq_mem, 1, trivial⟩

theorem nv_SphereVar_x10b_headline : hyp% CFT.SphereVar.x10b_headline := by
  obtain ⟨b, hb⟩ := CFT.SphereVar.exists_frame om1
  nonvac_split
  · exact ⟨3, le_rfl, 1, f1, h1, om, v1, v1, om1, ip0, ip0, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, om, v1, v1, om1, ip0, ip0, 1, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, om, om1, onb, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, 1, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, 1, le_rfl, trivial⟩
  · exact ⟨3, le_rfl, 1, f1, h1, 1, ⟨om, om1, f1om⟩, trivial⟩
  · exact ⟨3, le_rfl, om, om, om1, 1 / 2, by rw [om1]; norm_num, trivial⟩
  · exact ⟨3, le_rfl, om, om, om1, trivial⟩
  · exact ⟨3, le_rfl, om, om, om1, v1, v1, ip0, ip0, trivial⟩
  · exact ⟨3, le_rfl, sA, sA_sym, sA_tr, om, om1, 0, by simp, trivial⟩
  · exact ⟨3, le_rfl, sA, sA_sym, sA_tr, om, om1, trivial⟩

theorem nv_SphereVar_x10b_S9 : hyp% CFT.SphereVar.x10b_S9 := by
  nonvac_split
  · exact ⟨fq, fq_mem, 1, trivial⟩

theorem nv_SphereVar_scal_confW : hyp% CFT.SphereVar.scal_confW := by
  obtain ⟨b, hb⟩ := CFT.SphereVar.exists_frame om1
  exact ⟨3, le_rfl, fun _ => 1, om, om1, contDiffAt_const, fun _ _ => one_pos, b, hb, trivial⟩

theorem nv_SphereVar_shape_second_variation : hyp% CFT.SphereVar.shape_second_variation := by
  exact ⟨3, f1, le_rfl, 1, h1, f1c, trivial⟩

theorem nv_SphereVar_shape_second_variation_normalized : hyp% CFT.SphereVar.shape_second_variation_normalized := by
  exact ⟨3, f1, le_rfl, 1, le_rfl, h1, f1c, trivial⟩

theorem nv_SphereVar_shapeB_invariant : hyp% CFT.SphereVar.shapeB_invariant := by
  exact ⟨3, le_rfl, 1, by simp, sA, sA, ⟨sA_sym, sA_tr⟩, ⟨sA_sym, sA_tr⟩, trivial⟩

theorem nv_SphereVar_Harm_eigen : hyp% CFT.SphereVar.Harm.eigen := by
  exact ⟨4, 1, f1, h1, om, trivial⟩

theorem nv_ClaimAssemblyX10B13_cap_linear_integrability_chi_ode : hyp% CFT.ClaimAssemblyX10B13.cap_linear_integrability_chi_ode := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, fun _ => 0, fun _ => 0, Real.cos 1, Real.sin 1, 1, 1, 0, 0, 0, 0,
    CFT.HypothesisType.cos_one_pos.ne', CFT.HypothesisType.sin_one_pos.ne', CFT.HypothesisType.sin_one_pos.ne', rfl, rfl,
    by nvc, by nvc, by nvc, by simp [CFT.RR.LinSol], by simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ), by nvc, rfl, rfl, trivial⟩

theorem nv_CapLinear_eymRes_deriv : hyp% CFT.CapLinear.eymRes_deriv := by
  exact ⟨1, one_ne_zero, CFT.CapLinear.modeF 1 1 1, CFT.CapLinear.modeW 1 1, mF, mW, 0, 1, 1, cdom, CFT.HypothesisType.sin_one_pos.ne', 0, 0, trivial⟩

theorem nv_CapLinear_equations_of_linear : hyp% CFT.CapLinear.equations_of_linear := by
  exact ⟨1, one_ne_zero, CFT.CapLinear.modeF 1 1 1, CFT.CapLinear.modeW 1 1, mF, mW, (CFT.CapLinear.x11_headline 1 one_ne_zero).1 1 1 1, (0, 1), cdom, trivial⟩

theorem nv_CapLinear_x11_headline : hyp% CFT.CapLinear.x11_headline := by
  nonvac_split
  · exact ⟨1, one_ne_zero, CFT.CapLinear.modeF 1 1 1, CFT.CapLinear.modeW 1 1, mF, mW, (CFT.CapLinear.x11_headline 1 one_ne_zero).1 1 1 1, (0, 1), cdom, trivial⟩
  · exact ⟨1, one_ne_zero, CFT.CapLinear.modeF 1 1 1, CFT.CapLinear.modeW 1 1, mF, mW, (CFT.CapLinear.x11_headline 1 one_ne_zero).1 1 1 1, 0, 1, by linarith [Real.pi_pos], by positivity, one_pos, CFT.HypothesisType.one_lt_pi, trivial⟩

theorem nv_TwistDirac_x12_headline : hyp% CFT.TwistDirac.x12_headline := by
  nonvac_split
  · exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, ![1, 0, 0], _, 0, nrp, capR nrp, capP nrp, Real.hasDerivAt_sin _, hasDerivAt_const _ _, trivial⟩
  · exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ => 1, fun _ => 1, ![1, 0, 0], 0, 0, nrp, capR nrp, capP nrp, Real.hasDerivAt_sin _, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩

theorem nv_TwistDirac_twist_dirac_singlet : hyp% CFT.TwistDirac.twist_dirac_singlet := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, ![1, 0, 0], _, 0, nrp, capR nrp, capP nrp, Real.hasDerivAt_sin _, hasDerivAt_const _ _, trivial⟩

theorem nv_TwistDirac_yukawa_zero_iff : hyp% CFT.TwistDirac.yukawa_zero_iff := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ => 1, fun _ => 1, ![1, 0, 0], _, 0, 0, nrp, capR nrp, capP nrp, Real.hasDerivAt_sin _, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩

theorem nv_TwistDirac_twist_zero_modes_iff : hyp% CFT.TwistDirac.twist_zero_modes_iff := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun x => x, 0, Real.pi, fun _ => 1, fun _ => 1, fun s hs => capI hs, capS, fun s hs => capP hs,
    fun ρ h => (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne', fun ρ _ => Real.hasDerivAt_sin ρ, fun ρ _ => hasDerivAt_id' ρ,
    fun _ _ => differentiableAt_const _, fun _ _ => differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_twist_cap_localization : hyp% CFT.TwistDirac.twist_cap_localization := by
  exact ⟨fun x => x, fun _ => 1, 0, 3, 1, 2, 1, by norm_num, by norm_num, by norm_num, fun t _ => hasDerivAt_id' t,
    fun _ _ => by norm_num, fun _ _ => by norm_num, 1 / 2, 5 / 2, by norm_num, by norm_num, trivial⟩

theorem nv_TwistDirac_Dumbbell_dumbbell_zero_modes : hyp% CFT.TwistDirac.Dumbbell.dumbbell_zero_modes := by
  nonvac_split
  · exact ⟨1, 1, by norm_num, by norm_num, fun _ => 1, fun _ => 1, fun _ _ => differentiableAt_const _, fun _ _ => differentiableAt_const _,
    1, ⟨one_pos, CFT.HypothesisType.one_lt_pi_half.le⟩, Real.pi / 2 + 1, ⟨le_rfl, by linarith [Real.pi_pos]⟩, trivial⟩

theorem nv_BridgeTwist_chi_deriv : hyp% CFT.BridgeTwist.chi_deriv := by
  exact ⟨fun _ => 1, Real.exp, fun _ => 1, 0, 0, 0, hasDerivAt_const _ _, by simpa using Real.hasDerivAt_exp 0, hasDerivAt_const _ _, one_ne_zero, (Real.exp_pos 0).ne', trivial⟩

theorem nv_BridgeThermal_accel_formula : hyp% CFT.BridgeThermal.accel_formula := by
  exact ⟨1, 1, -3, 2, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_BridgeThermal_deser_levin : hyp% CFT.BridgeThermal.deser_levin := by
  nonvac_split
  · exact ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, 1, by norm_num, trivial⟩

theorem nv_BridgeThermal_junction_tan : hyp% CFT.BridgeThermal.junction_tan := by
  have h1 : 1 < Real.cosh (1 / 1) := Real.one_lt_cosh.mpr (by norm_num)
  have h2 : 0 < 1 / Real.cosh (1 / 1) := by positivity
  have h3 : 1 / Real.cosh (1 / 1) < 1 := (div_lt_one (by positivity)).mpr h1
  exact ⟨1, 1, Real.arcsin (1 / Real.cosh (1 / 1)), one_pos, one_pos, Real.arcsin_pos.mpr h2,
    Real.arcsin_lt_pi_div_two.mpr h3, Real.sin_arcsin (by linarith) h3.le, trivial⟩

/-- 4 番目の仮定（r″ の連続性）を外した残りをみたす例 -/
theorem nv_RootJunction_no_C2_junction : hypExcept% CFT.RootJunction.no_C2_junction 4 := by
  exact ⟨1, 0, one_ne_zero, fun s => Real.cos (min s 0), fun s => if s < 0 then -Real.cos s else 0, (by fun_prop : Continuous fun s : ℝ => Real.cos (min s 0)).continuousAt, by simp, fun s hs => by simp [hs, min_eq_left hs.le],
    fun s hs => by simp [not_lt.mpr hs.le], trivial⟩

/-- 5 番目の仮定（r″ の連続性）を外した残りをみたす例 -/
theorem nv_StrongClaimRange_x14_headline_assembly : hypExcept% CFT.StrongClaimRange.x14_headline_assembly 5 := by
  nonvac_split
  · exact ⟨1, 1, one_pos, one_ne_zero, 0, fun s => Real.cos (min s 0), fun s => if s < 0 then -Real.cos s else 0, (by fun_prop : Continuous fun s : ℝ => Real.cos (min s 0)).continuousAt, by simp, fun s hs => by simp [hs, min_eq_left hs.le],
    fun s hs => by simp [not_lt.mpr hs.le], trivial⟩

end CFT.NonemptyHandC
