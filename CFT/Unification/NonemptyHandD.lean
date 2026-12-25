import CFT.Foundations.ClaimAssembly
import CFT.Foundations.ClaimReinforcement
import CFT.Foundations.ConfiningDomain
import CFT.Foundations.ConfiningSpectrum
import CFT.Foundations.HeadlineAssemblyClock
import CFT.Foundations.HeadlineAssemblySeamCylinderQuantum
import CFT.Foundations.HypothesisType
import CFT.Foundations.LorentzPolarDecomposition
import CFT.Junction.JunctionUniqueness
import CFT.Quantum.ConstantAreaData
import CFT.Quantum.DyonNeckAttractor
import CFT.Quantum.DyonYangMills
import CFT.Quantum.HiggsCapNeck
import CFT.Quantum.HiggsNeckStability
import CFT.Quantum.HiggsReduction
import CFT.Quantum.KantowskiSachsWDW
import CFT.Quantum.NeckModeEnergy
import CFT.Quantum.QuarticMaxwellStress
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.SelfDualUniform
import CFT.Quantum.TwistDiracAction
import CFT.Quantum.TwistDiracLevels
import CFT.Quantum.TwistDiracSpacetime
import CFT.Quantum.XI3MarginalTrappedAssembly
import CFT.Quantum.XI6HawkingPageLambda
import CFT.Quantum.XINeckWGCAssembly
import CFT.Spherical.CapNeckConformalAssembly
import CFT.Spherical.ClaimAssemblyXV19To28
import CFT.Spherical.ConformalFrameOmega
import CFT.Spherical.ConstantAreaSlices
import CFT.Spherical.EYMDStress
import CFT.Spherical.HiggsSupportedNeck
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.SemiclassicalThroatAssembly
import CFT.Spherical.ShapeFluctuationsAreaVolume
import CFT.Spherical.SphericalCanonicalAction
import CFT.Spherical.SphericalDiracThermoClose
import CFT.Spherical.XV19VolumeAssembly
import CFT.Spherical.XV24ShapePolarizationAssembly
import CFT.Spherical.XV28ThermoAssembly
import CFT.Unification.CanonicalQuantumFamousAssembly
import CFT.Unification.FamousEquationsCheck
import CFT.Unification.SelfDualCapAssembly
import CFT.Unification.SelfDualConnection
import CFT.Unification.WeakGravityWindow
import CFT.Unification.WgcCasimirDiracBridges

/-!
# 台帳の「完」の定理の仮定をみたす例（XI〜XV、手で選んだ値）
-/

namespace CFT.NonemptyHandD

set_option maxHeartbeats 0

/-! ### 共通の部品 -/

theorem two_lt_pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]

/-- Minkowski 計量（定義） -/
def etaM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]
theorem eta_sq : etaM * etaM = 1 := by
  rw [etaM, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Matrix.one_apply]
theorem eta_det : etaM.det < 0 := by
  rw [etaM, Matrix.det_diagonal, Fin.prod_univ_four]; simp

theorem xi3v : Real.cos (Real.pi / 4) / Real.sin (Real.pi / 4) - Real.sin (Real.pi / 4) / Real.cos (Real.pi / 4) = 0 := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; exact sub_self _

theorem hq (u : ℝ) : HasDerivAt (fun u : ℝ => (u - 1) * (2 - u)) (3 - 2 * u) u :=
  (((hasDerivAt_id' u).sub_const 1).mul ((hasDerivAt_id' u).const_sub 2)).congr_deriv (by ring)

theorem pE0 : CFT.DAlembert.pE (fun _ => 0) = fun _ => 0 := by funext p; simp [CFT.DAlembert.pE]
theorem pC0 : CFT.DAlembert.pC (fun _ => 0) = fun _ => 0 := by funext p; simp [CFT.DAlembert.pC]

theorem mk0 : CFT.EYMD.mk8 0 0 (-0) 0 0 0 0 0 = 0 := by
  rw [neg_zero]; funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
theorem KT1 : CFT.ReducedAction.KTf (fun _ => 1) = fun _ => 0 := by
  funext p; simp [CFT.ReducedAction.KTf, CFT.DAlembert.pE]
theorem Dg1 : CFT.ReducedAction.Dg (fun _ => 1) (fun _ => 1) = fun _ => 0 := by
  funext p; simp [CFT.ReducedAction.Dg, CFT.DAlembert.pC]
theorem Dg0 : CFT.ReducedAction.Dg (fun _ => 1) (fun _ => 0) = fun _ => 0 := by
  funext p; simp [CFT.ReducedAction.Dg, CFT.DAlembert.pC]

theorem g6 : 3 * Real.pi ^ 2 / (√6 * Real.pi) ^ 2 = ((0 : ℕ) : ℝ) + 1 / 2 := by
  have := Real.pi_ne_zero
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp <;> ring
theorem l23 : 3 * Real.pi / (2 * 1) / 2 * √(2 / (3 * Real.pi)) ^ 2 = ((0 : ℕ) : ℝ) + 1 / 2 := by
  have := Real.pi_pos
  rw [Real.sq_sqrt (by positivity)]
  field_simp <;> ring

theorem conf : CFT.LinearOde.Conf fun x => 1 + x ^ 2 :=
  ⟨by fun_prop, fun x => by simp, fun _ => le_rfl⟩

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

theorem nv_FixDyn_extremal_lighter : hyp% CFT.FixDyn.extremal_lighter := by
  exact ⟨5 / 4, 9 / 80, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_FixDyn_neck_shrinks : hyp% CFT.FixDyn.neck_shrinks := by
  exact ⟨5 / 4, 9 / 80, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_XIAssembly_xi2_extremal_lighter_and_neck_shrinks : hyp% CFT.XIAssembly.xi2_extremal_lighter_and_neck_shrinks := by
  exact ⟨49 / 40, 5 / 4, 9 / 80, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_QuarticMaxwell_stress_from_action : hyp% CFT.QuarticMaxwell.stress_from_action := by
  exact ⟨1, etaM, etaM, 1, 0, by simp, eta_sq, by intro i j; simp [Matrix.one_apply, eq_comm], eta_det, trivial⟩

theorem nv_XIAssembly_xi3_marginal_exactly_at_front_before_collapse : hyp% CFT.XIAssembly.xi3_marginal_exactly_at_front_before_collapse := by
  nonvac_split
  · exact ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], Real.pi / 4, by positivity, by linarith [Real.pi_pos], xi3v, trivial⟩

theorem nv_XI3Assembly_xi3_marginal_at_front_and_neck : hyp% CFT.XI3Assembly.xi3_marginal_at_front_and_neck := by
  nonvac_split
  · exact ⟨Real.pi / 4, 1, 1, by positivity, by linarith [Real.pi_pos], by norm_num, Real.pi / 4, by positivity, by linarith [Real.pi_pos], xi3v, trivial⟩

theorem nv_HiggsNeck_hardy_neck : hyp% CFT.HiggsNeck.hardy_neck := by
  exact ⟨1, 2, fun u => (u - 1) * (2 - u), fun u => 3 - 2 * u, by norm_num, by norm_num, two_lt_pi, hq, by fun_prop, by fun_prop, by norm_num, by norm_num, trivial⟩

theorem nv_HiggsNeck_no_growing_mode : hyp% CFT.HiggsNeck.no_growing_mode := by
  exact ⟨1, 2, 0, fun u => (u - 1) * (2 - u), fun u => 3 - 2 * u, by norm_num, by norm_num, two_lt_pi, by norm_num, hq, by fun_prop, by fun_prop, by norm_num, by norm_num, trivial⟩

theorem nv_XIAssembly_xi4_higgs_neck_exact_and_stable : hyp% CFT.XIAssembly.xi4_higgs_neck_exact_and_stable := by
  nonvac_split
  · exact ⟨1, 1, 1, 1, 1, 2, by norm_num, by norm_num, fun u => (u - 1) * (2 - u), fun u => 3 - 2 * u, by norm_num, by norm_num, two_lt_pi, hq, by fun_prop, by fun_prop, by norm_num, by norm_num, trivial⟩

theorem nv_HiggsConf_hardy_coercive : hyp% CFT.HiggsConf.hardy_coercive := by
  exact ⟨0, 1, 2, by norm_num, by norm_num, by norm_num, two_lt_pi, fun u => (u - 1) * (2 - u), fun u => 3 - 2 * u, fun χ _ => hq χ,
    (by fun_prop : Continuous fun u : ℝ => 3 - 2 * u).continuousOn, by norm_num, by norm_num, trivial⟩

theorem nv_HiggsConf_neck_mode_bounded : hyp% CFT.HiggsConf.neck_mode_bounded := by
  exact ⟨0, by norm_num, fun _ => 0, contDiffOn_const, 1, 2, by norm_num, by norm_num, two_lt_pi, fun η χ _ => by simp [pE0, pC0], by simp, by simp, 0, trivial⟩

theorem nv_HiggsConf_energy_conserved : hyp% CFT.HiggsConf.energy_conserved := by
  exact ⟨0, fun _ => 0, contDiffOn_const, 1, 2, by norm_num, by norm_num, two_lt_pi, fun η χ _ => by simp [pE0, pC0], by simp, by simp, 0, 1, trivial⟩

theorem nv_HiggsConf_xi4_headline : hyp% CFT.HiggsConf.xi4_headline := by
  have hp := Real.pi_ne_zero
  nonvac_split
  · exact ⟨1 / (4 * Real.pi), 1, 1, 1, 1, by norm_num, by norm_num, by field_simp, 0, Or.inl ⟨by norm_num, by norm_num⟩, 1, 2, by norm_num, by norm_num, two_lt_pi, fun _ => 0, contDiffOn_const, fun η χ _ => by simp [pE0, pC0], by simp, by simp, 0, trivial⟩
  · exact ⟨1 / (4 * Real.pi), 1, 1, 1, 1, by norm_num, by norm_num, by field_simp, 0, Or.inl ⟨by norm_num, by norm_num⟩, 1, 2, by norm_num, by norm_num, two_lt_pi, 1, fun _ => 0, fun _ => 0, by nvc, by nvc, rfl, rfl, 1, by norm_num, trivial⟩
  · exact ⟨1, 1, 1, 1, √(4 * Real.pi), by norm_num, (Real.sqrt_pos.mpr (by positivity)).ne',
      by rw [Real.sq_sqrt (by positivity)]; ring, 1, by norm_num, by norm_num, trivial⟩

theorem nv_DyonNeck_dilaton_effective_potential : hyp% CFT.DyonNeck.dilaton_effective_potential := by
  exact ⟨1, CFT.DyonNeck.pU (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun y => y) (fun _ => 0) 1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, fun y => y, fun _ => 0, 1,
    by norm_num, by norm_num, by norm_num, rfl, by simp, rfl, trivial⟩

theorem nv_DyonNeck_xi5_headline : hyp% CFT.DyonNeck.xi5_headline := by
  obtain ⟨-, -, -, h, E, φ, hh, hs, -⟩ := CFT.DyonNeck.xi5_headline 1 1 one_pos one_pos
  nonvac_split
  · exact ⟨1, 1, one_pos, one_pos, h, h, E, φ, hh, hh, hs, trivial⟩

theorem nv_XI6Lambda_xi6_phase_in_temperature : hyp% CFT.XI6Lambda.xi6_phase_in_temperature := by
  have h3 : (17 / 10 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  nonvac_split
  · exact ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨9 / 10, 1, 1, by norm_num, by norm_num, by norm_num, by rw [div_lt_iff₀ (by positivity)]; linarith,
      by norm_num, trivial⟩

theorem nv_OC_oc_higgs_vev : hyp% CFT.OC.oc_higgs_vev := by
  exact ⟨0, 1, 1, 1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_HiggsConf_higgs_reduction : hyp% CFT.HiggsConf.higgs_reduction := by
  have hp := Real.pi_ne_zero
  exact ⟨CFT.DAlembert.strip, CFT.DAlembert.isOpen_strip, fun p h => (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne', 1 / (4 * Real.pi), 1, 1, 1, 1, by norm_num,
    by field_simp, fun _ => 1, fun _ => 1, fun _ => 1, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, 0, 1, ⟨one_pos, CFT.HypothesisType.one_lt_pi⟩, trivial⟩

theorem nv_HiggsConf_cap_symmetric_iff : hyp% CFT.HiggsConf.cap_symmetric_iff := by
  have hp := Real.pi_ne_zero
  exact ⟨1 / (4 * Real.pi), 1, 1, 1, 1, by norm_num, by field_simp, 0, 1, fun _ => 1, fun _ => 0, fun _ => 0, by nvc, by nvc, contDiffOn_const, fun _ _ => one_ne_zero,
    1 / 2, 1, by norm_num, one_pos, CFT.HypothesisType.one_lt_pi, trivial⟩

theorem nv_HiggsConf_xi7_headline : hyp% CFT.HiggsConf.xi7_headline := by
  have hp := Real.pi_ne_zero
  nonvac_split
  · exact ⟨1 / (4 * Real.pi), 1, 1, 1, 1, by norm_num, by norm_num, by field_simp, CFT.DAlembert.strip, CFT.DAlembert.isOpen_strip, fun p h => h, fun _ => 1, fun _ => 1, fun _ _ => one_ne_zero, continuousOn_const, trivial⟩
  · exact ⟨1 / (4 * Real.pi), 1, 1, 1, 1, by norm_num, by norm_num, by field_simp, by unfold CFT.HiggsConf.lamC; positivity, trivial⟩

theorem nv_WGC_wgc_lambda_eq : hyp% CFT.WGC.wgc_lambda_eq := by
  exact ⟨1, one_ne_zero, √2, by norm_num, trivial⟩

theorem nv_Assembly_polar_exists_unique : hyp% CFT.Assembly.polar_exists_unique := by
  exact ⟨1, Matrix.det_one, trivial⟩

theorem nv_Polar_polar_exists : hyp% CFT.Polar.polar_exists := by
  exact ⟨1, Matrix.det_one, trivial⟩

theorem nv_Polar_polar_unique : hyp% CFT.Polar.polar_unique := by
  exact ⟨1, 1, 1, 1, by simp, by simp, by simp, by simp, Matrix.det_one, Matrix.det_one, 2, 2, by rw [Matrix.trace_one]; norm_num, by rw [Matrix.trace_one]; norm_num, by norm_num, by norm_num, rfl, trivial⟩

theorem nv_Polar_boost_from_square : hyp% CFT.Polar.boost_from_square := by
  exact ⟨1, Matrix.det_one, 2, by rw [Matrix.trace_one]; norm_num, by norm_num, trivial⟩

theorem nv_Polar_sphere_meets_hyperboloid : hyp% CFT.Polar.sphere_meets_hyperboloid := by
  exact ⟨1, by simp, by simp, Matrix.det_one, 2, by rw [Matrix.trace_one]; norm_num, by norm_num, trivial⟩

theorem nv_SelfDual4_proper_time : hyp% CFT.SelfDual4.proper_time := by
  exact ⟨fun _ => 1, fun _ => 1, fun x => x, 0, 0, hasDerivAt_id' _, hasDerivAt_const _ _, fun _ => rfl, one_ne_zero, trivial⟩

theorem nv_SelfDual_friedmann_selfdual : hyp% CFT.SelfDual.friedmann_selfdual := by
  have hp := Real.pi_ne_zero
  exact ⟨1, 3 / (8 * Real.pi), 1, 0, by field_simp, trivial⟩

theorem nv_SelfDualCapAssembly_xii3_cap_selfdual_headline : hyp% CFT.SelfDualCapAssembly.xii3_cap_selfdual_headline := by
  have hp := Real.pi_ne_zero
  nonvac_split
  · exact ⟨1 / (4 * Real.pi), 1, 1, 0, 3 / 2, 1, 0, by norm_num, by norm_num, ⟨by linarith [Real.pi_pos], by positivity⟩, by field_simp, trivial⟩
  · exact ⟨1 / (4 * Real.pi), 1, 1, 0, 3 / 2, 1, 0, by norm_num, by norm_num, ⟨by linarith [Real.pi_pos], by positivity⟩, by field_simp, by field_simp <;> ring, trivial⟩

theorem nv_Assembly_xii5_common_conformal_clock : hyp% CFT.Assembly.xii5_common_conformal_clock := by
  nonvac_split
  · exact ⟨1, Real.pi * 1 / 2, 0, Real.pi / 2, Real.pi / 2, by norm_num, rfl, by simp, by simp, by positivity,
      by linarith [Real.pi_pos], by positivity, by linarith [Real.pi_pos], trivial⟩
  · exact ⟨1, Real.pi * 1 / 2, 0, Real.pi / 2, Real.pi / 2, by norm_num, rfl, by simp, by simp, by positivity,
      by linarith [Real.pi_pos], by positivity, by linarith [Real.pi_pos], 0, by simp, trivial⟩

theorem nv_JU_ju_jump_fixed : hyp% CFT.JU.ju_jump_fixed := by
  exact ⟨0, 1, 1, one_pos, fun _ => 1 / (√2 * 1), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, by nvc, rfl, rfl, 1 / 2, by norm_num, trivial⟩

theorem nv_JU_ju_theorem_A : hyp% CFT.JU.ju_theorem_A := by
  nonvac_split
  · exact ⟨1, Real.pi * 1 / 2, 1, one_pos, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num, rfl, trivial⟩

theorem nv_CapNeckAssembly_xiii4A_full : hyp% CFT.CapNeckAssembly.xiii4A_full := by
  nonvac_split
  · exact ⟨1, Real.pi * 1 / 2, 1, 0, 1, one_pos, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num, fun _ => 1 / (√2 * 1), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, by nvc, rfl, rfl, by simp, trivial⟩
  · exact ⟨1, Real.pi * 1 / 2, 1, 0, 1, one_pos, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num, fun _ => 1 / (√2 * 1), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, by nvc, rfl, rfl, trivial⟩
  · exact ⟨1, Real.pi * 1 / 2, 1, 0, 1, one_pos, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num, fun _ => 1 / (√2 * 1), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, by nvc, rfl, rfl, 0, trivial⟩
  · exact ⟨1, Real.pi * 1 / 2, 1, 0, 1, one_pos, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num, fun _ => 1 / (√2 * 1), fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, by nvc, rfl, rfl, 1 / 2, by norm_num, trivial⟩

theorem nv_Conformal_quantized : hyp% CFT.Conformal.quantized := by
  have hp := Real.pi_ne_zero
  exact ⟨1, Real.pi, 5 / 2, hp, by norm_num, by field_simp <;> ring, trivial⟩

theorem nv_SemiclassicalThroat_semiclassical_quantization : hyp% CFT.SemiclassicalThroat.semiclassical_quantization := by
  exact ⟨1, √6 * Real.pi, √(4 * Real.pi * 1 / (√6 * Real.pi) ^ 2), 1, 1, 0, one_ne_zero, by positivity, one_ne_zero, g6,
    Real.sq_sqrt (by positivity), trivial⟩

theorem nv_Reinforce_esu_ym_on_functions : hyp% CFT.Reinforce.esu_ym_on_functions := by
  exact ⟨√2, √2, by norm_num, by rw [div_self (by positivity)]; exact CFT.HypothesisType.sin_one_pos.ne', trivial⟩

theorem nv_Assembly_headline_uniform_mode_quantization : hyp% CFT.Assembly.headline_uniform_mode_quantization := by
  nonvac_split
  · exact ⟨1, √6 * Real.pi, √(2 / (3 * Real.pi)), 1 / 2, 0, by norm_num, by positivity, l23, by rw [g6]; norm_num, by norm_num, trivial⟩
  · exact ⟨1, √6 * Real.pi, √(2 / (3 * Real.pi)), 1 / 2, 0, by norm_num, by positivity, l23, by rw [g6]; norm_num, by norm_num, 0, trivial⟩
  · exact ⟨1, √6 * Real.pi, √(2 / (3 * Real.pi)), 1 / 2, 0, by norm_num, by positivity, l23, by rw [g6]; norm_num, by norm_num, by norm_num, 1, 1, trivial⟩

theorem nv_LinearOde_confining_spectrum : hyp% CFT.LinearOde.confining_spectrum := by
  nonvac_split
  · exact ⟨fun x => 1 + x ^ 2, conf, trivial⟩

theorem nv_LinearOde_domain_symm : hyp% CFT.LinearOde.domain_symm := by
  exact ⟨fun x => 1 + x ^ 2, conf, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, continuous_const, MeasureTheory.zero_mem_ℒp', by simpa using MeasureTheory.zero_mem_ℒp',
    0, fun _ => 0, fun _ => 0, fun x => ⟨hasDerivAt_const _ _, by simpa using hasDerivAt_const x (0 : ℝ)⟩, MeasureTheory.zero_mem_ℒp', trivial⟩

theorem nv_KS_ks_hj_solves : hyp% CFT.KS.ks_hj_solves := by
  exact ⟨1, 1, 1, 4, 1, 1, by norm_num, by norm_num, trivial⟩

theorem nv_CAN_can_mass_constraint : hyp% CFT.CAN.can_mass_constraint := by
  exact ⟨1, 0, 0, 1, 0, 0, 0, 0, 1 / 2, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_FAM_fam_birkhoff_slice : hyp% CFT.FAM.fam_birkhoff_slice := by
  exact ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_CanonicalQuantumFamous_xv15_birkhoff_slice_mass_F : hyp% CFT.CanonicalQuantumFamous.xv15_birkhoff_slice_mass_F := by
  exact ⟨1, 1, 0, 1, 0, 0, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_Reinforce_hagedorn_below : hyp% CFT.Reinforce.hagedorn_below := by
  have h3 : √3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨1 / 4, by norm_num, by linarith, trivial⟩

theorem nv_Reinforce_hagedorn_above : hyp% CFT.Reinforce.hagedorn_above := by
  have h3 : (3 / 2 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨1 / 2, by linarith, by norm_num, trivial⟩

theorem nv_ClaimAssemblyXV19_xv19_static_multiplier_no_neck : hyp% CFT.ClaimAssemblyXV19.xv19_static_multiplier_no_neck := by
  exact ⟨1, 1, 2, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_XV19Assembly_xv19_volume_headline_assembly : hyp% CFT.XV19Assembly.xv19_volume_headline_assembly := by
  nonvac_split
  · exact ⟨1, 1, 1, 2, 3 / 4, one_pos, fun η => 2 * Real.pi ^ 2 * 1 ^ 3 * Real.cos η ^ 3, fun _ => rfl, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 1, 1, 2, 3 / 4, one_pos, fun η => 2 * Real.pi ^ 2 * 1 ^ 3 * Real.cos η ^ 3, fun _ => rfl, by norm_num, by norm_num, 1, one_ne_zero, trivial⟩

theorem nv_TwistDirac_action_sphere_4d : hyp% CFT.TwistDirac.action_sphere_4d := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, 0, 1, _, one_pos, capR one_pos, capP one_pos,
    Real.hasDerivAt_sin _, fun _ _ => differentiableAt_const _, fun _ _ => one_pos, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_density_sph : hyp% CFT.TwistDirac.density_sph := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, 0, ![1, 0, 0], _, nrp, capR nrp, capP nrp,
    Real.hasDerivAt_sin _, differentiableAt_const _, one_pos, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_spacetime_reduction : hyp% CFT.TwistDirac.spacetime_reduction := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, 0, ![1, 0, 0], _, nrp, capR nrp, capP nrp,
    Real.hasDerivAt_sin _, differentiableAt_const _, one_pos, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_dumbbell_mass_and_mode : hyp% CFT.TwistDirac.dumbbell_mass_and_mode := by
  nonvac_split
  · exact ⟨1, by norm_num, Real.pi / 2, ⟨le_rfl, by linarith⟩, trivial⟩
  · exact ⟨1, by norm_num, Real.pi / 2 + 1 + 1 / 2, ⟨by linarith, by linarith [Real.pi_gt_three]⟩, trivial⟩

theorem nv_Assembly_fer_ym_constraint_prop : hyp% CFT.Assembly.fer_ym_constraint_prop := by
  exact ⟨1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_ClaimAssemblyXV19_xv24_focusing_equality : hyp% CFT.ClaimAssemblyXV19.xv24_focusing_equality := by
  exact ⟨1, 0, 0, 0, 0, 0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_XV24Assembly_xv24_shape_parametrization : hyp% CFT.XV24Assembly.xv24_shape_parametrization := by
  exact ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_SF_sf_area_const_rigid : hyp% CFT.SF.sf_area_const_rigid := by
  exact ⟨1, 1, 0, 0, 0, 1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_CA_ca_constraint : hyp% CFT.CA.ca_constraint := by
  exact ⟨1, 0, 0, 1, by norm_num, by norm_num, trivial⟩

theorem nv_CA_ca_soliton : hyp% CFT.CA.ca_soliton := by
  exact ⟨√2, 3 / 4, 5 / 4, 4 / 5, 0, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_CA_ca_collapse : hyp% CFT.CA.ca_collapse := by
  exact ⟨1, 0, 0, 1, by norm_num, by norm_num, trivial⟩

theorem nv_ConstantArea_profile_data : hyp% CFT.ConstantArea.profile_data := by
  exact ⟨1, 1, one_pos, one_pos, fun _ => 0, contDiff_const, by intro s; simp [CFT.XV2526.rhs26], 0, trivial⟩

theorem nv_ConstantArea_xv26_headline : hyp% CFT.ConstantArea.xv26_headline := by
  nonvac_split
  · exact ⟨1, 1, one_pos, one_pos, fun _ => 0, 1, one_pos, differentiable_const _, by intro x; simp [CFT.XV2526.rhs26], fun _ => rfl, trivial⟩

theorem nv_ConstantArea_slice_constraint : hyp% CFT.ConstantArea.slice_constraint := by
  nonvac_split
  · exact ⟨Set.univ, isOpen_univ, 1, 1, 0, 0, one_ne_zero, fun _ => 1, fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, contDiffOn_const, Set.mem_univ _, one_pos, one_pos,
      Filter.Eventually.of_forall fun _ => rfl, Filter.Eventually.of_forall fun _ => by simp [CFT.DAlembert.pE], by simp [CFT.DAlembert.pE],
      by simp [CFT.DAlembert.pE], trivial⟩
  · exact ⟨Set.univ, isOpen_univ, 1, 1, 0, 0, one_ne_zero, fun _ => 1, fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, contDiffOn_const, Set.mem_univ _, one_pos, one_pos,
      Filter.Eventually.of_forall fun _ => rfl, Filter.Eventually.of_forall fun _ => by simp [CFT.DAlembert.pE], by simp [CFT.DAlembert.pE],
      by simp [CFT.DAlembert.pE], (by norm_num [CFT.ReducedAction.aT, KT1, Dg1, Dg0, CFT.ReducedAction.Kxf, CFT.DAlembert.pE, CFT.DAlembert.pC]), trivial⟩
  · exact ⟨Set.univ, isOpen_univ, 1, 1, 0, 0, one_ne_zero, fun _ => 1, fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, contDiffOn_const, Set.mem_univ _, one_pos, one_pos,
      Filter.Eventually.of_forall fun _ => rfl, Filter.Eventually.of_forall fun _ => by simp [CFT.DAlembert.pE], by simp [CFT.DAlembert.pE],
      by simp [CFT.DAlembert.pE], (by norm_num [CFT.ReducedAction.aH, KT1, Dg1, Dg0, CFT.ReducedAction.Kxf, CFT.DAlembert.pE, CFT.DAlembert.pC]), (by norm_num [CFT.ReducedAction.aT, KT1, Dg1, Dg0, CFT.ReducedAction.Kxf, CFT.DAlembert.pE, CFT.DAlembert.pC]), trivial⟩

theorem nv_WgcCasimirDirac_xv27_tau_coefficient_unique : hyp% CFT.WgcCasimirDirac.xv27_tau_coefficient_unique := by
  exact ⟨1 / 2, by intros; subst_vars; ring, trivial⟩

theorem nv_EYMD_weyl_alone_current : hyp% CFT.EYMD.weyl_alone_current := by
  nonvac_split
  · exact ⟨0, 0, by rw [mk0]; simp [CFT.EYMD.curD, CFT.EYMD.pairL, CFT.EYMD.inn], trivial⟩

theorem nv_SC_sc_second_law : hyp% CFT.SC.sc_second_law := by
  exact ⟨1, -1, -1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_ClaimAssemblyXV19_xv28_cone_coefficients : hyp% CFT.ClaimAssemblyXV19.xv28_cone_coefficients := by
  exact ⟨1, 1, 1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_ClaimAssemblyXV19_xv28_second_law_area : hyp% CFT.ClaimAssemblyXV19.xv28_second_law_area := by
  exact ⟨1, -1, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_XV28Assembly_xv28_thermodynamics_assembly : hyp% CFT.XV28Assembly.xv28_thermodynamics_assembly := by
  exact ⟨1, 4 * Real.pi, 1, -1, -1, 1, 1, 1, by norm_num, by norm_num, by ring, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

end CFT.NonemptyHandD
