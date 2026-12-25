import CFT.Foundations.BerryWignerConnections
import CFT.Foundations.BerryWignerCurvatureJet
import CFT.Foundations.ClaimAssembly
import CFT.Foundations.G1RealStructures
import CFT.Foundations.HeadlineAssemblyI234
import CFT.Foundations.HypothesisType
import CFT.Foundations.OneThingTwoFaces
import CFT.Foundations.QuaternionBasics
import CFT.Geometry.DiagonalClassNonexistence
import CFT.Geometry.GaussMapSinSqMass
import CFT.Geometry.HyperbolicBPSMonopoleClosed
import CFT.Junction.CapNeckGluing
import CFT.Junction.IsraelTimelikeObstructionAssembly
import CFT.Junction.NeckNoFlatAssembly
import CFT.Junction.RealFunctionJunction
import CFT.Quantum.BerryFueterGlobalGauge
import CFT.Quantum.ConformalDiracBall
import CFT.Quantum.DiracLimitPoint
import CFT.Quantum.DiracLimitPointCap
import CFT.Quantum.FoldyWouthuysenExpansion
import CFT.Quantum.FoldyWouthuysenSecond
import CFT.Quantum.FwBetaNeckAssembly
import CFT.Quantum.HemisphereDiracHeatKernel
import CFT.Quantum.NeckWDWReducedPhase
import CFT.Quantum.WignerRotationHolonomy
import CFT.Spherical.CompletionNeckDynamics
import CFT.Spherical.DumbbellShapeBasics
import CFT.Spherical.HjWkbAssembly
import CFT.Spherical.StaticDumbbellNonexistence
import CFT.Spherical.WavefrontEvolution
import CFT.Unification.ActionSpinConnection
import CFT.Unification.EYMInitialData
import CFT.Unification.SpinConnectionUnique

/-!
# 台帳の「完」の定理の仮定をみたす例（I〜V、手で選んだ値）

帽子・首・Dirac 行列・質量殻の点などを、定理の型から作った命題 `hyp% T` に入れて確かめる。
-/

namespace CFT.NonemptyHandA

/-! ### 共通の部品 -/

/-- Pauli 行列 σ_z、σ_x（定義） -/
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem szz : sz * sz = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sz]
theorem sxx : sx * sx = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx]
theorem szx : sz * sx = -(sx * sz) := by ext i j; fin_cases i <;> fin_cases j <;> simp [sz, sx]
theorem sxz : sx * sz = -(sz * sx) := by ext i j; fin_cases i <;> fin_cases j <;> simp [sz, sx]

/-- Dirac 行列 β、α₁、α₂、α₃（定義） -/
def gB : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
def g1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
def g2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, -Complex.I, 0, 0; Complex.I, 0, 0, 0]
def g3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0]

theorem bb : gB * gB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gB, Matrix.mul_apply, Fin.sum_univ_four]
theorem b11 : g1 * g1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g1, Matrix.mul_apply, Fin.sum_univ_four]
theorem b22 : g2 * g2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g2, Matrix.mul_apply, Fin.sum_univ_four]
theorem b33 : g3 * g3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g3, Matrix.mul_apply, Fin.sum_univ_four]
theorem b1b : g1 * gB = -(gB * g1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g1, gB, Matrix.mul_apply, Fin.sum_univ_four]
theorem b2b : g2 * gB = -(gB * g2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g2, gB, Matrix.mul_apply, Fin.sum_univ_four]
theorem b3b : g3 * gB = -(gB * g3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g3, gB, Matrix.mul_apply, Fin.sum_univ_four]
theorem b21 : g2 * g1 = -(g1 * g2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g2, g1, Matrix.mul_apply, Fin.sum_univ_four]
theorem b31 : g3 * g1 = -(g1 * g3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g3, g1, Matrix.mul_apply, Fin.sum_univ_four]
theorem b32 : g3 * g2 = -(g2 * g3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [g3, g2, Matrix.mul_apply, Fin.sum_univ_four]

theorem nr1 : 0 < CFT.TwistDirac.nr ![1, 0, 0] := by
  unfold CFT.TwistDirac.nr
  exact Real.sqrt_pos.mpr (by norm_num [CFT.FrameDirac.rr])

theorem bdd1 (δ : ℝ) : CFT.LimitPoint.Bdd δ fun _ => 1 :=
  ⟨MeasureTheory.aestronglyMeasurable_const, 1, by intros; simp⟩

theorem maxDom0 : CFT.LimitPoint.MaxDom 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  constructor <;> first
    | simp
    | (intro a b _ _ _; simp)

theorem isSol0 : CFT.LimitPoint.IsSol 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) 0
    (fun _ => 0) (fun _ => 0) := by
  intro s _
  constructor <;> simpa using hasDerivAt_const s (0 : ℂ)

/-! ### 例 -/

theorem nv_HeadlineAssemblyI234_i3_rho_su2_lorentz_real_structures : hyp% CFT.HeadlineAssemblyI234.i3_rho_su2_lorentz_real_structures := by
  nonvac_split
  · exact ⟨1, (by ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.G1.tau1]), trivial⟩
  · exact ⟨1, (by ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.G1.tau2, CFT.G1.tau1, CFT.G1.kappa]), trivial⟩

theorem nv_TwoFaces_two_faces : hyp% CFT.TwoFaces.two_faces := by
  nonvac_split
  · exact ⟨1, (by ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.G1.tau1]), trivial⟩
  · exact ⟨1, (by ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.G1.tau2, CFT.G1.tau1, CFT.G1.kappa]), trivial⟩

theorem nv_G1_g1_tau1_fixed_det : hyp% CFT.G1.g1_tau1_fixed_det := by
  exact ⟨1, (by ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.G1.tau1]), trivial⟩

theorem nv_G1_g1_tau2_fixed_lorentz : hyp% CFT.G1.g1_tau2_fixed_lorentz := by
  exact ⟨1, (by ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.G1.tau2, CFT.G1.tau1, CFT.G1.kappa]), trivial⟩

theorem nv_HeadlineAssemblyI234_i4_dirac_projector_quantum_metric : hyp% CFT.HeadlineAssemblyI234.i4_dirac_projector_quantum_metric := by
  nonvac_split
  · exact ⟨Matrix (Fin 4) (Fin 4) ℂ, inferInstance, inferInstance, gB, g1, g2, g3, 1, 2, 4, 2, 5,
      bb, b11, b22, b33, b1b, b2b, b3b, b21, b31, b32, by norm_num, by norm_num, trivial⟩
  · exact ⟨3, 1 / 5, ![4, 0, 0], by norm_num, 0, 0, trivial⟩

theorem nv_AlphaI_qD_unit : hyp% CFT.AlphaI.qD_unit := by
  exact ⟨1, 2, 4, 2, 5, by norm_num, by norm_num, trivial⟩

theorem nv_AlphaI_AW_berry_not_gauge_wigner : hyp% CFT.AlphaI_AW.berry_not_gauge_wigner := by
  exact ⟨3, 5, by norm_num, by norm_num, ![4, 0, 0], by norm_num, trivial⟩

theorem nv_BerryWignerJet_wigner_curvature_jet : hyp% CFT.BerryWignerJet.wigner_curvature_jet := by
  exact ⟨3, 5, by norm_num, by norm_num, ![4, 0, 0], by norm_num, trivial⟩

theorem nv_BerryWignerJet_berry_curvature_jet : hyp% CFT.BerryWignerJet.berry_curvature_jet := by
  exact ⟨3, 5, by norm_num, by norm_num, ![4, 0, 0], by norm_num, trivial⟩

theorem nv_AlphaCompleteC2_bps : hyp% CFT.AlphaCompleteC2.bps := by
  exact ⟨3, 1 / 5, 1 / 16, ![4, 0, 0], by norm_num, by norm_num, 0, trivial⟩

theorem nv_AlphaCompleteC2_bps_closed : hyp% CFT.AlphaCompleteC2.bps_closed := by
  exact ⟨3, 1 / 5, 1 / 16, ![4, 0, 0], by norm_num, by norm_num, 0, trivial⟩

theorem nv_ActionUniq_spin_unique : hyp% CFT.ActionUniq.spin_unique := by
  exact ⟨1, 0, 1, 0, by norm_num, by norm_num, 0, by intros; simp, by
    intro a i j; fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [CFT.Action.de], trivial⟩

theorem nv_Action_lambda_zero : hyp% CFT.Action.lambda_zero := by
  exact ⟨1, 2, 0, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_EYM_phase_form : hyp% CFT.EYM.phase_form := by
  exact ⟨2, 1, 0, -1, by norm_num, by norm_num, by norm_num, by unfold CFT.EYM.hamC; norm_num, trivial⟩

theorem nv_Diagonal_diagonal_class_degenerate : hyp% CFT.Diagonal.diagonal_class_degenerate := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 1, 0, by nvc, by nvc, by nvc [CFT.Diagonal.lx, CFT.Diagonal.ly, CFT.Diagonal.lt, CFT.Diagonal.sig2, CFT.Diagonal.Ap, CFT.Diagonal.Bp], by nvc [CFT.Diagonal.lx, CFT.Diagonal.ly, CFT.Diagonal.lt, CFT.Diagonal.sig2, CFT.Diagonal.Ap, CFT.Diagonal.Bp], by nvc [CFT.Diagonal.lx, CFT.Diagonal.ly, CFT.Diagonal.lt, CFT.Diagonal.sig2, CFT.Diagonal.Ap, CFT.Diagonal.Bp],
    1 / 2, by norm_num, trivial⟩

theorem nv_Diagonal_flow_s1 : hyp% CFT.Diagonal.flow_s1 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, by nvc, by nvc, by nvc [CFT.Diagonal.lx, CFT.Diagonal.ly, CFT.Diagonal.lt, CFT.Diagonal.sig2, CFT.Diagonal.Ap, CFT.Diagonal.Bp], by nvc [CFT.Diagonal.lx, CFT.Diagonal.ly, CFT.Diagonal.lt, CFT.Diagonal.sig2, CFT.Diagonal.Ap, CFT.Diagonal.Bp], trivial⟩

theorem nv_Z5_static_classification : hyp% CFT.Z5.static_classification := by
  exact ⟨1, fun _ => 1, fun _ => 0, fun _ => 0, Real.cosh, Real.sinh, 0, 1, by norm_num, by norm_num, by nvc, fun s _ => (Real.cosh_pos s).ne', by nvc, by nvc, fun s _ => Real.hasDerivAt_cosh s,
    by nvc [CFT.Z5.ham, CFT.Z5.rho, CFT.Z5.prf], by nvc [CFT.Z5.ham, CFT.Z5.rho, CFT.Z5.prf], by nvc, trivial⟩

theorem nv_Z5_static_W_trichotomy : hyp% CFT.Z5.static_W_trichotomy := by
  exact ⟨1, fun _ => 1, fun _ => 0, fun _ => 0, Real.cosh, Real.sinh, 0, 1, by norm_num, by nvc, fun s _ => (Real.cosh_pos s).ne', by nvc, by nvc, fun s _ => Real.hasDerivAt_cosh s,
    by nvc [CFT.Z5.ham, CFT.Z5.rho, CFT.Z5.prf], by nvc [CFT.Z5.ham, CFT.Z5.rho, CFT.Z5.prf], by nvc, 1 / 2, by norm_num, trivial⟩

theorem nv_Z5_const_of_discrete : hyp% CFT.Z5.const_of_discrete := by
  exact ⟨0, 1, fun _ => 1, continuousOn_const, fun _ _ => Or.inr (by norm_num), 1 / 2, by norm_num, 1 / 3,
    by norm_num, trivial⟩

theorem nv_Z5_flow_E0 : hyp% CFT.Z5.flow_E0 := by
  refine ⟨1, Real.sin, Real.cos, fun s => -Real.sin s, 1, CFT.HypothesisType.sin_one_pos.ne',
    CFT.HypothesisType.cos_one_pos.ne', Real.hasDerivAt_sin 1, Real.hasDerivAt_cos 1,
    (Real.hasDerivAt_sin 1).neg.congr_deriv ?_, trivial⟩
  have hs := CFT.HypothesisType.sin_one_pos.ne'
  have hc := CFT.HypothesisType.cos_one_pos.ne'
  have h : Real.cos 1 ^ 2 = 1 - Real.sin 1 ^ 2 := by have := Real.sin_sq_add_cos_sq 1; linarith
  unfold CFT.Z5.r3f CFT.Z5.nfun CFT.Z5.prf
  rw [h]
  field_simp <;> ring

theorem nv_RJ_rj_color_dumbbell : hyp% CFT.RJ.rj_color_dumbbell := by
  obtain ⟨j, hj⟩ := CFT.RJ.rj_color_nonempty 1 1 0 2
  exact ⟨1, 1, 0, 2, j, by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_lt_four], hj, trivial⟩

theorem nv_IsraelAssembly_timelike_shellfree_impossible : hyp% CFT.IsraelAssembly.timelike_shellfree_impossible := by
  obtain ⟨j, hj⟩ := CFT.RJ.rj_color_nonempty 1 1 0 2
  exact ⟨1, 1, 1, 1, 0, 2, j, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_lt_four], hj, trivial⟩

theorem nv_RJ_rj_slice_dumbbell : hyp% CFT.RJ.rj_slice_dumbbell := by
  obtain ⟨m, hm⟩ := CFT.RJ.rj_slice_nonempty 1 0 2
  have hp := Real.pi_ne_zero
  exact ⟨1, 0, 2, m, 1, -2 / 1 * m / (8 * Real.pi * 1), by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_lt_four], hm,
    mul_div_cancel₀ _ (by positivity), trivial⟩

theorem nv_RJ_rj_null_real : hyp% CFT.RJ.rj_null_real := by
  exact ⟨0, 1, 0, 1, 2, 1, by norm_num, by norm_num, by norm_num, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0,
    fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, fun _ _ => continuousOn_const,
    fun _ _ => continuousOn_const, by nvc, by nvc, by nvc, by nvc, by nvc, by nvc, by nvc, by nvc, rfl, by nvc, by nvc,
    1 / 2, by norm_num, trivial⟩

theorem nv_RJ_rj_front_tangential : hyp% CFT.RJ.rj_front_tangential := by
  exact ⟨0, 1, by norm_num, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, 1, 1 / 2, by norm_num, trivial⟩

theorem nv_Shape_penrose_from_constraints : hyp% CFT.Shape.penrose_from_constraints := by
  exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, 0, 1, by nvc, by nvc, by nvc, by nvc, by nvc,
    by nvc, by nvc, by nvc, by nvc, by norm_num, 1 / 2, by norm_num, trivial⟩

theorem nv_NeckNoFlat_neck_radius_and_no_flat : hyp% CFT.NeckNoFlat.neck_radius_and_no_flat := by
  nonvac_split
  · exact ⟨1, 1, by norm_num, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, 0, 1, by nvc, by nvc, by nvc, by nvc, by nvc,
    by nvc, by nvc, by nvc, by nvc, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 1, by norm_num, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, 0, 1, by nvc, by nvc, by nvc, by nvc, by nvc,
    by nvc, by nvc, by nvc, by nvc, by norm_num, by norm_num, 1 / 2, by norm_num, trivial⟩

theorem nv_Glue_no_flat_from_constraints : hyp% CFT.Glue.no_flat_from_constraints := by
  exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, 0, 1, by nvc, by nvc, by nvc, by nvc, by nvc,
    by nvc, by nvc, by nvc, by nvc, by norm_num, by norm_num, 1 / 2, by norm_num, trivial⟩

theorem nv_Assembly_ell_min_mass_of_einstein : hyp% CFT.Assembly.ell_min_mass_of_einstein := by
  have hp := Real.pi_ne_zero
  exact ⟨1 / (4 * Real.pi), 1, 1, by positivity, by norm_num, by norm_num, by field_simp <;> ring, trivial⟩

theorem nv_AlphaIV_jump_const : hyp% CFT.AlphaIV.jump_const := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, by nvc [CFT.AlphaIV.FW], by nvc [CFT.AlphaIV.FW], 0, 1, trivial⟩

theorem nv_RJ_rj_Wu_transport : hyp% CFT.RJ.rj_Wu_transport := by
  exact ⟨0, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, by nvc, by nvc, by nvc, by nvc, 1 / 2, by norm_num, trivial⟩

theorem nv_RJ_rj_ruu_corner : hyp% CFT.RJ.rj_ruu_corner := by
  exact ⟨1, 0, 1 / (√2 * 1), 0, -(2 * 1 ^ 2 * (1 / (√2 * 1)) ^ 2 / 1), 0, by norm_num, by ring, by norm_num, rfl, rfl,
    trivial⟩

theorem nv_AlphaCompleteA_center_ode : hyp% CFT.AlphaCompleteA.center_ode := by
  exact ⟨1, 1, 0, -2, 0, 0, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_HjWkb_hj_wkb_wdw_exact : hyp% CFT.HjWkb.hj_wkb_wdw_exact := by
  exact ⟨1, 1, 1 / 2, 1, 3, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_AlphaCompleteA_hj_exact : hyp% CFT.AlphaCompleteA.hj_exact := by
  exact ⟨1, 1, 1 / 2, 1, 3, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_AlphaVI_wdw_exact : hyp% CFT.AlphaVI.wdw_exact := by
  exact ⟨1, 1, 1 / 2, 1, 3, 1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_AlphaIV_wdw_exact : hyp% CFT.AlphaIV.wdw_exact := by
  exact ⟨1, 1, 1 / 2, 1, 3, 1, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_Wigner_transport : hyp% CFT.Wigner.transport := by
  exact ⟨fun _ => 1, fun _ => 1, fun _ => 1, 0, 0, 0, 1, 0, by simp, by simp, by simp, by simp, by simp, fun a b => hasDerivAt_const _ _, fun a b => hasDerivAt_const _ _,
    (by intro a b; nvc), by simp, trivial⟩

theorem nv_Wigner_berry_fueter_gauge : hyp% CFT.Wigner.berry_fueter_gauge := by
  exact ⟨7, 25, 1 / 40, -(24 * 57) / 64000, 24, ![24, 0, 0], ![25, 0, 0], by norm_num, by norm_num,
    by norm_num [CFT.Wigner.dotc], by norm_num [CFT.Wigner.dotc], by norm_num, by norm_num, trivial⟩

theorem nv_FWOrder_fw_order2 : hyp% CFT.FWOrder.fw_order2 := by
  exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, sz, sx, sz, szz, szx, rfl, 1 / 2, 1, by norm_num, trivial⟩

theorem nv_FixFW_second_fw : hyp% CFT.FixFW.second_fw := by
  exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, sz, sx, sz, szz, szx, rfl, 1 / 2, 1, by norm_num, trivial⟩

theorem nv_FwBetaNeckAssembly_fw_two_steps : hyp% CFT.FwBetaNeckAssembly.fw_two_steps := by
  exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, sz, sx, sz, szz, szx, rfl, 1 / 2, 1, by norm_num, trivial⟩

theorem nv_FixFW_double_comm_pi : hyp% CFT.FixFW.double_comm_pi := by
  exact ⟨ℂ, inferInstance, fun _ => 0, Complex.I, 0, by simp, by simp, 0, 1, 1, trivial⟩

theorem nv_FwBetaNeckAssembly_double_comm_pi_sum : hyp% CFT.FwBetaNeckAssembly.double_comm_pi_sum := by
  exact ⟨ℂ, inferInstance, fun _ => 0, Complex.I, 0, by simp, by simp, 1, 1, trivial⟩

theorem nv_AlphaV_fw_generator : hyp% CFT.AlphaV.fw_generator := by
  exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, sz, sx, szz, sxx, sxz, trivial⟩

theorem nv_FrameDirac_v1_conformal_headline : hyp% CFT.FrameDirac.v1_conformal_headline := by
  nonvac_split
  · exact ⟨0, by simp [CFT.FrameDirac.rr], 0, 0, trivial⟩
  · exact ⟨fun _ => 0, 0, by simp [CFT.FrameDirac.rr], differentiableAt_const _, trivial⟩

theorem nv_BerryFueterForms_v1_connection_headline : hyp% CFT.BerryFueterForms.v1_connection_headline := by
  nonvac_split
  · exact ⟨1, by norm_num, fun _ => 1, 0, 0, 0, fun _ => 1, 0, hasDerivAt_const _ _, fun a b => hasDerivAt_const _ _, trivial⟩

theorem nv_AlphaV_gauss_vacuum : hyp% CFT.AlphaV.gauss_vacuum := by
  exact ⟨-1, 2, by norm_num, by norm_num, trivial⟩

theorem nv_GaussMass_sin_sq_chi_eq_two_Gm_div_r : hyp% CFT.GaussMass.sin_sq_chi_eq_two_Gm_div_r := by
  exact ⟨1, CFT.RR.msMass 1 1 (Real.cos 1), 1, Real.cos 1, Real.sin 1, 1, by norm_num, by norm_num,
    Real.cos_sq_add_sin_sq 1, rfl, rfl, trivial⟩

theorem nv_LimitPoint_v5_headline : hyp% CFT.LimitPoint.v5_headline := by
  nonvac_split
  · exact ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => 1, by norm_num, by norm_num, bdd1 1, bdd1 1, bdd1 1, trivial⟩
  · exact ⟨fun _ => 1, fun _ => 1, bdd1 1, bdd1 1, trivial⟩
  · exact ⟨fun _ => 1, fun _ => 1, ![1, 0, 0], 0, 0, nr1, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩
  · exact ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, ![1, 0, 0], 0, 0, nr1, fun _ => rfl, fun _ => rfl, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩

theorem nv_LimitPoint_endpoint_zero : hyp% CFT.LimitPoint.endpoint_zero := by
  exact ⟨1, 1, by norm_num, by norm_num, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, bdd1 1, bdd1 1, bdd1 1, maxDom0, trivial⟩

theorem nv_LimitPoint_limitPoint_of_half_le : hyp% CFT.LimitPoint.limitPoint_of_half_le := by
  exact ⟨1, 1, by norm_num, by norm_num, fun _ => 1, fun _ => 1, fun _ => 1, bdd1 1, bdd1 1, bdd1 1, trivial⟩

theorem nv_LimitPoint_weyl_one_dim : hyp% CFT.LimitPoint.weyl_one_dim := by
  exact ⟨1, 1, by norm_num, by norm_num, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, continuousOn_const, continuousOn_const,
    continuousOn_const, ⟨1, by intros; simp⟩, ⟨1, by intros; simp⟩, ⟨1, by intros; simp⟩, isSol0, isSol0, by simp, by simp, by simp, by simp, 1 / 2, by norm_num, trivial⟩

theorem nv_LimitPoint_cap_limitPoint : hyp% CFT.LimitPoint.cap_limitPoint := by
  exact ⟨fun _ => 1, fun _ => 1, bdd1 1, bdd1 1, trivial⟩

theorem nv_LimitPoint_cap_left_pole : hyp% CFT.LimitPoint.cap_left_pole := by
  exact ⟨fun _ => 1, fun _ => 1, ![1, 0, 0], 0, 0, nr1, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩

theorem nv_LimitPoint_cap_right_pole : hyp% CFT.LimitPoint.cap_right_pole := by
  exact ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1, ![1, 0, 0], 0, 0, nr1, fun _ => rfl, fun _ => rfl, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩

end CFT.NonemptyHandA
