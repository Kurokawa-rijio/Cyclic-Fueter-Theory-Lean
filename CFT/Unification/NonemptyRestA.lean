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
import CFT.Junction.IsraelJunctionFromCurvature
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
import CFT.Quantum.UniformFactorization
import CFT.Quantum.WignerRotationHolonomy
import CFT.Spherical.CompletionNeckDynamics
import CFT.Spherical.DumbbellShapeAssembly
import CFT.Spherical.DumbbellShapeBasics
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.HjWkbAssembly
import CFT.Spherical.NeckThroatCollapse
import CFT.Spherical.StaticDumbbellNonexistence
import CFT.Spherical.WavefrontEvolution
import CFT.Unification.ActionSpinConnection
import CFT.Unification.EYMInitialData
import CFT.Unification.SpinConnectionUnique

/-!
# 台帳の「完」の定理の仮定をみたす例（I〜V、個別に作るもの）
-/

namespace CFT.NonemptyRestA -- 再

set_option format.width 100000
set_option maxHeartbeats 0

theorem nv_EYM_phase_neck : hyp% CFT.EYM.phase_neck := by nonvac2

theorem nv_Assembly_energy_deriv_nonneg : hyp% CFT.Assembly.energy_deriv_nonneg := by nonvac2

theorem nv_AlphaIV_energy_deriv : hyp% CFT.AlphaIV.energy_deriv := by nonvac2

theorem nv_UniformFactor_hj_exact : hyp% CFT.UniformFactor.hj_exact := by nonvac2

#hyp_survey CFT.HeadlineAssemblyI234.i3_rho_su2_lorentz_real_structures
#hyp_survey CFT.HeadlineAssemblyI234.i4_dirac_projector_quantum_metric
#hyp_survey CFT.AlphaI.qD_unit
#hyp_survey CFT.AlphaI_AW.berry_not_gauge_wigner
#hyp_survey CFT.BerryWignerJet.wigner_curvature_jet
#hyp_survey CFT.BerryWignerJet.berry_curvature_jet
#hyp_survey CFT.AlphaCompleteC2.bps
#hyp_survey CFT.AlphaCompleteC2.bps_closed
#hyp_survey CFT.TwoFaces.two_faces
#hyp_survey CFT.G1.g1_tau1_fixed_det
#hyp_survey CFT.G1.g1_tau2_fixed_lorentz
#hyp_survey CFT.ActionUniq.spin_unique
#hyp_survey CFT.Action.lambda_zero
#hyp_survey CFT.EYM.phase_form
#hyp_survey CFT.Diagonal.diagonal_class_degenerate
#hyp_survey CFT.Diagonal.flow_s1
#hyp_survey CFT.Z5.static_classification
#hyp_survey CFT.Z5.static_W_trichotomy
#hyp_survey CFT.Z5.const_of_discrete
#hyp_survey CFT.Z5.flow_E0
#hyp_survey CFT.S4J.gauss_tube
#hyp_survey CFT.RJ.rj_color_dumbbell
#hyp_survey CFT.IsraelAssembly.timelike_shellfree_impossible
#hyp_survey CFT.RJ.rj_null_real
#hyp_survey CFT.RJ.rj_front_tangential
#hyp_survey CFT.Shape.penrose_from_constraints
#hyp_survey CFT.NeckNoFlat.neck_radius_and_no_flat
#hyp_survey CFT.Glue.no_flat_from_constraints
#hyp_survey CFT.Assembly.ell_min_mass_of_einstein
#hyp_survey CFT.RJ.rj_slice_dumbbell
#hyp_survey CFT.IsraelAssembly.gauss_shellfree_gnn_eq
#hyp_survey CFT.AlphaIV.jump_const
#hyp_survey CFT.S5.goursat_W
#hyp_survey CFT.RJ.rj_Wu_transport
#hyp_survey CFT.RJ.rj_ruu_corner
#hyp_survey CFT.AlphaCompleteA.center_ode
#hyp_survey CFT.Z9.r_lt
#hyp_survey CFT.DumbbellAssembly.collapse_before_half_period
#hyp_survey CFT.HjWkb.hj_wkb_wdw_exact
#hyp_survey CFT.AlphaCompleteA.hj_exact
#hyp_survey CFT.AlphaVI.wdw_exact
#hyp_survey CFT.AlphaIV.wdw_exact
#hyp_survey CFT.Wigner.transport
#hyp_survey CFT.Wigner.berry_fueter_gauge
#hyp_survey CFT.FWOrder.fw_order2
#hyp_survey CFT.FixFW.second_fw
#hyp_survey CFT.FixFW.double_comm_pi
#hyp_survey CFT.FwBetaNeckAssembly.fw_two_steps
#hyp_survey CFT.FwBetaNeckAssembly.double_comm_pi_sum
#hyp_survey CFT.FrameDirac.v1_conformal_headline
#hyp_survey CFT.BerryFueterForms.v1_connection_headline
#hyp_survey CFT.AlphaV.fw_generator
#hyp_survey CFT.AlphaV.gauss_vacuum
#hyp_survey CFT.GaussMass.sin_sq_chi_eq_two_Gm_div_r
#hyp_survey CFT.LimitPoint.v5_headline
#hyp_survey CFT.LimitPoint.endpoint_zero
#hyp_survey CFT.LimitPoint.limitPoint_of_half_le
#hyp_survey CFT.LimitPoint.weyl_one_dim
#hyp_survey CFT.LimitPoint.cap_limitPoint
#hyp_survey CFT.LimitPoint.cap_left_pole
#hyp_survey CFT.LimitPoint.cap_right_pole

end CFT.NonemptyRestA
