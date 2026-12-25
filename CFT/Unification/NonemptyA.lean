import CFT.Foundations.BerryWignerConnections
import CFT.Foundations.FueterOperatorSquares
import CFT.Foundations.G1RealStructures
import CFT.Foundations.HeadlineAssemblyI234
import CFT.Foundations.HypothesisType
import CFT.Foundations.QuaternionBasics
import CFT.Foundations.QuaternionConventionsNorm
import CFT.Foundations.SphereHyperboloidDuality
import CFT.Geometry.HyperbolicBPSMonopole
import CFT.Geometry.HyperbolicBPSMonopoleClosed
import CFT.Geometry.OpenHemisphereBijection
import CFT.Geometry.SchwarzschildSectionalCurvature
import CFT.Junction.DumbbellJunctionNecessity
import CFT.Junction.IsraelJunctionFromCurvature
import CFT.Junction.NullDiscontinuityStress
import CFT.Junction.RealFunctionJunction
import CFT.Junction.SphericalJunction
import CFT.Quantum.DiracEndpointAsymptotics
import CFT.Quantum.DiracLimitPointCap
import CFT.Quantum.FoldyWouthuysenExact
import CFT.Quantum.FoldyWouthuysenStaticField
import CFT.Quantum.GeometryRederivation
import CFT.Quantum.HemisphereDiracHeatKernel
import CFT.Quantum.MomentumSpaceMetrics
import CFT.Quantum.SpinConnectionPullback
import CFT.Quantum.WignerRotationHolonomy
import CFT.Spherical.CapNeckIntegrals
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.NeckThroatCollapse
import CFT.Spherical.SliceGlobalPhases
import CFT.Spherical.StaticDumbbellNonexistence
import CFT.Spherical.WavefrontEvolution
import CFT.Unification.ActionSpinConnection
import CFT.Unification.EYMInitialData
import CFT.Unification.UnifiedEquationPhases

/-!
# 台帳の「完」の定理の仮定をみたす例（I〜V、簡単な値で済むもの）
-/

namespace CFT.NonemptyA

theorem nv_AlphaI_i_sq : hyp% CFT.AlphaI.i_sq := by nonvac

theorem nv_Operators_conj_product : hyp% CFT.Operators.conj_product := by nonvac

theorem nv_QuaternionConventions_quaternion_conventions_and_norm_mul : hyp% CFT.QuaternionConventions.quaternion_conventions_and_norm_mul := by nonvac

theorem nv_AlphaI_ijk : hyp% CFT.AlphaI.ijk := by nonvac

theorem nv_GeoRe_ijk : hyp% CFT.GeoRe.ijk := by nonvac

theorem nv_HeadlineAssemblyI234_i2_cyclic_fueter_kernel_rank : hyp% CFT.HeadlineAssemblyI234.i2_cyclic_fueter_kernel_rank := by nonvac

theorem nv_QBij_qmap_bij : hyp% CFT.QBij.qmap_bij := by nonvac

theorem nv_AlphaI_qD_upper : hyp% CFT.AlphaI.qD_upper := by nonvac

theorem nv_AlphaI_Qm_unit : hyp% CFT.AlphaI.Qm_unit := by nonvac

theorem nv_AlphaI_AW_curv_formula : hyp% CFT.AlphaI_AW.curv_formula := by nonvac

theorem nv_AlphaI_AW_ratio : hyp% CFT.AlphaI_AW.ratio := by nonvac

theorem nv_AlphaCompleteC_starF_closed : hyp% CFT.AlphaCompleteC.starF_closed := by nonvac

theorem nv_AlphaCompleteC2_aB_eq : hyp% CFT.AlphaCompleteC2.aB_eq := by nonvac

theorem nv_AlphaCompleteC2_apB_eq : hyp% CFT.AlphaCompleteC2.apB_eq := by nonvac

theorem nv_AlphaI_bps_k : hyp% CFT.AlphaI.bps_k := by nonvac

theorem nv_AlphaI_bps_f : hyp% CFT.AlphaI.bps_f := by nonvac

theorem nv_G1_g1_kappa_eq_tau1_tau2 : hyp% CFT.G1.g1_kappa_eq_tau1_tau2 := by nonvac

theorem nv_RootDuality_det_M : hyp% CFT.RootDuality.det_M := by nonvac

theorem nv_RootDuality_real_slice_unitary : hyp% CFT.RootDuality.real_slice_unitary := by nonvac

theorem nv_RootDuality_imag_slice_hermitian : hyp% CFT.RootDuality.imag_slice_hermitian := by nonvac

theorem nv_RootDuality_wick_path : hyp% CFT.RootDuality.wick_path := by nonvac

theorem nv_RootDuality_curvature_flip : hyp% CFT.RootDuality.curvature_flip := by nonvac

theorem nv_RootDuality_hemisphere_on_sphere : hyp% CFT.RootDuality.hemisphere_on_sphere := by nonvac

theorem nv_RootDuality_hemisphere_deriv : hyp% CFT.RootDuality.hemisphere_deriv := by nonvac

theorem nv_RootDuality_hemisphere_conformal : hyp% CFT.RootDuality.hemisphere_conformal := by nonvac

theorem nv_RootDuality_equator_at_infinity : hyp% CFT.RootDuality.equator_at_infinity := by nonvac

theorem nv_Action_spin_torsion_free : hyp% CFT.Action.spin_torsion_free := by nonvac

theorem nv_Action_spin_is_witten : hyp% CFT.Action.spin_is_witten := by nonvac

theorem nv_Action_junction_ghy : hyp% CFT.Action.junction_ghy := by nonvac

theorem nv_EYM_ym_stress : hyp% CFT.EYM.ym_stress := by nonvac

theorem nv_EYM_sector_geodesic : hyp% CFT.EYM.sector_geodesic := by nonvac

theorem nv_FixGeo_s3_global : hyp% CFT.FixGeo.s3_global := by nonvac

theorem nv_FixGeo_s3_amplitude : hyp% CFT.FixGeo.s3_amplitude := by nonvac

theorem nv_FixGeo_s3_pole_regular : hyp% CFT.FixGeo.s3_pole_regular := by nonvac

theorem nv_FixGeo_flat_global : hyp% CFT.FixGeo.flat_global := by nonvac

theorem nv_AlphaII_br_lapse_d1 : hyp% CFT.AlphaII.br_lapse_d1 := by nonvac

theorem nv_Z5_E0_eq : hyp% CFT.Z5.E0_eq := by nonvac

theorem nv_AlphaIII_israel_jump : hyp% CFT.AlphaIII.israel_jump := by nonvac

theorem nv_RJ_rj_tube_mismatch : hyp% CFT.RJ.rj_tube_mismatch := by nonvac

theorem nv_AlphaIII_null_front : hyp% CFT.AlphaIII.null_front := by nonvac

theorem nv_S4J_jump_mixed : hyp% CFT.S4J.jump_mixed := by nonvac

theorem nv_AlphaIII_integrand_nonneg : hyp% CFT.AlphaIII.integrand_nonneg := by nonvac

theorem nv_AlphaIII_a_eq_l : hyp% CFT.AlphaIII.a_eq_l := by nonvac

theorem nv_AlphaIII_M2_neck : hyp% CFT.AlphaIII.M2_neck := by nonvac

theorem nv_AlphaIII_schw_not_I : hyp% CFT.AlphaIII.schw_not_I := by nonvac

theorem nv_SchwarzschildCurvature_schwarzschild_not_condition_I : hyp% CFT.SchwarzschildCurvature.schwarzschild_not_condition_I := by nonvac

theorem nv_AlphaIII_cap_newton : hyp% CFT.AlphaIII.cap_newton := by nonvac

theorem nv_AlphaIII_flat_mass_rate : hyp% CFT.AlphaIII.flat_mass_rate := by nonvac

theorem nv_AlphaIII_min_mass : hyp% CFT.AlphaIII.min_mass := by nonvac

theorem nv_EYM_ell_cap : hyp% CFT.EYM.ell_cap := by nonvac

theorem nv_Junction_no_shell_iff : hyp% CFT.Junction.no_shell_iff := by nonvac

theorem nv_Junction_constraint_form : hyp% CFT.Junction.constraint_form := by nonvac

theorem nv_AlphaIV_ruu_jump : hyp% CFT.AlphaIV.ruu_jump := by nonvac

theorem nv_AlphaIV_energy_nondecreasing : hyp% CFT.AlphaIV.energy_nondecreasing := by nonvac

theorem nv_Z9_acc_le : hyp% CFT.Z9.acc_le := by nonvac

theorem nv_AlphaIV_front_deriv : hyp% CFT.AlphaIV.front_deriv := by nonvac

theorem nv_S5_front_gd_inv : hyp% CFT.S5.front_gd_inv := by nonvac

theorem nv_S5_neck_mercator : hyp% CFT.S5.neck_mercator := by nonvac

theorem nv_AlphaIV_fronts_meet_before : hyp% CFT.AlphaIV.fronts_meet_before := by nonvac

theorem nv_AlphaIV_cap_lifetime : hyp% CFT.AlphaIV.cap_lifetime := by nonvac

theorem nv_S5_flat_clock : hyp% CFT.S5.flat_clock := by nonvac

theorem nv_S5_flat_front : hyp% CFT.S5.flat_front := by nonvac

theorem nv_Wigner_metric_pullback : hyp% CFT.Wigner.metric_pullback := by nonvac

theorem nv_FrameDirac_v1_spin_connection_headline : hyp% CFT.FrameDirac.v1_spin_connection_headline := by nonvac

theorem nv_FrameDirac_ballMap_metric : hyp% CFT.FrameDirac.ballMap_metric := by nonvac

theorem nv_FWStatic_v1_fw_headline_smooth : hyp% CFT.FWStatic.v1_fw_headline_smooth := by nonvac

theorem nv_AlphaV_fw_exact : hyp% CFT.AlphaV.fw_exact := by nonvac

theorem nv_AlphaV_SS_singlet : hyp% CFT.AlphaV.SS_singlet := by nonvac

theorem nv_AlphaV_level_shift : hyp% CFT.AlphaV.level_shift := by nonvac

theorem nv_AlphaV_level_triplet : hyp% CFT.AlphaV.level_triplet := by nonvac

theorem nv_AlphaV_gauss_compactness : hyp% CFT.AlphaV.gauss_compactness := by nonvac

theorem nv_AlphaIntegrals_endpoint_F : hyp% CFT.AlphaIntegrals.endpoint_F := by nonvac

theorem nv_Endpoint_xy_system : hyp% CFT.Endpoint.xy_system := by nonvac

theorem nv_LimitPoint_not_limitPoint_of_lt_half : hyp% CFT.LimitPoint.not_limitPoint_of_lt_half := by nonvac

end CFT.NonemptyA
