import CFT.Foundations.BerryWignerConnections
import CFT.Foundations.ClaimReinforcement
import CFT.Foundations.ClosedMassInversionEntry
import CFT.Foundations.GaugeCovarianceSmooth
import CFT.Foundations.GaugeCurvatureCovariance
import CFT.Foundations.HeadlineAssemblyYangMillsMassBackreaction
import CFT.Foundations.HypothesisType
import CFT.Foundations.SmoothFunctionDerivations
import CFT.FrontFlatAssembly
import CFT.Geometry.BerryConnectionChainRule
import CFT.Geometry.HyperbolicBPSDPhiExpand
import CFT.Geometry.HyperbolicBPSDerivatives
import CFT.Geometry.OpenHemisphereBijection
import CFT.Geometry.SchwarzschildSectionalDerivation
import CFT.Junction.IsraelNormalStressWeakFormAssembly
import CFT.Quantum.AreaRadiusDAlembert
import CFT.Quantum.AreaRadiusTraceSolution
import CFT.Quantum.CapDiracPartnerAssembly
import CFT.Quantum.CapLinearizedEquations
import CFT.Quantum.ConstraintAlgebra
import CFT.Quantum.DyonNeckAttractor
import CFT.Quantum.DyonYangMills
import CFT.Quantum.GaugeFieldRealization
import CFT.Quantum.LiftingSteps
import CFT.Quantum.NeckLinearModes
import CFT.Quantum.QuantumStressJTZeroModeClassification
import CFT.Quantum.QuarticMaxwellBlackHole
import CFT.Quantum.QuarticMaxwellStress
import CFT.Quantum.S3YangMillsPartitionFunction
import CFT.Quantum.SelfDualUniform
import CFT.Quantum.SphericalJetRealization
import CFT.Quantum.SphericalReductionIntegral
import CFT.Quantum.UniformSphaleron
import CFT.Quantum.V2LevelsAssembly
import CFT.Quantum.XISignEqualityClassification
import CFT.Quantum.XV9KIXV23XV29Assembly
import CFT.Spherical.CapNeckConformalBridge
import CFT.Spherical.CapNeckFullAssembly
import CFT.Spherical.SlicePhaseConstant
import CFT.Spherical.SphericalReducedLagrangianEL
import CFT.Spherical.UniformYMGeneralSolution
import CFT.Spherical.XV24ShapePolarizationAssembly
import CFT.Unification.ActionSpinConnection
import CFT.Unification.ConvexWzwDensityBridges
import CFT.Unification.DyonHiggsQuantizationAssembly
import CFT.Unification.GaugeConnectionFullAssembly
import CFT.Unification.MixingLevelEndpointAssembly
import CFT.Unification.NoetherFromLagrangian
import CFT.Unification.NoetherWkbDegreeBridges
import CFT.Unification.PatiSalamEmbeddingNeckBridges
import CFT.Unification.SelfDualPhaseClassification
import CFT.Unification.SpinFrameDerivatives
import CFT.Unification.WgcCasimirDiracBridges
import CFT.Unification.XV12XV13XV15FunctionBridges
import CFT.Unification.XV17HeadlineAssembly
import CFT.Unification.XV17ThermodynamicsAssembly
import CFT.XV5InvariantAssembly

/-!
# 台帳の「完」の行の本文にだけ名前が出る定理の、仮定をみたす例（自動で見つかるもの）
-/

namespace CFT.NonemptyText

set_option maxHeartbeats 0

theorem nv_Action_spin_antisymmetric : hyp% CFT.Action.spin_antisymmetric := by nonvac
theorem nv_AlphaI_AW_trG_B : hyp% CFT.AlphaI_AW.trG_B := by nonvac
theorem nv_AlphaI_AW_trG_W : hyp% CFT.AlphaI_AW.trG_W := by nonvac
theorem nv_AreaRadiusTrace_trace_solution_radius_wave : hyp% CFT.AreaRadiusTrace.trace_solution_radius_wave := by nonvac
theorem nv_BPSDPhi_dPhi_expand : hyp% CFT.BPSDPhi.dPhi_expand := by nonvac
theorem nv_BPSDeriv_inv_E_deriv : hyp% CFT.BPSDeriv.inv_E_deriv := by nonvac
theorem nv_BPSDeriv_p_over_E_deriv : hyp% CFT.BPSDeriv.p_over_E_deriv := by nonvac
theorem nv_BPSDeriv_pj_over_E_deriv : hyp% CFT.BPSDeriv.pj_over_E_deriv := by nonvac
theorem nv_BerryChain_a_times_linear_deriv : hyp% CFT.BerryChain.a_times_linear_deriv := by nonvac
theorem nv_BerryChain_berry_a_times_linear_deriv : hyp% CFT.BerryChain.berry_a_times_linear_deriv := by nonvac
theorem nv_CANEL_cov_density_eq_lag : hyp% CFT.CANEL.cov_density_eq_lag := by nonvac
theorem nv_CANEL_scal_conformal : hyp% CFT.CANEL.scal_conformal := by nonvac
theorem nv_CANEL_total_deriv_W : hyp% CFT.CANEL.total_deriv_W := by nonvac
theorem nv_CANEL_total_deriv_r : hyp% CFT.CANEL.total_deriv_r := by nonvac
theorem nv_Canon_cap_example : hyp% CFT.Canon.cap_example := by nonvac
theorem nv_Canon_neck_example : hyp% CFT.Canon.neck_example := by nonvac
theorem nv_CapDiracPartner_cap_zero_mode_and_tower : hyp% CFT.CapDiracPartner.cap_zero_mode_and_tower := by nonvac
theorem nv_CapDiracPartner_mass_sign_change_and_peak : hyp% CFT.CapDiracPartner.mass_sign_change_and_peak := by nonvac
theorem nv_CapLinear_amplitude_excluded : hyp% CFT.CapLinear.amplitude_excluded := by nonvac
theorem nv_CapNeckBridge_xiii1_static_box_iff : hyp% CFT.CapNeckBridge.xiii1_static_box_iff := by nonvac
theorem nv_CapNeckBridge_xiii3_eta_all_points_iff : hyp% CFT.CapNeckBridge.xiii3_eta_all_points_iff := by nonvac
theorem nv_CapNeckBridge_xiii3_scale_sign : hyp% CFT.CapNeckBridge.xiii3_scale_sign := by nonvac
theorem nv_CapNeckFullAssembly_neck_coordinate_tendsto_ends : hyp% CFT.CapNeckFullAssembly.neck_coordinate_tendsto_ends := by nonvac
theorem nv_ClosedMassInversionEntry_ks_constant_sector_sign_flip_iff : hyp% CFT.ClosedMassInversionEntry.ks_constant_sector_sign_flip_iff := by nonvac
theorem nv_ClosedMassInversionEntry_ks_inversion_defect : hyp% CFT.ClosedMassInversionEntry.ks_inversion_defect := by nonvac
theorem nv_ClosedMassInversionEntry_ks_inversion_sqrt_two_counterexample : hyp% CFT.ClosedMassInversionEntry.ks_inversion_sqrt_two_counterexample := by nonvac
theorem nv_ClosedMassInversionEntry_no_end_cap_profile : hyp% CFT.ClosedMassInversionEntry.no_end_cap_profile := by nonvac
theorem nv_ClosedMassInversionEntry_xv9i_inversion_exact_range : hyp% CFT.ClosedMassInversionEntry.xv9i_inversion_exact_range := by nonvac
theorem nv_ConvexWzwDensity_wzw_level_general_convention : hyp% CFT.ConvexWzwDensity.wzw_level_general_convention := by nonvac
theorem nv_DAlembert_const_eq_diff_imp_zero : hyp% CFT.DAlembert.const_eq_diff_imp_zero := by nonvac
theorem nv_DyonHiggsQuantization_xi5_dyon_neck_assembly : hyp% CFT.DyonHiggsQuantization.xi5_dyon_neck_assembly := by nonvac
theorem nv_DyonHiggsQuantization_xi7_higgs_cap_neck_assembly : hyp% CFT.DyonHiggsQuantization.xi7_higgs_cap_neck_assembly := by nonvac
theorem nv_DyonNeck_W_linearized : hyp% CFT.DyonNeck.W_linearized := by nonvac
theorem nv_DyonNeck_bf_violated : hyp% CFT.DyonNeck.bf_violated := by nonvac
theorem nv_DyonNeck_dyon_EB : hyp% CFT.DyonNeck.dyon_EB := by nonvac
theorem nv_DyonNeck_source_effective_potential : hyp% CFT.DyonNeck.source_effective_potential := by nonvac
theorem nv_FrontFlatAssembly_iii6_flat_limit_assembly : hyp% CFT.FrontFlatAssembly.iii6_flat_limit_assembly := by nonvac
theorem nv_FrontFlatAssembly_iv8_arrival_cap_lifetime_assembly : hyp% CFT.FrontFlatAssembly.iv8_arrival_cap_lifetime_assembly := by nonvac
theorem nv_GaugeConnectionFull_rho_surjective_isSU2 : hyp% CFT.GaugeConnectionFull.rho_surjective_isSU2 := by nonvac
theorem nv_GaugeCov_curvature_gauge_covariant : hyp% CFT.GaugeCov.curvature_gauge_covariant := by nonvac
theorem nv_GaugeCovSmooth_curvature_gauge_covariant_smooth : hyp% CFT.GaugeCovSmooth.curvature_gauge_covariant_smooth := by nonvac
theorem nv_HeadlineAssemblyYangMillsMassBackreaction_ix4_ym_first_variation_assembly : hyp% CFT.HeadlineAssemblyYangMillsMassBackreaction.ix4_ym_first_variation_assembly := by nonvac
theorem nv_HeadlineAssemblyYangMillsMassBackreaction_xi7c_monopole_partition_assembly : hyp% CFT.HeadlineAssemblyYangMillsMassBackreaction.xi7c_monopole_partition_assembly := by nonvac
theorem nv_IsraelWeakAssembly_normal_stress_jump_identified : hyp% CFT.IsraelWeakAssembly.normal_stress_jump_identified := by nonvac
theorem nv_IsraelWeakAssembly_slice_dumbbell_weak_shellfree : hyp% CFT.IsraelWeakAssembly.slice_dumbbell_weak_shellfree := by nonvac
theorem nv_LiftingSteps_juttner_bound_integrable : hyp% CFT.LiftingSteps.juttner_bound_integrable := by nonvac
theorem nv_LiftingSteps_juttner_integral_to_maxwell : hyp% CFT.LiftingSteps.juttner_integral_to_maxwell := by nonvac
theorem nv_MixingLevelEndpoint_levels_assembly : hyp% CFT.MixingLevelEndpoint.levels_assembly := by nonvac
theorem nv_MixingLevelEndpoint_reducedOp_eigenspaces : hyp% CFT.MixingLevelEndpoint.reducedOp_eigenspaces := by nonvac
theorem nv_NoetherWkbDegree_noether_charge_constant : hyp% CFT.NoetherWkbDegree.noether_charge_constant := by nonvac
theorem nv_NoetherWkbDegree_noether_total_derivative : hyp% CFT.NoetherWkbDegree.noether_total_derivative := by nonvac
theorem nv_PatiSalamEmbeddingNeck_ix15_complex_dimension_classification : hyp% CFT.PatiSalamEmbeddingNeck.ix15_complex_dimension_classification := by nonvac
theorem nv_PatiSalamEmbeddingNeck_ix15_neck_dimension_assembly : hyp% CFT.PatiSalamEmbeddingNeck.ix15_neck_dimension_assembly := by nonvac
theorem nv_PatiSalamEmbeddingNeck_ix15_real_dimension_iff : hyp% CFT.PatiSalamEmbeddingNeck.ix15_real_dimension_iff := by nonvac
theorem nv_PatiSalamEmbeddingNeck_vii8_commute_iff_cross_block_zero : hyp% CFT.PatiSalamEmbeddingNeck.vii8_commute_iff_cross_block_zero := by nonvac
theorem nv_PatiSalamEmbeddingNeck_vii8_one_neutrality_not_enough : hyp% CFT.PatiSalamEmbeddingNeck.vii8_one_neutrality_not_enough := by nonvac
theorem nv_QBij_qinv_left : hyp% CFT.QBij.qinv_left := by nonvac
theorem nv_QBij_qinv_right : hyp% CFT.QBij.qinv_right := by nonvac
theorem nv_QuantumStressJTZeroMode_xv16_potential_sign_and_slope : hyp% CFT.QuantumStressJTZeroMode.xv16_potential_sign_and_slope := by nonvac
theorem nv_QuantumStressJTZeroMode_xv16_w_potential_classification : hyp% CFT.QuantumStressJTZeroMode.xv16_w_potential_classification := by nonvac
theorem nv_QuarticMaxwell_maxwell_divergence : hyp% CFT.QuarticMaxwell.maxwell_divergence := by nonvac
theorem nv_QuarticMaxwell_outer_extremal_unique : hyp% CFT.QuarticMaxwell.outer_extremal_unique := by nonvac
theorem nv_ReducedAction_partial_sq2 : hyp% CFT.ReducedAction.partial_sq2 := by nonvac
theorem nv_ReducedAction_sphDh_realized : hyp% CFT.ReducedAction.sphDh_realized := by nonvac
theorem nv_ReducedAction_ymdA_realized : hyp% CFT.ReducedAction.ymdA_realized := by nonvac
theorem nv_Reinforce_penrose_hypotheses_satisfiable : hyp% CFT.Reinforce.penrose_hypotheses_satisfiable := by nonvac
theorem nv_Residual_neck_linearized : hyp% CFT.Residual.neck_linearized := by nonvac
theorem nv_Residual_neck_not_rigid : hyp% CFT.Residual.neck_not_rigid := by nonvac
theorem nv_S3Partition_partition_function_eq_one_iff : hyp% CFT.S3Partition.partition_function_eq_one_iff := by nonvac
theorem nv_SchwarzschildSectionalDerivation_schwarzschild_sectional_derived : hyp% CFT.SchwarzschildSectionalDerivation.schwarzschild_sectional_derived := by nonvac
theorem nv_SelfDual4_cF_eq : hyp% CFT.SelfDual4.cF_eq := by nonvac
theorem nv_SelfDual4_scalar_eq : hyp% CFT.SelfDual4.scalar_eq := by nonvac
theorem nv_SelfDualPhaseClassification_xi6_mass_entropy_free_energy : hyp% CFT.SelfDualPhaseClassification.xi6_mass_entropy_free_energy := by nonvac
theorem nv_SelfDualPhaseClassification_xii3_cap_polar_and_injective : hyp% CFT.SelfDualPhaseClassification.xii3_cap_polar_and_injective := by nonvac
theorem nv_SelfDualPhaseClassification_xii4_neck_phase_arg_abs : hyp% CFT.SelfDualPhaseClassification.xii4_neck_phase_arg_abs := by nonvac
theorem nv_SlicePhase_phase_constant : hyp% CFT.SlicePhase.phase_constant := by nonvac
theorem nv_SmoothBridge_abelian_gauge_invariance_smooth : hyp% CFT.SmoothBridge.abelian_gauge_invariance_smooth := by nonvac
theorem nv_SpinFrameDeriv_frame_derivatives : hyp% CFT.SpinFrameDeriv.frame_derivatives := by nonvac
theorem nv_UniformEYM_bounce_uniform : hyp% CFT.UniformEYM.bounce_uniform := by nonvac
theorem nv_UniformEYM_linearized_operator : hyp% CFT.UniformEYM.linearized_operator := by nonvac
theorem nv_UniformEYM_linearized_rate : hyp% CFT.UniformEYM.linearized_rate := by nonvac
theorem nv_UniformYM_sphaleron_linearization_assembly : hyp% CFT.UniformYM.sphaleron_linearization_assembly := by nonvac
theorem nv_V2LevelsAssembly_v2_levels_assembly : hyp% CFT.V2LevelsAssembly.v2_levels_assembly := by nonvac
theorem nv_WgcCasimirDirac_xi8_electric_magnetic_wgc_iff : hyp% CFT.WgcCasimirDirac.xi8_electric_magnetic_wgc_iff := by nonvac
theorem nv_WgcCasimirDirac_xv27_B_tau_derivatives : hyp% CFT.WgcCasimirDirac.xv27_B_tau_derivatives := by nonvac
theorem nv_XISignEquality_xi2_neck_radius_sign_classification : hyp% CFT.XISignEquality.xi2_neck_radius_sign_classification := by nonvac
theorem nv_XISignEquality_xi3_expansion_sign_trichotomy : hyp% CFT.XISignEquality.xi3_expansion_sign_trichotomy := by nonvac
theorem nv_XISignEquality_xi3_marginal_time_unique_before_collapse : hyp% CFT.XISignEquality.xi3_marginal_time_unique_before_collapse := by nonvac
theorem nv_XV12XV13XV15Bridges_xv12_hasDerivAt_massFunction : hyp% CFT.XV12XV13XV15Bridges.xv12_hasDerivAt_massFunction := by nonvac
theorem nv_XV12XV13XV15Bridges_xv12_mass_eq_coefficient_sharp : hyp% CFT.XV12XV13XV15Bridges.xv12_mass_eq_coefficient_sharp := by nonvac
theorem nv_XV12XV13XV15Bridges_xv15_rn_factorization_and_roots : hyp% CFT.XV12XV13XV15Bridges.xv15_rn_factorization_and_roots := by nonvac
theorem nv_XV12XV13XV15Bridges_xv15_rn_positive_horizon_iff : hyp% CFT.XV12XV13XV15Bridges.xv15_rn_positive_horizon_iff := by nonvac
theorem nv_XV17Assembly_xv17_extremal_temperature : hyp% CFT.XV17Assembly.xv17_extremal_temperature := by nonvac
theorem nv_XV17Headline_xv17_headline_assembly : hyp% CFT.XV17Headline.xv17_headline_assembly := by nonvac
theorem nv_XV24Assembly_xv24_kn_area_minimum_and_strict : hyp% CFT.XV24Assembly.xv24_kn_area_minimum_and_strict := by nonvac
theorem nv_XV5InvariantAssembly_xv5_invariant_regular_cap_neck : hyp% CFT.XV5InvariantAssembly.xv5_invariant_regular_cap_neck := by nonvac
theorem nv_XV9KIXV23XV29Assembly_xv9i_inversion_action : hyp% CFT.XV9KIXV23XV29Assembly.xv9i_inversion_action := by nonvac
theorem nv_noether_from_lagrangian : hyp% CFT.noether_from_lagrangian := by nonvac

end CFT.NonemptyText
