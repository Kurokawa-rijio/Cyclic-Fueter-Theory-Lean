import CFT.Foundations.CartanEinstein
import CFT.Foundations.ClaimAssembly
import CFT.Foundations.ClaimReinforcement
import CFT.Foundations.HypothesisType
import CFT.Foundations.LorentzPolarDecomposition
import CFT.Junction.DumbbellJunctionNecessity
import CFT.Junction.JunctionUniqueness
import CFT.Junction.RealFunctionClosings
import CFT.Quantum.AreaRadiusWaveEquation
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Quantum.CapDiracPartnerAssembly
import CFT.Quantum.CapOrbitGroup
import CFT.Quantum.CapPhaseGauge
import CFT.Quantum.CapQuantumStates
import CFT.Quantum.ClaimAssemblyXV5To9
import CFT.Quantum.ConformalFrameTheorem
import CFT.Quantum.ConformalKillingAnsatzNecessity
import CFT.Quantum.ConformalKillingBracket
import CFT.Quantum.ConstantAreaData
import CFT.Quantum.DyonNeckAttractor
import CFT.Quantum.EulerPontryaginCanonical
import CFT.Quantum.FermionDiracSpectrum
import CFT.Quantum.HawkingPageAction
import CFT.Quantum.HiggsCapNeck
import CFT.Quantum.HiggsLinearized
import CFT.Quantum.KantowskiSachsWDW
import CFT.Quantum.NeckInvariantConfiguration
import CFT.Quantum.NeckKillingFields
import CFT.Quantum.NeckSpinConnection
import CFT.Quantum.NeckUniqueOnStrip
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Quantum.OscillatorHilbert
import CFT.Quantum.OscillatorSl2
import CFT.Quantum.PhysicalStateUnique
import CFT.Quantum.QuarticMaxwellBlackHole
import CFT.Quantum.S3DiracHeadline
import CFT.Quantum.S3DiracOperator
import CFT.Quantum.S3DiracSpectrum
import CFT.Quantum.S3DiracSquare
import CFT.Quantum.S3YangMillsPartitionFunction
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.Stage4GeometryProofs
import CFT.Quantum.TwistDiracAction
import CFT.Quantum.TwistDiracAssembly
import CFT.Quantum.TwistDiracLevels
import CFT.Quantum.TwoQuantumNumbers
import CFT.Quantum.TwoQuantumNumbersFull
import CFT.Quantum.UniformActionWdw
import CFT.Quantum.UniformModeStates
import CFT.Quantum.XINeckWGCAssembly
import CFT.Spherical.CapNeckConformalAssembly
import CFT.Spherical.CapNeckIntegrals
import CFT.Spherical.ClaimAssemblyXV19To28
import CFT.Spherical.ConformalFrameEHDensity
import CFT.Spherical.ConformalFrameFreeField
import CFT.Spherical.ConformalFrameOmega
import CFT.Spherical.ConstantAreaSlices
import CFT.Spherical.DumbbellBogomolnyBound
import CFT.Spherical.DumbbellShapeCircle
import CFT.Spherical.EYMDStress
import CFT.Spherical.GeneralShapeModes
import CFT.Spherical.HiggsSupportedNeck
import CFT.Spherical.NeckDilatonEquation
import CFT.Spherical.NeckThroatCollapse
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.OmegaLastItems
import CFT.Spherical.SemiclassicalThroatAssembly
import CFT.Spherical.ShapeFluctuationsAreaVolume
import CFT.Spherical.SphericalCanonicalAction
import CFT.Spherical.SphericalDiracThermoClose
import CFT.Spherical.SphericalReducedLagrangianEL
import CFT.Spherical.StaticSmoothnessMap
import CFT.Spherical.WeylMassMagneticSelfEnergy
import CFT.Spherical.XV19VolumeAssembly
import CFT.Spherical.XV24ShapePolarizationAssembly
import CFT.Spherical.XV27Headline
import CFT.Spherical.XV28ThermoAssembly
import CFT.SphericalTheory
import CFT.Unification.CanonicalQuantumFamousAssembly
import CFT.Unification.FamousEquationsCheck
import CFT.Unification.IdeaChecks
import CFT.Unification.JTNeckAssembly
import CFT.Unification.SelfDualConnection
import CFT.Unification.UnificationConsistencyChecks
import CFT.Unification.WeakGravityWindow
import CFT.Unification.XV12CanonicalMassAssembly
import CFT.Unification.XV17ThermodynamicsAssembly

/-!
# 台帳の「完」の定理の仮定をみたす例（XI〜XV、簡単な値で済むもの）
-/

namespace CFT.NonemptyD

theorem nv_Thermo_mass_function : hyp% CFT.Thermo.mass_function := by nonvac

theorem nv_Thermo_lighter_extremal : hyp% CFT.Thermo.lighter_extremal := by nonvac

theorem nv_FixDyn_extremal_iff_critical : hyp% CFT.FixDyn.extremal_iff_critical := by nonvac

theorem nv_FixDyn_critical_radius : hyp% CFT.FixDyn.critical_radius := by nonvac

theorem nv_FixDyn_extremal_mass : hyp% CFT.FixDyn.extremal_mass := by nonvac

theorem nv_QuarticMaxwell_einstein_iff : hyp% CFT.QuarticMaxwell.einstein_iff := by nonvac

theorem nv_QuarticMaxwell_xi2_headline : hyp% CFT.QuarticMaxwell.xi2_headline := by nonvac

theorem nv_FixNeck_front_marginally_trapped : hyp% CFT.FixNeck.front_marginally_trapped := by nonvac

theorem nv_AlphaIII_neck_marginal : hyp% CFT.AlphaIII.neck_marginal := by nonvac

theorem nv_FixNeck_neck_marginal : hyp% CFT.FixNeck.neck_marginal := by nonvac

theorem nv_HiggsNeck_neck_rho : hyp% CFT.HiggsNeck.neck_rho := by nonvac

theorem nv_HiggsNeck_force_W_zero : hyp% CFT.HiggsNeck.force_W_zero := by nonvac

theorem nv_HiggsNeck_force_H_zero : hyp% CFT.HiggsNeck.force_H_zero := by nonvac

theorem nv_HiggsNeck_w_mass_neck : hyp% CFT.HiggsNeck.w_mass_neck := by nonvac

theorem nv_HiggsNeck_planck_condition : hyp% CFT.HiggsNeck.planck_condition := by nonvac

theorem nv_HiggsConf_eqW_linearized : hyp% CFT.HiggsConf.eqW_linearized := by nonvac

theorem nv_CartanEinstein_quad_expansion : hyp% CFT.CartanEinstein.quad_expansion := by nonvac

theorem nv_HiggsNeck_quad_expansion : hyp% CFT.HiggsNeck.quad_expansion := by nonvac

theorem nv_Unify_energy_conserved : hyp% CFT.Unify.energy_conserved := by nonvac

theorem nv_RR_rr_dyon_bf : hyp% CFT.RR.rr_dyon_bf := by nonvac

theorem nv_OC_oc_attractor : hyp% CFT.OC.oc_attractor := by nonvac

theorem nv_OC_oc_EB : hyp% CFT.OC.oc_EB := by nonvac

theorem nv_DyonNeck_neck_iff : hyp% CFT.DyonNeck.neck_iff := by nonvac

theorem nv_OL_ol_hp_sign : hyp% CFT.OL.ol_hp_sign := by nonvac

theorem nv_OL_ol_hp_temperature : hyp% CFT.OL.ol_hp_temperature := by nonvac

theorem nv_XIAssembly_xi6_hawking_page_phase_diagram : hyp% CFT.XIAssembly.xi6_hawking_page_phase_diagram := by nonvac

theorem nv_HawkingPage_xi6_headline : hyp% CFT.HawkingPage.xi6_headline := by nonvac

theorem nv_OC_oc_higgs_sym : hyp% CFT.OC.oc_higgs_sym := by nonvac

theorem nv_HiggsConf_cap_with_constant_exists : hyp% CFT.HiggsConf.cap_with_constant_exists := by nonvac

theorem nv_Assembly_id_bogomolny_first : hyp% CFT.Assembly.id_bogomolny_first := by nonvac

theorem nv_ID_id_Z_integral : hyp% CFT.ID.id_Z_integral := by nonvac

theorem nv_ID_id_bog1 : hyp% CFT.ID.id_bog1 := by nonvac

theorem nv_ID_id_bog1_form : hyp% CFT.ID.id_bog1_form := by nonvac

theorem nv_ID_id_bog2 : hyp% CFT.ID.id_bog2 := by nonvac

theorem nv_ID_id_Z_sinh : hyp% CFT.ID.id_Z_sinh := by nonvac

theorem nv_WGC_wgc_monopole : hyp% CFT.WGC.wgc_monopole := by nonvac

theorem nv_WGC_wgc_window : hyp% CFT.WGC.wgc_window := by nonvac

theorem nv_WGC_wgc_window_nonempty : hyp% CFT.WGC.wgc_window_nonempty := by nonvac

theorem nv_WGC_wgc_lambda_id : hyp% CFT.WGC.wgc_lambda_id := by nonvac

theorem nv_WGC_wgc_lambda : hyp% CFT.WGC.wgc_lambda := by nonvac

theorem nv_WGC_wgc_fl : hyp% CFT.WGC.wgc_fl := by nonvac

theorem nv_Polar_ch2 : hyp% CFT.Polar.ch2 := by nonvac

theorem nv_SelfDual_curvature_real : hyp% CFT.SelfDual.curvature_real := by nonvac

theorem nv_SelfDual_norm_c : hyp% CFT.SelfDual.norm_c := by nonvac

theorem nv_SelfDual_phase_lemma : hyp% CFT.SelfDual.phase_lemma := by nonvac

theorem nv_SelfDual_cap_hubble : hyp% CFT.SelfDual.cap_hubble := by nonvac

theorem nv_SelfDual_cap_modulus : hyp% CFT.SelfDual.cap_modulus := by nonvac

theorem nv_SelfDual_cap_rhs : hyp% CFT.SelfDual.cap_rhs := by nonvac

theorem nv_SelfDual_neck_extrinsic : hyp% CFT.SelfDual.neck_extrinsic := by nonvac

theorem nv_NeckSpin_neckKup_eq : hyp% CFT.NeckSpin.neckKup_eq := by nonvac

theorem nv_AlphaIntegrals_neck_constraint : hyp% CFT.AlphaIntegrals.neck_constraint := by nonvac

theorem nv_SelfDual_neck_constraint : hyp% CFT.SelfDual.neck_constraint := by nonvac

theorem nv_QG23Canonical_constraint_iff : hyp% CFT.QG23Canonical.constraint_iff := by nonvac

theorem nv_NeckSpin_constraint_iff : hyp% CFT.NeckSpin.constraint_iff := by nonvac

theorem nv_SelfDual_real_part : hyp% CFT.SelfDual.real_part := by nonvac

theorem nv_SelfDual_cap_real_part : hyp% CFT.SelfDual.cap_real_part := by nonvac

theorem nv_CapNeckAssembly_xii6_neck_testB : hyp% CFT.CapNeckAssembly.xii6_neck_testB := by nonvac

theorem nv_Conformal_cap_box : hyp% CFT.Conformal.cap_box := by nonvac

theorem nv_Conformal_neck_coordinate : hyp% CFT.Conformal.neck_coordinate := by nonvac

theorem nv_Conformal_eta_cap : hyp% CFT.Conformal.eta_cap := by nonvac

theorem nv_Assembly_rr_general_W_realizable : hyp% CFT.Assembly.rr_general_W_realizable := by nonvac

theorem nv_RR_rr_general_W_rpp : hyp% CFT.RR.rr_general_W_rpp := by nonvac

theorem nv_RR_rr_general_W_any : hyp% CFT.RR.rr_general_W_any := by nonvac

theorem nv_JU_ju_C1_auto : hyp% CFT.JU.ju_C1_auto := by nonvac

theorem nv_JU_ju_cap_second : hyp% CFT.JU.ju_cap_second := by nonvac

theorem nv_DS_ds_weyl_mass : hyp% CFT.DS.ds_weyl_mass := by nonvac

theorem nv_DS_ds_mass_u : hyp% CFT.DS.ds_mass_u := by nonvac

theorem nv_DS_ds_N_u : hyp% CFT.DS.ds_N_u := by nonvac

theorem nv_WeylMass_weyl_eq_three_N_div_r_sq_and_flat_iff : hyp% CFT.WeylMass.weyl_eq_three_N_div_r_sq_and_flat_iff := by nonvac

theorem nv_Assembly_ds2_bound_saturated : hyp% CFT.Assembly.ds2_bound_saturated := by nonvac

theorem nv_DS_ds2_mass_prime : hyp% CFT.DS.ds2_mass_prime := by nonvac

theorem nv_DS_ds2_bogomolny : hyp% CFT.DS.ds2_bogomolny := by nonvac

theorem nv_DS_ds2_num : hyp% CFT.DS.ds2_num := by nonvac

theorem nv_DS_ds2_W_ge : hyp% CFT.DS.ds2_W_ge := by nonvac

theorem nv_DS_ds2_saturated : hyp% CFT.DS.ds2_saturated := by nonvac

theorem nv_DS_ds2_friedmann : hyp% CFT.DS.ds2_friedmann := by nonvac

theorem nv_Conformal_periodic : hyp% CFT.Conformal.periodic := by nonvac

theorem nv_Conformal_energy_balance : hyp% CFT.Conformal.energy_balance := by nonvac

theorem nv_CapNeckAssembly_xiii6_minisuperspace_general : hyp% CFT.CapNeckAssembly.xiii6_minisuperspace_general := by nonvac

theorem nv_CapNeckAssembly_xiii6_energy_nonpos : hyp% CFT.CapNeckAssembly.xiii6_energy_nonpos := by nonvac

theorem nv_AlphaIntegrals_cap_energy : hyp% CFT.AlphaIntegrals.cap_energy := by nonvac

theorem nv_Conformal_cap_energy : hyp% CFT.Conformal.cap_energy := by nonvac

theorem nv_Conformal_ground_state : hyp% CFT.Conformal.ground_state := by nonvac

theorem nv_Smooth_no_static_throat : hyp% CFT.Smooth.no_static_throat := by nonvac

theorem nv_Smooth_throat_mode : hyp% CFT.Smooth.throat_mode := by nonvac

theorem nv_Smooth_bf_violation : hyp% CFT.Smooth.bf_violation := by nonvac

theorem nv_SemiclassicalThroat_throat_bf_oscillation : hyp% CFT.SemiclassicalThroat.throat_bf_oscillation := by nonvac

theorem nv_SemiclassicalThroat_throat_mode_antiperiodic : hyp% CFT.SemiclassicalThroat.throat_mode_antiperiodic := by nonvac

theorem nv_SemiclassicalThroat_throat_mode_zeros : hyp% CFT.SemiclassicalThroat.throat_mode_zeros := by nonvac

theorem nv_TwoN_Osc_quantum_n : hyp% CFT.TwoN.Osc.quantum_n := by nonvac

theorem nv_TwoN_Osc_phi_orthogonal : hyp% CFT.TwoN.Osc.phi_orthogonal := by nonvac

theorem nv_TwoN_Osc_toFun_isometry : hyp% CFT.TwoN.Osc.toFun_isometry := by nonvac

theorem nv_TwoN_principal_shift_unitary : hyp% CFT.TwoN.principal_shift_unitary := by nonvac

theorem nv_TwoN_principal_shift_casimir : hyp% CFT.TwoN.principal_shift_casimir := by nonvac

theorem nv_TwoN_principal_shift_minusOne : hyp% CFT.TwoN.principal_shift_minusOne := by nonvac

theorem nv_TwoN_static_weight : hyp% CFT.TwoN.static_weight := by nonvac

theorem nv_TwoN_delta_both : hyp% CFT.TwoN.delta_both := by nonvac

theorem nv_TwoN_static_third_deriv : hyp% CFT.TwoN.static_third_deriv := by nonvac

theorem nv_TwoN_neck_ym_from_4d : hyp% CFT.TwoN.neck_ym_from_4d := by nonvac

theorem nv_TwoN_discrete_unitary : hyp% CFT.TwoN.discrete_unitary := by nonvac

theorem nv_TwoN_principal_unitary : hyp% CFT.TwoN.principal_unitary := by nonvac

theorem nv_TwoN_principal_casimir : hyp% CFT.TwoN.principal_casimir := by nonvac

theorem nv_TwoN_neck_killing : hyp% CFT.TwoN.neck_killing := by nonvac

theorem nv_TwoN_neck_sl2 : hyp% CFT.TwoN.neck_sl2 := by nonvac

theorem nv_TwoN_ym_linearized : hyp% CFT.TwoN.ym_linearized := by nonvac

theorem nv_TwoN_weight_roots : hyp% CFT.TwoN.weight_roots := by nonvac

theorem nv_OC_oc_discrete_casimir : hyp% CFT.OC.oc_discrete_casimir := by nonvac

theorem nv_OC_oc_principal : hyp% CFT.OC.oc_principal := by nonvac

theorem nv_OC_oc_node_spacing : hyp% CFT.OC.oc_node_spacing := by nonvac

theorem nv_SemiclassicalThroat_two_n_casimir_separated : hyp% CFT.SemiclassicalThroat.two_n_casimir_separated := by nonvac

theorem nv_Stage4_static_iff : hyp% CFT.Stage4.static_iff := by nonvac

theorem nv_TwoN_static_iff : hyp% CFT.TwoN.static_iff := by nonvac

theorem nv_Z9_static_iff : hyp% CFT.Z9.static_iff := by nonvac

theorem nv_TwistDirac_static_solution : hyp% CFT.TwistDirac.static_solution := by nonvac

theorem nv_TwoN_static_solution : hyp% CFT.TwoN.static_solution := by nonvac

theorem nv_Smooth_superpos_null : hyp% CFT.Smooth.superpos_null := by nonvac

theorem nv_OQ_oq_M_superpos : hyp% CFT.OQ.oq_M_superpos := by nonvac

theorem nv_OQ_oq_product : hyp% CFT.OQ.oq_product := by nonvac

theorem nv_OQ_oq_action_quadratic : hyp% CFT.OQ.oq_action_quadratic := by nonvac

theorem nv_ConformalEHDensity_eh_density_conformal_frame : hyp% CFT.ConformalEHDensity.eh_density_conformal_frame := by nonvac

theorem nv_ConformalFreeField_ym_density_conformal_invariant : hyp% CFT.ConformalFreeField.ym_density_conformal_invariant := by nonvac

theorem nv_ConformalFreeField_conformal_frame_separation : hyp% CFT.ConformalFreeField.conformal_frame_separation := by nonvac

theorem nv_ConformalFreeField_cap_constraint_coupling : hyp% CFT.ConformalFreeField.cap_constraint_coupling := by nonvac

theorem nv_ConformalEinstein_xv1_conformal_frame_headline : hyp% CFT.ConformalEinstein.xv1_conformal_frame_headline := by nonvac

theorem nv_ConformalEinstein_xv1_conformal_frame_at : hyp% CFT.ConformalEinstein.xv1_conformal_frame_at := by nonvac

theorem nv_OQ_oq_radius_wave : hyp% CFT.OQ.oq_radius_wave := by nonvac

theorem nv_OQ_oq_cap_dalembert : hyp% CFT.OQ.oq_cap_dalembert := by nonvac

theorem nv_AreaRadius_radius_wave_of_omega : hyp% CFT.AreaRadius.radius_wave_of_omega := by nonvac

theorem nv_AreaRadius_cap_radius_wave : hyp% CFT.AreaRadius.cap_radius_wave := by nonvac

theorem nv_OQ_oq_periodic : hyp% CFT.OQ.oq_periodic := by nonvac

theorem nv_OQ_oq_antipodal : hyp% CFT.OQ.oq_antipodal := by nonvac

theorem nv_SemiclassicalThroat_periodic_antipodal : hyp% CFT.SemiclassicalThroat.periodic_antipodal := by nonvac

theorem nv_OQ_oq_neck_unique : hyp% CFT.OQ.oq_neck_unique := by nonvac

theorem nv_OC_oc_invariant_not_regular : hyp% CFT.OC.oc_invariant_not_regular := by nonvac

theorem nv_NeckInvariant_cap_not_invariant : hyp% CFT.NeckInvariant.cap_not_invariant := by nonvac

theorem nv_OQ_oq_sl2_bracket : hyp% CFT.OQ.oq_sl2_bracket := by nonvac

theorem nv_ConformalKilling_sl2_bracket_relations : hyp% CFT.ConformalKilling.sl2_bracket_relations := by nonvac

theorem nv_ConformalKilling_constraintDeterminesW_pointwise_iff : hyp% CFT.ConformalKilling.constraintDeterminesW_pointwise_iff := by nonvac

theorem nv_OQ_oq_neck_invariant : hyp% CFT.OQ.oq_neck_invariant := by nonvac

theorem nv_ClaimAssemblyXV_xv7_neck_unique_and_invariant : hyp% CFT.ClaimAssemblyXV.xv7_neck_unique_and_invariant := by nonvac

theorem nv_NeckInvariant_invariant_w_not_forced_zero : hyp% CFT.NeckInvariant.invariant_w_not_forced_zero := by nonvac

theorem nv_NeckIsometry_neck_unique_iff : hyp% CFT.NeckIsometry.neck_unique_iff := by nonvac

theorem nv_NeckIsometry_invariant_iff : hyp% CFT.NeckIsometry.invariant_iff := by nonvac

theorem nv_NeckIsometry_killing_iff_span : hyp% CFT.NeckIsometry.killing_iff_span := by nonvac

theorem nv_NeckIsometry_capOrbit_iff : hyp% CFT.NeckIsometry.capOrbit_iff := by nonvac

theorem nv_CapPhase_xv8_local : hyp% CFT.CapPhase.xv8_local := by nonvac

theorem nv_CapPhase_Cxi_eq_om6 : hyp% CFT.CapPhase.Cxi_eq_om6 := by nonvac

theorem nv_CapPhase_constraint_iff_gauge : hyp% CFT.CapPhase.constraint_iff_gauge := by nonvac

theorem nv_CapPhase_canonical_coords : hyp% CFT.CapPhase.canonical_coords := by nonvac

theorem nv_CapPhase_opQ_constraint : hyp% CFT.CapPhase.opQ_constraint := by nonvac

theorem nv_CapPhase_gv_is_mode : hyp% CFT.CapPhase.gv_is_mode := by nonvac

theorem nv_CapPhase_constraint_phases : hyp% CFT.CapPhase.constraint_phases := by nonvac

theorem nv_CapPhase_opQ_comm : hyp% CFT.CapPhase.opQ_comm := by nonvac

theorem nv_PhysState_physical_state_unique : hyp% CFT.PhysState.physical_state_unique := by nonvac

theorem nv_PhysState_group_average : hyp% CFT.PhysState.group_average := by nonvac

theorem nv_UniformEYM_uniform_hamiltonian : hyp% CFT.UniformEYM.uniform_hamiltonian := by nonvac

theorem nv_UniformEYM_wdw_from_action : hyp% CFT.UniformEYM.wdw_from_action := by nonvac

theorem nv_UniformStates_uniform_states : hyp% CFT.UniformStates.uniform_states := by nonvac

theorem nv_UniformStates_clock_solution : hyp% CFT.UniformStates.clock_solution := by nonvac

theorem nv_OL_ol_reduced_action : hyp% CFT.OL.ol_reduced_action := by nonvac

theorem nv_OL_ol_gauge_k2 : hyp% CFT.OL.ol_gauge_k2 := by nonvac

theorem nv_OL_ol_gauge_count : hyp% CFT.OL.ol_gauge_count := by nonvac

theorem nv_ClaimAssemblyXV_xv8_reduced_density_eq_wave : hyp% CFT.ClaimAssemblyXV.xv8_reduced_density_eq_wave := by nonvac

theorem nv_ClaimAssemblyXV_xv8_reduced_density_zero_iff : hyp% CFT.ClaimAssemblyXV.xv8_reduced_density_zero_iff := by nonvac

theorem nv_KS_ks_hamiltonian : hyp% CFT.KS.ks_hamiltonian := by nonvac

theorem nv_KS_ks_rn : hyp% CFT.KS.ks_rn := by nonvac

theorem nv_KS_ks_hj : hyp% CFT.KS.ks_hj := by nonvac

theorem nv_KS_ks_inversion_theta : hyp% CFT.KS.ks_inversion_theta := by nonvac

theorem nv_KS_ks_inversion_sigma : hyp% CFT.KS.ks_inversion_sigma := by nonvac

theorem nv_KS_ks_fold_id : hyp% CFT.KS.ks_fold_id := by nonvac

theorem nv_KS_ks_fold_le : hyp% CFT.KS.ks_fold_le := by nonvac

theorem nv_KS_ks_fold_eq : hyp% CFT.KS.ks_fold_eq := by nonvac

theorem nv_KS_ks_inverted : hyp% CFT.KS.ks_inverted := by nonvac

theorem nv_Assembly_id_inversion_action_sign : hyp% CFT.Assembly.id_inversion_action_sign := by nonvac

theorem nv_ID_id_inv_kinetic : hyp% CFT.ID.id_inv_kinetic := by nonvac

theorem nv_ID_id_inv_potential : hyp% CFT.ID.id_inv_potential := by nonvac

theorem nv_CANEL_cov_density_eq_lag_computed : hyp% CFT.CANEL.cov_density_eq_lag_computed := by nonvac

theorem nv_CANEL_el_W_from_lag : hyp% CFT.CANEL.el_W_from_lag := by nonvac

theorem nv_CANEL_el_r_from_lag : hyp% CFT.CANEL.el_r_from_lag := by nonvac

theorem nv_CANEL_el_omega_from_lag : hyp% CFT.CANEL.el_omega_from_lag := by nonvac

theorem nv_CANEL_total_deriv_omega : hyp% CFT.CANEL.total_deriv_omega := by nonvac

theorem nv_Spherical_spherical_field_equations : hyp% CFT.Spherical.spherical_field_equations := by nonvac

theorem nv_CAN_can_el_Om_of : hyp% CFT.CAN.can_el_Om_of := by nonvac

theorem nv_CAN_can_el_W_of : hyp% CFT.CAN.can_el_W_of := by nonvac

theorem nv_CAN_can_el_r_of : hyp% CFT.CAN.can_el_r_of := by nonvac

theorem nv_CAN_can_mass_identity : hyp% CFT.CAN.can_mass_identity := by nonvac

theorem nv_CAN_can_F : hyp% CFT.CAN.can_F := by nonvac

theorem nv_CAN_can_ks_match : hyp% CFT.CAN.can_ks_match := by nonvac

theorem nv_CanonicalQuantumFamous_xv12_mass_constraint_defect : hyp% CFT.CanonicalQuantumFamous.xv12_mass_constraint_defect := by nonvac

theorem nv_CanonicalQuantumFamous_xv12_mass_eq_iff_combination : hyp% CFT.CanonicalQuantumFamous.xv12_mass_eq_iff_combination := by nonvac

theorem nv_XV12CanonicalMass_xv12_constraints_iff_mass_eq_and_momentum : hyp% CFT.XV12CanonicalMass.xv12_constraints_iff_mass_eq_and_momentum := by nonvac

theorem nv_FAM_fam_birkhoff_u : hyp% CFT.FAM.fam_birkhoff_u := by nonvac

theorem nv_FAM_fam_rn_mass : hyp% CFT.FAM.fam_rn_mass := by nonvac

theorem nv_CanonicalQuantumFamous_xv15_rn_mass_F : hyp% CFT.CanonicalQuantumFamous.xv15_rn_mass_F := by nonvac

theorem nv_FAM_fam_jt_U0 : hyp% CFT.FAM.fam_jt_U0 := by nonvac

theorem nv_FAM_fam_jt_slope : hyp% CFT.FAM.fam_jt_slope := by nonvac

theorem nv_FAM_fam_jt_coeff : hyp% CFT.FAM.fam_jt_coeff := by nonvac

theorem nv_FAM_fam_jt_S0 : hyp% CFT.FAM.fam_jt_S0 := by nonvac

theorem nv_FAM_fam_jt_Wmass : hyp% CFT.FAM.fam_jt_Wmass := by nonvac

theorem nv_FAM_fam_no_real_dim : hyp% CFT.FAM.fam_no_real_dim := by nonvac

theorem nv_CanonicalQuantumFamous_xv16_jt_density_expansion : hyp% CFT.CanonicalQuantumFamous.xv16_jt_density_expansion := by nonvac

theorem nv_JTNeck_xv16_jt_neck_assembly : hyp% CFT.JTNeck.xv16_jt_neck_assembly := by nonvac

theorem nv_FAM_fam_hawking_slope : hyp% CFT.FAM.fam_hawking_slope := by nonvac

theorem nv_FAM_fam_schw_T : hyp% CFT.FAM.fam_schw_T := by nonvac

theorem nv_FAM_fam_extremal_T : hyp% CFT.FAM.fam_extremal_T := by nonvac

theorem nv_FAM_fam_first_law : hyp% CFT.FAM.fam_first_law := by nonvac

theorem nv_CanonicalQuantumFamous_xv17_rn_first_law_from_slope : hyp% CFT.CanonicalQuantumFamous.xv17_rn_first_law_from_slope := by nonvac

theorem nv_CanonicalQuantumFamous_xv17_schwarzschild_temperature_from_slope : hyp% CFT.CanonicalQuantumFamous.xv17_schwarzschild_temperature_from_slope := by nonvac

theorem nv_XV17Assembly_xv17_first_law_deriv_assembly : hyp% CFT.XV17Assembly.xv17_first_law_deriv_assembly := by nonvac

theorem nv_XV17Assembly_xv17_schwarzschild_first_law : hyp% CFT.XV17Assembly.xv17_schwarzschild_first_law := by nonvac

theorem nv_Reinforce_hagedorn_unique : hyp% CFT.Reinforce.hagedorn_unique := by nonvac

theorem nv_FAM_fam_hagedorn : hyp% CFT.FAM.fam_hagedorn := by nonvac

theorem nv_S3Partition_partition_function_tsum : hyp% CFT.S3Partition.partition_function_tsum := by nonvac

theorem nv_FER_vol_cap : hyp% CFT.FER.vol_cap := by nonvac

theorem nv_FER_vol_total : hyp% CFT.FER.vol_total := by nonvac

theorem nv_FER_vol_neck_length : hyp% CFT.FER.vol_neck_length := by nonvac

theorem nv_FER_vol_static_cap : hyp% CFT.FER.vol_static_cap := by nonvac

theorem nv_FER_vol_no_neck : hyp% CFT.FER.vol_no_neck := by nonvac

theorem nv_ClaimAssemblyXV19_xv19_volume_determines_neck_length_unique : hyp% CFT.ClaimAssemblyXV19.xv19_volume_determines_neck_length_unique := by nonvac

theorem nv_XV19Assembly_xv19_neck_equation_solvable_iff : hyp% CFT.XV19Assembly.xv19_neck_equation_solvable_iff := by nonvac

theorem nv_FER_fer_free_plus : hyp% CFT.FER.fer_free_plus := by nonvac

theorem nv_FER_fer_free_minus : hyp% CFT.FER.fer_free_minus := by nonvac

theorem nv_FER_fer_hedgehog : hyp% CFT.FER.fer_hedgehog := by nonvac

theorem nv_FER_fer_hedgehog_zero : hyp% CFT.FER.fer_hedgehog_zero := by nonvac

theorem nv_FER_fer_triplet : hyp% CFT.FER.fer_triplet := by nonvac

theorem nv_FER_fer_j_half : hyp% CFT.FER.fer_j_half := by nonvac

theorem nv_ClaimAssemblyXV19_xv20_hedgehog_zero_iff_and_sign : hyp% CFT.ClaimAssemblyXV19.xv20_hedgehog_zero_iff_and_sign := by nonvac

theorem nv_ClaimAssemblyXV19_xv20_free_spectrum_pair : hyp% CFT.ClaimAssemblyXV19.xv20_free_spectrum_pair := by nonvac

theorem nv_ClaimAssemblyXV19_xv20_j_half_eigenvalues : hyp% CFT.ClaimAssemblyXV19.xv20_j_half_eigenvalues := by nonvac

theorem nv_S3Op_dirac_eq_K : hyp% CFT.S3Op.dirac_eq_K := by nonvac

theorem nv_S3Op_free_spectrum_iff : hyp% CFT.S3Op.free_spectrum_iff := by nonvac

theorem nv_S3Op_zeroMode_iff_mem_span : hyp% CFT.S3Op.zeroMode_iff_mem_span := by nonvac

theorem nv_S3Op_xv20_half_levels : hyp% CFT.S3Op.xv20_half_levels := by nonvac

theorem nv_FER_fer_susy_factor : hyp% CFT.FER.fer_susy_factor := by nonvac

theorem nv_FER_fer_cap_partner : hyp% CFT.FER.fer_cap_partner := by nonvac

theorem nv_FER_fer_tower_d1 : hyp% CFT.FER.fer_tower_d1 := by nonvac

theorem nv_FER_fer_tower_d2 : hyp% CFT.FER.fer_tower_d2 := by nonvac

theorem nv_FER_fer_tower : hyp% CFT.FER.fer_tower := by nonvac

theorem nv_FER_fer_zero_mode_neck : hyp% CFT.FER.fer_zero_mode_neck := by nonvac

theorem nv_ClaimAssemblyXV19_xv21_tower_zero_iff : hyp% CFT.ClaimAssemblyXV19.xv21_tower_zero_iff := by nonvac

theorem nv_TwistDirac_coframe_det : hyp% CFT.TwistDirac.coframe_det := by nonvac

theorem nv_TwistDirac_cap_weyl_iff : hyp% CFT.TwistDirac.cap_weyl_iff := by nonvac

theorem nv_TwistDirac_cap_levels_iff : hyp% CFT.TwistDirac.cap_levels_iff := by nonvac

theorem nv_TwistDirac_dumbbell_zero_mode_unique : hyp% CFT.TwistDirac.dumbbell_zero_mode_unique := by nonvac

theorem nv_CapDiracPartner_partner_factorizations : hyp% CFT.CapDiracPartner.partner_factorizations := by nonvac

theorem nv_FER_fer_constraint_prop : hyp% CFT.FER.fer_constraint_prop := by nonvac

theorem nv_FER_fer_ym_conservation : hyp% CFT.FER.fer_ym_conservation := by nonvac

theorem nv_GEN_gen_unimodular : hyp% CFT.GEN.gen_unimodular := by nonvac

theorem nv_GEN_gen_trace_free : hyp% CFT.GEN.gen_trace_free := by nonvac

theorem nv_GEN_gen_shear : hyp% CFT.GEN.gen_shear := by nonvac

theorem nv_GEN_gen_focusing : hyp% CFT.GEN.gen_focusing := by nonvac

theorem nv_GEN_gen_kn_area : hyp% CFT.GEN.gen_kn_area := by nonvac

theorem nv_GEN_gen_kn_area_ge : hyp% CFT.GEN.gen_kn_area_ge := by nonvac

theorem nv_GEN_gen_kn_round_iff : hyp% CFT.GEN.gen_kn_round_iff := by nonvac

theorem nv_ClaimAssemblyXV19_xv24_shape_unimodular_shear : hyp% CFT.ClaimAssemblyXV19.xv24_shape_unimodular_shear := by nonvac

theorem nv_ClaimAssemblyXV19_xv24_shape_trace_free : hyp% CFT.ClaimAssemblyXV19.xv24_shape_trace_free := by nonvac

theorem nv_XV24Assembly_xv24_round_iff_beta_eq_zero : hyp% CFT.XV24Assembly.xv24_round_iff_beta_eq_zero := by nonvac

theorem nv_XV24Assembly_xv24_shear_eq_zero_iff : hyp% CFT.XV24Assembly.xv24_shear_eq_zero_iff := by nonvac

theorem nv_SF_sf_volume_rate : hyp% CFT.SF.sf_volume_rate := by nonvac

theorem nv_SF_sf_weight_volume : hyp% CFT.SF.sf_weight_volume := by nonvac

theorem nv_SF_sf_weight_area : hyp% CFT.SF.sf_weight_area := by nonvac

theorem nv_SF_sf_quantum_focus : hyp% CFT.SF.sf_quantum_focus := by nonvac

theorem nv_CA_ca_turning : hyp% CFT.CA.ca_turning := by nonvac

theorem nv_CA_ca_neck_fixed : hyp% CFT.CA.ca_neck_fixed := by nonvac

theorem nv_CA_ca_soliton_deriv : hyp% CFT.CA.ca_soliton_deriv := by nonvac

theorem nv_ConstantArea_periodic_profile : hyp% CFT.ConstantArea.periodic_profile := by nonvac

theorem nv_ConstantArea_soliton_data : hyp% CFT.ConstantArea.soliton_data := by nonvac

theorem nv_SC_sc_number : hyp% CFT.SC.sc_number := by nonvac

theorem nv_SC_sc_B_u : hyp% CFT.SC.sc_B_u := by nonvac

theorem nv_SC_sc_tau_v : hyp% CFT.SC.sc_tau_v := by nonvac

theorem nv_SC_sc_conservation : hyp% CFT.SC.sc_conservation := by nonvac

theorem nv_ClaimAssemblyXV19_xv27_fermion_number_conservation : hyp% CFT.ClaimAssemblyXV19.xv27_fermion_number_conservation := by nonvac

theorem nv_EYMD_xv27_neck_example : hyp% CFT.EYMD.xv27_neck_example := by nonvac

theorem nv_EYMD_current_variation : hyp% CFT.EYMD.current_variation := by nonvac

theorem nv_SC_sc_cone : hyp% CFT.SC.sc_cone := by nonvac

theorem nv_SC_sc_cone_flat : hyp% CFT.SC.sc_cone_flat := by nonvac

theorem nv_SC_sc_temperature : hyp% CFT.SC.sc_temperature := by nonvac

theorem nv_ClaimAssemblyXV19_xv28_temperature_iff : hyp% CFT.ClaimAssemblyXV19.xv28_temperature_iff := by nonvac

theorem nv_XV28Assembly_xv28_smooth_period_unique : hyp% CFT.XV28Assembly.xv28_smooth_period_unique := by nonvac

end CFT.NonemptyD
