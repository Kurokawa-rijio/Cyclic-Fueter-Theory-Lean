import CFT.Foundations.HypothesisType
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Quantum.GravitonFock
import CFT.Quantum.GravitonModeGeneralSolution
import CFT.Quantum.SchwarzianAmplitude
import CFT.Quantum.SchwarzianClassical
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.SchwarzianDensityHeadline
import CFT.Quantum.SchwarzianEigenfunction
import CFT.Quantum.SchwarzianLaplace
import CFT.Quantum.SchwarzianStateDensity
import CFT.Quantum.TTTensorReal
import CFT.Quantum.TTTensorSpectrum
import CFT.Spherical.DumbbellC1InfiniteSequence
import CFT.Spherical.DumbbellClockLift
import CFT.Spherical.DumbbellClockSequence
import CFT.Spherical.DumbbellShapeAssembly
import CFT.Spherical.DumbbellShapeCircle
import CFT.Spherical.DumbbellShapeHeadline
import CFT.Spherical.OpenItemsSplit
import CFT.Unification.ConvexWzwDensityBridges
import CFT.Unification.IdeaChecks
import CFT.Unification.MixingLevelEndpointAssembly

/-!
# 台帳の「完」の定理の仮定をみたす例（XIII.4-B・XV.9・XV.10-T・IX.29、自動で見つかるもの）
-/

namespace CFT.NonemptyNew

set_option maxHeartbeats 0

theorem nv_SchwEigen_psi_eq : hyp% CFT.SchwEigen.psi_eq := by nonvac
theorem nv_SchwEigen_psi_asymptotic : hyp% CFT.SchwEigen.psi_asymptotic := by nonvac
theorem nv_SchwEigen_gamma_sq : hyp% CFT.SchwEigen.gamma_sq := by nonvac
theorem nv_SchwEigen_box_norm : hyp% CFT.SchwEigen.box_norm := by nonvac
theorem nv_SchwEigen_ratio_lim : hyp% CFT.SchwEigen.ratio_lim := by nonvac
theorem nv_SchwEigen_mu_eq : hyp% CFT.SchwEigen.mu_eq := by nonvac
theorem nv_SchwEigen_heat_limit : hyp% CFT.SchwEigen.heat_limit := by nonvac
theorem nv_SchwEigen_partition : hyp% CFT.SchwEigen.partition := by nonvac
theorem nv_SchwEigen_mean_energy : hyp% CFT.SchwEigen.mean_energy := by nonvac
theorem nv_SchwLaplace_density_laplace : hyp% CFT.SchwLaplace.density_laplace := by nonvac
theorem nv_ConvexWzwDensity_ix29_general_energy_temperature : hyp% CFT.ConvexWzwDensity.ix29_general_energy_temperature := by nonvac
theorem nv_Thermo_laplace_exponent : hyp% CFT.Thermo.laplace_exponent := by nonvac
theorem nv_Thermo_micro_temperature : hyp% CFT.Thermo.micro_temperature := by nonvac
theorem nv_FixDyn_micro_exact_deriv : hyp% CFT.FixDyn.micro_exact_deriv := by nonvac
theorem nv_FixDyn_coth_eq : hyp% CFT.FixDyn.coth_eq := by nonvac
theorem nv_FixDyn_micro_exact_bound : hyp% CFT.FixDyn.micro_exact_bound := by nonvac
theorem nv_FixDyn_canonical_vs_micro : hyp% CFT.FixDyn.canonical_vs_micro := by nonvac
theorem nv_DumbbellClock_solution_iff_clock : hyp% CFT.DumbbellClock.solution_iff_clock := by nonvac
theorem nv_DumbbellClock_clock_to_seq : hyp% CFT.DumbbellClock.clock_to_seq := by nonvac
theorem nv_DumbbellClock_necks_realized : hyp% CFT.DumbbellClock.necks_realized := by nonvac
theorem nv_DumbbellClock_slice_exists : hyp% CFT.DumbbellClock.slice_exists := by nonvac
theorem nv_DumbbellClock_direction_iff_disc : hyp% CFT.DumbbellClock.direction_iff_disc := by nonvac
theorem nv_DS_ds_circle_of_flat : hyp% CFT.DS.ds_circle_of_flat := by nonvac
theorem nv_DS_ds_cap_on_circle : hyp% CFT.DS.ds_cap_on_circle := by nonvac
theorem nv_DS_ds_neck_on_circle : hyp% CFT.DS.ds_neck_on_circle := by nonvac
theorem nv_DS_ds_cap_disc : hyp% CFT.DS.ds_cap_disc := by nonvac
theorem nv_DS_ds_slope_disc : hyp% CFT.DS.ds_slope_disc := by nonvac
theorem nv_DS_ds_slope_real : hyp% CFT.DS.ds_slope_real := by nonvac
theorem nv_DS_ds_branch : hyp% CFT.DS.ds_branch := by nonvac
theorem nv_DumbbellAssembly_circle_and_branch : hyp% CFT.DumbbellAssembly.circle_and_branch := by nonvac
theorem nv_DumbbellAssembly_cap_reaches_neck_point : hyp% CFT.DumbbellAssembly.cap_reaches_neck_point := by nonvac
theorem nv_DumbbellAssembly_w_deriv_jump_at_junction : hyp% CFT.DumbbellAssembly.w_deriv_jump_at_junction := by nonvac
theorem nv_DumbbellC1Seq_exists_positions_of_neck_sequence : hyp% CFT.DumbbellC1Seq.exists_positions_of_neck_sequence := by nonvac
theorem nv_TTS3_lapT_spectrum : hyp% CFT.TTS3.lapT_spectrum := by nonvac
theorem nv_TTS3_finrank_eigR : hyp% CFT.TTS3.finrank_eigR := by nonvac
theorem nv_TTS3_exists_orthonormal : hyp% CFT.TTS3.exists_orthonormal := by nonvac
theorem nv_GravFock_ccr_same : hyp% CFT.GravFock.ccr_same := by nonvac
theorem nv_GravFock_vacuum_iff : hyp% CFT.GravFock.vacuum_iff := by nonvac
theorem nv_XV9Graviton_oscillator_general_solution : hyp% CFT.XV9Graviton.oscillator_general_solution := by nonvac
theorem nv_OS_os_graviton : hyp% CFT.OS.os_graviton := by nonvac
theorem nv_OS_os_graviton_count : hyp% CFT.OS.os_graviton_count := by nonvac
theorem nv_XV9Graviton_mode_equation_iff : hyp% CFT.XV9Graviton.mode_equation_iff := by nonvac
theorem nv_ID_id_tt_count : hyp% CFT.ID.id_tt_count := by nonvac
theorem nv_ID_id_parity : hyp% CFT.ID.id_parity := by nonvac
theorem nv_ID_id_even : hyp% CFT.ID.id_even := by nonvac
theorem nv_MixingLevelEndpoint_mixing_selection_assembly : hyp% CFT.MixingLevelEndpoint.mixing_selection_assembly := by nonvac
theorem nv_SchwLaplace_gauss_integral : hyp% CFT.SchwLaplace.gauss_integral := by nonvac
theorem nv_SchwClassical_hamilton : hyp% CFT.SchwClassical.hamilton := by nonvac

end CFT.NonemptyNew
