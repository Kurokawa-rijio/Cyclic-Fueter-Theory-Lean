import CFT.Foundations.CyclicMatrixKernels
import CFT.Foundations.HypothesisType
import CFT.Foundations.LichnerowiczIndexZero
import CFT.Foundations.OdeWellPosedness
import CFT.Foundations.QuaternionBasics
import CFT.Foundations.RealFormsQuantumMetric
import CFT.Geometry.PeriodicEigenCodazziAssembly
import CFT.Quantum.ConformalWignerGaugeAssembly
import CFT.Quantum.DiracEigenvalueIdentification
import CFT.Quantum.DiracSphereReduction
import CFT.Quantum.NullSplitRaychaudhuri
import CFT.Quantum.NumericCertificationAssembly
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Quantum.ReducedVariationConverse
import CFT.Quantum.SchwarzianThermoJuttnerCore
import CFT.Quantum.SphericalReductionDerivation
import CFT.Spherical.ConformalFrameOmega
import CFT.Spherical.NumericWedgeWeylJumpCore
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.SliceGlobalPhases
import CFT.Spherical.StaticSmoothnessMap
import CFT.Spherical.XV25XV26ValidRange
import CFT.Unification.AttractorHawkingPageCore
import CFT.Unification.BlockOrthogonalEquivariance
import CFT.Unification.BridgeCommonClock
import CFT.Unification.CapLinearGaugeClassification
import CFT.Unification.DyonHiggsQuantizationAssembly
import CFT.Unification.EYMInitialData
import CFT.Unification.EntropyFunctionCritical
import CFT.Unification.MagneticWindingAssembly
import CFT.Unification.NoetherWkbDegreeBridges
import CFT.Unification.NonemptyYamabeNeckAssembly
import CFT.Unification.RelativisticFluidMHD
import CFT.Unification.RepresentationIrreducibility
import CFT.Unification.SelfDualConnection
import CFT.Unification.TwistZeroModeAssembly
import CFT.Unification.WgcCasimirDiracBridges

/-!
# 索引（`CFT/Index.lean`）にだけ名前が出る定理などの、仮定をみたす例
-/

namespace CFT.NonemptyIndex

set_option format.width 100000
set_option maxHeartbeats 0

theorem nv_NullSplit_raychaudhuri : hyp% CFT.NullSplit.raychaudhuri :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, 0, contDiff_const, contDiff_const, contDiff_const, contDiff_const, fun _ => one_pos, one_ne_zero, fun _ _ => rfl, trivial⟩
theorem nv_NullSplit_constraint_uu : hyp% CFT.NullSplit.constraint_uu :=
  ⟨⟨1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, 0, 0, contDiff_const, contDiff_const, contDiff_const, contDiff_const, fun _ => one_pos, one_ne_zero, fun _ _ => rfl, trivial⟩,
    ⟨1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, 0, 0, contDiff_const, contDiff_const, contDiff_const, contDiff_const, fun _ => one_pos, one_ne_zero, fun _ _ => rfl,
      ((CFT.NullSplit.constraint_uu 1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 0
        contDiff_const contDiff_const contDiff_const contDiff_const (fun _ => one_pos) one_ne_zero (fun _ _ => rfl)).1).2
        (by simp [CFT.NullSplit.pd]), trivial⟩⟩

#hyp_survey CFT.AlphaCompleteB.quantum_metric
#hyp_survey CFT.AlphaI.det_lorentz
#hyp_survey CFT.AlphaI.det_rho
#hyp_survey CFT.AlphaI.dirac_sq
#hyp_survey CFT.AlphaI.proj_idem
#hyp_survey CFT.AlphaI.rho_mul
#hyp_survey CFT.AttractorHawkingPageCore.xi2_extremal_attractor_headline
#hyp_survey CFT.AttractorHawkingPageCore.xi5_attractor_headline
#hyp_survey CFT.AttractorHawkingPageCore.xi6_hawking_page_headline
#hyp_survey CFT.BlockOrthogonal.orth_centralizer_eq
#hyp_survey CFT.BridgeClock.cap_gaussian
#hyp_survey CFT.BridgeClock.neck_centre_clock
#hyp_survey CFT.BridgeClock.neck_gaussian
#hyp_survey CFT.BridgeClock.on_hyperboloid
#hyp_survey CFT.BridgeClock.same_point
#hyp_survey CFT.BridgeClock.static_clock
#hyp_survey CFT.BridgeClock.two_events
#hyp_survey CFT.CapLinearGauge.cap_linear_classification
#hyp_survey CFT.Conformal.junction_seam
#hyp_survey CFT.Conformal.r_prime_conformal
#hyp_survey CFT.ConformalWignerGauge.conformal_correspondence_assembly
#hyp_survey CFT.DiracEigenId.vii7_integer_charge_of_identification
#hyp_survey CFT.DiracSphereReduction.dirac_charge_quantization
#hyp_survey CFT.DyonHiggsQuantization.xv8_reduced_gauge_assembly
#hyp_survey CFT.EYM.cap_stress
#hyp_survey CFT.EntropyFunctionCritical.entropy_critical_iff_attractor
#hyp_survey CFT.FixGeo.cap_friedmann_l
#hyp_survey CFT.FixGeo.cap_rho
#hyp_survey CFT.Fluid.cap_radiation
#hyp_survey CFT.FueterC.rank_three
#hyp_survey CFT.FueterC.right_kernel
#hyp_survey CFT.FueterC.singular
#hyp_survey CFT.Lichnerowicz.index_zero
#hyp_survey CFT.MagneticWinding.magnetic_charge_from_winding
#hyp_survey CFT.NoetherWkbDegree.neck_wavefront_wkb_data
#hyp_survey CFT.NonemptyYamabeNeck.yamabe_nat_degree_classification
#hyp_survey CFT.NumericCertification.headline_cap_testfield_spectrum
#hyp_survey CFT.NumericWedgeWeylJump.weyl_growth_ratio
#hyp_survey CFT.OC.oc_ads_global
#hyp_survey CFT.OC.oc_ads_sync
#hyp_survey CFT.OC.oc_focus
#hyp_survey CFT.OC.oc_omega_level
#hyp_survey CFT.OQ.oq_classical_scale
#hyp_survey CFT.OQ.oq_energy_coeff
#hyp_survey CFT.OQ.oq_quantized_scale
#hyp_survey CFT.OdeWellPosedness.IsSolutionOn.exists_extension
#hyp_survey CFT.OdeWellPosedness.exists_solution_linear_scalar
#hyp_survey CFT.ReducedVariationConverse.alpha_imp_three_faces
#hyp_survey CFT.RemainingSteps.xv26_phase_portrait_assembly
#hyp_survey CFT.RepresentationIrreducibility.equivariant_eq_zero_or_bijective
#hyp_survey CFT.SchwarzianThermoJuttnerCore.ix27_juttner_assembly
#hyp_survey CFT.SchwarzianThermoJuttnerCore.ix29_density_thermo_assembly
#hyp_survey CFT.SelfDual.end_phase
#hyp_survey CFT.Smooth.cylinder_family
#hyp_survey CFT.Smooth.cylinder_max
#hyp_survey CFT.SphericalReductionDerivation.first_variation_boundary_iff_el_reduced
#hyp_survey CFT.SphericalReductionDerivation.spherical_reduction_derivation
#hyp_survey CFT.TwistZeroModeAssembly.zero_mode_unique_both_signs
#hyp_survey CFT.WgcCasimirDirac.xiv7_casimir_ranges_meet_only_at_boundary
#hyp_survey CFT.XV2526.xv26_headline_assembly

end CFT.NonemptyIndex
