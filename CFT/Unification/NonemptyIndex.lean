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

theorem nv_AlphaI_det_lorentz : hyp% CFT.AlphaI.det_lorentz := by nonvac
theorem nv_AlphaI_det_rho : hyp% CFT.AlphaI.det_rho := by nonvac
theorem nv_AlphaI_proj_idem : hyp% CFT.AlphaI.proj_idem := by nonvac
theorem nv_AlphaI_rho_mul : hyp% CFT.AlphaI.rho_mul := by nonvac
theorem nv_AttractorHawkingPageCore_xi5_attractor_headline : hyp% CFT.AttractorHawkingPageCore.xi5_attractor_headline := by nonvac
theorem nv_AttractorHawkingPageCore_xi6_hawking_page_headline : hyp% CFT.AttractorHawkingPageCore.xi6_hawking_page_headline := by nonvac
theorem nv_BridgeClock_cap_gaussian : hyp% CFT.BridgeClock.cap_gaussian := by nonvac
theorem nv_BridgeClock_neck_gaussian : hyp% CFT.BridgeClock.neck_gaussian := by nonvac
theorem nv_BridgeClock_on_hyperboloid : hyp% CFT.BridgeClock.on_hyperboloid := by nonvac
theorem nv_BridgeClock_same_point : hyp% CFT.BridgeClock.same_point := by nonvac
theorem nv_BridgeClock_two_events : hyp% CFT.BridgeClock.two_events := by nonvac
theorem nv_Conformal_junction_seam : hyp% CFT.Conformal.junction_seam := by nonvac
theorem nv_Conformal_r_prime_conformal : hyp% CFT.Conformal.r_prime_conformal := by nonvac
theorem nv_ConformalWignerGauge_conformal_correspondence_assembly : hyp% CFT.ConformalWignerGauge.conformal_correspondence_assembly := by nonvac
theorem nv_DiracSphereReduction_dirac_charge_quantization : hyp% CFT.DiracSphereReduction.dirac_charge_quantization := by nonvac
theorem nv_DyonHiggsQuantization_xv8_reduced_gauge_assembly : hyp% CFT.DyonHiggsQuantization.xv8_reduced_gauge_assembly := by nonvac
theorem nv_EYM_cap_stress : hyp% CFT.EYM.cap_stress := by nonvac
theorem nv_EntropyFunctionCritical_entropy_critical_iff_attractor : hyp% CFT.EntropyFunctionCritical.entropy_critical_iff_attractor := by nonvac
theorem nv_FixGeo_cap_friedmann_l : hyp% CFT.FixGeo.cap_friedmann_l := by nonvac
theorem nv_FixGeo_cap_rho : hyp% CFT.FixGeo.cap_rho := by nonvac
theorem nv_Fluid_cap_radiation : hyp% CFT.Fluid.cap_radiation := by nonvac
theorem nv_FueterC_rank_three : hyp% CFT.FueterC.rank_three := by nonvac
theorem nv_FueterC_right_kernel : hyp% CFT.FueterC.right_kernel := by nonvac
theorem nv_FueterC_singular : hyp% CFT.FueterC.singular := by nonvac
theorem nv_Lichnerowicz_index_zero : hyp% CFT.Lichnerowicz.index_zero := by nonvac
theorem nv_MagneticWinding_magnetic_charge_from_winding : hyp% CFT.MagneticWinding.magnetic_charge_from_winding := by nonvac
theorem nv_NoetherWkbDegree_neck_wavefront_wkb_data : hyp% CFT.NoetherWkbDegree.neck_wavefront_wkb_data := by nonvac
theorem nv_NonemptyYamabeNeck_yamabe_nat_degree_classification : hyp% CFT.NonemptyYamabeNeck.yamabe_nat_degree_classification := by nonvac
theorem nv_NumericWedgeWeylJump_weyl_growth_ratio : hyp% CFT.NumericWedgeWeylJump.weyl_growth_ratio := by nonvac
theorem nv_OC_oc_ads_global : hyp% CFT.OC.oc_ads_global := by nonvac
theorem nv_OC_oc_ads_sync : hyp% CFT.OC.oc_ads_sync := by nonvac
theorem nv_OC_oc_omega_level : hyp% CFT.OC.oc_omega_level := by nonvac
theorem nv_OQ_oq_classical_scale : hyp% CFT.OQ.oq_classical_scale := by nonvac
theorem nv_OQ_oq_energy_coeff : hyp% CFT.OQ.oq_energy_coeff := by nonvac
theorem nv_OdeWellPosedness_exists_solution_linear_scalar : hyp% CFT.OdeWellPosedness.exists_solution_linear_scalar := by nonvac
theorem nv_SchwarzianThermoJuttnerCore_ix27_juttner_assembly : hyp% CFT.SchwarzianThermoJuttnerCore.ix27_juttner_assembly := by nonvac
theorem nv_SchwarzianThermoJuttnerCore_ix29_density_thermo_assembly : hyp% CFT.SchwarzianThermoJuttnerCore.ix29_density_thermo_assembly := by nonvac
theorem nv_SelfDual_end_phase : hyp% CFT.SelfDual.end_phase := by nonvac
theorem nv_Smooth_cylinder_family : hyp% CFT.Smooth.cylinder_family := by nonvac
theorem nv_Smooth_cylinder_max : hyp% CFT.Smooth.cylinder_max := by nonvac
theorem nv_TwistZeroModeAssembly_zero_mode_unique_both_signs : hyp% CFT.TwistZeroModeAssembly.zero_mode_unique_both_signs := by nonvac

end CFT.NonemptyIndex
