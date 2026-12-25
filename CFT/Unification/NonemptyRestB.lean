import CFT.Foundations.HypothesisType
import CFT.Quantum.EllipsoidGaussEquation
import CFT.Quantum.EllipsoidMasslessModes
import CFT.Quantum.MonopoleZeroModeComplete
import CFT.Quantum.MonopoleZeroModeHeadline
import CFT.Quantum.OddDiracIndexMonopoleZeroMode
import CFT.Quantum.WDWTwoBranches
import CFT.Spherical.NoKillingSpinorAssembly
import CFT.Spherical.NoKillingSpinorCap
import CFT.Spherical.SliceGlobalPhases
import CFT.Spherical.UltrastaticSphereNoGo
import CFT.Spherical.UltrastaticSphereSmooth
import CFT.Unification.ClaimAssemblyVIIVIII
import CFT.Unification.EllipsoidSymmetryAlgebra
import CFT.Unification.GaugeStandardEmbedding
import CFT.Unification.HyperchargeCommutantAssembly
import CFT.Unification.HyperchargeObstructionAssembly
import CFT.Unification.N1ObstructionBreaking
import CFT.Unification.PatiSalamChargeUnique
import CFT.Unification.PatiSalamGeneration
import CFT.Unification.S9ToPatiSalam
import CFT.Unification.SpinorPatiSalamDecomposition
import CFT.Unification.SpinorSixteen
import CFT.Unification.StringAttractorDilaton

/-!
# 台帳の「完」の定理の仮定をみたす例（VI〜VIII、個別に作るもの）
-/

namespace CFT.NonemptyRestB

set_option format.width 100000

theorem nv_N1_center_pure_trivial : hyp% CFT.N1.center_pure_trivial := by nonvac2

theorem nv_SpinorPatiSalam_intertwine : hyp% CFT.SpinorPatiSalam.intertwine := by nonvac2

theorem nv_FixGauge_scal_pos_of_convex : hyp% CFT.FixGauge.scal_pos_of_convex := by nonvac2

theorem nv_AssemblyVIIVIII_convex_no_massless_internal : hyp% CFT.AssemblyVIIVIII.convex_no_massless_internal := by nonvac2

set_option maxHeartbeats 20000

#hyp_survey CFT.VIStatic.static_S3_YM_impossible
#hyp_survey CFT.SmoothBridge.static_S3_YM_impossible_smooth
#hyp_survey CFT.WKB2.wdw_exact_of
#hyp_survey CFT.WKB2.wdw_exact_neg
#hyp_survey CFT.WKB2.wdw_exact_LB
#hyp_survey CFT.WKB2.wdw_exact_LB_neg
#hyp_survey CFT.HyperchargeObstructionAssembly.hypercharge_left_obstruction
#hyp_survey CFT.HyperchargeCommutantAssembly.hypercharge_obstruction_so4
#hyp_survey CFT.OddIndexMonopole.vii6_odd_dirac_index_zero
#hyp_survey CFT.AssemblyVIIVIII.zero_modes_integer_charge
#hyp_survey CFT.MonopoleDirac.vii7_headline
#hyp_survey CFT.MonopoleDirac.zeroModes_eq_span
#hyp_survey CFT.MonopoleDirac.vii7_modes_regular
#hyp_survey CFT.SO10.ellipsoid_breaks
#hyp_survey CFT.AssemblyVIIVIII.ellipsoid_cross_block_zero
#hyp_survey CFT.PatiSalamGeneration.vii8_headline
#hyp_survey CFT.PatiSalamGeneration.charge_generator_unique
#hyp_survey CFT.PatiSalamGeneration.color_centralizer
#hyp_survey CFT.PatiSalamGeneration.BL_unique
#hyp_survey CFT.EllipsoidSymmetry.sphere_isometry_iff
#hyp_survey CFT.Spinor16.weight_spaces
#hyp_survey CFT.FixGauge.ellipsoid_II_pos
#hyp_survey CFT.FixGauge.no_massless_internal
#hyp_survey CFT.EllipsoidDirac.vii8c_headline
#hyp_survey CFT.EllipsoidDirac.vii8c_S9
#hyp_survey CFT.EllipsoidDirac.lichnerowicz_bochner
#hyp_survey CFT.EllipsoidDirac.gauss_equation
#hyp_survey CFT.EllipsoidDirac.scal_eq
#hyp_survey CFT.StringAttractor.string_attractor
#hyp_survey CFT.StringAttractor.no_attractor_magnetic
#hyp_survey CFT.AssemblyVIIVIII.attractor_entropy_veff
#hyp_survey CFT.AssemblyVIIVIII.witten_wzw_level_quarter
#hyp_survey CFT.Z44Cap.no_killing_spinor_cap
#hyp_survey CFT.FixGeo.no_killing_spinor_local
#hyp_survey CFT.NoKillingSpinorAssembly.no_killing_spinor_cap_assembly

end CFT.NonemptyRestB
