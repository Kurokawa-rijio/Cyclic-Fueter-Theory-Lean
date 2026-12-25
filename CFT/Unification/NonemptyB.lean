import CFT.Foundations.ClaimAssembly
import CFT.Foundations.ClaimReinforcement
import CFT.Foundations.HypothesisType
import CFT.Quantum.MonopoleDiracGauge
import CFT.Quantum.MonopoleZeroModes
import CFT.Quantum.NeckWDWReducedPhase
import CFT.Quantum.SpinCurvatureS3
import CFT.Quantum.ZeroModeL2Condition
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.NoKillingSpinorCap
import CFT.Spherical.SliceGlobalPhases
import CFT.Unification.BridgeTwistDirac
import CFT.Unification.ClaimAssemblyVIIVIII
import CFT.Unification.EllipsoidSymmetryAlgebra
import CFT.Unification.EllipsoidSymmetryExp
import CFT.Unification.GaugeStandardEmbedding
import CFT.Unification.MagneticChargeQuantizationAssembly
import CFT.Unification.MonopoleBundleChern
import CFT.Unification.MonopoleDiracGenerations
import CFT.Unification.N1ObstructionBreaking
import CFT.Unification.PatiSalamGeneration
import CFT.Unification.S9ToPatiSalam
import CFT.Unification.SpinorSixteen
import CFT.Unification.StringAttractorDilaton
import CFT.Unification.WZWLevelObstruction

/-!
# 台帳の「完」の定理の仮定をみたす例（VI〜VIII、簡単な値で済むもの）
-/

namespace CFT.NonemptyB

theorem nv_AlphaVI_s3_not_ultrastatic : hyp% CFT.AlphaVI.s3_not_ultrastatic := by nonvac

theorem nv_Bundle_dirac_quantization : hyp% CFT.Bundle.dirac_quantization := by nonvac

theorem nv_Bundle_chern_eq_two_q : hyp% CFT.Bundle.chern_eq_two_q := by nonvac

theorem nv_MagneticChargeAssembly_magnetic_charge_quantization : hyp% CFT.MagneticChargeAssembly.magnetic_charge_quantization := by nonvac

theorem nv_N1_no_mixing : hyp% CFT.N1.no_mixing := by nonvac

theorem nv_Reinforce_index_eq_zero_finrank : hyp% CFT.Reinforce.index_eq_zero_finrank := by nonvac

theorem nv_AlphaVII_monopole_zero_modes : hyp% CFT.AlphaVII.monopole_zero_modes := by nonvac

theorem nv_ZeroModeL2_zero_mode_L2 : hyp% CFT.ZeroModeL2.zero_mode_L2 := by nonvac

theorem nv_AssemblyVIIVIII_zero_modes_half_charge : hyp% CFT.AssemblyVIIVIII.zero_modes_half_charge := by nonvac

theorem nv_AssemblyVIIVIII_zero_mode_other_not_L2 : hyp% CFT.AssemblyVIIVIII.zero_mode_other_not_L2 := by nonvac

theorem nv_MonopoleDirac_flux_monopole : hyp% CFT.MonopoleDirac.flux_monopole := by nonvac

theorem nv_AlphaCompleteD_zero_mode : hyp% CFT.AlphaCompleteD.zero_mode := by nonvac

theorem nv_BridgeTwist_zero_mode : hyp% CFT.BridgeTwist.zero_mode := by nonvac

theorem nv_SO10_spinor16_charges : hyp% CFT.SO10.spinor16_charges := by nonvac

theorem nv_N1_charges_leptons : hyp% CFT.N1.charges_leptons := by nonvac

theorem nv_PatiSalamGeneration_charge_table_qn : hyp% CFT.PatiSalamGeneration.charge_table_qn := by nonvac

theorem nv_PatiSalamGeneration_color_action : hyp% CFT.PatiSalamGeneration.color_action := by nonvac

theorem nv_EllipsoidSymmetry_ellipsoid_symmetry_SO : hyp% CFT.EllipsoidSymmetry.ellipsoid_symmetry_SO := by nonvac

theorem nv_EllipsoidSymmetry_mem_stab_iff_exp : hyp% CFT.EllipsoidSymmetry.mem_stab_iff_exp := by nonvac

theorem nv_Spinor16_isClifford_G : hyp% CFT.Spinor16.isClifford_G := by nonvac

theorem nv_Assembly_twist_charge_unique_zero_mode : hyp% CFT.Assembly.twist_charge_unique_zero_mode := by nonvac

theorem nv_FixGauge_twist_charge : hyp% CFT.FixGauge.twist_charge := by nonvac

theorem nv_FixGauge_twist_zero_mode : hyp% CFT.FixGauge.twist_zero_mode := by nonvac

theorem nv_SpinCurvature_spin_curvature : hyp% CFT.SpinCurvature.spin_curvature := by nonvac

theorem nv_FixGauge_spin_curvature : hyp% CFT.FixGauge.spin_curvature := by nonvac

theorem nv_StringAttractor_veff_min : hyp% CFT.StringAttractor.veff_min := by nonvac

theorem nv_Z38_ell_witten : hyp% CFT.Z38.ell_witten := by nonvac

theorem nv_Z38_wzw_level : hyp% CFT.Z38.wzw_level := by nonvac

theorem nv_FixGeo_cap_unique_local : hyp% CFT.FixGeo.cap_unique_local := by nonvac

theorem nv_S5_cap_unique : hyp% CFT.S5.cap_unique := by nonvac

theorem nv_Z44Cap_cap_unique : hyp% CFT.Z44Cap.cap_unique := by nonvac

end CFT.NonemptyB
