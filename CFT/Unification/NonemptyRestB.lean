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
set_option maxHeartbeats 0

theorem nv_N1_center_pure_trivial : hyp% CFT.N1.center_pure_trivial := by nonvac2

theorem nv_PatiSalamGeneration_color_centralizer : hyp% CFT.PatiSalamGeneration.color_centralizer := by nonvac2

theorem nv_SpinorPatiSalam_intertwine : hyp% CFT.SpinorPatiSalam.intertwine := by nonvac2

theorem nv_FixGauge_scal_pos_of_convex : hyp% CFT.FixGauge.scal_pos_of_convex := by nonvac2


end CFT.NonemptyRestB
