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

namespace CFT.NonemptyRestA

set_option format.width 100000
set_option maxHeartbeats 0

theorem nv_EYM_phase_neck : hyp% CFT.EYM.phase_neck := by nonvac2

theorem nv_Assembly_energy_deriv_nonneg : hyp% CFT.Assembly.energy_deriv_nonneg := by nonvac2

theorem nv_AlphaIV_energy_deriv : hyp% CFT.AlphaIV.energy_deriv := by nonvac2

theorem nv_UniformFactor_hj_exact : hyp% CFT.UniformFactor.hj_exact := by nonvac2


end CFT.NonemptyRestA
