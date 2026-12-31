import CFT.Quantum.VII4Headline
import CFT.Quantum.NeckQuantumHeadline
import CFT.Quantum.MeronHeadline
import CFT.Quantum.CapStressHeadline
/-
  命題群 α の索引:各項目を「運動学(ダンベルの部品と量)・作用・力学」の形で並べ、代表の Lean 定理への
  別名(alias)を置く。区分:運動学 = 幾何そのもの(作用なし)、ダンベル = ダンベルの量に作用を入れて
  力学を出したもの、一般 = 一般の物理を Lean で確かめたもの。判定は docs/CLAIM_STATUS_JA.md の判定（完（単一）/完（連言）/部品完/部/数値）と同じで、旧判定は「旧:」として併記する。完（連言）は主張が式の列挙そのもので部品が一対一に対応する項目、部品完は部品は揃っているが単一の組立て定理がなく「完」に数えない項目である。
  別名は元の定理とまったく同じ主張をもつ(新しい仮定は加えない)。
-/
import CFT.Quantum.GravitonHeadline
import CFT.Spherical.DumbbellShapeHeadline
import CFT.Quantum.AffineHeadline
import CFT.Quantum.LongNeckHeadline
import CFT.Quantum.PiTwoHeadline
import CFT.Quantum.MonopoleHeadline
import CFT.Quantum.MonopoleExplicitSolution
import CFT.Junction.SliceFromQuaternions
import CFT.Unification.StandardEmbeddingHeadline
import CFT.Cartan.SecondStageHeadline
import CFT.Quantum.SchwarzianDensityHeadline
import CFT.Quantum.TensorMixingHeadline
import CFT.Quantum.ResidualGauge
import CFT.Quantum.SelfDualUniform
import CFT.Quantum.SphericalReductionDerivation
import CFT.Quantum.QuarticMaxwellBlackHole
import CFT.Quantum.DyonNeckAttractor
import CFT.Quantum.DiracSphereReduction
import CFT.Unification.RepresentationIrreducibility
import CFT.Foundations.OdeWellPosedness
import CFT.Geometry.PeriodicEigenCodazziAssembly
import CFT.FrontFlatAssembly
import CFT.Spherical.NumericEllipsoidBMCore
import CFT.Quantum.SchwarzianThermoJuttnerCore
import CFT.Unification.AttractorHawkingPageCore
import CFT.Foundations.RiccatiFocusing
import CFT.Geometry.GaussBonnetSectorDegree
import CFT.Spherical.XV25XV26ValidRange
import CFT.Foundations.ClosedMassInversionEntry
import CFT.Unification.BlockOrthogonalEquivariance
import CFT.Spherical.NumericWedgeWeylJumpCore
import CFT.Quantum.NumericCertificationAssembly
import CFT.Geometry.StrongClaimRangeAssembly
import CFT.Quantum.UnstartedLayersAssembly
import CFT.Geometry.NeckActionGaussBonnet
import CFT.Quantum.OddDiracIndexMonopoleZeroMode
import CFT.Unification.Ellipsoid54Decomposition
import CFT.Foundations.HeadlineAssemblyYangMillsMassBackreaction
import CFT.Quantum.XV9KIXV23XV29Assembly
import CFT.Foundations.HeadlineAssemblyI234
import CFT.Foundations.HeadlineAssemblyClock
import CFT.Foundations.HeadlineAssemblySeamCylinderQuantum
import CFT.Unification.BridgeCommonClock
import CFT.Unification.XI8WgcHeadlineAssembly
import CFT.Spherical.IV5CollapseHeadlineAssembly
import CFT.Unification.XV15HeadlineAssembly
import CFT.Unification.XV16HeadlineAssembly
import CFT.Unification.BridgeNeckTemperature
import CFT.Unification.BridgeTwistDirac
import CFT.Spherical.SphericalCanonicalAction
import CFT.Spherical.CompletionNeckDynamics
import CFT.Foundations.RealFormsQuantumMetric
import CFT.Geometry.HyperbolicBPSMonopole
import CFT.Quantum.MonopoleZeroModes
import CFT.Spherical.ConstantAreaSlices
import CFT.Spherical.DumbbellBogomolnyBound
import CFT.Spherical.DumbbellShapeCircle
import CFT.Unification.FamousEquationsCheck
import CFT.Quantum.FermionDiracSpectrum
import CFT.Quantum.SchwarzianDensityEnsembles
import CFT.Quantum.FoldyWouthuysenSecond
import CFT.Unification.GaugeStandardEmbedding
import CFT.Spherical.SliceGlobalPhases
import CFT.Spherical.NeckDilatonEquation
import CFT.Quantum.MagneticChargeThermo
import CFT.Unification.NoetherWkbNeck
import CFT.Geometry.EllipsoidConformalEigenvalue
import CFT.Spherical.GeneralShapeModes
import CFT.Foundations.QuaternionBasics
import CFT.Unification.UnifiedEquationPhases
import CFT.Junction.DumbbellJunctionNecessity
import CFT.Junction.NeckNoFlatAssembly
import CFT.Spherical.SphericalReducedLagrangianEL
import CFT.Junction.SphericalJunction
import CFT.Junction.NullDiscontinuityStress
import CFT.Spherical.DumbbellShapeBasics
import CFT.Unification.ActionSpinConnection
import CFT.Geometry.DiagonalClassNonexistence
import CFT.Unification.EYMInitialData
import CFT.Spherical.StaticDumbbellNonexistence
import CFT.Spherical.WavefrontEvolution
import CFT.Quantum.WDWTwoBranches
import CFT.Spherical.NeckThroatCollapse
import CFT.Unification.MaxwellFromAction
import CFT.Unification.MaxwellGaussAmpereSmooth
import CFT.Unification.RelativisticFluidMHD
import CFT.Quantum.JTFromReduction
import CFT.Quantum.SecondLawPhaseTransitions
import CFT.Quantum.KMSFluctuationDissipation
import CFT.Quantum.BlackHoleThermodynamics
import CFT.Unification.YangMillsVariation
import CFT.Foundations.BerryWignerConnections
import CFT.Foundations.CyclicMatrixKernels
import CFT.Foundations.FueterOperatorSquares
import CFT.Unification.IdeaChecks
import CFT.Spherical.CapNeckIntegrals
import CFT.Junction.JunctionUniqueness
import CFT.Quantum.KantowskiSachsWDW
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.OmegaLastItems
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Spherical.OpenItemsSplit
import CFT.Spherical.ConformalFrameOmega
import CFT.Foundations.LorentzPolarDecomposition
import CFT.Unification.SelfDualConnection
import CFT.Spherical.StaticSmoothnessMap
import CFT.Quantum.QuantumSphericalWDW
import CFT.Junction.RealFunctionJunction
import CFT.Junction.RealFunctionClosings
import CFT.Foundations.SphereHyperboloidDuality
import CFT.Junction.RootJunctionJump
import CFT.Spherical.FourDimensionalMatch
import CFT.Spherical.ELAlphaMatching
import CFT.Junction.IsraelJunctionFromCurvature
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.ShapeFluctuationsAreaVolume
import CFT.Spherical.SphericalDiracThermoClose
import CFT.Quantum.HemisphereDiracHeatKernel
import CFT.Quantum.NeckWDWReducedPhase
import CFT.Unification.MonopoleDiracGenerations
import CFT.Unification.StandardEmbeddingEOM
import CFT.Unification.StringAttractorDilaton
import CFT.Unification.WZWLevelObstruction
import CFT.Spherical.NoKillingSpinorCap
import CFT.Unification.MonopoleBundleChern
import CFT.Foundations.LichnerowiczIndexZero
import CFT.Unification.N1ObstructionBreaking
import CFT.Unification.S9ToPatiSalam
import CFT.Quantum.S9DiracPerturbation
import CFT.Quantum.HeatKernelA4Derivation
import CFT.Quantum.DiracEndpointAsymptotics
import CFT.Quantum.FoldyWouthuysenExpansion
import CFT.Quantum.NeckQuantumStress
import CFT.Quantum.WignerRotationHolonomy
import CFT.Unification.WeakGravityWindow
import CFT.Spherical.HiggsSupportedNeck
import CFT.Unification.UnificationConsistencyChecks
import CFT.Cartan.SecondStageRank12
import CFT.Cartan.BjVanishesOnC2
import CFT.SphericalTheory
import CFT.Quantum.ZeroModeL2Condition
import Batteries.Tactic.Alias
import CFT.Spherical.UltrastaticSphereNoGo
import CFT.Foundations.ClaimReinforcement
import CFT.Foundations.SmoothFunctionDerivations
import CFT.Geometry.OpenHemisphereBijection
import CFT.Foundations.GaugeConnectionCurvature
import CFT.Foundations.QuaternionConventionsNorm
import CFT.Geometry.EuclideanNeckHyperbolicCurvature
import CFT.Geometry.GaussMapSinSqMass
import CFT.Geometry.SchwarzschildSectionalCurvature
import CFT.Quantum.AreaRadiusWaveEquation
import CFT.Quantum.ClaimAssemblyXV5To9
import CFT.Quantum.EntropyTemperatureMagneticAction
import CFT.Quantum.S3YangMillsPartitionFunction
import CFT.Quantum.TolmanEhrenfestDerivation
import CFT.Spherical.CapNeckConformalAssembly
import CFT.Spherical.ConformalFrameEHDensity
import CFT.Spherical.SemiclassicalThroatAssembly
import CFT.Spherical.UltrastaticSphereSmooth
import CFT.Spherical.UniformYangMillsLinearization
import CFT.Spherical.WeylMassMagneticSelfEnergy
import CFT.Unification.BianchiFaradayChargeConservation
import CFT.Unification.ClaimAssemblyX
import CFT.Unification.MaxwellFirstVariationSmooth
import CFT.Unification.MaxwellStressConservationSmooth
import CFT.Unification.PerfectFluidSmooth
import CFT.Quantum.XI6HawkingPageLambda
import CFT.Unification.JTNeckAssembly
import CFT.Unification.SelfDualCapAssembly
import CFT.Unification.XII4NeckRotationBoostAssembly
import CFT.Unification.XV12CanonicalMassAssembly
import CFT.Unification.XV15BirkhoffRNAssembly
import CFT.Quantum.PhysicalInnerProductUniquenessAssembly
import CFT.Foundations.GaugeConnectionSU2LeviCivita
import CFT.Quantum.ConformalKillingAnsatzNecessity
import CFT.Spherical.DumbbellC1InfiniteSequence
import CFT.Spherical.ConformalFrameFreeField
import CFT.Unification.XV17ThermodynamicsAssembly
import CFT.Spherical.XV19VolumeAssembly
import CFT.Spherical.XV24ShapePolarizationAssembly
import CFT.Spherical.XV28ThermoAssembly
import CFT.Quantum.PhysicalInnerProductAssembly
import CFT.Junction.IsraelNormalStressWeakFormAssembly
import CFT.Quantum.DiracEigenvalueIdentification
import CFT.Quantum.LiftingSteps
import CFT.Quantum.TolmanEhrenfestComponentForm
import CFT.Spherical.UniformYMGeneralSolution
import CFT.Quantum.AreaRadiusTraceSolution
import CFT.Spherical.HjWkbFunctionLevel
import CFT.Spherical.ConformalScalarCurvatureDerivation
import CFT.Geometry.SchwarzschildSectionalDerivation
import CFT.Quantum.ReducedVariationConverse
import CFT.Unification.CapLinearGaugeClassification
import CFT.Unification.TwistZeroModeAssembly
import CFT.Quantum.CapDiracPartnerAssembly
import CFT.Cartan.SecondStageRank12Near
import CFT.Quantum.ConformalWignerGaugeAssembly
import CFT.Unification.MagneticWindingAssembly
import CFT.Unification.EntropyFunctionCritical
import CFT.Junction.ClosedSliceMass
import CFT.Spherical.CapNeckConformalBridge
import CFT.Quantum.NeckInvariantConfiguration
import CFT.Quantum.GravitonModeGeneralSolution
import CFT.Quantum.SphericalReductionAngleDensity
import CFT.Quantum.LongNeckSchwarzianAssembly
import CFT.Quantum.MagneticCanonicalWeights
import CFT.Unification.NoetherWkbDegreeBridges
import CFT.Unification.NonemptyYamabeNeckAssembly
import CFT.Unification.DyonHiggsQuantizationAssembly
import CFT.Unification.MixingLevelEndpointAssembly
import CFT.Unification.ConvexWzwDensityBridges
import CFT.Unification.WgcCasimirDiracBridges
import CFT.Quantum.BetaNeckEllipsoidClassification
import CFT.Unification.PatiSalamEmbeddingNeckBridges
import CFT.Quantum.XISignEqualityClassification
import CFT.Unification.SelfDualPhaseClassification
import CFT.Unification.XV12XV13XV15FunctionBridges
import CFT.Quantum.QuantumStressJTZeroModeClassification

import CFT.Unification.GaugeConnectionFullAssembly
import CFT.Quantum.HjWkbSigmaExistence
import CFT.Spherical.CapNeckFullAssembly
import CFT.Junction.JunctionClassificationAssembly
import CFT.Unification.NoetherFromLagrangian
import CFT.Unification.AttractorEntropyAssembly
import CFT.XIII3EtaAssembly
import CFT.XV5InvariantAssembly
import CFT.Quantum.V2LevelsAssembly
import CFT.VII1MagneticYMThooftAssembly
import CFT.Unification.XV17HeadlineAssembly
import CFT.Spherical.XV28HeadlineAssembly
import CFT.Quantum.BerryWignerHeadlineAssembly
import CFT.Unification.NeckDilatonKillingAssembly
import CFT.Quantum.CapArealRadiusExpansionAssembly
import CFT.Quantum.NeckWModeDimensionAssembly
import CFT.Quantum.NeckKillingSigns
import CFT.Quantum.CylinderNoStatic
import CFT.Quantum.SphericalReductionField
import CFT.Spherical.NoKillingSpinorRegion
import CFT.Spherical.NeckCollapseExact
import CFT.Quantum.FiniteCouplingLevel
import CFT.Quantum.NullFocusing
import CFT.Quantum.NeckGrowthHeadline
import CFT.Quantum.SelfDualMassShell
import CFT.Quantum.ConformalFlatHeadline
import CFT.Quantum.NeckReductionHeadline
import CFT.Spherical.SphericalTheoryEntry
import CFT.Cartan.CodazziGeneralSolution
import CFT.Unification.XTenHeadline
import CFT.Unification.EllipsoidHeadline
import CFT.Quantum.CapTestField
import CFT.Geometry.NeckActionHeadline
import CFT.Quantum.SemiclassicalFinal

namespace CFT.Index

/-! ## α-I 四元数と量子球面 Q -/

/-- I.1(運動学、完（連言）、旧:完):四元数の規約とノルムの乗法性。運動学:四元数 ℍ、ノルム |pq| = |p||q|。作用:—。力学:— -/
alias I_1_i_sq := CFT.AlphaI.i_sq

/-- I.1(運動学、完（連言）、旧:完):四元数の規約とノルムの乗法性。運動学:四元数 ℍ、ノルム |pq| = |p||q|。作用:—。力学:— -/
alias I_1_ijk := CFT.AlphaI.ijk

/-- I.1(運動学、完（連言）、旧:完):四元数の規約とノルムの乗法性。運動学:四元数 ℍ、ノルム |pq| = |p||q|。作用:—。力学:— -/
alias I_1_conj_product := CFT.Operators.conj_product

/-- I.2(運動学、部品完、旧:完（単一）/完):巡回 Fueter 係数とその核。運動学:係数行列 C(階数 3)、核 (1, −k, −1, k)。作用:—。力学:— -/
alias I_2_right_kernel := CFT.FueterC.right_kernel

/-- I.2(運動学、部品完、旧:完（単一）/完):巡回 Fueter 係数とその核。運動学:係数行列 C(階数 3)、核 (1, −k, −1, k)。作用:—。力学:— -/
alias I_2_rank_three := CFT.FueterC.rank_three

/-- I.2(運動学、部品完、旧:完（単一）/完):巡回 Fueter 係数とその核。運動学:係数行列 C(階数 3)、核 (1, −k, −1, k)。作用:—。力学:— -/
alias I_2_singular := CFT.FueterC.singular

/-- I.3(運動学、部品完、旧:完):ρ: ℍ → SU(2)、SL(2,ℂ) の Lorentz 不変量。運動学:ℍ_ℂ = M₂(ℂ) の二つの実構造。作用:—。力学:— -/
alias I_3_det_rho := CFT.AlphaI.det_rho

/-- I.3(運動学、部品完、旧:完):ρ: ℍ → SU(2)、SL(2,ℂ) の Lorentz 不変量。運動学:ℍ_ℂ = M₂(ℂ) の二つの実構造。作用:—。力学:— -/
alias I_3_rho_mul := CFT.AlphaI.rho_mul

/-- I.3(運動学、部品完、旧:完):ρ: ℍ → SU(2)、SL(2,ℂ) の Lorentz 不変量。運動学:ℍ_ℂ = M₂(ℂ) の二つの実構造。作用:—。力学:— -/
alias I_3_det_lorentz := CFT.AlphaI.det_lorentz

/-- I.4(運動学、部品完、旧:完):H² = E²、射影 P、量子計量。運動学:質量殻、正エネルギーの射影。作用:—。力学:— -/
alias I_4_dirac_sq := CFT.AlphaI.dirac_sq

/-- I.4(運動学、部品完、旧:完):H² = E²、射影 P、量子計量。運動学:質量殻、正エネルギーの射影。作用:—。力学:— -/
alias I_4_proj_idem := CFT.AlphaI.proj_idem

/-- I.4(運動学、部品完、旧:完):H² = E²、射影 P、量子計量。運動学:質量殻、正エネルギーの射影。作用:—。力学:— -/
alias I_4_quantum_metric := CFT.AlphaCompleteB.quantum_metric

/-- I.5(運動学、完（単一）、2026-12-16 点検で再判定、旧:完):Q(p) の開いた上半球への全単射（単位四元数、半径 1）。運動学:量子半球(帽子のもと)。作用:—。力学:— -/
alias I_5_qD_unit := CFT.AlphaI.qD_unit

/-- I.5(運動学、完（単一）、2026-12-16 点検で再判定、旧:完):Q(p) の開いた上半球への全単射（単位四元数、半径 1）。運動学:量子半球(帽子のもと)。作用:—。力学:— -/
alias I_5_qD_upper := CFT.AlphaI.qD_upper

/-- I.5(運動学、完（単一）、2026-12-16 点検で再判定、旧:完):Q(p) の開いた上半球への全単射（単位四元数、半径 1）。運動学:量子半球(帽子のもと)。作用:—。力学:— -/
alias I_5_Qm_unit := CFT.AlphaI.Qm_unit

/-- I.5(運動学、完（単一）)：Q(p) の開いた上半球への全単射。この定理が述べること：m > 0 のとき Q(p) = (m/E, p/E) は ℝ³ から開いた上半球 {(w, x) : w > 0, w² + |x|² = 1} への全単射（2026-12-16 点検で追加）。種類：定理。残る仮定：m > 0 -/
alias I_5_qmap_bij := CFT.QBij.qmap_bij

/-- I.6(運動学、部（推論欠落）、旧:完):Berry 曲率と Wigner 曲率の非ゲージ同値性。運動学:半球と H³ の二つの接続。作用:—。力学:— -/
alias I_6_curv_formula := CFT.AlphaI_AW.curv_formula

/-- I.6(運動学、部（推論欠落）、旧:完):Berry 曲率と Wigner 曲率の非ゲージ同値性。運動学:半球と H³ の二つの接続。作用:—。力学:— -/
alias I_6_ratio := CFT.AlphaI_AW.ratio

/-- I.6(運動学、部（推論欠落）)：Berry 曲率と Wigner 曲率の非ゲージ同値性。この定理が述べること：E > m > 0 の各点で、F_B = gF_Wg⁻¹ となる可逆な g は存在しない（2026-12-16 突き合わせで追加）。種類：定理。残る仮定：ゲージ同値から曲率の共役 F′ = gFg⁻¹ が従うことは入力 -/
alias I_6_berry_not_gauge_wigner := CFT.AlphaI_AW.berry_not_gauge_wigner

/-- I.7(運動学、完（連言）、旧:部（推論欠落）):H³ 上の Berry 接続と BPS 単極子。運動学:双曲面 H³ と単極子。作用:—。力学:BPS 方程式 -/
alias I_7_bps_k := CFT.AlphaI.bps_k

/-- I.7(運動学、完（連言）、旧:部（推論欠落）):H³ 上の Berry 接続と BPS 単極子。運動学:双曲面 H³ と単極子。作用:—。力学:BPS 方程式 -/
alias I_7_bps_f := CFT.AlphaI.bps_f

/-- I.7(運動学、完（連言）、旧:部（推論欠落）):H³ 上の Berry 接続と BPS 単極子。運動学:双曲面 H³ と単極子。作用:—。力学:BPS 方程式 -/
alias I_7_starF_closed := CFT.AlphaCompleteC.starF_closed

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_det_M := CFT.RootDuality.det_M

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_real_slice_unitary := CFT.RootDuality.real_slice_unitary

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_imag_slice_hermitian := CFT.RootDuality.imag_slice_hermitian

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_wick_path := CFT.RootDuality.wick_path

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_curvature_flip := CFT.RootDuality.curvature_flip

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_hemisphere_on_sphere := CFT.RootDuality.hemisphere_on_sphere

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_hemisphere_deriv := CFT.RootDuality.hemisphere_deriv

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_hemisphere_conformal := CFT.RootDuality.hemisphere_conformal

/-- I.8(運動学、完（連言）、旧:部（推論欠落）):量子半球と相対双曲面は一つのものの二つの顔:M(z) = z₀ + i z·σ の行列式 z₀² + z·z の実の切り口(SU(2)、S³)と虚の切り口(Hermite、Minkowski、H³)、回転 c = e^{−iθ} で滑らかにつながる(Cartan の双対)。量子半球は双曲面の半球模型で、赤道は双曲面の無限遠。運動学:ℍ_ℂ = M₂(ℂ)、量子半球 Q = (m/E, p/E)、質量殻 H³。作用:—。力学:— -/
alias I_8_equator_at_infinity := CFT.RootDuality.equator_at_infinity


/-! ## α-II 作用・相の分類・Cartan 幾何 -/

/-- II.1(完（連言）の部品):EYM + GHY 作用、W = r′ とスピン接続の関係。運動学:初期データ(W = r′)。作用:EYM + GHY。力学:W = r′ が保たれるのは三つの相だけ -/
alias II_1_ym_stress := CFT.EYM.ym_stress

/-- II.1(完（連言）の部品):EYM + GHY 作用、W = r′ とスピン接続の関係。運動学:初期データ(W = r′)。作用:EYM + GHY。力学:W = r′ が保たれるのは三つの相だけ -/
alias II_1_sector_geodesic := CFT.EYM.sector_geodesic

/-- II.1(完（連言）の部品):EYM + GHY 作用、W = r′ とスピン接続の関係。運動学:初期データ(W = r′)。作用:EYM + GHY。力学:W = r′ が保たれるのは三つの相だけ -/
alias II_1_phase_form := CFT.EYM.phase_form

/-- II.2(ダンベル、部（推論欠落）、旧:完(外)):平坦・S³(ℓ)・S²×ℝ 相の分類(CIS Theorem A)。運動学:球対称な空間の相。作用:ハミルトン拘束。力学:三つの相と半径 ℓ -/
alias II_2_three_phases := CFT.AlphaII.three_phases

/-- II.2(ダンベル、部（推論欠落）、旧:完(外)):平坦・S³(ℓ)・S²×ℝ 相の分類(CIS Theorem A)。運動学:球対称な空間の相。作用:ハミルトン拘束。力学:三つの相と半径 ℓ -/
alias II_2_phase_neck := CFT.EYM.phase_neck

/-- II.3(ダンベル、完（連言）、旧:部（推論欠落）):大域的分類:球対称な断面は S³(ℓ) の一部・平坦・首(半径 ℓ)の三つだけ(一般の場合は CIS Theorem B)。運動学:球対称な空間の断面 ds² + r(s)²dΩ²。作用:ハミルトン拘束(II.2 の三つの相)。力学:S³ 相は r = r(0)cos(s/ℓ) + ℓr′(0)sin(s/ℓ)(振幅 ℓ、極で滑らか)、平坦相は直線、首は r = ℓ -/
alias II_3_s3_global := CFT.FixGeo.s3_global

/-- II.3(ダンベル、完（連言）、旧:部（推論欠落）):大域的分類:球対称な断面は S³(ℓ) の一部・平坦・首(半径 ℓ)の三つだけ(一般の場合は CIS Theorem B)。運動学:球対称な空間の断面 ds² + r(s)²dΩ²。作用:ハミルトン拘束(II.2 の三つの相)。力学:S³ 相は r = r(0)cos(s/ℓ) + ℓr′(0)sin(s/ℓ)(振幅 ℓ、極で滑らか)、平坦相は直線、首は r = ℓ -/
alias II_3_s3_amplitude := CFT.FixGeo.s3_amplitude

/-- II.3(ダンベル、完（連言）、旧:部（推論欠落）):大域的分類:球対称な断面は S³(ℓ) の一部・平坦・首(半径 ℓ)の三つだけ(一般の場合は CIS Theorem B)。運動学:球対称な空間の断面 ds² + r(s)²dΩ²。作用:ハミルトン拘束(II.2 の三つの相)。力学:S³ 相は r = r(0)cos(s/ℓ) + ℓr′(0)sin(s/ℓ)(振幅 ℓ、極で滑らか)、平坦相は直線、首は r = ℓ -/
alias II_3_s3_pole_regular := CFT.FixGeo.s3_pole_regular

/-- II.3(ダンベル、完（連言）、旧:部（推論欠落）):大域的分類:球対称な断面は S³(ℓ) の一部・平坦・首(半径 ℓ)の三つだけ(一般の場合は CIS Theorem B)。運動学:球対称な空間の断面 ds² + r(s)²dΩ²。作用:ハミルトン拘束(II.2 の三つの相)。力学:S³ 相は r = r(0)cos(s/ℓ) + ℓr′(0)sin(s/ℓ)(振幅 ℓ、極で滑らか)、平坦相は直線、首は r = ℓ -/
alias II_3_flat_global := CFT.FixGeo.flat_global

/-- II.3(ダンベル、完（連言）、旧:部（推論欠落）):大域的分類:球対称な断面は S³(ℓ) の一部・平坦・首(半径 ℓ)の三つだけ(一般の場合は CIS Theorem B)。運動学:球対称な空間の断面 ds² + r(s)²dΩ²。作用:ハミルトン拘束(II.2 の三つの相)。力学:S³ 相は r = r(0)cos(s/ℓ) + ℓr′(0)sin(s/ℓ)(振幅 ℓ、極で滑らか)、平坦相は直線、首は r = ℓ -/
alias II_3_phase_neck := CFT.EYM.phase_neck

/-- II.4(運動学、完（連言）の部品、旧:部（主張が強い）、2026-12-16 突き合わせで再判定、旧:完):Codazzi 一般解、構造式、第一段階の両立条件。運動学:Cartan 幾何。作用:—。力学:— -/
alias II_4_codazzi_to_flow := CFT.Diagonal.codazzi_to_flow

/-- II.5(運動学、完（連言）、旧:🔒):部品。見出しは `II_5_headline` -/
alias II_5_Bj_frame := CFT.Cartan.C2.Bj_frame

/-- II.5(運動学、完（連言）、旧:🔒):部品。見出しは `II_5_headline` -/
alias II_5_Bj_star := CFT.Cartan.Bj_star

/-- II.5(運動学、完（連言）、旧:🔒):部品。見出しは `II_5_headline` -/
alias II_5_rank12_star := CFT.Cartan.rank12_star

/-- II.6(運動学、完（単一）、2026-12-16 突き合わせで再判定、旧:完):対角型・整列型の非存在。運動学:Cartan 幾何。作用:—。力学:— -/
alias II_6_flow_s1 := CFT.Diagonal.flow_s1

/-- II.6(運動学、完（単一）)：対角型・整列型の非存在。この定理が述べること：Codazzi の式と σ₂ 一定のもとで、区間上で Δ = 0（対角型は退化する）（2026-12-16 突き合わせで追加）。種類：定理。残る仮定：Codazzi の式、σ₂ 一定 -/
alias II_6_diagonal_class_degenerate := CFT.Diagonal.diagonal_class_degenerate

/-- II.9(ダンベル、完（単一）の部品):静的解は首(W ≡ 0)か平坦(W ≡ ±1)のみ。運動学:静的な球対称。作用:EYM。力学:静的解の分類 -/
alias II_9_br_lapse_d1 := CFT.AlphaII.br_lapse_d1

/-- II.9(ダンベル、完（単一）の部品):静的解は首(W ≡ 0)か平坦(W ≡ ±1)のみ。運動学:静的な球対称。作用:EYM。力学:静的解の分類 -/
alias II_9_flow_E0 := CFT.Z5.flow_E0

/-- II.9(ダンベル、完（単一）の部品):静的解は首(W ≡ 0)か平坦(W ≡ ±1)のみ。運動学:静的な球対称。作用:EYM。力学:静的解の分類 -/
alias II_9_E0_eq := CFT.Z5.E0_eq

/-- II.9（完（単一））：静的解は首（W ≡ 0、r² ≡ ℓ²）か平坦（W² ≡ 1、V ≡ 0、ρ ≡ 0）のみ。
    区間 (p, q) で静的な場の式を仮定した分類。種類：定理／強さ：重／仮定：p < q、ℓ ≠ 0、r・N が 0 にならない、静的な場の式 -/
alias II_9_static_classification := CFT.Z5.static_classification


/-! ## α-III ダンベルの形と接合 -/

/-- III.1(ダンベル、部品完、旧:部（推論欠落、旧:完）):Israel 接合と法線応力の跳び:瞬間での [T_nn] = −1/(4πGℓ²) ≠ 0、時間的な管は面積半径が帽子 √(ℓ² − τ²)・首 ℓ で τ ≠ 0 で一致せず接合面になれない、表面の色の流れ j = s/ℓ ≠ 0(実関数と弱い形で、RealLine なし)。運動学:接合面。作用:EYM の Einstein 方程式と YM 方程式(弱い形)。力学:時間的な接合は不可能、接合はヌルの波面へ -/
alias III_1_israel_jump := CFT.AlphaIII.israel_jump

/-- III.1(ダンベル、部品完、旧:部（推論欠落、旧:完）):Israel 接合と法線応力の跳び:瞬間での [T_nn] = −1/(4πGℓ²) ≠ 0、時間的な管は面積半径が帽子 √(ℓ² − τ²)・首 ℓ で τ ≠ 0 で一致せず接合面になれない、表面の色の流れ j = s/ℓ ≠ 0(実関数と弱い形で、RealLine なし)。運動学:接合面。作用:EYM の Einstein 方程式と YM 方程式(弱い形)。力学:時間的な接合は不可能、接合はヌルの波面へ -/
alias III_1_gauss_tube := CFT.S4J.gauss_tube

/-- III.1(ダンベル、部品完、旧:部（推論欠落、旧:完）):Israel 接合と法線応力の跳び:瞬間での [T_nn] = −1/(4πGℓ²) ≠ 0、時間的な管は面積半径が帽子 √(ℓ² − τ²)・首 ℓ で τ ≠ 0 で一致せず接合面になれない、表面の色の流れ j = s/ℓ ≠ 0(実関数と弱い形で、RealLine なし)。運動学:接合面。作用:EYM の Einstein 方程式と YM 方程式(弱い形)。力学:時間的な接合は不可能、接合はヌルの波面へ -/
alias III_1_rj_tube_mismatch := CFT.RJ.rj_tube_mismatch

/-- III.1(ダンベル、部品完、旧:部（推論欠落、旧:完）):Israel 接合と法線応力の跳び:瞬間での [T_nn] = −1/(4πGℓ²) ≠ 0、時間的な管は面積半径が帽子 √(ℓ² − τ²)・首 ℓ で τ ≠ 0 で一致せず接合面になれない、表面の色の流れ j = s/ℓ ≠ 0(実関数と弱い形で、RealLine なし)。運動学:接合面。作用:EYM の Einstein 方程式と YM 方程式(弱い形)。力学:時間的な接合は不可能、接合はヌルの波面へ -/
alias III_1_rj_color_dumbbell := CFT.RJ.rj_color_dumbbell

/-- III.2(ダンベル、部品完、旧:完):波面での k^μ[T_μν] = 0:各 v の弱い形の uu 方程式と混合成分の式、角での [r_u] = 0 から面密度 μ = 0。W の連続から [T_vv] = 0、YM の表面流 0(実関数、RealLine なし)。運動学:ヌルの波面。作用:EYM(二重ヌル、弱い形)。力学:殻も表面流もない -/
alias III_2_null_front := CFT.AlphaIII.null_front

/-- III.2(ダンベル、部品完、旧:完):波面での k^μ[T_μν] = 0:各 v の弱い形の uu 方程式と混合成分の式、角での [r_u] = 0 から面密度 μ = 0。W の連続から [T_vv] = 0、YM の表面流 0(実関数、RealLine なし)。運動学:ヌルの波面。作用:EYM(二重ヌル、弱い形)。力学:殻も表面流もない -/
alias III_2_jump_mixed := CFT.S4J.jump_mixed

/-- III.2(ダンベル、部品完、旧:完):波面での k^μ[T_μν] = 0:各 v の弱い形の uu 方程式と混合成分の式、角での [r_u] = 0 から面密度 μ = 0。W の連続から [T_vv] = 0、YM の表面流 0(実関数、RealLine なし)。運動学:ヌルの波面。作用:EYM(二重ヌル、弱い形)。力学:殻も表面流もない -/
alias III_2_rj_null_real := CFT.RJ.rj_null_real

/-- III.2(ダンベル、部品完、旧:完):波面での k^μ[T_μν] = 0:各 v の弱い形の uu 方程式と混合成分の式、角での [r_u] = 0 から面密度 μ = 0。W の連続から [T_vv] = 0、YM の表面流 0(実関数、RealLine なし)。運動学:ヌルの波面。作用:EYM(二重ヌル、弱い形)。力学:殻も表面流もない -/
alias III_2_rj_front_tangential := CFT.RJ.rj_front_tangential

/-- III.3(ダンベル、完（単一）、旧:完):質量の下限 M₂ ≥ r₀。運動学:帽子と首の形。作用:拘束方程式。力学:質量の下限 -/
alias III_3_penrose_from_constraints := CFT.Shape.penrose_from_constraints

/-- III.3(ダンベル、完（単一）、旧:完):質量の下限 M₂ ≥ r₀。運動学:帽子と首の形。作用:拘束方程式。力学:質量の下限 -/
alias III_3_integrand_nonneg := CFT.AlphaIII.integrand_nonneg

/-- III.3(ダンベル、完（単一）)：質量の下限 M₂ ≥ r₀。この定理が述べること：penrose_from_constraints の 11 個の仮定は同時にみたされ（円柱 r = c）、そこで下限は等号（2026-12-16 突き合わせで追加）。種類：定理（仮定の証人）。残る仮定：c > 0 -/
alias III_3_penrose_hypotheses_satisfiable := CFT.Reinforce.penrose_hypotheses_satisfiable

/-- III.4(ダンベル、完（連言）の部品):a = ℓ、首は平坦に開けない。運動学:帽子・赤道・首。作用:拘束方程式。力学:a = ℓ -/
alias III_4_a_eq_l := CFT.AlphaIII.a_eq_l

/-- III.4（組立て定理）：a = ℓ、かつ拘束方程式・|rK_T| ≤ r′・|J| ≤ ρ・s₀ で境界的のもとで区間のどの点でも平坦（r′ = 1、K_T = 0）にならない -/
alias III_4_neck_radius_and_no_flat := CFT.NeckNoFlat.neck_radius_and_no_flat

/-- III.4(ダンベル、完（連言）の部品):a = ℓ、首は平坦に開けない。運動学:帽子・赤道・首。作用:拘束方程式。力学:a = ℓ -/
alias III_4_M2_neck := CFT.AlphaIII.M2_neck

/-- III.5(ダンベル、部品完、旧:完):Schwarzschild は条件 (I) を満たさない。運動学:外部の候補。作用:Einstein 方程式。力学:条件 (I) の否定 -/
alias III_5_schw_not_I := CFT.AlphaIII.schw_not_I

/-- III.6(ダンベル、部品完、旧:完):平坦極限との整合。運動学:平坦極限。作用:Einstein 方程式。力学:Newton 極限の質量 -/
alias III_6_cap_newton := CFT.AlphaIII.cap_newton

/-- III.6(ダンベル、部品完、旧:完):平坦極限との整合。運動学:平坦極限。作用:Einstein 方程式。力学:Newton 極限の質量 -/
alias III_6_flat_mass_rate := CFT.AlphaIII.flat_mass_rate

/-- III.7(ダンベル、完（単一）、旧:完):ℓ*/(2G) = √π M_Pl/g。運動学:首の半径 ℓ。作用:ハミルトン拘束。力学:ℓ² = 4πG/g² -/
alias III_7_min_mass := CFT.AlphaIII.min_mass

/-- III.7(ダンベル、完（単一）、旧:完):ℓ*/(2G) = √π M_Pl/g。運動学:首の半径 ℓ。作用:ハミルトン拘束。力学:ℓ² = 4πG/g² -/
alias III_7_ell_cap := CFT.EYM.ell_cap

/-- III.9(ダンベル、部品完、旧:部（推論欠落、旧:完）):Gauss–Codazzi、時間的・空間的・ヌルの接合:空間的(時間対称な切り口)は [R′] = 0 で殻なし、³R は 6/ℓ² → 2/ℓ² と跳ぶ。時間的は不可能(III.1)、ヌルは殻なしの弱い不連続(III.2、IV.2)。運動学:接合面。作用:Einstein 方程式(弱い形)。力学:接合条件の分類 -/
alias III_9_no_shell_iff := CFT.Junction.no_shell_iff

/-- III.9(ダンベル、部品完、旧:部（推論欠落、旧:完）):Gauss–Codazzi、時間的・空間的・ヌルの接合:空間的(時間対称な切り口)は [R′] = 0 で殻なし、³R は 6/ℓ² → 2/ℓ² と跳ぶ。時間的は不可能(III.1)、ヌルは殻なしの弱い不連続(III.2、IV.2)。運動学:接合面。作用:Einstein 方程式(弱い形)。力学:接合条件の分類 -/
alias III_9_constraint_form := CFT.Junction.constraint_form

/-- III.9(ダンベル、部品完、旧:部（推論欠落、旧:完）):Gauss–Codazzi、時間的・空間的・ヌルの接合:空間的(時間対称な切り口)は [R′] = 0 で殻なし、³R は 6/ℓ² → 2/ℓ² と跳ぶ。時間的は不可能(III.1)、ヌルは殻なしの弱い不連続(III.2、IV.2)。運動学:接合面。作用:Einstein 方程式(弱い形)。力学:接合条件の分類 -/
alias III_9_rj_slice_dumbbell := CFT.RJ.rj_slice_dumbbell


/-! ## α-IV 時間発展と崩壊 -/

/-- IV.1(ダンベル、部（推論欠落）、旧:完(外)):初期データと適切性。運動学:帽子・首の初期データ。作用:EYM。力学:拘束と適切性 -/
alias IV_1_cap_constraint := CFT.AlphaIntegrals.cap_constraint

/-- IV.1(ダンベル、部（推論欠落）、旧:完(外)):初期データと適切性。運動学:帽子・首の初期データ。作用:EYM。力学:拘束と適切性 -/
alias IV_1_neck_constraint := CFT.AlphaIntegrals.neck_constraint

/-- IV.1(ダンベル、部（推論欠落）、旧:完(外)):初期データと適切性。運動学:帽子・首の初期データ。作用:EYM。力学:拘束と適切性 -/
alias IV_1_junction_jumps := CFT.AlphaIntegrals.junction_jumps

/-- IV.2(ダンベル、部品完、旧:完):波面での跳びの輸送:W_uv が両側で共通の値なら [W_u] は波面に沿って一定(角の値 1/(√2ℓ))、[r_u] = 0、角での [r_uu] = −1/ℓ(帽子の r = ℓcos²(u/(√2ℓ)) と一致)。運動学:波面。作用:EYM(二重ヌル)。力学:跳びは減衰も増幅もせず光速で運ばれる -/
alias IV_2_jump_const := CFT.AlphaIV.jump_const

/-- IV.2(ダンベル、部品完、旧:完):波面での跳びの輸送:W_uv が両側で共通の値なら [W_u] は波面に沿って一定(角の値 1/(√2ℓ))、[r_u] = 0、角での [r_uu] = −1/ℓ(帽子の r = ℓcos²(u/(√2ℓ)) と一致)。運動学:波面。作用:EYM(二重ヌル)。力学:跳びは減衰も増幅もせず光速で運ばれる -/
alias IV_2_ruu_jump := CFT.AlphaIV.ruu_jump

/-- IV.2(ダンベル、部品完、旧:完):波面での跳びの輸送:W_uv が両側で共通の値なら [W_u] は波面に沿って一定(角の値 1/(√2ℓ))、[r_u] = 0、角での [r_uu] = −1/ℓ(帽子の r = ℓcos²(u/(√2ℓ)) と一致)。運動学:波面。作用:EYM(二重ヌル)。力学:跳びは減衰も増幅もせず光速で運ばれる -/
alias IV_2_goursat_W := CFT.S5.goursat_W

/-- IV.2(ダンベル、部品完、旧:完):波面での跳びの輸送:W_uv が両側で共通の値なら [W_u] は波面に沿って一定(角の値 1/(√2ℓ))、[r_u] = 0、角での [r_uu] = −1/ℓ(帽子の r = ℓcos²(u/(√2ℓ)) と一致)。運動学:波面。作用:EYM(二重ヌル)。力学:跳びは減衰も増幅もせず光速で運ばれる -/
alias IV_2_rj_Wu_transport := CFT.RJ.rj_Wu_transport

/-- IV.2(ダンベル、部品完、旧:完):波面での跳びの輸送:W_uv が両側で共通の値なら [W_u] は波面に沿って一定(角の値 1/(√2ℓ))、[r_u] = 0、角での [r_uu] = −1/ℓ(帽子の r = ℓcos²(u/(√2ℓ)) と一致)。運動学:波面。作用:EYM(二重ヌル)。力学:跳びは減衰も増幅もせず光速で運ばれる -/
alias IV_2_rj_ruu_corner := CFT.RJ.rj_ruu_corner

/-- IV.3(ダンベル、完（単一）、旧:完):二重ヌル方程式から中心の式を導出。運動学:帽子の中心。作用:EYM。力学:中心の ODE -/
alias IV_3_center_ode := CFT.AlphaCompleteA.center_ode

/-- IV.4(ダンベル、完（単一）、旧:完):中心の質量 dE/dτ = −2W²r′。運動学:帽子の中心。作用:EYM。力学:質量の変化 -/
alias IV_4_energy_deriv := CFT.AlphaIV.energy_deriv

/-- IV.4(ダンベル、完（単一）、旧:完):中心の質量 dE/dτ = −2W²r′。運動学:帽子の中心。作用:EYM。力学:質量の変化 -/
alias IV_4_energy_nondecreasing := CFT.AlphaIV.energy_nondecreasing

/-- IV.5(ダンベル、部（主張が強い）、旧:完):有限時間崩壊、t < πr₁/2。運動学:帽子 a(η)。作用:EYM。力学:有限時間の崩壊 -/
alias IV_5_acc_le := CFT.Z9.acc_le

/-- IV.5(ダンベル、部（主張が強い）、旧:完):有限時間崩壊、t < πr₁/2。運動学:帽子 a(η)。作用:EYM。力学:有限時間の崩壊 -/
alias IV_5_r_lt := CFT.Z9.r_lt

/-- IV.7(ダンベル、部品完、旧:完):gd と首のヌル波面。運動学:首 −dt² + cos²(t/ℓ)dz²、Gudermann 関数。作用:EYM(首は厳密解)。力学:ヌルの波面 -/
alias IV_7_front_deriv := CFT.AlphaIV.front_deriv

/-- IV.7(ダンベル、部品完、旧:完):gd と首のヌル波面。運動学:首 −dt² + cos²(t/ℓ)dz²、Gudermann 関数。作用:EYM(首は厳密解)。力学:ヌルの波面 -/
alias IV_7_front_gd_inv := CFT.S5.front_gd_inv

/-- IV.7(ダンベル、部品完、旧:完):gd と首のヌル波面。運動学:首 −dt² + cos²(t/ℓ)dz²、Gudermann 関数。作用:EYM(首は厳密解)。力学:ヌルの波面 -/
alias IV_7_neck_mercator := CFT.S5.neck_mercator

/-- IV.8(ダンベル、部品完、旧:完):波面到着時間、キャップ寿命。運動学:波面と帽子。作用:EYM。力学:到着時間と寿命 -/
alias IV_8_fronts_meet_before := CFT.AlphaIV.fronts_meet_before

/-- IV.8(ダンベル、部品完、旧:完):波面到着時間、キャップ寿命。運動学:波面と帽子。作用:EYM。力学:到着時間と寿命 -/
alias IV_8_cap_lifetime := CFT.AlphaIV.cap_lifetime

/-- IV.9(ダンベル、完（連言）、旧:完):平坦極限。運動学:平坦極限。作用:EYM。力学:平坦極限の時計と波面 -/
alias IV_9_flat_clock := CFT.S5.flat_clock

/-- IV.9(ダンベル、完（連言）、旧:完):平坦極限。運動学:平坦極限。作用:EYM。力学:平坦極限の時計と波面 -/
alias IV_9_flat_front := CFT.S5.flat_front

/-- IV.12(ダンベル、部（推論欠落）、旧:完(外)):HJ 厳密解と WKB 波動関数の WDW 解。運動学:ミニ超空間。作用:EH の縮約。力学:HJ と WKB -/
alias IV_12_hj_exact := CFT.AlphaCompleteA.hj_exact

/-- IV.12(ダンベル、部（推論欠落）、旧:完(外)):HJ 厳密解と WKB 波動関数の WDW 解。運動学:ミニ超空間。作用:EH の縮約。力学:HJ と WKB -/
alias IV_12_wdw_exact := CFT.AlphaIV.wdw_exact


/-! ## α-V 量子力学とスピン -/

/-- V.1(一般、部（推論欠落）、旧:完(外)):共形対応、FW 生成子、スピン接続、FW 変換(静的な外場)。運動学:質量殻 H³ と運動量の半球(Z14)。作用:Dirac の作用。力学:Wigner 回転の輸送、FW の 1/m² まで、Darwin とスピン軌道の形 -/
alias V_1_metric_pullback := CFT.Wigner.metric_pullback

/-- V.1(一般、部（推論欠落）、旧:完(外)):共形対応、FW 生成子、スピン接続、FW 変換(静的な外場)。運動学:質量殻 H³ と運動量の半球(Z14)。作用:Dirac の作用。力学:Wigner 回転の輸送、FW の 1/m² まで、Darwin とスピン軌道の形 -/
alias V_1_transport := CFT.Wigner.transport

/-- V.1(一般、部（推論欠落）、旧:完(外)):共形対応、FW 生成子、スピン接続、FW 変換(静的な外場)。運動学:質量殻 H³ と運動量の半球(Z14)。作用:Dirac の作用。力学:Wigner 回転の輸送、FW の 1/m² まで、Darwin とスピン軌道の形 -/
alias V_1_berry_fueter_gauge := CFT.Wigner.berry_fueter_gauge

/-- V.1(一般、部（推論欠落）、旧:完(外)):共形対応、FW 生成子、スピン接続、FW 変換(静的な外場)。運動学:質量殻 H³ と運動量の半球(Z14)。作用:Dirac の作用。力学:Wigner 回転の輸送、FW の 1/m² まで、Darwin とスピン軌道の形 -/
alias V_1_fw_order2 := CFT.FWOrder.fw_order2

/-- V.1(一般、部（推論欠落）、旧:完(外)):共形対応、FW 生成子、スピン接続、FW 変換(静的な外場)。運動学:質量殻 H³ と運動量の半球(Z14)。作用:Dirac の作用。力学:Wigner 回転の輸送、FW の 1/m² まで、Darwin とスピン軌道の形 -/
alias V_1_second_fw := CFT.FixFW.second_fw

/-- V.1(一般、部（推論欠落）、旧:完(外)):共形対応、FW 生成子、スピン接続、FW 変換(静的な外場)。運動学:質量殻 H³ と運動量の半球(Z14)。作用:Dirac の作用。力学:Wigner 回転の輸送、FW の 1/m² まで、Darwin とスピン軌道の形 -/
alias V_1_double_comm_pi := CFT.FixFW.double_comm_pi

/-- V.2(ダンベル、部（推論欠落）、旧:完(外)):準位 3/2 − 3λ、3/2 + λ(左不変な 4 次元の部分空間)。運動学:帽子 S³。作用:Dirac の作用。力学:準位 -/
alias V_2_SS_singlet := CFT.AlphaV.SS_singlet

/-- V.2(ダンベル、部（推論欠落）、旧:完(外)):準位 3/2 − 3λ、3/2 + λ(左不変な 4 次元の部分空間)。運動学:帽子 S³。作用:Dirac の作用。力学:準位 -/
alias V_2_level_shift := CFT.AlphaV.level_shift

/-- V.2(ダンベル、部（推論欠落）、旧:完(外)):準位 3/2 − 3λ、3/2 + λ(左不変な 4 次元の部分空間)。運動学:帽子 S³。作用:Dirac の作用。力学:準位 -/
alias V_2_level_triplet := CFT.AlphaV.level_triplet

/-- V.4(ダンベル、部品完、旧:完):Gauss 写像から sin²χ = 2Gm/r。運動学:帽子。作用:Einstein 方程式。力学:sin²χ = 2Gm/r -/
alias V_4_gauss_compactness := CFT.AlphaV.gauss_compactness

/-- V.4(ダンベル、部品完、旧:完):Gauss 写像から sin²χ = 2Gm/r。運動学:帽子。作用:Einstein 方程式。力学:sin²χ = 2Gm/r -/
alias V_4_gauss_vacuum := CFT.AlphaV.gauss_vacuum

/-- V.5(ダンベル、部（推論欠落）、旧:完(外)):端点 Dirac 方程式の limit-point 性。運動学:帽子の端点。作用:Dirac の作用。力学:limit-point 性 -/
alias V_5_endpoint_F := CFT.AlphaIntegrals.endpoint_F

/-- V.5(ダンベル、部（推論欠落）、旧:完(外)):端点 Dirac 方程式の limit-point 性。運動学:帽子の端点。作用:Dirac の作用。力学:limit-point 性 -/
alias V_5_xy_system := CFT.Endpoint.xy_system

/-- V.7（ダンベル、完（連言））の旧い部品。代表定理は `CFT.CapStress.v7_headline` -/
alias V_7_a4_meron := CFT.AlphaV.a4_meron

/-- V.7（ダンベル、完（連言））の旧い部品。代表定理は `CFT.CapStress.v7_headline` -/
alias V_7_curvature_traceless := CFT.A4.curvature_traceless

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_rho_beta_unique := CFT.NeckQuantum.rho_beta_unique

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_running_coupling := CFT.NeckQuantum.running_coupling

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_total_conserved := CFT.FixDyn.total_conserved

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_cap_X := CFT.FixDyn.cap_X

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_cap_backreaction_ratio := CFT.FixDyn.cap_backreaction_ratio

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_backreaction_grows := CFT.FixDyn.backreaction_grows

/-- V.7-N（ダンベル、完（連言））の旧い部品。代表定理は `CFT.NeckQuantumHeadline.v7n_backreaction` -/
alias V_7N_neck_ricci := CFT.NeckQuantum.neck_ricci

/-- V.7-N（ダンベル、完（連言））の旧い部品。代表定理は `CFT.NeckQuantumHeadline.v7n_backreaction` -/
alias V_7N_neck_H3 := CFT.NeckQuantum.neck_H3

/-- V.7-N（ダンベル、完（連言））の旧い部品。代表定理は `CFT.NeckQuantumHeadline.v7n_backreaction` -/
alias V_7N_neck_backreaction := CFT.NeckQuantum.neck_backreaction


/-! ## α-VI 量子重力 -/

/-- VI.3(ダンベル、完（単一）、旧:完):S³ 相は宇宙定数なしでは静的でない。運動学:S³ 相。作用:EH。力学:静的でない -/
alias VI_3_s3_not_ultrastatic := CFT.AlphaVI.s3_not_ultrastatic

/-- VI.3(ダンベル、完（単一）)：S³ 相は宇宙定数なしでは静的でない。この定理が述べること：超静的な S³ の計量で、Einstein テンソルの対角成分と YM の応力が等しいとすると矛盾（2026-12-16 突き合わせで追加）。種類：定理。実関数の版は下の組立て定理の alias を参照 -/
alias VI_3_static_S3_YM_impossible := CFT.VIStatic.static_S3_YM_impossible

/-- VI.4(ダンベル、完（連言）、2026-12-16 突き合わせで再判定、旧:完):WDW 方程式の厳密解(二つの順序、二つの枝)。運動学:ミニ超空間。作用:EH の縮約。力学:WDW の解 -/
alias VI_4_wdw_exact_LB := CFT.WKB2.wdw_exact_LB

/-- VI.4(ダンベル、完（連言）)：WDW の厳密解。この定理が述べること：通常の順序で、正の枝の一般形が厳密解（2026-12-16 突き合わせで追加）。種類：定理 -/
alias VI_4_wdw_exact_of := CFT.WKB2.wdw_exact_of

/-- VI.4(ダンベル、完（連言）)：WDW の厳密解。この定理が述べること：通常の順序で、負の枝 σ = −√Q も厳密解（2026-12-16 突き合わせで追加）。種類：定理 -/
alias VI_4_wdw_exact_neg := CFT.WKB2.wdw_exact_neg

/-- VI.4(ダンベル、完（連言）)：WDW の厳密解。この定理が述べること：Laplace–Beltrami の順序で、負の枝も厳密解（2026-12-16 突き合わせで追加）。種類：定理 -/
alias VI_4_wdw_exact_LB_neg := CFT.WKB2.wdw_exact_LB_neg

/-- VI.6(ダンベル、完（連言）、旧:🔒):部品。見出しは `VI_6_headline` -/
alias VI_6_bracket_TK := CFT.AlphaVI.bracket_TK

/-- VI.6(ダンベル、完（連言）、旧:🔒):部品。見出しは `VI_6_headline` -/
alias VI_6_H_a := CFT.AlphaCompleteA.H_a

/-- VI.8:旧い部品（縮約模型）。いまの見出しは VI_8_limit_measure・VI_8_orbit_clock -/
alias VI_8_constraint_conserved := CFT.AlphaVI.constraint_conserved

/-- VI.8:旧い部品（縮約模型）。いまの見出しは VI_8_limit_measure・VI_8_orbit_clock -/
alias VI_8_instanton_action := CFT.AlphaVI.instanton_action


/-! ## α-VII ゲージ場・物質・指数 -/

/-- VII.1(ダンベル、部（推論欠落）、旧:完（連言）の部品):磁荷の量子化、YM 一様場、'tHooft 分解。運動学:帽子・首の S² と単極子。作用:YM。力学:磁荷の量子化 -/
alias VII_1_dirac_quantization := CFT.Bundle.dirac_quantization

/-- VII.1(ダンベル、部（推論欠落）、旧:完（連言）の部品):磁荷の量子化、YM 一様場、'tHooft 分解。運動学:帽子・首の S² と単極子。作用:YM。力学:磁荷の量子化 -/
alias VII_1_chern_eq_two_q := CFT.Bundle.chern_eq_two_q

/-- VII.3(運動学、部（推論欠落）、旧:完):SU(2) 単独で独立な超電荷 Y を作れない障害。運動学:四元数の左の作用。作用:—。力学:— -/
alias VII_3_center_pure_trivial := CFT.N1.center_pure_trivial

/-- VII.3(運動学、部（推論欠落）、旧:完):SU(2) 単独で独立な超電荷 Y を作れない障害。運動学:四元数の左の作用。作用:—。力学:— -/
alias VII_3_no_mixing := CFT.N1.no_mixing

/-- VII.4（ダンベル、完（連言））の旧い部品。代表定理は `CFT.EllipsoidSphere.vii4_expansion` -/
alias VII_4_ellipsoid_first_order := CFT.FixZ28.ellipsoid_first_order

/-- VII.4（ダンベル、完（連言））の旧い部品。代表定理は `CFT.EllipsoidSphere.vii4_expansion` -/
alias VII_4_killing_stress := CFT.FixZ28.killing_stress

/-- VII.4（ダンベル、完（連言））の旧い部品。代表定理は `CFT.EllipsoidSphere.vii4_expansion` -/
alias VII_4_normalized_first_variation := CFT.FixZ28.normalized_first_variation

/-- VII.4（ダンベル、完（連言））の旧い部品。代表定理は `CFT.EllipsoidSphere.vii4_expansion` -/
alias VII_4_z28d_values := CFT.Z28d.z28d_values

/-- VII.4（ダンベル、完（連言））の旧い部品。代表定理は `CFT.EllipsoidSphere.vii4_expansion` -/
alias VII_4_ellipsoid_local_min := CFT.FixZ28.ellipsoid_local_min

/-- VII.6(一般、部（推論欠落）、2026-12-16 突き合わせで再判定、旧:完(外)):奇数次元の指数は 0。運動学:奇数次元の内部空間。作用:Dirac。力学:指数 0 -/
alias VII_6_index_zero := CFT.Lichnerowicz.index_zero

/-- VII.6(運動学、部（推論欠落）)：奇数次元の指数は 0。この定理が述べること：有限次元の内積空間で、対称な作用素の指数 dim ker − dim coker は 0（2026-12-16 突き合わせで追加）。種類：定理。残る仮定：奇数次元のディラック作用素が対称になることは入力 -/
alias VII_6_index_eq_zero_finrank := CFT.Reinforce.index_eq_zero_finrank

/-- VII.7(ダンベル、部（推論欠落）、旧:完):ゼロモード厳密解、2|q| 個、カイラリティ sign(q)。運動学:S² の単極子。作用:Dirac。力学:ゼロモード -/
alias VII_7_zero_mode := CFT.AlphaCompleteD.zero_mode

/-- VII.7(ダンベル、部（推論欠落）、旧:完):ゼロモード厳密解、2|q| 個、カイラリティ sign(q)。運動学:S² の単極子。作用:Dirac。力学:ゼロモード -/
alias VII_7_monopole_zero_modes := CFT.AlphaVII.monopole_zero_modes

/-- VII.7(ダンベル、部（推論欠落）、旧:完):ゼロモード厳密解、2|q| 個、カイラリティ sign(q)。運動学:S² の単極子。作用:Dirac。力学:ゼロモード -/
alias VII_7_zero_mode_L2 := CFT.ZeroModeL2.zero_mode_L2

/-- VII.8(ダンベル、部（推論欠落）、旧:完(外)):SO(10) → Pati–Salam、一世代の電荷。運動学:S⁹ の等長群と楕円体の破れ。作用:—。力学:電荷の表 -/
alias VII_8_ellipsoid_breaks := CFT.SO10.ellipsoid_breaks

/-- VII.8(ダンベル、部（推論欠落）、旧:完(外)):SO(10) → Pati–Salam、一世代の電荷。運動学:S⁹ の等長群と楕円体の破れ。作用:—。力学:電荷の表 -/
alias VII_8_spinor16_charges := CFT.SO10.spinor16_charges

/-- VII.8(ダンベル、部（推論欠落）、旧:完(外)):SO(10) → Pati–Salam、一世代の電荷。運動学:S⁹ の等長群と楕円体の破れ。作用:—。力学:電荷の表 -/
alias VII_8_charges_leptons := CFT.N1.charges_leptons

/-- VII.8-C(ダンベル、部（推論欠落）、旧:完(外)):質量ゼロのカイラルなモード(内部 Dirac 作用素の核)。運動学:楕円体 S⁹(凸)。作用:内部の Dirac の作用。力学:核は 0:内部の核からは出ない(否定的) -/
alias VII_8C_scal_pos_of_convex := CFT.FixGauge.scal_pos_of_convex

/-- VII.8-C(ダンベル、部（推論欠落）、旧:完(外)):質量ゼロのカイラルなモード(内部 Dirac 作用素の核)。運動学:楕円体 S⁹(凸)。作用:内部の Dirac の作用。力学:核は 0:内部の核からは出ない(否定的) -/
alias VII_8C_ellipsoid_II_pos := CFT.FixGauge.ellipsoid_II_pos

/-- VII.8-C(ダンベル、部（推論欠落）、旧:完(外)):質量ゼロのカイラルなモード(内部 Dirac 作用素の核)。運動学:楕円体 S⁹(凸)。作用:内部の Dirac の作用。力学:核は 0:内部の核からは出ない(否定的) -/
alias VII_8C_no_massless_internal := CFT.FixGauge.no_massless_internal

/-- VII.9(ダンベル、完（連言）、旧:完（単一）/完):ひねりの電荷 q = 1/2 でゼロモード 1 個。運動学:単位 S² の枠とスピン接続。作用:Dirac(U(1)_F = ½ω でひねる)。力学:q = 1/2、ゼロモードはちょうど 1 個 -/
alias VII_9_spin_curvature := CFT.FixGauge.spin_curvature

/-- VII.9(ダンベル、完（連言）、旧:完（単一）/完):ひねりの電荷 q = 1/2 でゼロモード 1 個。運動学:単位 S² の枠とスピン接続。作用:Dirac(U(1)_F = ½ω でひねる)。力学:q = 1/2、ゼロモードはちょうど 1 個 -/
alias VII_9_twist_charge := CFT.FixGauge.twist_charge

/-- VII.9(ダンベル、完（連言）、旧:完（単一）/完):ひねりの電荷 q = 1/2 でゼロモード 1 個。運動学:単位 S² の枠とスピン接続。作用:Dirac(U(1)_F = ½ω でひねる)。力学:q = 1/2、ゼロモードはちょうど 1 個 -/
alias VII_9_twist_zero_mode := CFT.FixGauge.twist_zero_mode


/-! ## α-VIII 弦理論との接点 -/

/-- VIII.2(一般、完（連言）、旧:🔒):部品。見出しは `VIII_2_headline` -/
alias VIII_2_all_alpha_terms_vanish := CFT.EmbeddingEOM.all_alpha_terms_vanish

/-- VIII.2(一般、完（連言）、旧:🔒):部品。見出しは `VIII_2_headline` -/
alias VIII_2_ymH_embed_iff := CFT.FixGauge.ymH_embed_iff

/-- VIII.2(一般、完（連言）、旧:🔒):部品。見出しは `VIII_2_headline` -/
alias VIII_2_iota_antisymm := CFT.FixGauge.iota_antisymm

/-- VIII.3(ダンベル、部（推論欠落）、旧:完(外)):アトラクターとエントロピー。運動学:首(磁荷)。作用:Einstein–ディラトン–Maxwell(a = 1)。力学:磁荷だけではディラトンが逃げる -/
alias VIII_3_string_attractor := CFT.StringAttractor.string_attractor

/-- VIII.3(ダンベル、部（推論欠落）、旧:完(外)):アトラクターとエントロピー。運動学:首(磁荷)。作用:Einstein–ディラトン–Maxwell(a = 1)。力学:磁荷だけではディラトンが逃げる -/
alias VIII_3_no_attractor_magnetic := CFT.StringAttractor.no_attractor_magnetic

/-- VIII.3(ダンベル、部（推論欠落）、旧:完(外)):アトラクターとエントロピー。運動学:首(磁荷)。作用:Einstein–ディラトン–Maxwell(a = 1)。力学:磁荷だけではディラトンが逃げる -/
alias VIII_3_veff_min := CFT.StringAttractor.veff_min

/-- VIII.5(ダンベル、部（推論欠落）、旧:完(外)):ℓ*² = α′/4、WZW 準位 k = 1/4。運動学:首の半径。作用:弦の有効作用。力学:ℓ*² = α′/4 -/
alias VIII_5_ell_witten := CFT.Z38.ell_witten

/-- VIII.5(ダンベル、部（推論欠落）、旧:完(外)):ℓ*² = α′/4、WZW 準位 k = 1/4。運動学:首の半径。作用:弦の有効作用。力学:ℓ*² = α′/4 -/
alias VIII_5_wzw_level := CFT.Z38.wzw_level

/-- VIII.7(ダンベル、部（推論欠落）、旧:完（連言）の部品):Killing スピノル不存在(超対称性の障害)、帽子の領域だけの仮定で。運動学:帽子 a = ℓ cos η(0 ≤ η < π/2)。作用:EYM。力学:Killing スピノルはない -/
alias VIII_7_cap_unique := CFT.Z44Cap.cap_unique

/-- VIII.7(ダンベル、部（推論欠落）、旧:完（連言）の部品):Killing スピノル不存在(超対称性の障害)、帽子の領域だけの仮定で。運動学:帽子 a = ℓ cos η(0 ≤ η < π/2)。作用:EYM。力学:Killing スピノルはない。**2026-12-26 差し替え**：仮定が両立しない（η = π/2 で割り算をしている）。`CFT.NoKillingSpinorRegion.no_killing_spinor_region` に差し替えた -/
alias VIII_7_no_killing_spinor_cap := CFT.Z44Cap.no_killing_spinor_cap

/-- VIII.7(ダンベル、部（推論欠落）、旧:完（連言）の部品):Killing スピノル不存在(超対称性の障害)、帽子の領域だけの仮定で。運動学:帽子 a = ℓ cos η(0 ≤ η < π/2)。作用:EYM。力学:Killing スピノルはない -/
alias VIII_7_cap_unique_local := CFT.FixGeo.cap_unique_local

/-- VIII.7(ダンベル、部（推論欠落）、旧:完（連言）の部品):Killing スピノル不存在(超対称性の障害)、帽子の領域だけの仮定で。運動学:帽子 a = ℓ cos η(0 ≤ η < π/2)。作用:EYM。力学:Killing スピノルはない。**2026-12-26 差し替え**：仮定が両立しない（η = π/2 で割り算をしている）。`CFT.NoKillingSpinorRegion.no_killing_spinor_region` に差し替えた -/
alias VIII_7_no_killing_spinor_local := CFT.FixGeo.no_killing_spinor_local

/-- VIII.7(完（連言）):代表定理。a ≠ 0 の領域だけで仮定する -/
alias VIII_7_no_killing_spinor_region := CFT.NoKillingSpinorRegion.no_killing_spinor_region


/-! ## α-IX 作用原理からの帰結 -/

/-- IX.0(ダンベル、部（推論欠落）、旧:完):縮約した作用の第一変分 ⇔ α の五つの方程式(4 次元の全成分と照合)。運動学:ダンベルの ansatz。作用:EYM + GHY(縮約)。力学:α の方程式 -/
alias IX_0_el_iff_alpha := CFT.S2.el_iff_alpha

/-- IX.0(ダンベル、部（推論欠落）、旧:完):縮約した作用の第一変分 ⇔ α の五つの方程式(4 次元の全成分と照合)。運動学:ダンベルの ansatz。作用:EYM + GHY(縮約)。力学:α の方程式 -/
alias IX_0_full_4d_iff_alpha := CFT.S2M.full_4d_iff_alpha

/-- IX.0(ダンベル、部（推論欠落）、旧:完):縮約した作用の第一変分 ⇔ α の五つの方程式(4 次元の全成分と照合)。運動学:ダンベルの ansatz。作用:EYM + GHY(縮約)。力学:α の方程式 -/
alias IX_0_palais_free := CFT.S2M.palais_free

/-- IX.1(一般、完（単一）、旧:完):電磁気学の第一変分。運動学:Minkowski。作用:Maxwell。力学:Maxwell の方程式 -/
alias IX_1_first_variation := CFT.Classical.first_variation

/-- IX.2(一般、完（連言）、旧:部（主張が強い）):∇·E = ρ、∇×B = J + ∂_tE。運動学:Minkowski。作用:Maxwell。力学:Gauss・Ampère -/
alias IX_2_gauss := CFT.Classical.gauss

/-- IX.2(一般、完（連言）、旧:部（主張が強い）):∇·E = ρ、∇×B = J + ∂_tE。運動学:Minkowski。作用:Maxwell。力学:Gauss・Ampère -/
alias IX_2_ampere := CFT.Classical.ampere

/-- IX.2(一般、完（連言）):∇·E = ρ、∇×B = J + ∂_tE。運動学:Minkowski。作用:Maxwell。力学:Gauss・Ampère。ℝ⁴ 上の C^∞ 関数の環の上で Euler–Lagrange 方程式から導く。E・B・ρ の同定は定義、逆向きは含まない -/
alias IX_2_gauss_ampere_smooth := CFT.SmoothBridge.maxwell_gauss_ampere_smooth

/-- IX.3(一般、完（連言）、旧:完):Bianchi、Faraday、電荷の保存。運動学:Minkowski。作用:Maxwell。力学:Faraday -/
alias IX_3_bianchi_div := CFT.Classical.bianchi_div

/-- IX.3(一般、完（連言）、旧:完):Bianchi、Faraday、電荷の保存。運動学:Minkowski。作用:Maxwell。力学:Faraday -/
alias IX_3_faraday := CFT.Classical.faraday

/-- IX.4(一般、部品完、旧:完):SU(2) = Q の Yang–Mills の第一変分。運動学:SU(2)。作用:YM。力学:YM 方程式 -/
alias IX_4_ym_first_variation := CFT.IXYM.ym_first_variation

/-- IX.4(一般、部品完、旧:完):SU(2) = Q の Yang–Mills の第一変分。運動学:SU(2)。作用:YM。力学:YM 方程式 -/
alias IX_4_u1_projection := CFT.IXYM.u1_projection

/-- IX.5(一般、部（主張が強い）、2026-12-16 突き合わせで再判定、旧:完):電荷と磁荷の区別。運動学:Minkowski。作用:Maxwell。力学:Gauss の積分 -/
alias IX_5_gauss_integral := CFT.Classical.gauss_integral

/-- IX.6(一般、完（単一）、旧:完):応力テンソルの保存。運動学:Minkowski。作用:Maxwell。力学:∂T = −FJ -/
alias IX_6_stress_divergence := CFT.Classical.stress_divergence

/-- IX.6(一般、完（単一）)：応力テンソルの保存。この定理が述べること：源のない Maxwell の式のもとで Σ_μ η^μ ∂_μ T_μν = 0（2026-12-16 突き合わせで追加）。種類：系。実関数の版は下の組立て定理の alias を参照 -/
alias IX_6_stress_conserved := CFT.Reinforce.stress_conserved

/-- IX.7(一般、完（単一）、2026-12-16 突き合わせで再判定、旧:完):荷電した塵の Lorentz 力。運動学:Minkowski。作用:Maxwell + 塵。力学:Lorentz 力 -/
alias IX_7_dust_lorentz := CFT.Classical.dust_lorentz

/-- IX.7(一般、完（単一）)：荷電した塵の Lorentz 力。この定理が述べること：ℝ⁴ の上の C^∞ 関数と実際の偏微分で、連続の式と全体の保存から ρu^μ∂_μu^ν = ρₑF^ν_k u^k（2026-12-16 追加）。種類：定理。残る仮定：連続の式、全体の保存 -/
alias IX_7_dust_lorentz_smooth := CFT.SmoothBridge.dust_lorentz_smooth

/-- IX.8(一般、完（単一）、2026-12-16 突き合わせで再判定、旧:完):粒子の Euler–Lagrange 方程式。運動学:Minkowski。作用:粒子の作用。力学:運動方程式 -/
alias IX_8_particle_el := CFT.Classical.particle_el

/-- IX.8(一般、完（単一）)：粒子の Euler–Lagrange 方程式。この定理が述べること：固有時の C^∞ 関数と実際の d/dτ で、荷電粒子の Euler–Lagrange 方程式（2026-12-16 追加）。種類：定理。残る仮定：m・q・η が定数、A_μ の連鎖律 -/
alias IX_8_particle_el_smooth := CFT.SmoothBridge.particle_el_smooth

/-- IX.9(一般、完（連言）、旧:完):Hamilton 形式と質量殻。運動学:質量殻。作用:粒子の作用。力学:Hamilton の式 -/
alias IX_9_hamilton := CFT.Classical.hamilton

/-- IX.9(一般、完（連言）、旧:完):Hamilton 形式と質量殻。運動学:質量殻。作用:粒子の作用。力学:Hamilton の式 -/
alias IX_9_mass_shell := CFT.Classical.mass_shell

/-- IX.10(ダンベル、部（推論欠落）、旧:完(橋)):球対称の縮約 S₂、U = 2 − 2ℓ²/Φ。運動学:首(球対称)。作用:EYM。力学:2 次元のディラトン重力 -/
alias IX_10_reduction_identity := CFT.JT.reduction_identity

/-- IX.10(ダンベル、部（推論欠落）、旧:完(橋)):球対称の縮約 S₂、U = 2 − 2ℓ²/Φ。運動学:首(球対称)。作用:EYM。力学:2 次元のディラトン重力 -/
alias IX_10_potential_from_YM := CFT.JT.potential_from_YM

/-- IX.11(ダンベル、部（推論欠落）、旧:完):首 Φ = ℓ² は厳密な解(AdS₂)、4 次元の Einstein 方程式でも。運動学:首 AdS₂ × S²(Ricci の固有値 (−1, −1, 1, 1)/ℓ²)。作用:IX.10 の作用、EYM。力学:U = 0、R = −2/ℓ²、G = 8πG T の 4 成分 ⇔ ℓ² = 4πG/g² -/
alias IX_11_neck_exact := CFT.JT.neck_exact

/-- IX.11(ダンベル、部（推論欠落）、旧:完):首 Φ = ℓ² は厳密な解(AdS₂)、4 次元の Einstein 方程式でも。運動学:首 AdS₂ × S²(Ricci の固有値 (−1, −1, 1, 1)/ℓ²)。作用:IX.10 の作用、EYM。力学:U = 0、R = −2/ℓ²、G = 8πG T の 4 成分 ⇔ ℓ² = 4πG/g² -/
alias IX_11_neck_metric_curvature := CFT.JT.neck_metric_curvature

/-- IX.11(ダンベル、部（推論欠落）、旧:完):首 Φ = ℓ² は厳密な解(AdS₂)、4 次元の Einstein 方程式でも。運動学:首 AdS₂ × S²(Ricci の固有値 (−1, −1, 1, 1)/ℓ²)。作用:IX.10 の作用、EYM。力学:U = 0、R = −2/ℓ²、G = 8πG T の 4 成分 ⇔ ℓ² = 4πG/g² -/
alias IX_11_neck_einstein := CFT.FixGeo.neck_einstein

/-- IX.12(ダンベル、完（連言）、旧:完):JT への展開(余りまで厳密)。運動学:首。作用:IX.10 の作用。力学:JT -/
alias IX_12_jt_expansion := CFT.JT.jt_expansion

/-- IX.12(ダンベル、完（連言）、旧:完):JT への展開(余りまで厳密)。運動学:首。作用:IX.10 の作用。力学:JT -/
alias IX_12_jt_kinetic := CFT.JT.jt_kinetic

/-- IX.13(ダンベル、完（連言）、旧:完(外)):基底のエントロピー S₀ = πℓ²/G = 4π²/g²(ディラトンのない EYM)。運動学:首。作用:EYM。力学:S₀ -/
alias IX_13_ground_entropy := CFT.JT.ground_entropy

/-- IX.14(ダンベル、完（連言）、旧:🔒):部品。見出しは `IX_14_headline` -/
alias IX_14_jt_neck_solution := CFT.FixNeck.jt_neck_solution

/-- IX.14(ダンベル、完（連言）、旧:🔒):部品。見出しは `IX_14_headline` -/
alias IX_14_no_static_dilaton := CFT.FixNeck.no_static_dilaton

/-- IX.14(ダンベル、完（連言）、旧:🔒):部品。見出しは `IX_14_headline` -/
alias IX_14_junction_near_boundary := CFT.FixNeck.junction_near_boundary

/-- IX.14(ダンベル、完（連言）、旧:🔒):部品。見出しは `IX_14_headline` -/
alias IX_14_schwarzian_energy := CFT.JT.schwarzian_energy

/-- IX.15(ダンベル、部（推論欠落）、旧:完(外)):1 ループ:m²ℓ² = −1 < −1/4、Δ = ½ ± i√3/2。運動学:首。作用:W の 2 次の作用。力学:BF 限界を下回る -/
alias IX_15_delta_roots := CFT.JT.delta_roots

/-- IX.15(ダンベル、部（推論欠落）、旧:完(外)):1 ループ:m²ℓ² = −1 < −1/4、Δ = ½ ± i√3/2。運動学:首。作用:W の 2 次の作用。力学:BF 限界を下回る -/
alias IX_15_neck_mode_below_BF := CFT.JT.neck_mode_below_BF

/-- IX.16(一般、部品完、旧:完(橋)):完全流体:連続の式と相対論的 Euler。運動学:Minkowski。作用:流体。力学:Euler 方程式 -/
alias IX_16_fluid_euler := CFT.Fluid.fluid_euler

/-- IX.17(ダンベル、部品完、旧:完（単一）/完):帽子は輻射の宇宙(p = ρ/3)、最大の半径は首の半径 ℓ。運動学:帽子 a = ℓ cos η。作用:YM(Friedmann)。力学:閉じた輻射 FRW、a′² + a² = (8πG/3)ρa⁴ = ℓ² -/
alias IX_17_cap_radiation := CFT.Fluid.cap_radiation

/-- IX.17(ダンベル、部品完、旧:完（単一）/完):帽子は輻射の宇宙(p = ρ/3)、最大の半径は首の半径 ℓ。運動学:帽子 a = ℓ cos η。作用:YM(Friedmann)。力学:閉じた輻射 FRW、a′² + a² = (8πG/3)ρa⁴ = ℓ² -/
alias IX_17_cap_stress := CFT.EYM.cap_stress

/-- IX.17(ダンベル、部品完、旧:完（単一）/完):帽子は輻射の宇宙(p = ρ/3)、最大の半径は首の半径 ℓ。運動学:帽子 a = ℓ cos η。作用:YM(Friedmann)。力学:閉じた輻射 FRW、a′² + a² = (8πG/3)ρa⁴ = ℓ² -/
alias IX_17_cap_rho := CFT.FixGeo.cap_rho

/-- IX.17(ダンベル、部品完、旧:完（単一）/完):帽子は輻射の宇宙(p = ρ/3)、最大の半径は首の半径 ℓ。運動学:帽子 a = ℓ cos η。作用:YM(Friedmann)。力学:閉じた輻射 FRW、a′² + a² = (8πG/3)ρa⁴ = ℓ² -/
alias IX_17_cap_friedmann_l := CFT.FixGeo.cap_friedmann_l

/-- IX.18(一般、完（単一）、2026-12-16 突き合わせで再判定、旧:完(橋)):Kelvin の循環定理の局所形。運動学:流体。作用:流体。力学:L_uω = 0 -/
alias IX_18_kelvin := CFT.Fluid.kelvin

/-- IX.18(一般、完（単一）)：Kelvin の循環定理（局所形）。この定理が述べること：ℝⁿ の C^∞ 関数で ω = dw、i_u ω = 0 なら L_u ω = 0（2026-12-16 追加）。種類：定理。残る仮定：i_u ω = 0 -/
alias IX_18_kelvin_smooth := CFT.SmoothBridge.kelvin_smooth

/-- IX.19(一般、完（単一）、2026-12-16 突き合わせで再判定、旧:完(橋)):理想 MHD の磁束凍結。運動学:流体。作用:MHD。力学:L_uF = 0 -/
alias IX_19_flux_freezing := CFT.Fluid.flux_freezing

/-- IX.19(一般、完（単一）)：理想 MHD の磁束凍結。この定理が述べること：ℝⁿ の C^∞ 関数で F = dA、i_u F = 0 なら L_u F = 0（2026-12-16 追加）。種類：系。残る仮定：理想 MHD の条件 -/
alias IX_19_flux_freezing_smooth := CFT.SmoothBridge.flux_freezing_smooth

/-- IX.20(一般、完（単一）、2026-12-16 突き合わせで再判定、旧:完(橋)):ヘリシティの釣り合い。運動学:Minkowski。作用:Maxwell。力学:ヘリシティの式 -/
alias IX_20_helicity_balance := CFT.Fluid.helicity_balance

/-- IX.20(一般、完（単一）)：ヘリシティの釣り合い。この定理が述べること：ℝ⁴ の C^∞ 関数で ∂_t(A·B) + ∇·(φB + E×A) + 2E·B = 0（2026-12-16 追加）。種類：定理。残る仮定：なし -/
alias IX_20_helicity_balance_smooth := CFT.SmoothBridge.helicity_balance_smooth

/-- IX.21(一般、完（連言）、旧:完(外)):Hawking 温度、RN の T。運動学:地平線。作用:Euclid の EH。力学:T = κ/2π -/
alias IX_21_conical_period := CFT.Thermo.conical_period

/-- IX.21(一般、完（連言）、旧:完(外)):Hawking 温度、RN の T。運動学:地平線。作用:Euclid の EH。力学:T = κ/2π -/
alias IX_21_rn_slope := CFT.Thermo.rn_slope

/-- IX.22(ダンベル、部品完、旧:完):Euclid の首は H²(曲率 −1/ℓ²)。運動学:首。作用:—。力学:— -/
alias IX_22_euclid_neck_curvature := CFT.Thermo.euclid_neck_curvature

/-- IX.23(一般、完（連言）、旧:完（単一）/完):第一法則と Smarr、極限で T = 0。運動学:磁荷の RN。作用:EYM。力学:第一法則 -/
alias IX_23_first_law := CFT.Thermo.first_law

/-- IX.23(一般、完（連言）、旧:完（単一）/完):第一法則と Smarr、極限で T = 0。運動学:磁荷の RN。作用:EYM。力学:第一法則 -/
alias IX_23_smarr := CFT.Thermo.smarr

/-- IX.24(ダンベル、完（連言）、旧:完(外)):Euclid 作用(磁荷):I = β(M − TS)(正準集団)、S = A/4。運動学:首の磁荷。作用:Euclid の EH + GHY + Maxwell。力学:磁荷を固定した正準集団 -/
alias IX_24_maxwell_magnetic := CFT.FixThermo.maxwell_magnetic

/-- IX.24(ダンベル、完（連言）、旧:完(外)):Euclid 作用(磁荷):I = β(M − TS)(正準集団)、S = A/4。運動学:首の磁荷。作用:Euclid の EH + GHY + Maxwell。力学:磁荷を固定した正準集団 -/
alias IX_24_magnetic_action := CFT.FixThermo.magnetic_action

/-- IX.25(ダンベル、部品完、旧:完):Tolman–Ehrenfest:∇_μT^μ_x = 0 から、首では T = T₀/cosh(x/ℓ)。運動学:首の静的な計量 −cosh²(x/ℓ)dt² + dx² + ℓ²dΩ²。作用:輻射。力学:p′ = −(ρ + p)N′/N、TN が一定 -/
alias IX_25_christoffel_static := CFT.FixGeo.christoffel_static

/-- IX.25(ダンベル、部品完、旧:完):Tolman–Ehrenfest:∇_μT^μ_x = 0 から、首では T = T₀/cosh(x/ℓ)。運動学:首の静的な計量 −cosh²(x/ℓ)dt² + dx² + ℓ²dΩ²。作用:輻射。力学:p′ = −(ρ + p)N′/N、TN が一定 -/
alias IX_25_static_euler := CFT.FixGeo.static_euler

/-- IX.25(ダンベル、部品完、旧:完):Tolman–Ehrenfest:∇_μT^μ_x = 0 から、首では T = T₀/cosh(x/ℓ)。運動学:首の静的な計量 −cosh²(x/ℓ)dt² + dx² + ℓ²dΩ²。作用:輻射。力学:p′ = −(ρ + p)N′/N、TN が一定 -/
alias IX_25_tolman := CFT.Thermo.tolman

/-- IX.25(ダンベル、部品完、旧:完):Tolman–Ehrenfest:∇_μT^μ_x = 0 から、首では T = T₀/cosh(x/ℓ)。運動学:首の静的な計量 −cosh²(x/ℓ)dt² + dx² + ℓ²dΩ²。作用:輻射。力学:p′ = −(ρ + p)N′/N、TN が一定 -/
alias IX_25_neck_tolman := CFT.FixGeo.neck_tolman

/-- IX.26(一般、完（単一）、旧:完):KMS 条件(有限次元)。運動学:有限系。作用:—。力学:KMS -/
alias IX_26_kms := CFT.Stat.kms

/-- IX.27(一般、部（推論欠落）、旧:完(外)):Jüttner 分布の非相対論の極限、Q の座標 m/E。運動学:質量殻。作用:—。力学:Jüttner → Maxwell -/
alias IX_27_juttner_to_maxwell := CFT.FixThermo.juttner_to_maxwell

/-- IX.27(一般、部（推論欠落）、旧:完(外)):Jüttner 分布の非相対論の極限、Q の座標 m/E。運動学:質量殻。作用:—。力学:Jüttner → Maxwell -/
alias IX_27_nr_monotone := CFT.FixThermo.nr_monotone

/-- IX.27(一般、部（推論欠落）、旧:完(外)):Jüttner 分布の非相対論の極限、Q の座標 m/E。運動学:質量殻。作用:—。力学:Jüttner → Maxwell -/
alias IX_27_q_coordinate := CFT.Thermo.q_coordinate

/-- IX.28(一般、完（単一）、旧:完):Planck の積分 π⁴/15、Stefan–Boltzmann。運動学:輻射。作用:—。力学:π⁴/15 -/
alias IX_28_bose_integral := CFT.Stat.bose_integral

/-- IX.28(一般、完（単一）、旧:完):Planck の積分 π⁴/15、Stefan–Boltzmann。運動学:輻射。作用:—。力学:π⁴/15 -/
alias IX_28_stefan_boltzmann := CFT.Stat.stefan_boltzmann

/-- IX.29(ダンベル、完（連言）、旧:🔒):旧い部品。見出しは `IX_29_density_headline` -/
alias IX_29_laplace_exponent := CFT.Thermo.laplace_exponent

/-- IX.29(ダンベル、完（連言）、旧:🔒):旧い部品。見出しは `IX_29_density_headline` -/
alias IX_29_micro_temperature := CFT.Thermo.micro_temperature

/-- IX.29(ダンベル、完（連言）、旧:🔒):旧い部品。見出しは `IX_29_density_headline` -/
alias IX_29_micro_exact_deriv := CFT.FixDyn.micro_exact_deriv

/-- IX.29(ダンベル、完（連言）、旧:🔒):旧い部品。見出しは `IX_29_density_headline` -/
alias IX_29_coth_eq := CFT.FixDyn.coth_eq

/-- IX.29(ダンベル、完（連言）、旧:🔒):旧い部品。見出しは `IX_29_density_headline` -/
alias IX_29_micro_exact_bound := CFT.FixDyn.micro_exact_bound

/-- IX.29(ダンベル、完（連言）、旧:🔒):旧い部品。見出しは `IX_29_density_headline` -/
alias IX_29_canonical_vs_micro := CFT.FixDyn.canonical_vs_micro

/-- IX.30(一般、完（単一）、旧:完):揺動散逸の関係(有限系、KMS から)。運動学:有限系。作用:—。力学:S(ω) = coth(βω/2)χ″(ω) -/
alias IX_30_kms_weights := CFT.FixThermo.kms_weights

/-- IX.30(一般、完（単一）、旧:完):揺動散逸の関係(有限系、KMS から)。運動学:有限系。作用:—。力学:S(ω) = coth(βω/2)χ″(ω) -/
alias IX_30_fdt_spectral := CFT.FixThermo.fdt_spectral

/-- IX.31(一般、完（連言）の部品):焦点を結ぶ定理。運動学:ヌルの測地線。作用:Einstein(NEC)。力学:θ → −∞ -/
alias IX_31_focusing := CFT.Second.focusing

/-- IX.32(運動学、完（連言）、旧:完):Euclid の首の測地線の偏差:Lyapunov 指数 1/ℓ(コンパクトな H²/Γ ではないのでエルゴード性は主張しない)。運動学:Euclid の首(曲率 −1/ℓ²、IX.22)。作用:—。力学:J = cosh(s/ℓ) ≥ e^{s/ℓ}/2 -/
alias IX_32_jacobi_neck := CFT.FixGeo.jacobi_neck

/-- IX.32(運動学、完（連言）、旧:完):Euclid の首の測地線の偏差:Lyapunov 指数 1/ℓ(コンパクトな H²/Γ ではないのでエルゴード性は主張しない)。運動学:Euclid の首(曲率 −1/ℓ²、IX.22)。作用:—。力学:J = cosh(s/ℓ) ≥ e^{s/ℓ}/2 -/
alias IX_32_lyapunov_neck := CFT.FixGeo.lyapunov_neck

/-- IX.33(ダンベル、部（推論欠落）、旧:完):相の比較(磁荷の正準集団)と W の凝縮。運動学:首につながる RN の枝。作用:IX.24 の Euclid 作用。力学:首につながる小さい枝が選ばれる -/
alias IX_33_small_branch_preferred := CFT.FixThermo.small_branch_preferred

/-- IX.33(ダンベル、部（推論欠落）、旧:完):相の比較(磁荷の正準集団)と W の凝縮。運動学:首につながる RN の枝。作用:IX.24 の Euclid 作用。力学:首につながる小さい枝が選ばれる -/
alias IX_33_heat_capacity_sign := CFT.FixThermo.heat_capacity_sign

/-- IX.33(ダンベル、部（推論欠落）、旧:完):相の比較(磁荷の正準集団)と W の凝縮。運動学:首につながる RN の枝。作用:IX.24 の Euclid 作用。力学:首につながる小さい枝が選ばれる -/
alias IX_33_landau := CFT.Second.landau

/-- IX.34(ダンベル、完（連言）、旧:🔒):部品。見出しは `IX_34_headline` -/
alias IX_34_hedgehog_jacobian := CFT.FixThermo.hedgehog_jacobian

/-- IX.34(ダンベル、完（連言）、旧:🔒):部品。見出しは `IX_34_headline` -/
alias IX_34_hedgehog_degree := CFT.FixThermo.hedgehog_degree


/-! ## α-X 統一と整合性 -/

/-- X.1(一般、部（推論欠落）、旧:完(橋)):Noether の定理を作用から一般に。運動学:有限自由度。作用:L(q, q̇)。力学:Σ p_iK_i の保存 -/
alias X_1_noether := CFT.FixUnify.noether

/-- X.1(一般、部（推論欠落）、旧:完(橋)):Noether の定理を作用から一般に。運動学:有限自由度。作用:L(q, q̇)。力学:Σ p_iK_i の保存 -/
alias X_1_cyclic_from_noether := CFT.FixUnify.cyclic_from_noether

/-- X.1(一般、部（推論欠落）、旧:完(橋)):Noether の定理を作用から一般に。運動学:有限自由度。作用:L(q, q̇)。力学:Σ p_iK_i の保存 -/
alias X_1_charge_conservation := CFT.Unify.charge_conservation

/-- X.2(ダンベル、完（連言）、旧:完(橋)):幾何光学 = HJ = WKB(首の波面)。運動学:首 −dt² + cos²(t/ℓ)dz²。作用:波動の作用。力学:アイコナール = 質量ゼロの HJ -/
alias X_2_wkb_2d := CFT.FixUnify.wkb_2d

/-- X.2(ダンベル、完（連言）、旧:完(橋)):幾何光学 = HJ = WKB(首の波面)。運動学:首 −dt² + cos²(t/ℓ)dz²。作用:波動の作用。力学:アイコナール = 質量ゼロの HJ -/
alias X_2_neck_eikonal := CFT.FixUnify.neck_eikonal

/-- X.3(一般、部品完、旧:完(橋)):ゲージ場 = 接続、力 = 曲率。運動学:U(1)、SU(2)、重力。作用:—。力学:— -/
alias X_3_abelian_gauge_invariance := CFT.Unify.abelian_gauge_invariance

/-- X.4(ダンベル、部品完、旧:完):質量(閉じたダンベルでは Misner–Sharp、ADM は定義されない)。運動学:帽子・首。作用:EYM(Friedmann)。力学:m = (4π/3)ρR³、dm = −p dV -/
alias X_4_cap_ms_mass := CFT.FixUnify.cap_ms_mass

/-- X.4(ダンベル、部品完、旧:完):質量(閉じたダンベルでは Misner–Sharp、ADM は定義されない)。運動学:帽子・首。作用:EYM(Friedmann)。力学:m = (4π/3)ρR³、dm = −p dV -/
alias X_4_cap_first_law := CFT.FixUnify.cap_first_law

/-- X.4(ダンベル、部品完、旧:完):質量(閉じたダンベルでは Misner–Sharp、ADM は定義されない)。運動学:帽子・首。作用:EYM(Friedmann)。力学:m = (4π/3)ρR³、dm = −p dV -/
alias X_4_weak_discontinuity_no_mass := CFT.Unify.weak_discontinuity_no_mass

/-- X.5(ダンベル、部（推論欠落）、旧:完(外)):色電荷 Q^a の接合面での保存。運動学:Witten の ansatz。作用:YM。力学:F_tr の交換子が消え Q = 0 -/
alias X_5_witten_Ftr := CFT.FixUnify.witten_Ftr

/-- X.5(ダンベル、部（推論欠落）、旧:完(外)):色電荷 Q^a の接合面での保存。運動学:Witten の ansatz。作用:YM。力学:F_tr の交換子が消え Q = 0 -/
alias X_5_color_charge_vanishes := CFT.FixUnify.color_charge_vanishes

/-- X.6(—、完（連言）、旧:🔒):すべての最終定理に非空性(実関数版の最終定理は部分積分で仮定が満たせることを示す。RealLine 版は仮定が満たせないので置き換えた)。運動学:—。作用:—。力学:— -/
alias X_6_nonempty_cap := CFT.Unify.nonempty_cap

/-- X.6(—、完（連言）、旧:🔒):すべての最終定理に非空性(実関数版の最終定理は部分積分で仮定が満たせることを示す。RealLine 版は仮定が満たせないので置き換えた)。運動学:—。作用:—。力学:— -/
alias X_6_nonempty_magnetic := CFT.FixThermo.nonempty_magnetic

/-- X.6(—、完（連言）、旧:🔒):すべての最終定理に非空性(実関数版の最終定理は部分積分で仮定が満たせることを示す。RealLine 版は仮定が満たせないので置き換えた)。運動学:—。作用:—。力学:— -/
alias X_6_nonempty_window := CFT.FixNeck.nonempty_window

/-- X.6(—、完（連言）、旧:🔒):すべての最終定理に非空性(実関数版の最終定理は部分積分で仮定が満たせることを示す。RealLine 版は仮定が満たせないので置き換えた)。運動学:—。作用:—。力学:— -/
alias X_6_rj_color_nonempty := CFT.RJ.rj_color_nonempty

/-- X.6(—、完（連言）、旧:🔒):すべての最終定理に非空性(実関数版の最終定理は部分積分で仮定が満たせることを示す。RealLine 版は仮定が満たせないので置き換えた)。運動学:—。作用:—。力学:— -/
alias X_6_rj_slice_nonempty := CFT.RJ.rj_slice_nonempty

/-- X.6(—、完（連言）、旧:🔒):すべての最終定理に非空性(実関数版の最終定理は部分積分で仮定が満たせることを示す。RealLine 版は仮定が満たせないので置き換えた)。運動学:—。作用:—。力学:— -/
alias X_6_rj_null_witness := CFT.RJ.rj_null_witness

/-- X.7(ダンベル、数値、旧:完):くさび(二つの波面のあいだ)の大域的な発展:拘束から (r_u/Ω)_u = −2W_u²/(rΩ) ≤ 0、波面では r_u = 0(首)、r_v = 0(帽子)なので、くさび全体で r_u ≤ 0、r_v ≤ 0(捕捉領域、定理)。数値(numerics/WedgeEvolution.py、2 次収束):[W_u] = 1/√2 は一定、r → 0 に崩壊、特異面は空間的、接合球の寿命は固有時間で約 1.271ℓ、W は 1 を越えて約 1.05。運動学:帽子・首・接合。作用:EYM(二重ヌル)。力学:くさびは捕捉領域で、首は帽子の崩壊に飲み込まれる -/
alias X_7_oc_raychaudhuri := CFT.OC.oc_raychaudhuri

/-- X.7(ダンベル、数値、旧:完):くさび(二つの波面のあいだ)の大域的な発展:拘束から (r_u/Ω)_u = −2W_u²/(rΩ) ≤ 0、波面では r_u = 0(首)、r_v = 0(帽子)なので、くさび全体で r_u ≤ 0、r_v ≤ 0(捕捉領域、定理)。数値(numerics/WedgeEvolution.py、2 次収束):[W_u] = 1/√2 は一定、r → 0 に崩壊、特異面は空間的、接合球の寿命は固有時間で約 1.271ℓ、W は 1 を越えて約 1.05。運動学:帽子・首・接合。作用:EYM(二重ヌル)。力学:くさびは捕捉領域で、首は帽子の崩壊に飲み込まれる -/
alias X_7_oc_raychaudhuri_sign := CFT.OC.oc_raychaudhuri_sign

/-- X.7(ダンベル、数値、旧:完):くさび(二つの波面のあいだ)の大域的な発展:拘束から (r_u/Ω)_u = −2W_u²/(rΩ) ≤ 0、波面では r_u = 0(首)、r_v = 0(帽子)なので、くさび全体で r_u ≤ 0、r_v ≤ 0(捕捉領域、定理)。数値(numerics/WedgeEvolution.py、2 次収束):[W_u] = 1/√2 は一定、r → 0 に崩壊、特異面は空間的、接合球の寿命は固有時間で約 1.271ℓ、W は 1 を越えて約 1.05。運動学:帽子・首・接合。作用:EYM(二重ヌル)。力学:くさびは捕捉領域で、首は帽子の崩壊に飲み込まれる -/
alias X_7_oc_trapped := CFT.OC.oc_trapped

/-- X.8(ダンベル、部品完、旧:完):閉じたダンベルの全エネルギーは 0:Misner–Sharp 質量 m = R(1 − R′²)/(2G) は m′ = 4πR²ρR′、両端の極で m = 0 なので ∫m′ = 0。帽子の m = ℓ sin³y/(2G) は赤道で首の ℓ/(2G) と一致。運動学:ダンベル全体(閉じた空間)。作用:EYM(ハミルトン拘束)。力学:全エネルギー 0 -/
alias X_8_rr_ms_constraint := CFT.RR.rr_ms_constraint

/-- X.8(ダンベル、部品完、旧:完):閉じたダンベルの全エネルギーは 0:Misner–Sharp 質量 m = R(1 − R′²)/(2G) は m′ = 4πR²ρR′、両端の極で m = 0 なので ∫m′ = 0。帽子の m = ℓ sin³y/(2G) は赤道で首の ℓ/(2G) と一致。運動学:ダンベル全体(閉じた空間)。作用:EYM(ハミルトン拘束)。力学:全エネルギー 0 -/
alias X_8_rr_closed_total_zero := CFT.RR.rr_closed_total_zero

/-- X.8(ダンベル、部品完、旧:完):閉じたダンベルの全エネルギーは 0:Misner–Sharp 質量 m = R(1 − R′²)/(2G) は m′ = 4πR²ρR′、両端の極で m = 0 なので ∫m′ = 0。帽子の m = ℓ sin³y/(2G) は赤道で首の ℓ/(2G) と一致。運動学:ダンベル全体(閉じた空間)。作用:EYM(ハミルトン拘束)。力学:全エネルギー 0 -/
alias X_8_rr_cap_mass := CFT.RR.rr_cap_mass

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_on_hyperboloid := CFT.BridgeClock.on_hyperboloid

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_neck_gaussian := CFT.BridgeClock.neck_gaussian

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_cap_gaussian := CFT.BridgeClock.cap_gaussian

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_two_events := CFT.BridgeClock.two_events

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_same_point := CFT.BridgeClock.same_point

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_static_clock := CFT.BridgeClock.static_clock

/-- X.9(ダンベル、部品完、旧:完):共通の時計:初期の断面からのガウス正規時間(帽子 τ_c = ℓ sin η、首 t)。帽子の崩壊 ℓ と首の焦点 πℓ/2 は別の出来事。運動学:首の AdS₂ の埋め込み(同期・静的の座標)、帽子 a = ℓ cos η。作用:EYM(帽子と首の解)。力学:g_tt = −1、sin τ = sin(t/ℓ) sin u、首の中心の静的な時計 = ガウス時間 -/
alias X_9_neck_centre_clock := CFT.BridgeClock.neck_centre_clock

/-- X.10(ダンベル、完（連言）の部品、旧:部（推論欠落）、旧:完（単一）/完(外)):随伴 Higgs の出どころ(候補の同定):S⁹ の楕円体の変形は SO(10) の対称トレースレス表現 54 にあたり、Pati–Salam の部分群のもとで 54 = (1,1) + (3,3) + (1,20′) + (4,6)。(3,3) = 1 + 3 + 5 は対角の SU(2) の随伴 3 を含む。随伴 Higgs は内部空間の形の揺らぎの中にある(この定理は次元の数え方だけ。分解と既約性は `CFT.OrthLie.x10_headline`)。運動学:内部空間 S⁹ の形の揺らぎ。作用:—。力学:随伴 3 は 54 の中にある -/
alias X_10_ol_rep_count := CFT.OL.ol_rep_count

/-- X.10-B(完（連言）):形の揺らぎの二次の項の部品。見出しを述べる定理は `CFT.SphereVar.x10b_curvature_headline`・`x10b_curvature_S9` -/
alias X_10B_os_yamabe_factor := CFT.OS.os_yamabe_factor

/-- X.10-B(完（連言）):形の揺らぎの二次の項の部品。見出しを述べる定理は `CFT.SphereVar.x10b_curvature_headline`・`x10b_curvature_S9` -/
alias X_10B_os_yamabe_l1 := CFT.OS.os_yamabe_l1

/-- X.10-B(完（連言）):形の揺らぎの二次の項の部品。見出しを述べる定理は `CFT.SphereVar.x10b_curvature_headline`・`x10b_curvature_S9` -/
alias X_10B_os_yamabe_l2 := CFT.OS.os_yamabe_l2

/-- X.10-B(完（連言）):形の揺らぎの二次の項の部品。見出しを述べる定理は `CFT.SphereVar.x10b_curvature_headline`・`x10b_curvature_S9` -/
alias X_10B_os_shape_S9 := CFT.OS.os_shape_S9

/-- X.10-B(完（連言）):形の揺らぎの二次の項の部品。見出しを述べる定理は `CFT.SphereVar.x10b_curvature_headline`・`x10b_curvature_S9` -/
alias X_10B_id_yamabe_k0 := CFT.ID.id_yamabe_k0

/-- X.10-C(ダンベル、完（連言）の部品、旧:数値、旧:完):曲率だけでは方向も真空も選ばれない(数値、numerics/EllipsoidCurvature.py):S⁹ の楕円体(k 本と 10 − k 本の軸)の、体積で規格化した全スカラー曲率は E/E₀ = 1 + 0.14259 tr φ² − 0.02037 tr φ³ + …。二次の係数は k = 1,…,9 のすべてで一致(54 の縮退を確認)、三次の係数も一致(三次の不変量は一つ)。調べた範囲(|ε| ≤ 3)で丸い球のほかに停留点はなく、E は両側で増える。三次の項が最も効くのは k = 1、9 で、Pati–Salam(6 + 4)は曲率だけでは選ばれない。運動学:内部空間 S⁹。作用:EH(内部空間の曲率)。力学:丸い球だけが停留点 -/
alias X_10C_os_yamabe_factor := CFT.OS.os_yamabe_factor

-- X.10-D(ダンベル、未着手):フラックス(ゲージ場)と 4 次元の重力との混合を含む還元で、形の揺らぎの質量の符号と XI.4 のポテンシャルが出るか。運動学:内部空間 S⁹ と首。作用:—。力学:—(Lean の定理なし:外部定理の引用または未着手)

/-- X.11(ダンベル、部（推論欠落）、旧:完):帽子の線形摂動(共形平坦・球対称・磁気的な部分):三つの共形 Killing の摂動が解、η 方向の可積分性から L[f] = 0、χ 方向は f_χ/sin χ が定数、η 方向は q″ = −q と p″ = −4p の一意性、振幅の変化 cos η は除かれる。摂動はすべてゲージ(GRG 投稿論文の定理 1)。運動学:帽子。作用:EYM(線形化)。力学:共形平坦な摂動はすべてゲージ -/
alias X_11_rr_mode1 := CFT.RR.rr_mode1

/-- X.11(ダンベル、部（推論欠落）、旧:完):帽子の線形摂動(共形平坦・球対称・磁気的な部分):三つの共形 Killing の摂動が解、η 方向の可積分性から L[f] = 0、χ 方向は f_χ/sin χ が定数、η 方向は q″ = −q と p″ = −4p の一意性、振幅の変化 cos η は除かれる。摂動はすべてゲージ(GRG 投稿論文の定理 1)。運動学:帽子。作用:EYM(線形化)。力学:共形平坦な摂動はすべてゲージ -/
alias X_11_rr_eta_integrability := CFT.RR.rr_eta_integrability

/-- X.11(ダンベル、部（推論欠落）、旧:完):帽子の線形摂動(共形平坦・球対称・磁気的な部分):三つの共形 Killing の摂動が解、η 方向の可積分性から L[f] = 0、χ 方向は f_χ/sin χ が定数、η 方向は q″ = −q と p″ = −4p の一意性、振幅の変化 cos η は除かれる。摂動はすべてゲージ(GRG 投稿論文の定理 1)。運動学:帽子。作用:EYM(線形化)。力学:共形平坦な摂動はすべてゲージ -/
alias X_11_rr_cos_mode_excluded := CFT.RR.rr_cos_mode_excluded

/-- X.11(ダンベル、部（推論欠落）、旧:完):帽子の線形摂動(共形平坦・球対称・磁気的な部分):三つの共形 Killing の摂動が解、η 方向の可積分性から L[f] = 0、χ 方向は f_χ/sin χ が定数、η 方向は q″ = −q と p″ = −4p の一意性、振幅の変化 cos η は除かれる。摂動はすべてゲージ(GRG 投稿論文の定理 1)。運動学:帽子。作用:EYM(線形化)。力学:共形平坦な摂動はすべてゲージ -/
alias X_11_oq_osc_unique := CFT.OQ.oq_osc_unique

/-- X.11(ダンベル、部（推論欠落）、旧:完):帽子の線形摂動(共形平坦・球対称・磁気的な部分):三つの共形 Killing の摂動が解、η 方向の可積分性から L[f] = 0、χ 方向は f_χ/sin χ が定数、η 方向は q″ = −q と p″ = −4p の一意性、振幅の変化 cos η は除かれる。摂動はすべてゲージ(GRG 投稿論文の定理 1)。運動学:帽子。作用:EYM(線形化)。力学:共形平坦な摂動はすべてゲージ -/
alias X_11_oq_osc_solution := CFT.OQ.oq_osc_solution

/-- X.11(ダンベル、部（推論欠落）、旧:完):帽子の線形摂動(共形平坦・球対称・磁気的な部分):三つの共形 Killing の摂動が解、η 方向の可積分性から L[f] = 0、χ 方向は f_χ/sin χ が定数、η 方向は q″ = −q と p″ = −4p の一意性、振幅の変化 cos η は除かれる。摂動はすべてゲージ(GRG 投稿論文の定理 1)。運動学:帽子。作用:EYM(線形化)。力学:共形平坦な摂動はすべてゲージ -/
alias X_11_oq_fc_over_sin := CFT.OQ.oq_fc_over_sin

/-- X.11-W(ダンベル、完（連言）の部品、旧:数値、旧:完):帽子の上の YM の試験場(磁気的な実の W、背景の計量は固定):δW = sin²χ·C_n^{(2)}(cos χ)·g(η) で g″ = −(n² + 4n + 1)g。すべて振動し、n = 0(振動数 1)は共形 Killing のゲージモード。帽子の上のポテンシャルは真空の上のもの + 3 なので ω² = (n + 2)² − 3。数値でも n = 0, 1, 2 を確認。運動学:帽子(静的宇宙の上の W)。作用:YM(線形化)。力学:ω² = (n + 2)² − 3 > 0:この ansatz の中に不安定なモードはない -/
alias X_11W_oq_testfield := CFT.OQ.oq_testfield

/-- X.11-W(ダンベル、完（連言）の部品、旧:数値、旧:完):帽子の上の YM の試験場(磁気的な実の W、背景の計量は固定):δW = sin²χ·C_n^{(2)}(cos χ)·g(η) で g″ = −(n² + 4n + 1)g。すべて振動し、n = 0(振動数 1)は共形 Killing のゲージモード。帽子の上のポテンシャルは真空の上のもの + 3 なので ω² = (n + 2)² − 3。数値でも n = 0, 1, 2 を確認。運動学:帽子(静的宇宙の上の W)。作用:YM(線形化)。力学:ω² = (n + 2)² − 3 > 0:この ansatz の中に不安定なモードはない -/
alias X_11W_oq_spectrum := CFT.OQ.oq_spectrum

/-- X.11-W(ダンベル、完（連言）の部品、旧:数値、旧:完):帽子の上の YM の試験場(磁気的な実の W、背景の計量は固定):δW = sin²χ·C_n^{(2)}(cos χ)·g(η) で g″ = −(n² + 4n + 1)g。すべて振動し、n = 0(振動数 1)は共形 Killing のゲージモード。帽子の上のポテンシャルは真空の上のもの + 3 なので ω² = (n + 2)² − 3。数値でも n = 0, 1, 2 を確認。運動学:帽子(静的宇宙の上の W)。作用:YM(線形化)。力学:ω² = (n + 2)² − 3 > 0:この ansatz の中に不安定なモードはない -/
alias X_11W_oq_potential_shift := CFT.OQ.oq_potential_shift

/-- X.11-B(ダンベル、部品完、旧:完):一様な YM の方向(スファレロンの方向、磁気的な実の W の ansatz の外):一様等方な部分は Ω(η) と f(η)。f″ = 2f(1 − f²) で f′² + (1 − f²)² は保存、帽子は障壁の頂上 f = 0 にあり δf″ = 2δf(不安定、成長率 √2、帽子の寿命のあいだに e^{√2π} ≈ 85 倍)。一方 Ω″ = −Ω は f によらず、Ω′² + Ω² は保存:場は不安定でも幾何は Tolman 宇宙のまま。運動学:帽子(一様等方な部分)。作用:EYM。力学:場は不安定、幾何は不変 -/
alias X_11B_ol_ym_energy := CFT.OL.ol_ym_energy

/-- X.11-B(ダンベル、部品完、旧:完):一様な YM の方向(スファレロンの方向、磁気的な実の W の ansatz の外):一様等方な部分は Ω(η) と f(η)。f″ = 2f(1 − f²) で f′² + (1 − f²)² は保存、帽子は障壁の頂上 f = 0 にあり δf″ = 2δf(不安定、成長率 √2、帽子の寿命のあいだに e^{√2π} ≈ 85 倍)。一方 Ω″ = −Ω は f によらず、Ω′² + Ω² は保存:場は不安定でも幾何は Tolman 宇宙のまま。運動学:帽子(一様等方な部分)。作用:EYM。力学:場は不安定、幾何は不変 -/
alias X_11B_ol_sphaleron_rate := CFT.OL.ol_sphaleron_rate

/-- X.11-B(ダンベル、部品完、旧:完):一様な YM の方向(スファレロンの方向、磁気的な実の W の ansatz の外):一様等方な部分は Ω(η) と f(η)。f″ = 2f(1 − f²) で f′² + (1 − f²)² は保存、帽子は障壁の頂上 f = 0 にあり δf″ = 2δf(不安定、成長率 √2、帽子の寿命のあいだに e^{√2π} ≈ 85 倍)。一方 Ω″ = −Ω は f によらず、Ω′² + Ω² は保存:場は不安定でも幾何は Tolman 宇宙のまま。運動学:帽子(一様等方な部分)。作用:EYM。力学:場は不安定、幾何は不変 -/
alias X_11B_ol_geometry_rigid := CFT.OL.ol_geometry_rigid

/-- X.11-C(ダンベル、部品完、旧:完):反作用を含む球対称な摂動の方程式の構造:面積 R = r² は R_uv = (Ω/r²)(ℓ²(1 − W²)² − R) をみたし、Weyl の変換で不変な Q = ln(Ω/r²) は Q_uv = 6 r_u r_v/r² − 3Ωℓ²(1 − W²)²/r⁴ + 2Ω/r²。YM の方程式は Q と W だけで閉じる。Q の源の W についての微分は 12Ωℓ²W(1 − W²)/r⁴ ≠ 0:W の摂動は一次で共形平坦からのずれを作る(線形の剛性 X.11 の裏側)。重力に独立な自由度はなく、動くのは W だけ。運動学:帽子とその近く(球対称)。作用:EYM。力学:反作用は一次で避けられない -/
alias X_11C_os_area_linear := CFT.OS.os_area_linear

/-- X.11-C(ダンベル、部品完、旧:完):反作用を含む球対称な摂動の方程式の構造:面積 R = r² は R_uv = (Ω/r²)(ℓ²(1 − W²)² − R) をみたし、Weyl の変換で不変な Q = ln(Ω/r²) は Q_uv = 6 r_u r_v/r² − 3Ωℓ²(1 − W²)²/r⁴ + 2Ω/r²。YM の方程式は Q と W だけで閉じる。Q の源の W についての微分は 12Ωℓ²W(1 − W²)/r⁴ ≠ 0:W の摂動は一次で共形平坦からのずれを作る(線形の剛性 X.11 の裏側)。重力に独立な自由度はなく、動くのは W だけ。運動学:帽子とその近く(球対称)。作用:EYM。力学:反作用は一次で避けられない -/
alias X_11C_os_Q_eq := CFT.OS.os_Q_eq

/-- X.11-C(ダンベル、部品完、旧:完):反作用を含む球対称な摂動の方程式の構造:面積 R = r² は R_uv = (Ω/r²)(ℓ²(1 − W²)² − R) をみたし、Weyl の変換で不変な Q = ln(Ω/r²) は Q_uv = 6 r_u r_v/r² − 3Ωℓ²(1 − W²)²/r⁴ + 2Ω/r²。YM の方程式は Q と W だけで閉じる。Q の源の W についての微分は 12Ωℓ²W(1 − W²)/r⁴ ≠ 0:W の摂動は一次で共形平坦からのずれを作る(線形の剛性 X.11 の裏側)。重力に独立な自由度はなく、動くのは W だけ。運動学:帽子とその近く(球対称)。作用:EYM。力学:反作用は一次で避けられない -/
alias X_11C_os_backreaction := CFT.OS.os_backreaction

/-- X.11-C(ダンベル、部品完、旧:完):反作用を含む球対称な摂動の方程式の構造:面積 R = r² は R_uv = (Ω/r²)(ℓ²(1 − W²)² − R) をみたし、Weyl の変換で不変な Q = ln(Ω/r²) は Q_uv = 6 r_u r_v/r² − 3Ωℓ²(1 − W²)²/r⁴ + 2Ω/r²。YM の方程式は Q と W だけで閉じる。Q の源の W についての微分は 12Ωℓ²W(1 − W²)/r⁴ ≠ 0:W の摂動は一次で共形平坦からのずれを作る(線形の剛性 X.11 の裏側)。重力に独立な自由度はなく、動くのは W だけ。運動学:帽子とその近く(球対称)。作用:EYM。力学:反作用は一次で避けられない -/
alias X_11C_os_backreaction_ne := CFT.OS.os_backreaction_ne

/-- X.11-D(ダンベル、数値、旧:完):反作用を含む摂動は崩壊に向かって成長する(数値):帽子の特性初期値で W に大きさ ε の波束を加え、拘束を解いて非線形の方程式を発展させると(numerics/WeylGrowthPerturbedWedge.py、格子 200・400・800 で収束、ε について線形)、W の摂動は ε の程度のままだが、Weyl の不変量 D = N/r² は η = 0.2 で 0.36ε、η = 1.4 で 118ε、およそ 1/cos²η で成長する。N 自身は 1〜10 ε の程度。等方的な特異点は保たれない(Weyl 曲率仮説の意味で帽子の崩壊は不安定)。厳密な式は XIII.4-C、成長率の証明はしていない。運動学:帽子。作用:EYM(非線形の数値)。力学:Weyl 曲率は 1/cos²η で成長 -/
alias X_11D_ds_N_u := CFT.DS.ds_N_u

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_gauge_singlet := CFT.BridgeTwist.gauge_singlet

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_eps_xsT := CFT.BridgeTwist.eps_xsT

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_xs_sq := CFT.BridgeTwist.xs_sq

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_pole_singlet := CFT.BridgeTwist.pole_singlet

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_chi_deriv := CFT.BridgeTwist.chi_deriv

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_conformal_transfer := CFT.BridgeTwist.conformal_transfer

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_twist_cancel := CFT.BridgeTwist.twist_cancel

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_system_reduce := CFT.BridgeTwist.system_reduce

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_zero_mode := CFT.BridgeTwist.zero_mode

/-- X.12(ダンベル、部（推論欠落）、旧:完(外)):W = r′ はねじれ:スピンとアイソスピンの一重項の上でスピン接続とゲージ場が打ち消し合う。湯川を入れたゼロモードは exp(∓∫m) で、二つの帽子に一つずつ局在(VII.8-C の否定的な結果が指した先)。外部:Dirac 作用素の共形共変性(Hitchin)、Callias の指数、4 次元の Dirac–湯川系を f′ = −img、g′ = imf へ縮約する部分(この縮約は形式化していない)。運動学:断面 dρ² + r²dΩ²、W = r′、極 2 の純粋ゲージ。作用:Dirac + 随伴 Higgs の湯川。力学:係数 (r′ − W)/r = 0、f = exp(∓∫m)、g = ±if、首で |f|² ≤ e^{−2m₀x} -/
alias X_12_localization := CFT.BridgeTwist.localization

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_dilaton_invariant := CFT.BridgeThermal.dilaton_invariant

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_dilaton_grad := CFT.BridgeThermal.dilaton_grad

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_xi_norm := CFT.BridgeThermal.xi_norm

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_accel_formula := CFT.BridgeThermal.accel_formula

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_accel_identity := CFT.BridgeThermal.accel_identity

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_deser_levin := CFT.BridgeThermal.deser_levin

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_three_classes := CFT.BridgeThermal.three_classes

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_rindler_lapse := CFT.BridgeThermal.rindler_lapse

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_unit_observer := CFT.BridgeThermal.unit_observer

/-- X.13(ダンベル、部（推論欠落）、旧:完(外)):首の温度の幾何:JT の dilaton が選ぶ Killing ベクトル、不変量 I による三つの類、a² − 1/ℓ² = (2πT_loc)²(IX.32 の否定的な結果が指した先)。運動学:首 −dt² + cos²(t/ℓ)dz²、dilaton φ。作用:JT(+ T = κ/2π は外部)。力学:I = (A² + B² − C²)/ℓ²、1/ℓ は温度が生じる臨界の加速度(Deser–Levin の形) -/
alias X_13_junction_tan := CFT.BridgeThermal.junction_tan

/-- X.14(ダンベル、部（主張が強い）、旧:完):接合での跳びの診断:形は C¹ でつながるが、曲率 ³R は 6/ℓ² → 2/ℓ²、密度は 3 分の 1、半径方向の圧力は符号が変わる。ハミルトン拘束は r″ の 2 次式で、接合では r″ = 0 と −1/ℓ の二つだけなので、帽子と首の厳密解(W = r′)を接合で貼り合わせる限り C² にはできない(一般の C² 解についての主張には ODE の一意性が要り、形式化していない)。運動学:帽子と首の接合 (r, r′) = (ℓ, 0)。作用:EYM + ハミルトン拘束。力学:C² の接合は不可能(つなぎ方か作用を変える必要) -/
alias X_14_curvature_jump := CFT.RootJunction.curvature_jump

/-- X.14(ダンベル、部（主張が強い）、旧:完):接合での跳びの診断:形は C¹ でつながるが、曲率 ³R は 6/ℓ² → 2/ℓ²、密度は 3 分の 1、半径方向の圧力は符号が変わる。ハミルトン拘束は r″ の 2 次式で、接合では r″ = 0 と −1/ℓ の二つだけなので、帽子と首の厳密解(W = r′)を接合で貼り合わせる限り C² にはできない(一般の C² 解についての主張には ODE の一意性が要り、形式化していない)。運動学:帽子と首の接合 (r, r′) = (ℓ, 0)。作用:EYM + ハミルトン拘束。力学:C² の接合は不可能(つなぎ方か作用を変える必要) -/
alias X_14_stress_jump := CFT.RootJunction.stress_jump

/-- X.14(ダンベル、部（主張が強い）、旧:完):接合での跳びの診断:形は C¹ でつながるが、曲率 ³R は 6/ℓ² → 2/ℓ²、密度は 3 分の 1、半径方向の圧力は符号が変わる。ハミルトン拘束は r″ の 2 次式で、接合では r″ = 0 と −1/ℓ の二つだけなので、帽子と首の厳密解(W = r′)を接合で貼り合わせる限り C² にはできない(一般の C² 解についての主張には ODE の一意性が要り、形式化していない)。運動学:帽子と首の接合 (r, r′) = (ℓ, 0)。作用:EYM + ハミルトン拘束。力学:C² の接合は不可能(つなぎ方か作用を変える必要) -/
alias X_14_hamC_quadratic := CFT.RootJunction.hamC_quadratic

/-- X.14(ダンベル、部（主張が強い）、旧:完):接合での跳びの診断:形は C¹ でつながるが、曲率 ³R は 6/ℓ² → 2/ℓ²、密度は 3 分の 1、半径方向の圧力は符号が変わる。ハミルトン拘束は r″ の 2 次式で、接合では r″ = 0 と −1/ℓ の二つだけなので、帽子と首の厳密解(W = r′)を接合で貼り合わせる限り C² にはできない(一般の C² 解についての主張には ODE の一意性が要り、形式化していない)。運動学:帽子と首の接合 (r, r′) = (ℓ, 0)。作用:EYM + ハミルトン拘束。力学:C² の接合は不可能(つなぎ方か作用を変える必要) -/
alias X_14_junction_two_values := CFT.RootJunction.junction_two_values

/-- X.14(ダンベル、部（主張が強い）、旧:完):接合での跳びの診断:形は C¹ でつながるが、曲率 ³R は 6/ℓ² → 2/ℓ²、密度は 3 分の 1、半径方向の圧力は符号が変わる。ハミルトン拘束は r″ の 2 次式で、接合では r″ = 0 と −1/ℓ の二つだけなので、帽子と首の厳密解(W = r′)を接合で貼り合わせる限り C² にはできない(一般の C² 解についての主張には ODE の一意性が要り、形式化していない)。運動学:帽子と首の接合 (r, r′) = (ℓ, 0)。作用:EYM + ハミルトン拘束。力学:C² の接合は不可能(つなぎ方か作用を変える必要) -/
alias X_14_no_C2_junction := CFT.RootJunction.no_C2_junction


/-! ## α-XI 弱い重力予想と首の安定性 -/

/-- XI.1(ダンベル、完（連言）の部品、旧:数値):首の不安定性の時間スケール(崩壊前の e 倍は首の中心の時計 = 共通のガウス時間で。接合のそばで測ると L によらず約 0.4 回(探索段階の暫定の数値、X.7 で確認予定))。運動学:首(大域 AdS₂)と接合 u_c。作用:W の 2 次の作用。力学:λ² ≥ (3/4 − π²/16)e^{2(L/ℓ−4)}/π²、L/ℓ ≥ 7 で崩壊前に e 倍 -/
alias XI_1_liouville_actual := CFT.FixNeck.liouville_actual

/-- XI.1(ダンベル、完（連言）の部品、旧:数値):首の不安定性の時間スケール(崩壊前の e 倍は首の中心の時計 = 共通のガウス時間で。接合のそばで測ると L によらず約 0.4 回(探索段階の暫定の数値、X.7 で確認予定))。運動学:首(大域 AdS₂)と接合 u_c。作用:W の 2 次の作用。力学:λ² ≥ (3/4 − π²/16)e^{2(L/ℓ−4)}/π²、L/ℓ ≥ 7 で崩壊前に e 倍 -/
alias XI_1_actual_form_neg := CFT.FixNeck.actual_form_neg

/-- XI.1(ダンベル、完（連言）の部品、旧:数値):首の不安定性の時間スケール(崩壊前の e 倍は首の中心の時計 = 共通のガウス時間で。接合のそばで測ると L によらず約 0.4 回(探索段階の暫定の数値、X.7 で確認予定))。運動学:首(大域 AdS₂)と接合 u_c。作用:W の 2 次の作用。力学:λ² ≥ (3/4 − π²/16)e^{2(L/ℓ−4)}/π²、L/ℓ ≥ 7 で崩壊前に e 倍 -/
alias XI_1_growth_rate_bound := CFT.FixNeck.growth_rate_bound

/-- XI.1(ダンベル、完（連言）の部品、旧:数値):首の不安定性の時間スケール(崩壊前の e 倍は首の中心の時計 = 共通のガウス時間で。接合のそばで測ると L によらず約 0.4 回(探索段階の暫定の数値、X.7 で確認予定))。運動学:首(大域 AdS₂)と接合 u_c。作用:W の 2 次の作用。力学:λ² ≥ (3/4 − π²/16)e^{2(L/ℓ−4)}/π²、L/ℓ ≥ 7 で崩壊前に e 倍 -/
alias XI_1_one_efold_before_collapse := CFT.FixNeck.one_efold_before_collapse

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_mass_function := CFT.Thermo.mass_function

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_lighter_extremal := CFT.Thermo.lighter_extremal

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_extremal_iff_critical := CFT.FixDyn.extremal_iff_critical

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_critical_radius := CFT.FixDyn.critical_radius

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_extremal_mass := CFT.FixDyn.extremal_mass

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_extremal_lighter := CFT.FixDyn.extremal_lighter

/-- XI.2(ダンベル、部（推論欠落）、旧:完(外)):高階補正(F⁴)の符号と穏やかな WGC(アトラクターの形:極限 = M(r) の臨界点)。運動学:首 = 極限の地平線(磁荷の RN)。作用:L = −F²/4 + α(F²)²。力学:p² = r² + 5k/r⁴、M = r + 2k/r⁵ < p、首は細くなる -/
alias XI_2_neck_shrinks := CFT.FixDyn.neck_shrinks

/-- XI.3(ダンベル、部（推論欠落）、旧:完):宇宙検閲:帽子の崩壊の前に捕捉面ができるか。運動学:帽子の波面、首。作用:EYM。力学:崩壊の前に波面の上に周辺的な捕捉面 -/
alias XI_3_no_trapped_in_cap := CFT.Second.no_trapped_in_cap

/-- XI.3(ダンベル、部（推論欠落）、旧:完):宇宙検閲:帽子の崩壊の前に捕捉面ができるか。運動学:帽子の波面、首。作用:EYM。力学:崩壊の前に波面の上に周辺的な捕捉面 -/
alias XI_3_front_marginally_trapped := CFT.FixNeck.front_marginally_trapped

/-- XI.3(ダンベル、部（推論欠落）、旧:完):宇宙検閲:帽子の崩壊の前に捕捉面ができるか。運動学:帽子の波面、首。作用:EYM。力学:崩壊の前に波面の上に周辺的な捕捉面 -/
alias XI_3_neck_marginal := CFT.FixNeck.neck_marginal

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_neck_rho := CFT.HiggsNeck.neck_rho

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_force_W_zero := CFT.HiggsNeck.force_W_zero

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_force_H_zero := CFT.HiggsNeck.force_H_zero

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_quad_expansion := CFT.HiggsNeck.quad_expansion

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_w_mass_neck := CFT.HiggsNeck.w_mass_neck

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_planck_condition := CFT.HiggsNeck.planck_condition

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_hardy_neck := CFT.HiggsNeck.hardy_neck

/-- XI.4(ダンベル、部（推論欠落）、旧:完(外)):首を Higgs 場で支える(EYM–Higgs):首は厳密な解のまま、W の質量 m²ℓ² = −1 + m_W²ℓ²、安定の条件。運動学:首(そのまま)。作用:EYM + 随伴 Higgs。力学:m_W²ℓ² ≥ 3/4(v ≳ 0.244 M_Pl)ならどの長さの首も安定 -/
alias XI_4_no_growing_mode := CFT.HiggsNeck.no_growing_mode

/-- XI.5(ダンベル、部（推論欠落）、旧:完(外)):dyon の首:有効ポテンシャル p²/x + q²x(x = e^{2φ})は x = p/q で最小値 2pq(アトラクター)。電場による有効質量の負のずれ(外部の公式)を入れても W の BF 限界の破れは残る。E·B ∝ pq/r⁴ ≠ 0 で、カイラルアノマリーの源は 0 でない(アノマリーの式は外部)。運動学:首(磁荷 p と電荷 q)。作用:EYM + ディラトン。力学:アトラクター 2pq、不安定性は残る、E·B ≠ 0 -/
alias XI_5_rr_dyon_bf := CFT.RR.rr_dyon_bf

/-- XI.5(ダンベル、部（推論欠落）、旧:完(外)):dyon の首:有効ポテンシャル p²/x + q²x(x = e^{2φ})は x = p/q で最小値 2pq(アトラクター)。電場による有効質量の負のずれ(外部の公式)を入れても W の BF 限界の破れは残る。E·B ∝ pq/r⁴ ≠ 0 で、カイラルアノマリーの源は 0 でない(アノマリーの式は外部)。運動学:首(磁荷 p と電荷 q)。作用:EYM + ディラトン。力学:アトラクター 2pq、不安定性は残る、E·B ≠ 0 -/
alias XI_5_oc_attractor := CFT.OC.oc_attractor

/-- XI.5(ダンベル、部（推論欠落）、旧:完(外)):dyon の首:有効ポテンシャル p²/x + q²x(x = e^{2φ})は x = p/q で最小値 2pq(アトラクター)。電場による有効質量の負のずれ(外部の公式)を入れても W の BF 限界の破れは残る。E·B ∝ pq/r⁴ ≠ 0 で、カイラルアノマリーの源は 0 でない(アノマリーの式は外部)。運動学:首(磁荷 p と電荷 q)。作用:EYM + ディラトン。力学:アトラクター 2pq、不安定性は残る、E·B ≠ 0 -/
alias XI_5_oc_EB := CFT.OC.oc_EB

/-- XI.6(一般、部（推論欠落）、旧:完(外)):実効的な負の宇宙定数(半径 L、V.7-N)での Hawking–Page 型の比較:自由エネルギーの差 F = (r/4G)(1 − r²/L²) は地平線の半径 r > L で負(ブラックホールの相)、転移の温度は 1/(πL)(F と T の式は外部:Hawking–Page 1983)。運動学:首(実効的な AdS の半径 L)。作用:量子応力を含む有効作用。力学:r > L で相が入れ替わる -/
alias XI_6_ol_hp_sign := CFT.OL.ol_hp_sign

/-- XI.6(一般、部（推論欠落）、旧:完(外)):実効的な負の宇宙定数(半径 L、V.7-N)での Hawking–Page 型の比較:自由エネルギーの差 F = (r/4G)(1 − r²/L²) は地平線の半径 r > L で負(ブラックホールの相)、転移の温度は 1/(πL)(F と T の式は外部:Hawking–Page 1983)。運動学:首(実効的な AdS の半径 L)。作用:量子応力を含む有効作用。力学:r > L で相が入れ替わる -/
alias XI_6_ol_hp_temperature := CFT.OL.ol_hp_temperature

/-- XI.7(ダンベル、部（推論欠落）、旧:完):Higgs を入れたときの帽子と首:W = cos χ は Higgs の質量項があると解でない(残差 −Ω²m²h² cos χ)。Higgs が真空の値 h = v にとどまる一様な解は W = 0 を要求する(首は h = v のまま厳密解)。帽子が残るのは対称な相 h ≡ 0 のときで、ポテンシャル λv⁴/4 が宇宙定数として加わる。運動学:帽子・首。作用:EYM + 随伴 Higgs。力学:首は残り、帽子は対称な相でだけ残る -/
alias XI_7_rr_higgs_cap_residual := CFT.RR.rr_higgs_cap_residual

/-- XI.7(ダンベル、部（推論欠落）、旧:完):Higgs を入れたときの帽子と首:W = cos χ は Higgs の質量項があると解でない(残差 −Ω²m²h² cos χ)。Higgs が真空の値 h = v にとどまる一様な解は W = 0 を要求する(首は h = v のまま厳密解)。帽子が残るのは対称な相 h ≡ 0 のときで、ポテンシャル λv⁴/4 が宇宙定数として加わる。運動学:帽子・首。作用:EYM + 随伴 Higgs。力学:首は残り、帽子は対称な相でだけ残る -/
alias XI_7_rr_higgs_cap_nonzero := CFT.RR.rr_higgs_cap_nonzero

/-- XI.7(ダンベル、部（推論欠落）、旧:完):Higgs を入れたときの帽子と首:W = cos χ は Higgs の質量項があると解でない(残差 −Ω²m²h² cos χ)。Higgs が真空の値 h = v にとどまる一様な解は W = 0 を要求する(首は h = v のまま厳密解)。帽子が残るのは対称な相 h ≡ 0 のときで、ポテンシャル λv⁴/4 が宇宙定数として加わる。運動学:帽子・首。作用:EYM + 随伴 Higgs。力学:首は残り、帽子は対称な相でだけ残る -/
alias XI_7_oc_higgs_vev := CFT.OC.oc_higgs_vev

/-- XI.7(ダンベル、部（推論欠落）、旧:完):Higgs を入れたときの帽子と首:W = cos χ は Higgs の質量項があると解でない(残差 −Ω²m²h² cos χ)。Higgs が真空の値 h = v にとどまる一様な解は W = 0 を要求する(首は h = v のまま厳密解)。帽子が残るのは対称な相 h ≡ 0 のときで、ポテンシャル λv⁴/4 が宇宙定数として加わる。運動学:帽子・首。作用:EYM + 随伴 Higgs。力学:首は残り、帽子は対称な相でだけ残る -/
alias XI_7_oc_higgs_sym := CFT.OC.oc_higgs_sym

/-- XI.7-B:旧い部品（平坦な極限の動径の式）。見出しは `XI_7B_headline` -/
alias XI_7B_ol_ps_W := CFT.OL.ol_ps_W

/-- XI.7-B:旧い部品（平坦な極限の動径の式）。見出しは `XI_7B_headline` -/
alias XI_7B_ol_ps_h := CFT.OL.ol_ps_h

/-- XI.7-C(ダンベル、部品完、旧:完):単極子 = 球面の上の向きの統計力学:Z = sinh x / x は分配関数 ½∫_{−1}^{1} e^{xu} du。Prasad–Sommerfield 解は W = 1/Z、h = (ln Z)′(Langevin 関数 = 向きの平均)。Bogomolny の方程式の一本 W′ = −W h は恒等式になり、もう一本は Z Z″ − Z′² = (Z² − 1)/x² と同値。運動学:単極子の芯。作用:YM + Higgs(BPS)。力学:W は分配関数の逆数、Higgs は向きの平均 -/
alias XI_7C_id_Z_integral := CFT.ID.id_Z_integral

/-- XI.7-C(ダンベル、部品完、旧:完):単極子 = 球面の上の向きの統計力学:Z = sinh x / x は分配関数 ½∫_{−1}^{1} e^{xu} du。Prasad–Sommerfield 解は W = 1/Z、h = (ln Z)′(Langevin 関数 = 向きの平均)。Bogomolny の方程式の一本 W′ = −W h は恒等式になり、もう一本は Z Z″ − Z′² = (Z² − 1)/x² と同値。運動学:単極子の芯。作用:YM + Higgs(BPS)。力学:W は分配関数の逆数、Higgs は向きの平均 -/
alias XI_7C_id_bog1 := CFT.ID.id_bog1

/-- XI.7-C(ダンベル、部品完、旧:完):単極子 = 球面の上の向きの統計力学:Z = sinh x / x は分配関数 ½∫_{−1}^{1} e^{xu} du。Prasad–Sommerfield 解は W = 1/Z、h = (ln Z)′(Langevin 関数 = 向きの平均)。Bogomolny の方程式の一本 W′ = −W h は恒等式になり、もう一本は Z Z″ − Z′² = (Z² − 1)/x² と同値。運動学:単極子の芯。作用:YM + Higgs(BPS)。力学:W は分配関数の逆数、Higgs は向きの平均 -/
alias XI_7C_id_bog1_form := CFT.ID.id_bog1_form

/-- XI.7-C(ダンベル、部品完、旧:完):単極子 = 球面の上の向きの統計力学:Z = sinh x / x は分配関数 ½∫_{−1}^{1} e^{xu} du。Prasad–Sommerfield 解は W = 1/Z、h = (ln Z)′(Langevin 関数 = 向きの平均)。Bogomolny の方程式の一本 W′ = −W h は恒等式になり、もう一本は Z Z″ − Z′² = (Z² − 1)/x² と同値。運動学:単極子の芯。作用:YM + Higgs(BPS)。力学:W は分配関数の逆数、Higgs は向きの平均 -/
alias XI_7C_id_bog2 := CFT.ID.id_bog2

/-- XI.7-C(ダンベル、部品完、旧:完):単極子 = 球面の上の向きの統計力学:Z = sinh x / x は分配関数 ½∫_{−1}^{1} e^{xu} du。Prasad–Sommerfield 解は W = 1/Z、h = (ln Z)′(Langevin 関数 = 向きの平均)。Bogomolny の方程式の一本 W′ = −W h は恒等式になり、もう一本は Z Z″ − Z′² = (Z² − 1)/x² と同値。運動学:単極子の芯。作用:YM + Higgs(BPS)。力学:W は分配関数の逆数、Higgs は向きの平均 -/
alias XI_7C_id_Z_sinh := CFT.ID.id_Z_sinh

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_W := CFT.WGC.wgc_W

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_monopole := CFT.WGC.wgc_monopole

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_window := CFT.WGC.wgc_window

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_window_nonempty := CFT.WGC.wgc_window_nonempty

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_lambda_id := CFT.WGC.wgc_lambda_id

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_lambda := CFT.WGC.wgc_lambda

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_lambda_eq := CFT.WGC.wgc_lambda_eq

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_lambda_g := CFT.WGC.wgc_lambda_g

/-- XI.8(ダンベル、部（推論欠落）、旧:完(外)):WGC のまわりで閉じる部分:ℓ² = 4πG/g² で、電荷 gq の粒子の WGC は m ≤ q/ℓ(外部の予想)。W ボソン(m_W = gv)では (m_W ℓ)² = 4πGv² で g によらず、BPS 単極子の(質量/極限の質量)² も同じ 4πGv²:電気的な WGC と磁気的な WGC は同じ条件 4πGv² ≤ 1。首の安定(XI.4、(m_W ℓ)² ≥ 3/4)と合わせた窓は 3/(16πG) ≤ v² ≤ 1/(4πG)。首が存在する宇宙定数の上限は Λ ≤ 1/(4ℓ²) = g²/(16πG)(等号は R² = 2ℓ²)。首が存在して安定なら、Festina Lente の下限 (m_W ℓ)² ≥ √(Λℓ²)(外部の予想、係数は要確認)は自動的に成り立つ。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_fl := CFT.WGC.wgc_fl

/-- XI.8(ダンベル、完（連言）、旧:部（推論欠落）):弱重力の条件、首の安定との窓、宇宙定数の上限、Festina Lente の下限の組立て。運動学:首、W ボソン、単極子。作用:EYM + 随伴 Higgs(+Λ)。力学:安定と WGC の窓は 3/4 ≤ (m_W ℓ)² ≤ 1 -/
alias XI_8_wgc_headline_assembly := CFT.XI8WgcHeadline.xi8_wgc_headline_assembly


/-! ## α-XII 新しい柱:ローレンツ群 = 回転 × ブーストと自己双対接続 -/

/-- XII.1(運動学、完（単一）、旧:完):極分解:SL(2,ℂ) の元はただ一通りに 回転(SU(2) = 球面)× ブースト(正の Hermite = 双曲面)に分かれる。運動学:ℍ_ℂ = M₂(ℂ)、I.8 の複素の球面。作用:—。力学:— -/
alias XII_1_ch2 := CFT.Polar.ch2

/-- XII.1(運動学、完（単一）、旧:完):極分解:SL(2,ℂ) の元はただ一通りに 回転(SU(2) = 球面)× ブースト(正の Hermite = 双曲面)に分かれる。運動学:ℍ_ℂ = M₂(ℂ)、I.8 の複素の球面。作用:—。力学:— -/
alias XII_1_polar_exists := CFT.Polar.polar_exists

/-- XII.1(運動学、完（単一）、旧:完):極分解:SL(2,ℂ) の元はただ一通りに 回転(SU(2) = 球面)× ブースト(正の Hermite = 双曲面)に分かれる。運動学:ℍ_ℂ = M₂(ℂ)、I.8 の複素の球面。作用:—。力学:— -/
alias XII_1_polar_unique := CFT.Polar.polar_unique

/-- XII.1(運動学、完（単一）、旧:完):極分解:SL(2,ℂ) の元はただ一通りに 回転(SU(2) = 球面)× ブースト(正の Hermite = 双曲面)に分かれる。運動学:ℍ_ℂ = M₂(ℂ)、I.8 の複素の球面。作用:—。力学:— -/
alias XII_1_boost_from_square := CFT.Polar.boost_from_square

/-- XII.2(運動学、完（単一）、旧:完):球面と双曲面は頂点(恒等変換 = 静止)だけで交わる。運動学:SU(2) と正の Hermite 行列。作用:—。力学:— -/
alias XII_2_sphere_meets_hyperboloid := CFT.Polar.sphere_meets_hyperboloid

/-- XII.2(運動学、完（単一）、旧:完):球面と双曲面は頂点(恒等変換 = 静止)だけで交わる。運動学:SU(2) と正の Hermite 行列。作用:—。力学:— -/
alias XII_2_det_M := CFT.RootDuality.det_M

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_curvature_real := CFT.SelfDual.curvature_real

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_norm_c := CFT.SelfDual.norm_c

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_friedmann_selfdual := CFT.SelfDual.friedmann_selfdual

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_phase_lemma := CFT.SelfDual.phase_lemma

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_cap_hubble := CFT.SelfDual.cap_hubble

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_cap_modulus := CFT.SelfDual.cap_modulus

/-- XII.3(ダンベル、完（連言）、旧:🔒):自己双対接続 A = Γ + iK で帽子を書く:一様等方な計量 a(η)²(−dη² + dΩ₃²) の Levi-Civita のスピン接続(ただ一つ)の自己双対の部分は A^a = c e^a、c = 1 + ia′/a = 1 + iȧ(e^a は S³ の左不変な枠、実部 Γ は回転、虚部 K はブースト)。A の曲率は時空の曲率の自己双対の部分で、空間の成分の係数 c² − 2c = −|c|² は実数。Gauss とベクトルの拘束は恒等的に成り立ち、スカラーの拘束 ⇔ G_00 = 8πGρ ⇔ |c|² = (8πG/3)ρa²(Friedmann)。帽子 a = ℓ cos η では c·cos η = e^{−iη}、つまり |c| = ℓ/a、arg c = −η(|η| < π/2、位相の符号を変えたものが共形時間)。見出しの定理は `CFT.SelfDual4.xii3_headline`。ここは部品 -/
alias XII_3_cap_rhs := CFT.SelfDual.cap_rhs

/-- XII.4(ダンベル、部（推論欠落）、旧:完(外)):首は「回転(S²)× ブースト(AdS₂)」:S² の向きは単極子 cos θ dφ(回転だけ)、AdS₂ の向きは K^z_z = −tan(t/ℓ)/ℓ(ブーストだけ)、拘束は ³R = 16πGρ(K と Γ の比を位相 t/ℓ と読むのは解釈で、Lean の範囲外)。運動学:首(同期の座標)。作用:EH(自己双対の変数)+ YM。力学:極分解が首の幾何として現れる -/
alias XII_4_neck_extrinsic := CFT.SelfDual.neck_extrinsic

/-- XII.4(ダンベル、部（推論欠落）、旧:完(外)):首は「回転(S²)× ブースト(AdS₂)」:S² の向きは単極子 cos θ dφ(回転だけ)、AdS₂ の向きは K^z_z = −tan(t/ℓ)/ℓ(ブーストだけ)、拘束は ³R = 16πGρ(K と Γ の比を位相 t/ℓ と読むのは解釈で、Lean の範囲外)。運動学:首(同期の座標)。作用:EH(自己双対の変数)+ YM。力学:極分解が首の幾何として現れる -/
alias XII_4_neck_constraint := CFT.SelfDual.neck_constraint

/-- XII.4(ダンベル、部（推論欠落）、旧:完(外)):首は「回転(S²)× ブースト(AdS₂)」:S² の向きは単極子 cos θ dφ(回転だけ)、AdS₂ の向きは K^z_z = −tan(t/ℓ)/ℓ(ブーストだけ)、拘束は ³R = 16πGρ(K と Γ の比を位相 t/ℓ と読むのは解釈で、Lean の範囲外)。運動学:首(同期の座標)。作用:EH(自己双対の変数)+ YM。力学:極分解が首の幾何として現れる -/
alias XII_4_spin_is_witten := CFT.Action.spin_is_witten

/-- XII.4(ダンベル、部（推論欠落）、旧:完(外)):首は「回転(S²)× ブースト(AdS₂)」:S² の向きは単極子 cos θ dφ(回転だけ)、AdS₂ の向きは K^z_z = −tan(t/ℓ)/ℓ(ブーストだけ)、拘束は ³R = 16πGρ(K と Γ の比を位相 t/ℓ と読むのは解釈で、Lean の範囲外)。運動学:首(同期の座標)。作用:EH(自己双対の変数)+ YM。力学:極分解が首の幾何として現れる -/
alias XII_4_neck_einstein := CFT.FixGeo.neck_einstein

/-- XII.5(ダンベル、部品完、旧:完):共通の時計は共形時間 η:首 AdS₂ の同期座標の焦点(t = πℓ/2)は大域座標で η = π/2、χ = π/2 の一点で、帽子の崩壊 Ω = ℓ cos η = 0 と同じ共形時間。固有時間では帽子 ℓ、首 πℓ/2 で異なる(X.9)。位相 0 → π/2 の読みは η そのもの。運動学:帽子と首。作用:EH + YM。力学:帽子の崩壊と首の焦点は同じ共形時間 η = π/2 -/
alias XII_5_end_phase := CFT.SelfDual.end_phase

/-- XII.5(ダンベル、部品完、旧:完):共通の時計は共形時間 η:首 AdS₂ の同期座標の焦点(t = πℓ/2)は大域座標で η = π/2、χ = π/2 の一点で、帽子の崩壊 Ω = ℓ cos η = 0 と同じ共形時間。固有時間では帽子 ℓ、首 πℓ/2 で異なる(X.9)。位相 0 → π/2 の読みは η そのもの。運動学:帽子と首。作用:EH + YM。力学:帽子の崩壊と首の焦点は同じ共形時間 η = π/2 -/
alias XII_5_phase_lemma := CFT.SelfDual.phase_lemma

/-- XII.5(ダンベル、部品完、旧:完):共通の時計は共形時間 η:首 AdS₂ の同期座標の焦点(t = πℓ/2)は大域座標で η = π/2、χ = π/2 の一点で、帽子の崩壊 Ω = ℓ cos η = 0 と同じ共形時間。固有時間では帽子 ℓ、首 πℓ/2 で異なる(X.9)。位相 0 → π/2 の読みは η そのもの。運動学:帽子と首。作用:EH + YM。力学:帽子の崩壊と首の焦点は同じ共形時間 η = π/2 -/
alias XII_5_oc_ads_global := CFT.OC.oc_ads_global

/-- XII.5(ダンベル、部品完、旧:完):共通の時計は共形時間 η:首 AdS₂ の同期座標の焦点(t = πℓ/2)は大域座標で η = π/2、χ = π/2 の一点で、帽子の崩壊 Ω = ℓ cos η = 0 と同じ共形時間。固有時間では帽子 ℓ、首 πℓ/2 で異なる(X.9)。位相 0 → π/2 の読みは η そのもの。運動学:帽子と首。作用:EH + YM。力学:帽子の崩壊と首の焦点は同じ共形時間 η = π/2 -/
alias XII_5_oc_ads_sync := CFT.OC.oc_ads_sync

/-- XII.5(ダンベル、部品完、旧:完):共通の時計は共形時間 η:首 AdS₂ の同期座標の焦点(t = πℓ/2)は大域座標で η = π/2、χ = π/2 の一点で、帽子の崩壊 Ω = ℓ cos η = 0 と同じ共形時間。固有時間では帽子 ℓ、首 πℓ/2 で異なる(X.9)。位相 0 → π/2 の読みは η そのもの。運動学:帽子と首。作用:EH + YM。力学:帽子の崩壊と首の焦点は同じ共形時間 η = π/2 -/
alias XII_5_oc_focus := CFT.OC.oc_focus

/-- XII.6(ダンベル、完（連言）、旧:完):テスト B(範囲を帽子と首の厳密解に限定):そこでは U21′(YM 場 = スピン接続、W = r′)は YM 場 = 自己双対接続の実部(回転の部分)と一致し、すべての時刻で成り立つ。一般の時間発展で YM = Re A が保たれるかは未(新しい原理として仮定)。運動学:帽子(W = cos χ は半径 a によらない)、首(W = 0)。作用:EYM。力学:厳密な領域で力学と矛盾しない -/
alias XII_6_real_part := CFT.SelfDual.real_part

/-- XII.6(ダンベル、完（連言）、旧:完):テスト B(範囲を帽子と首の厳密解に限定):そこでは U21′(YM 場 = スピン接続、W = r′)は YM 場 = 自己双対接続の実部(回転の部分)と一致し、すべての時刻で成り立つ。一般の時間発展で YM = Re A が保たれるかは未(新しい原理として仮定)。運動学:帽子(W = cos χ は半径 a によらない)、首(W = 0)。作用:EYM。力学:厳密な領域で力学と矛盾しない -/
alias XII_6_cap_real_part := CFT.SelfDual.cap_real_part

/-- XII.6(ダンベル、完（連言）、旧:完):テスト B(範囲を帽子と首の厳密解に限定):そこでは U21′(YM 場 = スピン接続、W = r′)は YM 場 = 自己双対接続の実部(回転の部分)と一致し、すべての時刻で成り立つ。一般の時間発展で YM = Re A が保たれるかは未(新しい原理として仮定)。運動学:帽子(W = cos χ は半径 a によらない)、首(W = 0)。作用:EYM。力学:厳密な領域で力学と矛盾しない -/
alias XII_6_spin_is_witten := CFT.Action.spin_is_witten

/-- XII.6(ダンベル、完（連言）、旧:完):テスト B(範囲を帽子と首の厳密解に限定):そこでは U21′(YM 場 = スピン接続、W = r′)は YM 場 = 自己双対接続の実部(回転の部分)と一致し、すべての時刻で成り立つ。一般の時間発展で YM = Re A が保たれるかは未(新しい原理として仮定)。運動学:帽子(W = cos χ は半径 a によらない)、首(W = 0)。作用:EYM。力学:厳密な領域で力学と矛盾しない -/
alias XII_6_frw_exact := CFT.EYM.frw_exact

/-- XII.7(ダンベル、完（連言）の部品、旧:部（主張が強い）):v6 の再現:帽子の自己双対接続の大きさと位相は v6 の質量殻と量子半球の式と同じ形になる(a/ℓ = cos η = 1/cosh ζ などは定理)。Γ = 質量、K = 運動量、|A| = エネルギー、帽子の一生 = 量子半球を頂点(静止)から赤道(光速)へ、という読みは解釈。運動学:量子半球 Q、質量殻、帽子。作用:EH + YM(自己双対の変数)。力学:a/ℓ = cos η = 1/cosh ζ = m/E、ȧ = −sinh ζ -/
alias XII_7_mass_shell := CFT.SelfDual.mass_shell

/-- XII.7(ダンベル、完（連言）の部品、旧:部（主張が強い）):v6 の再現:帽子の自己双対接続の大きさと位相は v6 の質量殻と量子半球の式と同じ形になる(a/ℓ = cos η = 1/cosh ζ などは定理)。Γ = 質量、K = 運動量、|A| = エネルギー、帽子の一生 = 量子半球を頂点(静止)から赤道(光速)へ、という読みは解釈。運動学:量子半球 Q、質量殻、帽子。作用:EH + YM(自己双対の変数)。力学:a/ℓ = cos η = 1/cosh ζ = m/E、ȧ = −sinh ζ -/
alias XII_7_gudermann_phase := CFT.SelfDual.gudermann_phase

/-- XII.7(ダンベル、完（連言）の部品、旧:部（主張が強い）):v6 の再現:帽子の自己双対接続の大きさと位相は v6 の質量殻と量子半球の式と同じ形になる(a/ℓ = cos η = 1/cosh ζ などは定理)。Γ = 質量、K = 運動量、|A| = エネルギー、帽子の一生 = 量子半球を頂点(静止)から赤道(光速)へ、という読みは解釈。運動学:量子半球 Q、質量殻、帽子。作用:EH + YM(自己双対の変数)。力学:a/ℓ = cos η = 1/cosh ζ = m/E、ȧ = −sinh ζ -/
alias XII_7_cap_modulus := CFT.SelfDual.cap_modulus

/-- XII.8(ダンベル、完（連言）、旧:数値。「決して一致しない」は 2026-12-26 に訂正、`XII_8_headline` を見よ):テスト C(新しい数を出す)の結論:候補 α = 3π/(4n + 2) は、YM のエネルギーを障壁の頂上の値 K = 3π²/g² とおいた半古典の式。一様な YM のハミルトニアン p²/(4K) + K(1 − f²)² の固有値の条件としては、弱結合で準位が 2m + 1(井戸の振動数 2)になり、Ω の準位 n + ½ と決して一致しない(数値でも K = 5, 20, 80 で確認)。この切り詰めからは信頼できる新しい数は出ない(否定的)。運動学:一様なモード。作用:EH + YM(ミニ超空間)。力学:否定的:切り詰めに依存し、弱結合で解なし -/
alias XII_8_quantized := CFT.Conformal.quantized

/-- XII.8(ダンベル、完（連言）、旧:数値。「決して一致しない」は 2026-12-26 に訂正、`XII_8_headline` を見よ):テスト C(新しい数を出す)の結論:候補 α = 3π/(4n + 2) は、YM のエネルギーを障壁の頂上の値 K = 3π²/g² とおいた半古典の式。一様な YM のハミルトニアン p²/(4K) + K(1 − f²)² の固有値の条件としては、弱結合で準位が 2m + 1(井戸の振動数 2)になり、Ω の準位 n + ½ と決して一致しない(数値でも K = 5, 20, 80 で確認)。この切り詰めからは信頼できる新しい数は出ない(否定的)。運動学:一様なモード。作用:EH + YM(ミニ超空間)。力学:否定的:切り詰めに依存し、弱結合で解なし -/
alias XII_8_oc_well := CFT.OC.oc_well

/-- XII.8(ダンベル、完（連言）、旧:数値。「決して一致しない」は 2026-12-26 に訂正、`XII_8_headline` を見よ):テスト C(新しい数を出す)の結論:候補 α = 3π/(4n + 2) は、YM のエネルギーを障壁の頂上の値 K = 3π²/g² とおいた半古典の式。一様な YM のハミルトニアン p²/(4K) + K(1 − f²)² の固有値の条件としては、弱結合で準位が 2m + 1(井戸の振動数 2)になり、Ω の準位 n + ½ と決して一致しない(数値でも K = 5, 20, 80 で確認)。この切り詰めからは信頼できる新しい数は出ない(否定的)。運動学:一様なモード。作用:EH + YM(ミニ超空間)。力学:否定的:切り詰めに依存し、弱結合で解なし -/
alias XII_8_oc_parity := CFT.OC.oc_parity


/-! ## α-XIII 共形の枠:物理の時空 = Ω² × 量子の球(静的宇宙 ℝ × S³)と滑らかさ -/

/-- XIII.1(部品完):帽子と首は同じ静的宇宙の共形倍(帽子 Ω = ℓ cos η、首 Ω = ℓ/sin u)で、どちらも同じ線形な方程式 □Ω = Ω をみたす(YM の共形不変性)。(A + Bu)/sin u は静的な解(Lean はこれが方程式をみたすことを示す)。首の両端の無限遠は S³ の極。運動学:静的宇宙(滑らかに閉じた S³)、倍率 Ω。作用:EYM(トレース R = 0、共形変換の公式は外部)。力学:□̂Ω = Ω -/
alias XIII_1_cap_box := CFT.Conformal.cap_box

/-- XIII.1(部品完):帽子と首は同じ静的宇宙の共形倍(帽子 Ω = ℓ cos η、首 Ω = ℓ/sin u)で、どちらも同じ線形な方程式 □Ω = Ω をみたす(YM の共形不変性)。(A + Bu)/sin u は静的な解(Lean はこれが方程式をみたすことを示す)。首の両端の無限遠は S³ の極。運動学:静的宇宙(滑らかに閉じた S³)、倍率 Ω。作用:EYM(トレース R = 0、共形変換の公式は外部)。力学:□̂Ω = Ω -/
alias XIII_1_neck_derivs := CFT.Conformal.neck_derivs

/-- XIII.1(部品完):帽子と首は同じ静的宇宙の共形倍(帽子 Ω = ℓ cos η、首 Ω = ℓ/sin u)で、どちらも同じ線形な方程式 □Ω = Ω をみたす(YM の共形不変性)。(A + Bu)/sin u は静的な解(Lean はこれが方程式をみたすことを示す)。首の両端の無限遠は S³ の極。運動学:静的宇宙(滑らかに閉じた S³)、倍率 Ω。作用:EYM(トレース R = 0、共形変換の公式は外部)。力学:□̂Ω = Ω -/
alias XIII_1_neck_box := CFT.Conformal.neck_box

/-- XIII.1(部品完):帽子と首は同じ静的宇宙の共形倍(帽子 Ω = ℓ cos η、首 Ω = ℓ/sin u)で、どちらも同じ線形な方程式 □Ω = Ω をみたす(YM の共形不変性)。(A + Bu)/sin u は静的な解(Lean はこれが方程式をみたすことを示す)。首の両端の無限遠は S³ の極。運動学:静的宇宙(滑らかに閉じた S³)、倍率 Ω。作用:EYM(トレース R = 0、共形変換の公式は外部)。力学:□̂Ω = Ω -/
alias XIII_1_neck_coordinate := CFT.Conformal.neck_coordinate

/-- XIII.1(部品完):帽子と首は同じ静的宇宙の共形倍(帽子 Ω = ℓ cos η、首 Ω = ℓ/sin u)で、どちらも同じ線形な方程式 □Ω = Ω をみたす(YM の共形不変性)。(A + Bu)/sin u は静的な解(Lean はこれが方程式をみたすことを示す)。首の両端の無限遠は S³ の極。運動学:静的宇宙(滑らかに閉じた S³)、倍率 Ω。作用:EYM(トレース R = 0、共形変換の公式は外部)。力学:□̂Ω = Ω -/
alias XIII_1_static_general := CFT.Conformal.static_general

/-- XIII.1(部品完):帽子と首は同じ静的宇宙の共形倍(帽子 Ω = ℓ cos η、首 Ω = ℓ/sin u)で、どちらも同じ線形な方程式 □Ω = Ω をみたす(YM の共形不変性)。(A + Bu)/sin u は静的な解(Lean はこれが方程式をみたすことを示す)。首の両端の無限遠は S³ の極。運動学:静的宇宙(滑らかに閉じた S³)、倍率 Ω。作用:EYM(トレース R = 0、共形変換の公式は外部)。力学:□̂Ω = Ω -/
alias XIII_1_static_general_deriv := CFT.Conformal.static_general_deriv

/-- XIII.2(ダンベル、部品完、旧:完):接合の跳び(X.14)は倍率の 2 階微分の縫い目:u = π/2 で Ω、Ω′ は一致、Ω″ は 0 と ℓ。物理の W = r′ は cos u + (Ω′/Ω) sin u。運動学:接合。作用:—。力学:跳び = Ω″ の跳び -/
alias XIII_2_junction_seam := CFT.Conformal.junction_seam

/-- XIII.2(ダンベル、部品完、旧:完):接合の跳び(X.14)は倍率の 2 階微分の縫い目:u = π/2 で Ω、Ω′ は一致、Ω″ は 0 と ℓ。物理の W = r′ は cos u + (Ω′/Ω) sin u。運動学:接合。作用:—。力学:跳び = Ω″ の跳び -/
alias XIII_2_r_prime_conformal := CFT.Conformal.r_prime_conformal

/-- XIII.3(ダンベル、部品完、旧:完(外)):Einstein の ηη 成分を共形の枠で再現:首 Ω² + Ω′² = ℓ²/sin⁴u、帽子 3(Ω² + Ω̇²) = 3ℓ²、どちらも ℓ² = 4πG/g²。運動学:帽子と首。作用:EYM(共形変換の公式は外部)。力学:IX.11・IX.17 と一致 -/
alias XIII_3_eta_neck := CFT.Conformal.eta_neck

/-- XIII.3(ダンベル、部品完、旧:完(外)):Einstein の ηη 成分を共形の枠で再現:首 Ω² + Ω′² = ℓ²/sin⁴u、帽子 3(Ω² + Ω̇²) = 3ℓ²、どちらも ℓ² = 4πG/g²。運動学:帽子と首。作用:EYM(共形変換の公式は外部)。力学:IX.11・IX.17 と一致 -/
alias XIII_3_eta_cap := CFT.Conformal.eta_cap

/-- XIII.4(ダンベル、完（連言）の部品、旧:数値):共形平坦(一つの Ω)のままでは跳びは消えない:静的な場合は数値、時間に依存する場合も W = r′ 型の時間対称な切り口では極値球面で r″ = Ω_ηη/Ω² ∈ {0, −1/ℓ}(二つの根)。運動学:共形の枠の時間対称な切り口。作用:EYM(トレースとハミルトン拘束)。力学:否定的(定理) -/
alias XIII_4_rr_hessian_char := CFT.RR.rr_hessian_char

/-- XIII.4(ダンベル、完（連言）の部品、旧:数値):共形平坦(一つの Ω)のままでは跳びは消えない:静的な場合は数値、時間に依存する場合も W = r′ 型の時間対称な切り口では極値球面で r″ = Ω_ηη/Ω² ∈ {0, −1/ℓ}(二つの根)。運動学:共形の枠の時間対称な切り口。作用:EYM(トレースとハミルトン拘束)。力学:否定的(定理) -/
alias XIII_4_rr_two_roots := CFT.RR.rr_two_roots

/-- XIII.4(ダンベル、完（連言）の部品、旧:数値):共形平坦(一つの Ω)のままでは跳びは消えない:静的な場合は数値、時間に依存する場合も W = r′ 型の時間対称な切り口では極値球面で r″ = Ω_ηη/Ω² ∈ {0, −1/ℓ}(二つの根)。運動学:共形の枠の時間対称な切り口。作用:EYM(トレースとハミルトン拘束)。力学:否定的(定理) -/
alias XIII_4_rr_conformal_two_values := CFT.RR.rr_conformal_two_values

/-- XIII.4-G(ダンベル、完（単一）、旧:完):一般の W では二つの根は消える:極値球面で r″ = (W² − W⁴/2 − ℓ²W′²)/ℓ、W = 0 なら任意の r″ ≤ 0 が W′ で実現できる。離散的な跳びは W = r′(スピン接続型)に固有。運動学:極値球面の初期データ。作用:EYM(ハミルトン拘束)。力学:跳びの離散性は W = r′ による -/
alias XIII_4G_rr_general_W_rpp := CFT.RR.rr_general_W_rpp

/-- XIII.4-G(ダンベル、完（単一）、旧:完):一般の W では二つの根は消える:極値球面で r″ = (W² − W⁴/2 − ℓ²W′²)/ℓ、W = 0 なら任意の r″ ≤ 0 が W′ で実現できる。離散的な跳びは W = r′(スピン接続型)に固有。運動学:極値球面の初期データ。作用:EYM(ハミルトン拘束)。力学:跳びの離散性は W = r′ による -/
alias XIII_4G_rr_general_W_any := CFT.RR.rr_general_W_any

/-- XIII.4-A(ダンベル、完（連言）、旧:完):定理 A(つなぎ方の一意性):球対称・磁気的で W = r′ の類の中では、帽子と首のつなぎ方に選択の余地がない。面積半径が連続になる場所は赤道 x = πℓ/2 だけ、そこで r′ は自動的に一致(C¹)、r″ は −1/ℓ と 0 で拘束の根はこの二つだけ(C² にできない)、時間的な管ではつなげず、ヌルの前線の上で [W_u] = 1/(√2ℓ) のまま。「なぜつなぐのか」(定理 B)は含まない。運動学:帽子・首(赤道の球面)。作用:EYM(拘束)。力学:つなぐならこの形しかない -/
alias XIII_4A_ju_location := CFT.JU.ju_location

/-- XIII.4-A(ダンベル、完（連言）、旧:完):定理 A(つなぎ方の一意性):球対称・磁気的で W = r′ の類の中では、帽子と首のつなぎ方に選択の余地がない。面積半径が連続になる場所は赤道 x = πℓ/2 だけ、そこで r′ は自動的に一致(C¹)、r″ は −1/ℓ と 0 で拘束の根はこの二つだけ(C² にできない)、時間的な管ではつなげず、ヌルの前線の上で [W_u] = 1/(√2ℓ) のまま。「なぜつなぐのか」(定理 B)は含まない。運動学:帽子・首(赤道の球面)。作用:EYM(拘束)。力学:つなぐならこの形しかない -/
alias XIII_4A_ju_C1_auto := CFT.JU.ju_C1_auto

/-- XIII.4-A(ダンベル、完（連言）、旧:完):定理 A(つなぎ方の一意性):球対称・磁気的で W = r′ の類の中では、帽子と首のつなぎ方に選択の余地がない。面積半径が連続になる場所は赤道 x = πℓ/2 だけ、そこで r′ は自動的に一致(C¹)、r″ は −1/ℓ と 0 で拘束の根はこの二つだけ(C² にできない)、時間的な管ではつなげず、ヌルの前線の上で [W_u] = 1/(√2ℓ) のまま。「なぜつなぐのか」(定理 B)は含まない。運動学:帽子・首(赤道の球面)。作用:EYM(拘束)。力学:つなぐならこの形しかない -/
alias XIII_4A_ju_cap_second := CFT.JU.ju_cap_second

/-- XIII.4-A(ダンベル、完（連言）、旧:完):定理 A(つなぎ方の一意性):球対称・磁気的で W = r′ の類の中では、帽子と首のつなぎ方に選択の余地がない。面積半径が連続になる場所は赤道 x = πℓ/2 だけ、そこで r′ は自動的に一致(C¹)、r″ は −1/ℓ と 0 で拘束の根はこの二つだけ(C² にできない)、時間的な管ではつなげず、ヌルの前線の上で [W_u] = 1/(√2ℓ) のまま。「なぜつなぐのか」(定理 B)は含まない。運動学:帽子・首(赤道の球面)。作用:EYM(拘束)。力学:つなぐならこの形しかない -/
alias XIII_4A_ju_jump_fixed := CFT.JU.ju_jump_fixed

/-- XIII.4-A(ダンベル、完（連言）、旧:完):定理 A(つなぎ方の一意性):球対称・磁気的で W = r′ の類の中では、帽子と首のつなぎ方に選択の余地がない。面積半径が連続になる場所は赤道 x = πℓ/2 だけ、そこで r′ は自動的に一致(C¹)、r″ は −1/ℓ と 0 で拘束の根はこの二つだけ(C² にできない)、時間的な管ではつなげず、ヌルの前線の上で [W_u] = 1/(√2ℓ) のまま。「なぜつなぐのか」(定理 B)は含まない。運動学:帽子・首(赤道の球面)。作用:EYM(拘束)。力学:つなぐならこの形しかない -/
alias XIII_4A_ju_theorem_A := CFT.JU.ju_theorem_A

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_circle_of_flat := CFT.DS.ds_circle_of_flat

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_cap_on_circle := CFT.DS.ds_cap_on_circle

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_neck_on_circle := CFT.DS.ds_neck_on_circle

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_cap_disc := CFT.DS.ds_cap_disc

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_slope_disc := CFT.DS.ds_slope_disc

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_slope_real := CFT.DS.ds_slope_real

/-- XIII.4-B(ダンベル、完（連言）、旧:🔒):部品。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_ds_branch := CFT.DS.ds_branch

/-- XIII.4-C(ダンベル、部品完、旧:完):Weyl 曲率 = 質量 − 磁気の自己エネルギー:球対称な EYM で Weyl の不変量は 3(2m/r − ℓ²(1 − W²)²/r²)(m は Misner–Sharp の質量)。共形平坦 ⇔ 2mr = ℓ²(1 − W²)²(各球面で極限 RN と同じ関係)。N = 2mr − ℓ²(1 − W²)² は輸送の式 N_u − (r_u/r)N = Σ_u に従う。Weyl 曲率と Misner–Sharp の質量とエネルギー密度の一般の関係は既知で、これはその EYM の場合。運動学:球対称な EYM の全体。作用:EYM。力学:共形平坦 = 質量がすべて磁気の自己エネルギー -/
alias XIII_4C_ds_weyl_mass := CFT.DS.ds_weyl_mass

/-- XIII.4-C(ダンベル、部品完、旧:完):Weyl 曲率 = 質量 − 磁気の自己エネルギー:球対称な EYM で Weyl の不変量は 3(2m/r − ℓ²(1 − W²)²/r²)(m は Misner–Sharp の質量)。共形平坦 ⇔ 2mr = ℓ²(1 − W²)²(各球面で極限 RN と同じ関係)。N = 2mr − ℓ²(1 − W²)² は輸送の式 N_u − (r_u/r)N = Σ_u に従う。Weyl 曲率と Misner–Sharp の質量とエネルギー密度の一般の関係は既知で、これはその EYM の場合。運動学:球対称な EYM の全体。作用:EYM。力学:共形平坦 = 質量がすべて磁気の自己エネルギー -/
alias XIII_4C_ds_mass_u := CFT.DS.ds_mass_u

/-- XIII.4-C(ダンベル、部品完、旧:完):Weyl 曲率 = 質量 − 磁気の自己エネルギー:球対称な EYM で Weyl の不変量は 3(2m/r − ℓ²(1 − W²)²/r²)(m は Misner–Sharp の質量)。共形平坦 ⇔ 2mr = ℓ²(1 − W²)²(各球面で極限 RN と同じ関係)。N = 2mr − ℓ²(1 − W²)² は輸送の式 N_u − (r_u/r)N = Σ_u に従う。Weyl 曲率と Misner–Sharp の質量とエネルギー密度の一般の関係は既知で、これはその EYM の場合。運動学:球対称な EYM の全体。作用:EYM。力学:共形平坦 = 質量がすべて磁気の自己エネルギー -/
alias XIII_4C_ds_N_u := CFT.DS.ds_N_u

/-- XIII.4-D(ダンベル、部品完、旧:完):W = r′ は仮定ではなく等号の場合:時間対称な切り口で、拘束は質量の形 m′ = r′ℓ²(W′² + (1 − W²)²/(2r²)) に書ける。共形平坦(2mr = ℓ²(1 − W²)²)と合わせると平方の完成ができて、W² ≠ 1 なら r′² ≤ W²。等号 W² = r′²(スピン接続型)は不等式がちょうど成り立つ端で、そのとき 1 階の方程式 r r′W′ = −W(1 − W²) になる。時間の方向の拘束 Ω² + Ω_η² = ℓ² は空間の方向の r² + ℓ²r′² = ℓ² と同じ形。運動学:時間対称な切り口。作用:EYM(拘束)と共形平坦。力学:スピン接続型は不等式の等号 -/
alias XIII_4D_ds2_mass_prime := CFT.DS.ds2_mass_prime

/-- XIII.4-D(ダンベル、部品完、旧:完):W = r′ は仮定ではなく等号の場合:時間対称な切り口で、拘束は質量の形 m′ = r′ℓ²(W′² + (1 − W²)²/(2r²)) に書ける。共形平坦(2mr = ℓ²(1 − W²)²)と合わせると平方の完成ができて、W² ≠ 1 なら r′² ≤ W²。等号 W² = r′²(スピン接続型)は不等式がちょうど成り立つ端で、そのとき 1 階の方程式 r r′W′ = −W(1 − W²) になる。時間の方向の拘束 Ω² + Ω_η² = ℓ² は空間の方向の r² + ℓ²r′² = ℓ² と同じ形。運動学:時間対称な切り口。作用:EYM(拘束)と共形平坦。力学:スピン接続型は不等式の等号 -/
alias XIII_4D_ds2_bogomolny := CFT.DS.ds2_bogomolny

/-- XIII.4-D(ダンベル、部品完、旧:完):W = r′ は仮定ではなく等号の場合:時間対称な切り口で、拘束は質量の形 m′ = r′ℓ²(W′² + (1 − W²)²/(2r²)) に書ける。共形平坦(2mr = ℓ²(1 − W²)²)と合わせると平方の完成ができて、W² ≠ 1 なら r′² ≤ W²。等号 W² = r′²(スピン接続型)は不等式がちょうど成り立つ端で、そのとき 1 階の方程式 r r′W′ = −W(1 − W²) になる。時間の方向の拘束 Ω² + Ω_η² = ℓ² は空間の方向の r² + ℓ²r′² = ℓ² と同じ形。運動学:時間対称な切り口。作用:EYM(拘束)と共形平坦。力学:スピン接続型は不等式の等号 -/
alias XIII_4D_ds2_num := CFT.DS.ds2_num

/-- XIII.4-D(ダンベル、部品完、旧:完):W = r′ は仮定ではなく等号の場合:時間対称な切り口で、拘束は質量の形 m′ = r′ℓ²(W′² + (1 − W²)²/(2r²)) に書ける。共形平坦(2mr = ℓ²(1 − W²)²)と合わせると平方の完成ができて、W² ≠ 1 なら r′² ≤ W²。等号 W² = r′²(スピン接続型)は不等式がちょうど成り立つ端で、そのとき 1 階の方程式 r r′W′ = −W(1 − W²) になる。時間の方向の拘束 Ω² + Ω_η² = ℓ² は空間の方向の r² + ℓ²r′² = ℓ² と同じ形。運動学:時間対称な切り口。作用:EYM(拘束)と共形平坦。力学:スピン接続型は不等式の等号 -/
alias XIII_4D_ds2_W_ge := CFT.DS.ds2_W_ge

/-- XIII.4-D(ダンベル、部品完、旧:完):W = r′ は仮定ではなく等号の場合:時間対称な切り口で、拘束は質量の形 m′ = r′ℓ²(W′² + (1 − W²)²/(2r²)) に書ける。共形平坦(2mr = ℓ²(1 − W²)²)と合わせると平方の完成ができて、W² ≠ 1 なら r′² ≤ W²。等号 W² = r′²(スピン接続型)は不等式がちょうど成り立つ端で、そのとき 1 階の方程式 r r′W′ = −W(1 − W²) になる。時間の方向の拘束 Ω² + Ω_η² = ℓ² は空間の方向の r² + ℓ²r′² = ℓ² と同じ形。運動学:時間対称な切り口。作用:EYM(拘束)と共形平坦。力学:スピン接続型は不等式の等号 -/
alias XIII_4D_ds2_saturated := CFT.DS.ds2_saturated

/-- XIII.4-D(ダンベル、部品完、旧:完):W = r′ は仮定ではなく等号の場合:時間対称な切り口で、拘束は質量の形 m′ = r′ℓ²(W′² + (1 − W²)²/(2r²)) に書ける。共形平坦(2mr = ℓ²(1 − W²)²)と合わせると平方の完成ができて、W² ≠ 1 なら r′² ≤ W²。等号 W² = r′²(スピン接続型)は不等式がちょうど成り立つ端で、そのとき 1 階の方程式 r r′W′ = −W(1 − W²) になる。時間の方向の拘束 Ω² + Ω_η² = ℓ² は空間の方向の r² + ℓ²r′² = ℓ² と同じ形。運動学:時間対称な切り口。作用:EYM(拘束)と共形平坦。力学:スピン接続型は不等式の等号 -/
alias XIII_4D_ds2_friedmann := CFT.DS.ds2_friedmann

/-- XIII.4-E(ダンベル、完（連言）の部品、旧:部（推論欠落）、2026-12-16 突き合わせで再判定、旧:完(外)):首の作用は角で決まる:首(R = 0、磁場だけ)のユークリッド作用の体積の項は A/(2G)(A は 2 次元の部分の面積)。Gauss–Bonnet(外部)で A = ℓ²(∮k ds + Σ(π − θ_i) − 2πχ) なので、測地線で囲んだ領域では辺の長さによらず、角の角度と位相だけで決まる。位相の項 −πℓ²/G は極限ブラックホールのエントロピーと同じ大きさ。首の長さは体積の項では決まらない(境界の GHY の項は未計算)。先行研究:面積と電荷の不等式 A ≥ 4πQ² の等号は積 [0, L] × S²(長さ L は自由)に限る(Dain–Jaramillo–Reiris 2012、Cruz–Mendes 2025、Einstein–Maxwell の場合)。首はその等号の場合にあたる。運動学:首。作用:EH + YM(ユークリッド)。力学:首の長さは体積の作用の平坦な方向 -/
alias XIII_4E_ds2_neck_action := CFT.DS.ds2_neck_action

/-- XIII.5(ダンベル、数値、旧:完(外)):滑らかな解は Weyl 曲率を許すと存在する:Bartnik–McKinnon 解の列(n 個の節)は n → ∞ で、滑らかな芯 + 半径ちょうど ℓ の無限に長い喉(W ≈ 0、N → 0、質量 → 極限の値)に近づく。接合も殻もない(数値で b_n = 0.4537、0.6517、0.6970、0.7048、0.7062 を再現。以前の計算の 0.6973、0.7055 は積分の打ち切りによる誤りで、ここで訂正)。運動学:芯(帽子の代わり)と首。作用:EYM(磁場だけ、Higgs なし)。力学:跳びのないダンベルの半分(極限で) -/
alias XIII_5_extremal_limit := CFT.Conformal.extremal_limit

/-- XIII.6(ダンベル、部品完、旧:完(外)):ミニ超空間:一様な Ω の作用 (3π/4G)∫(Ω² − Ω̇²)、解は周期 2π(巡回)、エネルギーは負で YM のエネルギー 3π²/g² と打ち消し合う ⇔ ℓ² = 4πG/g²。運動学:帽子(静的宇宙の上の一様な Ω)。作用:EH(共形の枠、外部)+ YM。力学:Hamilton 拘束 = エネルギーの釣り合い -/
alias XIII_6_periodic := CFT.Conformal.periodic

/-- XIII.6(ダンベル、部品完、旧:完(外)):ミニ超空間:一様な Ω の作用 (3π/4G)∫(Ω² − Ω̇²)、解は周期 2π(巡回)、エネルギーは負で YM のエネルギー 3π²/g² と打ち消し合う ⇔ ℓ² = 4πG/g²。運動学:帽子(静的宇宙の上の一様な Ω)。作用:EH(共形の枠、外部)+ YM。力学:Hamilton 拘束 = エネルギーの釣り合い -/
alias XIII_6_cap_energy := CFT.Conformal.cap_energy

/-- XIII.6(ダンベル、部品完、旧:完(外)):ミニ超空間:一様な Ω の作用 (3π/4G)∫(Ω² − Ω̇²)、解は周期 2π(巡回)、エネルギーは負で YM のエネルギー 3π²/g² と打ち消し合う ⇔ ℓ² = 4πG/g²。運動学:帽子(静的宇宙の上の一様な Ω)。作用:EH(共形の枠、外部)+ YM。力学:Hamilton 拘束 = エネルギーの釣り合い -/
alias XIII_6_energy_balance := CFT.Conformal.energy_balance

/-- XIII.7(完（連言）):量子化(半古典):Ω は振動数 1 の負のエネルギーの振動子(基底状態の固有値 ½)。YM を帽子の古典の値に固定すると拘束 3π²/g² = n + ½ から ℓ²/ℓ_P² = 4(n + ½)/(3π)、α = 3π/(4n + 2)。運動学:帽子。作用:量子化した Ω + 古典の YM。力学:ℓ と g のとびとびの値(候補) -/
alias XIII_7_ground_state := CFT.Conformal.ground_state

/-- XIII.7(完（連言）):量子化(半古典):Ω は振動数 1 の負のエネルギーの振動子(基底状態の固有値 ½)。YM を帽子の古典の値に固定すると拘束 3π²/g² = n + ½ から ℓ²/ℓ_P² = 4(n + ½)/(3π)、α = 3π/(4n + 2)。運動学:帽子。作用:量子化した Ω + 古典の YM。力学:ℓ と g のとびとびの値(候補) -/
alias XIII_7_quantized := CFT.Conformal.quantized


/-! ## α-XIV 滑らかさの地図:静的な形の分類と、閉じた滑らかな形(葉巻) -/

/-- XIV.1(ダンベル、完（単一）、旧:完):静的な喉はない:r′ = 0 の点では r″ = −2W′²/r ≤ 0。静的な形はくびれをもてず、くびれの極限は r″ = 0 の円柱だけ(ヌルエネルギー条件)。運動学:断面 r(s)。作用:EYM + Λ(静的)。力学:ダンベルの首は静的には作れない。首は円柱(境界の場合) -/
alias XIV_1_no_static_throat := CFT.Smooth.no_static_throat

/-- XIV.2(ダンベル、部品完、旧:完):首(円柱)の族:W = 0、半径 R の円柱は Λ = 1/R² − 1/R⁴、時間の向き k² = (2 − R²)/R⁴(AdS₂ × S²、平坦 × S²、dS₂ × S²)。Λ ≤ 1/(4ℓ²)、等号は R = √2ℓ(磁荷 1 の RN–de Sitter の超冷極限、Plebański–Hacyan の Minkowski₂ × S²)。Λ = 0 では R = ℓ(新しい柱の首 = ブースト × 回転)。dS₂ × S²(k² < 0)は ν′ が定数の形では表せず、Lean の範囲外。運動学:首。作用:EYM + Λ。力学:首の三つの顔 -/
alias XIV_2_cylinder_family := CFT.Smooth.cylinder_family

/-- XIV.2(ダンベル、部品完、旧:完):首(円柱)の族:W = 0、半径 R の円柱は Λ = 1/R² − 1/R⁴、時間の向き k² = (2 − R²)/R⁴(AdS₂ × S²、平坦 × S²、dS₂ × S²)。Λ ≤ 1/(4ℓ²)、等号は R = √2ℓ(磁荷 1 の RN–de Sitter の超冷極限、Plebański–Hacyan の Minkowski₂ × S²)。Λ = 0 では R = ℓ(新しい柱の首 = ブースト × 回転)。dS₂ × S²(k² < 0)は ν′ が定数の形では表せず、Lean の範囲外。運動学:首。作用:EYM + Λ。力学:首の三つの顔 -/
alias XIV_2_cylinder_max := CFT.Smooth.cylinder_max

/-- XIV.3(ダンベル、完（単一）、2026-12-16 突き合わせで再判定、旧:完):静的宇宙 + YM は厳密解:r = √2ℓ sin(s/√2ℓ)、W = cos(s/√2ℓ)、Λ = 3/(4ℓ²)。帽子(量子の球)をそのまま閉じた静的な世界。運動学:帽子(S³ 全体)。作用:EYM + Λ。力学:閉じた滑らかな形の n = 1 -/
alias XIV_3_esu_ym := CFT.Smooth.esu_ym

/-- XIV.3(ダンベル、完（単一）)：静的宇宙 + YM は厳密解。この定理が述べること：r = a sin(s/a)、W = cos(s/a) の微分を HasDerivAt で確かめ、sin(s/a) ≠ 0 の任意の点で場の式が成り立つ（2026-12-16 突き合わせで追加）。種類：定理。残る仮定：a² = 2（ℓ = 1、Λ = 3/4） -/
alias XIV_3_esu_ym_on_functions := CFT.Reinforce.esu_ym_on_functions

/-- XIV.4(ダンベル、数値、旧:完(外)):閉じた滑らかな形の列(葉巻):EYM + Λ には極から極まで縫い目のない静的な解が Λ_n = 3/4、0.364244、0.293218、0.270328、0.260895、… → 1/4 で並ぶ(数値で 10 段まで、文献と 6 桁一致)。n が増えると中央は半径 √2ℓ の円柱(超冷)に近づき(長さの 53% → 71%)、1 段ごとの長さの伸びは漸近的に π√2ℓ(静的宇宙 1 個分)に近づく(n = 10 で 4.34ℓ)。中央の YM は cos(s/√2ℓ)(静的宇宙と同じ関数)。運動学:帽子 + 首 + 帽子(縫い目なし)。作用:EYM + Λ(外部:Volkov ほか 1996、hep-th/9605089)。力学:滑らかなダンベル(太さのそろった葉巻) -/
alias XIV_4_cylinder_mode := CFT.Smooth.cylinder_mode

/-- XIV.4(ダンベル、数値、旧:完(外)):閉じた滑らかな形の列(葉巻):EYM + Λ には極から極まで縫い目のない静的な解が Λ_n = 3/4、0.364244、0.293218、0.270328、0.260895、… → 1/4 で並ぶ(数値で 10 段まで、文献と 6 桁一致)。n が増えると中央は半径 √2ℓ の円柱(超冷)に近づき(長さの 53% → 71%)、1 段ごとの長さの伸びは漸近的に π√2ℓ(静的宇宙 1 個分)に近づく(n = 10 で 4.34ℓ)。中央の YM は cos(s/√2ℓ)(静的宇宙と同じ関数)。運動学:帽子 + 首 + 帽子(縫い目なし)。作用:EYM + Λ(外部:Volkov ほか 1996、hep-th/9605089)。力学:滑らかなダンベル(太さのそろった葉巻) -/
alias XIV_4_esu_ym := CFT.Smooth.esu_ym

/-- XIV.4(ダンベル、数値、旧:完(外)):閉じた滑らかな形の列(葉巻):EYM + Λ には極から極まで縫い目のない静的な解が Λ_n = 3/4、0.364244、0.293218、0.270328、0.260895、… → 1/4 で並ぶ(数値で 10 段まで、文献と 6 桁一致)。n が増えると中央は半径 √2ℓ の円柱(超冷)に近づき(長さの 53% → 71%)、1 段ごとの長さの伸びは漸近的に π√2ℓ(静的宇宙 1 個分)に近づく(n = 10 で 4.34ℓ)。中央の YM は cos(s/√2ℓ)(静的宇宙と同じ関数)。運動学:帽子 + 首 + 帽子(縫い目なし)。作用:EYM + Λ(外部:Volkov ほか 1996、hep-th/9605089)。力学:滑らかなダンベル(太さのそろった葉巻) -/
alias XIV_4_cylinder_max := CFT.Smooth.cylinder_max

/-- XIV.5(ダンベル、完（連言）、旧:完):喉(AdS₂ × S²)の中の YM は BF 下限を破る:有効質量 −1 < −1/4、解 e^{−s/2}cos(√3 s/2)。これが BM の節が無限に続く理由。運動学:首。作用:YM(喉の上の線形化)。力学:首の不安定性(XI と整合) -/
alias XIV_5_throat_mode := CFT.Smooth.throat_mode

/-- XIV.5(ダンベル、完（連言）、旧:完):喉(AdS₂ × S²)の中の YM は BF 下限を破る:有効質量 −1 < −1/4、解 e^{−s/2}cos(√3 s/2)。これが BM の節が無限に続く理由。運動学:首。作用:YM(喉の上の線形化)。力学:首の不安定性(XI と整合) -/
alias XIV_5_bf_violation := CFT.Smooth.bf_violation

/-- XIV.6(ダンベル、数値、旧:完(外)):BM 列の量子化:1 − M_n ∝ e^{−πn/√3}(比 6.13、n = 8 まで)、喉の長さは 1 段ごとに π/√3 ℓ ずつ伸び、喉の中の節の間隔は 2π/√3 ℓ(数値と XIV.5 の線形解析が一致)。運動学:首。作用:EYM。力学:首の長さが n で量子化される -/
alias XIV_6_throat_mode := CFT.Smooth.throat_mode

/-- XIV.6(ダンベル、数値、旧:完(外)):BM 列の量子化:1 − M_n ∝ e^{−πn/√3}(比 6.13、n = 8 まで)、喉の長さは 1 段ごとに π/√3 ℓ ずつ伸び、喉の中の節の間隔は 2π/√3 ℓ(数値と XIV.5 の線形解析が一致)。運動学:首。作用:EYM。力学:首の長さが n で量子化される -/
alias XIV_6_bf_violation := CFT.Smooth.bf_violation

/-- XIV.7（ダンベル、完（連言））の旧い部品。代表定理は `CFT.TwoN.xiv7_headline`・`CFT.TwoN.xiv7_full` -/
alias XIV_7_oc_discrete_casimir := CFT.OC.oc_discrete_casimir

/-- XIV.7（ダンベル、完（連言））の旧い部品。代表定理は `CFT.TwoN.xiv7_headline`・`CFT.TwoN.xiv7_full` -/
alias XIV_7_oc_principal := CFT.OC.oc_principal

/-- XIV.7（ダンベル、完（連言））の旧い部品。代表定理は `CFT.TwoN.xiv7_headline`・`CFT.TwoN.xiv7_full` -/
alias XIV_7_oc_node_spacing := CFT.OC.oc_node_spacing

/-- XIV.8(ダンベル、部（推論欠落）、旧:完):帽子と首の倍率の足し算 Ω = A cos η + B/sin u(AB ≠ 0)は、どの時間帯でも EYM の解にならない:kl 成分から (1 − W²)² = A²S⁴ + 2ABcS + B²、これを微分した式と N₊ − N₋ を合わせると √D の 3 次式になり、開集合の上では成り立たない(定理)。AB cos η > 0 の極の近くではヌルエネルギー条件も破る。運動学:静的宇宙の上の Ω の重ね合わせ。作用:EYM。力学:否定的(定理):Ω の方程式は線形でも、拘束が重ね合わせを禁じる -/
alias XIV_8_superpos_null := CFT.Smooth.superpos_null

/-- XIV.8(ダンベル、部（推論欠落）、旧:完):帽子と首の倍率の足し算 Ω = A cos η + B/sin u(AB ≠ 0)は、どの時間帯でも EYM の解にならない:kl 成分から (1 − W²)² = A²S⁴ + 2ABcS + B²、これを微分した式と N₊ − N₋ を合わせると √D の 3 次式になり、開集合の上では成り立たない(定理)。AB cos η > 0 の極の近くではヌルエネルギー条件も破る。運動学:静的宇宙の上の Ω の重ね合わせ。作用:EYM。力学:否定的(定理):Ω の方程式は線形でも、拘束が重ね合わせを禁じる -/
alias XIV_8_oq_M_superpos := CFT.OQ.oq_M_superpos

/-- XIV.8(ダンベル、部（推論欠落）、旧:完):帽子と首の倍率の足し算 Ω = A cos η + B/sin u(AB ≠ 0)は、どの時間帯でも EYM の解にならない:kl 成分から (1 − W²)² = A²S⁴ + 2ABcS + B²、これを微分した式と N₊ − N₋ を合わせると √D の 3 次式になり、開集合の上では成り立たない(定理)。AB cos η > 0 の極の近くではヌルエネルギー条件も破る。運動学:静的宇宙の上の Ω の重ね合わせ。作用:EYM。力学:否定的(定理):Ω の方程式は線形でも、拘束が重ね合わせを禁じる -/
alias XIV_8_oq_product := CFT.OQ.oq_product

/-- XIV.8(ダンベル、部（推論欠落）、旧:完):帽子と首の倍率の足し算 Ω = A cos η + B/sin u(AB ≠ 0)は、どの時間帯でも EYM の解にならない:kl 成分から (1 − W²)² = A²S⁴ + 2ABcS + B²、これを微分した式と N₊ − N₋ を合わせると √D の 3 次式になり、開集合の上では成り立たない(定理)。AB cos η > 0 の極の近くではヌルエネルギー条件も破る。運動学:静的宇宙の上の Ω の重ね合わせ。作用:EYM。力学:否定的(定理):Ω の方程式は線形でも、拘束が重ね合わせを禁じる -/
alias XIV_8_oq_no_superposition := CFT.OQ.oq_no_superposition


/-! ## α-XV Ω の量子幾何学:負の符号の自由場 Ω と YM、拘束でつながる -/

/-- XV.1(ダンベル、部品完、旧:完(外)):共形の枠の Einstein–Hilbert の密度は √g R = 6Ω² − 6Ω□̂Ω で Ω の 2 次式。共形平坦な部分では、重力は静的宇宙の上の自由場 Ω(運動項の符号は負)で、YM は共形不変なので Ω と直接は結合しない。両者をつなぐのは拘束(N±、M:全体の応力が 0)だけ。運動学:静的宇宙 ℝ × S³ の上の Ω と W。作用:EH + YM(共形の枠)。力学:□̂Ω = Ω(線形)、拘束 = 全応力 0 -/
alias XV_1_oq_action_quadratic := CFT.OQ.oq_action_quadratic

/-- XV.2(ダンベル、部品完、旧:完):面積半径 r = Ω sin χ は平らな 2 次元の波動方程式 r_ηη = r_χχ の解(トレースの方程式と同値)。r = F(η + χ) − F(η − χ)、帽子は F = (ℓ/2) sin、首は r = ℓ(定数)。運動学:面積半径 r(η, χ)。作用:EH(トレース)。力学:ダランベールの解 -/
alias XV_2_oq_radius_wave := CFT.OQ.oq_radius_wave

/-- XV.2(ダンベル、部品完、旧:完):面積半径 r = Ω sin χ は平らな 2 次元の波動方程式 r_ηη = r_χχ の解(トレースの方程式と同値)。r = F(η + χ) − F(η − χ)、帽子は F = (ℓ/2) sin、首は r = ℓ(定数)。運動学:面積半径 r(η, χ)。作用:EH(トレース)。力学:ダランベールの解 -/
alias XV_2_oq_cap_dalembert := CFT.OQ.oq_cap_dalembert

/-- XV.3(ダンベル、完（連言）、旧:完):両方の極で正則なら F は周期 2π。対蹠の写像 (η, χ) ↦ (η + π, π − χ) で Ω ↦ −Ω、計量 Ω²ĝ は不変:Ω = 0 の面(始まりと終わり)を越えると宇宙は対蹠の像として繰り返す(共形の時間で周期 π)。運動学:静的宇宙の対蹠の写像。作用:EH(トレース)。力学:共形的に周期的な宇宙 -/
alias XV_3_oq_periodic := CFT.OQ.oq_periodic

/-- XV.3(ダンベル、完（連言）、旧:完):両方の極で正則なら F は周期 2π。対蹠の写像 (η, χ) ↦ (η + π, π − χ) で Ω ↦ −Ω、計量 Ω²ĝ は不変:Ω = 0 の面(始まりと終わり)を越えると宇宙は対蹠の像として繰り返す(共形の時間で周期 π)。運動学:静的宇宙の対蹠の写像。作用:EH(トレース)。力学:共形的に周期的な宇宙 -/
alias XV_3_oq_antipodal := CFT.OQ.oq_antipodal

/-- XV.4(ダンベル、部品完、旧:完（単一）/完):一様なモードの量子化(仮定を明示した形):Ω は質量 M = 3π/(2G)、振動数 1 の振動子(符号は負)で、エネルギー (M/2)ℓ² = n + ½ ⇔ ℓ² = (2n + 1)/M、つまり ℓ²/G = 4(n + ½)/(3π)。古典の拘束は ℓ² = 4πG/g²。YM 側を障壁の頂上の値 K とおけば g²/(4π) = 3π/(4n + 2)(半古典。固有値としての扱いは XII.8)。運動学:一様なモード(振動数 1)。作用:EH + YM(ミニ超空間)。力学:ℓ² の量子化(Ω の振動子) -/
alias XV_4_oq_energy_coeff := CFT.OQ.oq_energy_coeff

/-- XV.4(ダンベル、部品完、旧:完（単一）/完):一様なモードの量子化(仮定を明示した形):Ω は質量 M = 3π/(2G)、振動数 1 の振動子(符号は負)で、エネルギー (M/2)ℓ² = n + ½ ⇔ ℓ² = (2n + 1)/M、つまり ℓ²/G = 4(n + ½)/(3π)。古典の拘束は ℓ² = 4πG/g²。YM 側を障壁の頂上の値 K とおけば g²/(4π) = 3π/(4n + 2)(半古典。固有値としての扱いは XII.8)。運動学:一様なモード(振動数 1)。作用:EH + YM(ミニ超空間)。力学:ℓ² の量子化(Ω の振動子) -/
alias XV_4_oq_classical_scale := CFT.OQ.oq_classical_scale

/-- XV.4(ダンベル、部品完、旧:完（単一）/完):一様なモードの量子化(仮定を明示した形):Ω は質量 M = 3π/(2G)、振動数 1 の振動子(符号は負)で、エネルギー (M/2)ℓ² = n + ½ ⇔ ℓ² = (2n + 1)/M、つまり ℓ²/G = 4(n + ½)/(3π)。古典の拘束は ℓ² = 4πG/g²。YM 側を障壁の頂上の値 K とおけば g²/(4π) = 3π/(4n + 2)(半古典。固有値としての扱いは XII.8)。運動学:一様なモード(振動数 1)。作用:EH + YM(ミニ超空間)。力学:ℓ² の量子化(Ω の振動子) -/
alias XV_4_oq_quantized_scale := CFT.OQ.oq_quantized_scale

/-- XV.4(ダンベル、部品完、旧:完（単一）/完):一様なモードの量子化(仮定を明示した形):Ω は質量 M = 3π/(2G)、振動数 1 の振動子(符号は負)で、エネルギー (M/2)ℓ² = n + ½ ⇔ ℓ² = (2n + 1)/M、つまり ℓ²/G = 4(n + ½)/(3π)。古典の拘束は ℓ² = 4πG/g²。YM 側を障壁の頂上の値 K とおけば g²/(4π) = 3π/(4n + 2)(半古典。固有値としての扱いは XII.8)。運動学:一様なモード(振動数 1)。作用:EH + YM(ミニ超空間)。力学:ℓ² の量子化(Ω の振動子) -/
alias XV_4_oc_omega_level := CFT.OC.oc_omega_level

/-- XV.5(ダンベル、部品完、旧:完):状態と境界条件:sl(2,ℝ) で不変な配位は r = Ω sin χ が定数(首)。極で r = 0(正則)なら恒等的に 0。正則な宇宙(帽子)は対称性で不変になれず、必ず軌道の上を動く。首は極が無限遠にある不変な配位。運動学:帽子と首。作用:EH + YM。力学:正則な宇宙は対称性を破る -/
alias XV_5_oq_neck_unique := CFT.OQ.oq_neck_unique

/-- XV.5(ダンベル、部品完、旧:完):状態と境界条件:sl(2,ℝ) で不変な配位は r = Ω sin χ が定数(首)。極で r = 0(正則)なら恒等的に 0。正則な宇宙(帽子)は対称性で不変になれず、必ず軌道の上を動く。首は極が無限遠にある不変な配位。運動学:帽子と首。作用:EH + YM。力学:正則な宇宙は対称性を破る -/
alias XV_5_oc_invariant_not_regular := CFT.OC.oc_invariant_not_regular

/-- XV.6(ダンベル、完（連言）、旧:🔒):残るゲージの対称性:共形平坦・球対称な族 {Ω(η,χ)²ĝ} で、座標の取り直しとして残る無限小の変換は、三つの共形 Killing ベクトルの線形結合と球面の回転の和。三つは一次独立で、sl(2,ℝ)(≅ so(2,1))の基底と同じ交換関係をもち([∂_η, ξ₁] = ξ₂、[∂_η, ξ₂] = −ξ₁、[ξ₁, ξ₂] = −∂_η)、sl(2,ℝ) の中心拡大は分裂する。Ω ≠ 0 の開集合の上で、Einstein 方程式(拘束 N±、M を含む)と Yang–Mills の方程式は Ω から W² を決める(W の符号は決まらない。Einstein 方程式だけでは W² は決まらない)。帽子のまわりの線形化した方程式の解は三つの生成子の作用だけ(X.11)で、線形の範囲で局所の自由度は残らない。首のまわりの線形化した方程式には、生成子の作用でない解がある(1 次の主張で、非線形の解の族があるとは言っていない)。見出しの定理は `CFT.Residual.xv6_headline`。ここは三本の交換関係の部品 -/
alias XV_6_oq_sl2_bracket := CFT.OQ.oq_sl2_bracket

/-- XV.7(ダンベル、部品完、旧:完):首は sl(2,ℝ) で不変なただ一つの配位:Ω = ℓ/sin χ、W = 0 は三つの生成子すべてで δΩ = 0、δW = 0。逆に、静的で ξ₁ で不変な Ω は定数/sin χ だけ。帽子のゲージの対称性(静的宇宙の共形 Killing)は、ちょうど首 AdS₂ の等長変換。帽子は不変でなく、sl(2,ℝ) の軌道の上を動く。運動学:首と帽子。作用:EH + YM。力学:首 = 不変な配位(真空にあたる)、帽子 = その上の軌道 -/
alias XV_7_oq_neck_invariant := CFT.OQ.oq_neck_invariant

/-- XV.7(ダンベル、部品完、旧:完):首は sl(2,ℝ) で不変なただ一つの配位:Ω = ℓ/sin χ、W = 0 は三つの生成子すべてで δΩ = 0、δW = 0。逆に、静的で ξ₁ で不変な Ω は定数/sin χ だけ。帽子のゲージの対称性(静的宇宙の共形 Killing)は、ちょうど首 AdS₂ の等長変換。帽子は不変でなく、sl(2,ℝ) の軌道の上を動く。運動学:首と帽子。作用:EH + YM。力学:首 = 不変な配位(真空にあたる)、帽子 = その上の軌道 -/
alias XV_7_oq_neck_unique := CFT.OQ.oq_neck_unique

/-- XV.8（ダンベル、完（連言））の旧い部品。代表定理は `CFT.CapPhase.xv8_local`・`CFT.UniformStates.uniform_states` -/
alias XV_8_ol_reduced_action := CFT.OL.ol_reduced_action

/-- XV.8（ダンベル、完（連言））の旧い部品。代表定理は `CFT.CapPhase.xv8_local`・`CFT.UniformStates.uniform_states` -/
alias XV_8_ol_gauge_k2 := CFT.OL.ol_gauge_k2

/-- XV.8（ダンベル、完（連言））の旧い部品。代表定理は `CFT.CapPhase.xv8_local`・`CFT.UniformStates.uniform_states` -/
alias XV_8_ol_gauge_count := CFT.OL.ol_gauge_count

/-- XV.9(ダンベル、完（連言）、旧:🔒):旧い部品（h の式から μ″ = −n²μ を出す点ごとの代数）。見出しは `XV_9_graviton_headline` -/
alias XV_9_os_graviton := CFT.OS.os_graviton

/-- XV.9(ダンベル、完（連言）、旧:🔒):旧い部品（縮退度の数の算術）。見出しは `XV_9_graviton_headline` -/
alias XV_9_os_graviton_count := CFT.OS.os_graviton_count

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_hamiltonian := CFT.KS.ks_hamiltonian

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_rn := CFT.KS.ks_rn

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_hj := CFT.KS.ks_hj

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_hj_solves := CFT.KS.ks_hj_solves

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_inversion_theta := CFT.KS.ks_inversion_theta

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_inversion_sigma := CFT.KS.ks_inversion_sigma

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_fold_id := CFT.KS.ks_fold_id

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_fold_le := CFT.KS.ks_fold_le

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_fold_eq := CFT.KS.ks_fold_eq

/-- XV.9-K(ダンベル、部品完、旧:完):首の側の量子重力の方程式(Kantowski–Sachs 型のミニ超空間 a(t)、r(t)、W(t)):拘束は −p_a p_r/(2r) + a p_a²/(4r²) + p_W²/(8ℓ²a) = c² a(1 − ℓ²(1 − W²)²/r²) で、p_r について 1 次(r が時計)。W = 0 の部分は σ = a²r/2、θ = −(r + ℓ²/r)/2 で ∂_σ∂_θΨ = −4c²Ψ(平坦な 2 次元の Klein–Gordon、厳密に解ける。演算子の順序を一つ選んだ場合)。反転 r → ℓ²/r、a → a r/ℓ は対称性で、θ ≤ −ℓ、等号は r = ℓ だけ:首はミニ超空間の折り目にあり、波動関数は反転について偶か奇かの境界条件を要する。W の方向は W = 0 で逆さの振動子(首の不安定性 XI.1 の量子版)。RN の内部の KS 型の WDW は先行研究がある(要確認)。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:首はミニ超空間の折り目 -/
alias XV_9K_ks_inverted := CFT.KS.ks_inverted

/-- XV.9-I(ダンベル、部品完、旧:完（単一）/完):反転 r → ℓ²/r、a → a r/ℓ の古典的な作用:KS の運動項は −(ℓ³/r³) 倍、ポテンシャルは −(r³/ℓ³) 倍。ラプスを N → Nℓ³/r³ と取り直すと作用は符号だけ変わるので、解は解に写る(RN の内部では二つの地平線の入れ替え)。W ≠ 0 では成り立たず、W = 0 の部分だけの対称性。sl(2,ℝ) との関係は KS の切り方では問いとして立たない。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:反転は作用の符号を変える対称性 -/
alias XV_9I_id_inv_kinetic := CFT.ID.id_inv_kinetic

/-- XV.9-I(ダンベル、部品完、旧:完（単一）/完):反転 r → ℓ²/r、a → a r/ℓ の古典的な作用:KS の運動項は −(ℓ³/r³) 倍、ポテンシャルは −(r³/ℓ³) 倍。ラプスを N → Nℓ³/r³ と取り直すと作用は符号だけ変わるので、解は解に写る(RN の内部では二つの地平線の入れ替え)。W ≠ 0 では成り立たず、W = 0 の部分だけの対称性。sl(2,ℝ) との関係は KS の切り方では問いとして立たない。運動学:首と RN の内部。作用:EH + YM(ミニ超空間)。力学:反転は作用の符号を変える対称性 -/
alias XV_9I_id_inv_potential := CFT.ID.id_inv_potential

/-- XV.10-T(ダンベル、完（連言）、旧:🔒):旧い部品（縮退度の数の算術）。見出しは `XV_10_T_mixing_headline` -/
alias XV_10T_id_tt_count := CFT.ID.id_tt_count

/-- XV.10-T(ダンベル、完（連言）、旧:🔒):旧い部品（パリティの代数）。見出しは `XV_10_T_mixing_headline` -/
alias XV_10T_id_parity := CFT.ID.id_parity

/-- XV.10-T(ダンベル、完（連言）、旧:🔒):旧い部品（ポテンシャルが f → −f で変わらないことの代数）。見出しは `XV_10_T_mixing_headline` -/
alias XV_10T_id_even := CFT.ID.id_even

/-- XV.11(ダンベル、完（連言）の部品):理論の完成・段階 1(作用 → 運動方程式):球対称な EYM の縮約した作用 S = (1/4G)∫d²x √−h { r²R_h + 2(∇r)² + 2 − 4ℓ²(∇W)² − 2ℓ²(1 − W²)²/r² }。共形ゲージで ω、W、r について変分した三つの Euler–Lagrange の式は、Goursat の形の三つの運動方程式で 0 になる。拘束は h_uu、h_vv の変分で、運動方程式で保たれる(既存の constraint_prop_u)。変分の計算そのものは手計算(標準)。運動学:球対称な EYM の全体。作用:EH + YM(縮約)。力学:一つの作用から運動方程式が出る -/
alias XV_11_can_el_Om_of := CFT.CAN.can_el_Om_of

/-- XV.11（完（連言））：共変な作用の密度は、Christoffel 記号から計算した曲率を入れると縮約ラグランジアンに一致する（Ω > 0） -/
alias XV_11_cov_density_eq_lag_computed := CFT.CANEL.cov_density_eq_lag_computed


/-- XV.11(ダンベル、完（連言）の部品):理論の完成・段階 1(作用 → 運動方程式):球対称な EYM の縮約した作用 S = (1/4G)∫d²x √−h { r²R_h + 2(∇r)² + 2 − 4ℓ²(∇W)² − 2ℓ²(1 − W²)²/r² }。共形ゲージで ω、W、r について変分した三つの Euler–Lagrange の式は、Goursat の形の三つの運動方程式で 0 になる。拘束は h_uu、h_vv の変分で、運動方程式で保たれる(既存の constraint_prop_u)。変分の計算そのものは手計算(標準)。運動学:球対称な EYM の全体。作用:EH + YM(縮約)。力学:一つの作用から運動方程式が出る -/
alias XV_11_can_el_W_of := CFT.CAN.can_el_W_of

/-- XV.11(ダンベル、完（連言）の部品):理論の完成・段階 1(作用 → 運動方程式):球対称な EYM の縮約した作用 S = (1/4G)∫d²x √−h { r²R_h + 2(∇r)² + 2 − 4ℓ²(∇W)² − 2ℓ²(1 − W²)²/r² }。共形ゲージで ω、W、r について変分した三つの Euler–Lagrange の式は、Goursat の形の三つの運動方程式で 0 になる。拘束は h_uu、h_vv の変分で、運動方程式で保たれる(既存の constraint_prop_u)。変分の計算そのものは手計算(標準)。運動学:球対称な EYM の全体。作用:EH + YM(縮約)。力学:一つの作用から運動方程式が出る -/
alias XV_11_can_el_r_of := CFT.CAN.can_el_r_of

/-- XV.12(ダンベル、完（連言）、旧:🔒):理論の完成・段階 2(正準形式と拘束の質量の形、G = 1):h = −N²dt² + Λ²(dx + N^x dt)² で H = −P_r P_Λ/r + ΛP_Λ²/(2r²) + r r″/Λ − r r′Λ′/Λ² + r′²/(2Λ) − Λ/2 + H_m、H_x = P_r r′ − ΛP_Λ′ + P_W W′、H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²)。質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) は恒等的に M′ = −(r′/Λ)H_g − (P_Λ/(rΛ))H_x,g。したがって拘束の結合 (r′/Λ)H + (P_Λ/(rΛ))H_x = 0 は M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ と同値(物質の中身によらない)。x によらない場合は首の側の拘束(XV.9-K)の 2 倍に一致。正準形式は 4 次元の作用から出て、拘束の代数は閉じる(`CFT.Canon.xv12_headline`、r > 0 の区間)。運動学:球対称な EYM のうち、実の W 一つの磁気的な部分の全体。作用:EH + YM(正準形式)。力学:拘束の一つの結合が質量の式になる -/
alias XV_12_can_mass_identity := CFT.CAN.can_mass_identity

/-- XV.12(ダンベル、完（連言）、旧:🔒):理論の完成・段階 2(正準形式と拘束の質量の形、G = 1):h = −N²dt² + Λ²(dx + N^x dt)² で H = −P_r P_Λ/r + ΛP_Λ²/(2r²) + r r″/Λ − r r′Λ′/Λ² + r′²/(2Λ) − Λ/2 + H_m、H_x = P_r r′ − ΛP_Λ′ + P_W W′、H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²)。質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) は恒等的に M′ = −(r′/Λ)H_g − (P_Λ/(rΛ))H_x,g。したがって拘束の結合 (r′/Λ)H + (P_Λ/(rΛ))H_x = 0 は M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ と同値(物質の中身によらない)。x によらない場合は首の側の拘束(XV.9-K)の 2 倍に一致。正準形式は 4 次元の作用から出て、拘束の代数は閉じる(`CFT.Canon.xv12_headline`、r > 0 の区間)。運動学:球対称な EYM のうち、実の W 一つの磁気的な部分の全体。作用:EH + YM(正準形式)。力学:拘束の一つの結合が質量の式になる -/
alias XV_12_can_mass_constraint := CFT.CAN.can_mass_constraint

/-- XV.12(ダンベル、完（連言）、旧:🔒):理論の完成・段階 2(正準形式と拘束の質量の形、G = 1):h = −N²dt² + Λ²(dx + N^x dt)² で H = −P_r P_Λ/r + ΛP_Λ²/(2r²) + r r″/Λ − r r′Λ′/Λ² + r′²/(2Λ) − Λ/2 + H_m、H_x = P_r r′ − ΛP_Λ′ + P_W W′、H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²)。質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) は恒等的に M′ = −(r′/Λ)H_g − (P_Λ/(rΛ))H_x,g。したがって拘束の結合 (r′/Λ)H + (P_Λ/(rΛ))H_x = 0 は M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ と同値(物質の中身によらない)。x によらない場合は首の側の拘束(XV.9-K)の 2 倍に一致。正準形式は 4 次元の作用から出て、拘束の代数は閉じる(`CFT.Canon.xv12_headline`、r > 0 の区間)。運動学:球対称な EYM のうち、実の W 一つの磁気的な部分の全体。作用:EH + YM(正準形式)。力学:拘束の一つの結合が質量の式になる -/
alias XV_12_can_F := CFT.CAN.can_F

/-- XV.12(ダンベル、完（連言）、旧:🔒):理論の完成・段階 2(正準形式と拘束の質量の形、G = 1):h = −N²dt² + Λ²(dx + N^x dt)² で H = −P_r P_Λ/r + ΛP_Λ²/(2r²) + r r″/Λ − r r′Λ′/Λ² + r′²/(2Λ) − Λ/2 + H_m、H_x = P_r r′ − ΛP_Λ′ + P_W W′、H_m = P_W²/(4ℓ²Λ) + ℓ²W′²/Λ + ℓ²Λ(1 − W²)²/(2r²)。質量 M = P_Λ²/(2r) + (r/2)(1 − r′²/Λ²) は恒等的に M′ = −(r′/Λ)H_g − (P_Λ/(rΛ))H_x,g。したがって拘束の結合 (r′/Λ)H + (P_Λ/(rΛ))H_x = 0 は M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ と同値(物質の中身によらない)。x によらない場合は首の側の拘束(XV.9-K)の 2 倍に一致。正準形式は 4 次元の作用から出て、拘束の代数は閉じる(`CFT.Canon.xv12_headline`、r > 0 の区間)。運動学:球対称な EYM のうち、実の W 一つの磁気的な部分の全体。作用:EH + YM(正準形式)。力学:拘束の一つの結合が質量の式になる -/
alias XV_12_can_ks_match := CFT.CAN.can_ks_match

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_kuchar_Lambda := CFT.QS.qs_kuchar_Lambda

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_kuchar_cross := CFT.QS.qs_kuchar_cross

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_neck_F := CFT.QS.qs_neck_F

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_cap_H := CFT.QS.qs_cap_H

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_cap_Hx := CFT.QS.qs_cap_Hx

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_dtheta := CFT.QS.qs_dtheta

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_dsigma := CFT.QS.qs_dsigma

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_planewave_flat := CFT.QS.qs_planewave_flat

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_length_pair := CFT.QS.qs_length_pair

/-- XV.13(ダンベル、部（推論欠落）、旧:完(外)):理論の完成・段階 3(量子の方程式):球対称な部分の全体の Wheeler–DeWitt 方程式は Ĥ(x)Ψ[Λ, r, W] = 0、Ĥ_x(x)Ψ = 0(形式的。順序と正則化は未定)。この一組の拘束は、帽子の形を入れると H = −(3 sin²χ/2Ω)(Ω_η² + Ω² − ℓ²)(Friedmann の拘束、Ω の振動子)、x によらない場合は首の側の Klein–Gordon 方程式になる:帽子と首は一つの方程式の二つの断面。質量の変数では M′ = [r′(P_W²/(4ℓ²) + ℓ²W′²) + F P_M P_W W′]/(r′²/F − F P_M²) + r′ℓ²(1 − W²)²/(2r²)(F = 1 − 2M/r ≠ 0 のところ。首では F = 0 で使えない)。首の長さ L の共役は −r ṙ で、ΔL·Δ(r ṙ) ≥ ħ/2(G = 1):首の長さは不確定性原理に従う量子的な変数(不確定性関係そのものは外部)。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:帽子と首は一つの拘束の二つの断面 -/
alias XV_13_qs_length_momentum := CFT.QS.qs_length_momentum

-- XV.14(ダンベル、未着手):W を含む Wheeler–DeWitt 方程式の一般の解と、演算子の順序・正則化。運動学:球対称な EYM の全体。作用:EH + YM(量子)。力学:—(Lean の定理なし:外部定理の引用または未着手)

/-- XV.15(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(1)Birkhoff、Schwarzschild、Reissner–Nordström:W² = 1 で場が消えると m_u = 0、切り口の上でも M′ = 0(質量は定数、|∇r|² = 1 − 2M/r)。W = 0 では M = m + ℓ²/(2r) が定数で F = 1 − 2M/r + ℓ²/r²。運動学:球対称な EYM の全体。作用:EH + YM。力学:真空と電荷のある解は極限として出る -/
alias XV_15_fam_birkhoff_u := CFT.FAM.fam_birkhoff_u

/-- XV.15(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(1)Birkhoff、Schwarzschild、Reissner–Nordström:W² = 1 で場が消えると m_u = 0、切り口の上でも M′ = 0(質量は定数、|∇r|² = 1 − 2M/r)。W = 0 では M = m + ℓ²/(2r) が定数で F = 1 − 2M/r + ℓ²/r²。運動学:球対称な EYM の全体。作用:EH + YM。力学:真空と電荷のある解は極限として出る -/
alias XV_15_fam_birkhoff_slice := CFT.FAM.fam_birkhoff_slice

/-- XV.15(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(1)Birkhoff、Schwarzschild、Reissner–Nordström:W² = 1 で場が消えると m_u = 0、切り口の上でも M′ = 0(質量は定数、|∇r|² = 1 − 2M/r)。W = 0 では M = m + ℓ²/(2r) が定数で F = 1 − 2M/r + ℓ²/r²。運動学:球対称な EYM の全体。作用:EH + YM。力学:真空と電荷のある解は極限として出る -/
alias XV_15_fam_rn_mass := CFT.FAM.fam_rn_mass

/-- XV.16(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(2)JT 重力:Φ = r²、W = 0 でポテンシャル U(Φ) = 2 − 2ℓ²/Φ。首 Φ = ℓ² で U = 0、U′ℓ² = 2 なので、Φ = ℓ²(1 + φ) の一次で作用は (ℓ²/4G)∫√−h R + (ℓ²/4G)∫√−h φ(R + 2/ℓ²)。位相の項の係数は πℓ²/G(極限ブラックホールのエントロピー、XIII.4-E と一致)。W は m²ℓ² = −1 の場で、Δ(Δ − 1) = −1 に実の解はない(首の不安定性)。運動学:首の近く。作用:EH + YM(縮約)。力学:首の近くは JT 重力 + 不安定な場 W -/
alias XV_16_fam_jt_U0 := CFT.FAM.fam_jt_U0

/-- XV.16(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(2)JT 重力:Φ = r²、W = 0 でポテンシャル U(Φ) = 2 − 2ℓ²/Φ。首 Φ = ℓ² で U = 0、U′ℓ² = 2 なので、Φ = ℓ²(1 + φ) の一次で作用は (ℓ²/4G)∫√−h R + (ℓ²/4G)∫√−h φ(R + 2/ℓ²)。位相の項の係数は πℓ²/G(極限ブラックホールのエントロピー、XIII.4-E と一致)。W は m²ℓ² = −1 の場で、Δ(Δ − 1) = −1 に実の解はない(首の不安定性)。運動学:首の近く。作用:EH + YM(縮約)。力学:首の近くは JT 重力 + 不安定な場 W -/
alias XV_16_fam_jt_slope := CFT.FAM.fam_jt_slope

/-- XV.16(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(2)JT 重力:Φ = r²、W = 0 でポテンシャル U(Φ) = 2 − 2ℓ²/Φ。首 Φ = ℓ² で U = 0、U′ℓ² = 2 なので、Φ = ℓ²(1 + φ) の一次で作用は (ℓ²/4G)∫√−h R + (ℓ²/4G)∫√−h φ(R + 2/ℓ²)。位相の項の係数は πℓ²/G(極限ブラックホールのエントロピー、XIII.4-E と一致)。W は m²ℓ² = −1 の場で、Δ(Δ − 1) = −1 に実の解はない(首の不安定性)。運動学:首の近く。作用:EH + YM(縮約)。力学:首の近くは JT 重力 + 不安定な場 W -/
alias XV_16_fam_jt_coeff := CFT.FAM.fam_jt_coeff

/-- XV.16(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(2)JT 重力:Φ = r²、W = 0 でポテンシャル U(Φ) = 2 − 2ℓ²/Φ。首 Φ = ℓ² で U = 0、U′ℓ² = 2 なので、Φ = ℓ²(1 + φ) の一次で作用は (ℓ²/4G)∫√−h R + (ℓ²/4G)∫√−h φ(R + 2/ℓ²)。位相の項の係数は πℓ²/G(極限ブラックホールのエントロピー、XIII.4-E と一致)。W は m²ℓ² = −1 の場で、Δ(Δ − 1) = −1 に実の解はない(首の不安定性)。運動学:首の近く。作用:EH + YM(縮約)。力学:首の近くは JT 重力 + 不安定な場 W -/
alias XV_16_fam_jt_S0 := CFT.FAM.fam_jt_S0

/-- XV.16(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(2)JT 重力:Φ = r²、W = 0 でポテンシャル U(Φ) = 2 − 2ℓ²/Φ。首 Φ = ℓ² で U = 0、U′ℓ² = 2 なので、Φ = ℓ²(1 + φ) の一次で作用は (ℓ²/4G)∫√−h R + (ℓ²/4G)∫√−h φ(R + 2/ℓ²)。位相の項の係数は πℓ²/G(極限ブラックホールのエントロピー、XIII.4-E と一致)。W は m²ℓ² = −1 の場で、Δ(Δ − 1) = −1 に実の解はない(首の不安定性)。運動学:首の近く。作用:EH + YM(縮約)。力学:首の近くは JT 重力 + 不安定な場 W -/
alias XV_16_fam_jt_Wmass := CFT.FAM.fam_jt_Wmass

/-- XV.16(ダンベル、部（推論欠落）、旧:完):有名な方程式の点検(2)JT 重力:Φ = r²、W = 0 でポテンシャル U(Φ) = 2 − 2ℓ²/Φ。首 Φ = ℓ² で U = 0、U′ℓ² = 2 なので、Φ = ℓ²(1 + φ) の一次で作用は (ℓ²/4G)∫√−h R + (ℓ²/4G)∫√−h φ(R + 2/ℓ²)。位相の項の係数は πℓ²/G(極限ブラックホールのエントロピー、XIII.4-E と一致)。W は m²ℓ² = −1 の場で、Δ(Δ − 1) = −1 に実の解はない(首の不安定性)。運動学:首の近く。作用:EH + YM(縮約)。力学:首の近くは JT 重力 + 不安定な場 W -/
alias XV_16_fam_no_real_dim := CFT.FAM.fam_no_real_dim

/-- XV.17(ダンベル、部（推論欠落）、旧:完(外)):有名な方程式の点検(3)熱力学:F = (r − r₊)(r − r₋)/r² の地平線での傾きは (r₊ − r₋)/r₊²。T = F′(r₊)/4π(周期の規則は外部)とすると Schwarzschild で 1/(8πM)、極限(首)で 0。M = (r₊ + ℓ²/r₊)/2 について第一法則 dM = T dS が S = πr₊² = A/4 で成り立つ。温度の規則をこの理論の中で導くことはしていない。運動学:RN の地平線。作用:EH + YM。力学:温度の規則を借りれば面積則とつながる -/
alias XV_17_fam_hawking_slope := CFT.FAM.fam_hawking_slope

/-- XV.17(ダンベル、部（推論欠落）、旧:完(外)):有名な方程式の点検(3)熱力学:F = (r − r₊)(r − r₋)/r² の地平線での傾きは (r₊ − r₋)/r₊²。T = F′(r₊)/4π(周期の規則は外部)とすると Schwarzschild で 1/(8πM)、極限(首)で 0。M = (r₊ + ℓ²/r₊)/2 について第一法則 dM = T dS が S = πr₊² = A/4 で成り立つ。温度の規則をこの理論の中で導くことはしていない。運動学:RN の地平線。作用:EH + YM。力学:温度の規則を借りれば面積則とつながる -/
alias XV_17_fam_schw_T := CFT.FAM.fam_schw_T

/-- XV.17(ダンベル、部（推論欠落）、旧:完(外)):有名な方程式の点検(3)熱力学:F = (r − r₊)(r − r₋)/r² の地平線での傾きは (r₊ − r₋)/r₊²。T = F′(r₊)/4π(周期の規則は外部)とすると Schwarzschild で 1/(8πM)、極限(首)で 0。M = (r₊ + ℓ²/r₊)/2 について第一法則 dM = T dS が S = πr₊² = A/4 で成り立つ。温度の規則をこの理論の中で導くことはしていない。運動学:RN の地平線。作用:EH + YM。力学:温度の規則を借りれば面積則とつながる -/
alias XV_17_fam_extremal_T := CFT.FAM.fam_extremal_T

/-- XV.17(ダンベル、部（推論欠落）、旧:完(外)):有名な方程式の点検(3)熱力学:F = (r − r₊)(r − r₋)/r² の地平線での傾きは (r₊ − r₋)/r₊²。T = F′(r₊)/4π(周期の規則は外部)とすると Schwarzschild で 1/(8πM)、極限(首)で 0。M = (r₊ + ℓ²/r₊)/2 について第一法則 dM = T dS が S = πr₊² = A/4 で成り立つ。温度の規則をこの理論の中で導くことはしていない。運動学:RN の地平線。作用:EH + YM。力学:温度の規則を借りれば面積則とつながる -/
alias XV_17_fam_first_law := CFT.FAM.fam_first_law

/-- XV.18(ダンベル、部品完、旧:完(外)):有名な方程式の点検(4)S³ の上の YM の Hagedorn 温度:1 粒子の分配関数 (6x² − 2x³)/(1 − x)³ が 1 になるのは x = 2 − √3(分配関数の式は外部:Sundborg、Aharony ほか 2003)。帽子は ℝ × S³ の上の YM なので同じ式が当てはまる。転移の次数には触れない。運動学:帽子(ℝ × S³)。作用:YM(自由場)。力学:x = 2 − √3 -/
alias XV_18_fam_hagedorn := CFT.FAM.fam_hagedorn

/-- XV.18(一般、部品完)：Hagedorn 温度。この定理が述べること：(0, 1) で 6x² − 2x³ = (1 − x)³ となる x は 2 − √3 ただ一つ（2026-12-16 突き合わせで追加）。種類：定理（一意存在）。残る仮定：分配関数の式は入力 -/
alias XV_18_hagedorn_unique := CFT.Reinforce.hagedorn_unique

/-- XV.18(一般、部品完)：Hagedorn 温度。この定理が述べること：0 < x < 2 − √3 では z(x) < 1（2026-12-16 突き合わせで追加）。種類：定理 -/
alias XV_18_hagedorn_below := CFT.Reinforce.hagedorn_below

/-- XV.18(一般、部品完)：Hagedorn 温度。この定理が述べること：2 − √3 < x < 1 では z(x) > 1（2026-12-16 突き合わせで追加）。種類：定理 -/
alias XV_18_hagedorn_above := CFT.Reinforce.hagedorn_above

/-- XV.19(ダンベル、部（推論欠落）、旧:完):体積一定の条件:時間対称な切り口で体積 V = ∫A(s) ds(断面積の積分)。帽子二つで 2π²ℓ³、長さ L の首で 4πℓ²L なので V = 2π²ℓ³ + 4πℓ²L:体積を決めると首の長さが決まる(形の定理 XIII.4-B で残った唯一の自由度)。接合の断面積 4πℓ² は理論がすでに固定している。一方、体積は時間発展では保たれない(帽子の体積は cos³η に比例)。乗数で時間的に固定すると宇宙定数と同じ形の項になり、静的な帽子は Λ = 3/(4ℓ²)、Ω² = 2ℓ² で存在するが、その Λ では首の式 1/r² = Λ + ℓ²/r⁴ に実の解がない:体積一定は初期データの条件としては自然、力学の法則としては首と両立しない。運動学:ダンベルの全体。作用:EYM + 大域的な条件。力学:体積が首の長さを決める -/
alias XV_19_vol_cap := CFT.FER.vol_cap

/-- XV.19(ダンベル、部（推論欠落）、旧:完):体積一定の条件:時間対称な切り口で体積 V = ∫A(s) ds(断面積の積分)。帽子二つで 2π²ℓ³、長さ L の首で 4πℓ²L なので V = 2π²ℓ³ + 4πℓ²L:体積を決めると首の長さが決まる(形の定理 XIII.4-B で残った唯一の自由度)。接合の断面積 4πℓ² は理論がすでに固定している。一方、体積は時間発展では保たれない(帽子の体積は cos³η に比例)。乗数で時間的に固定すると宇宙定数と同じ形の項になり、静的な帽子は Λ = 3/(4ℓ²)、Ω² = 2ℓ² で存在するが、その Λ では首の式 1/r² = Λ + ℓ²/r⁴ に実の解がない:体積一定は初期データの条件としては自然、力学の法則としては首と両立しない。運動学:ダンベルの全体。作用:EYM + 大域的な条件。力学:体積が首の長さを決める -/
alias XV_19_vol_total := CFT.FER.vol_total

/-- XV.19(ダンベル、部（推論欠落）、旧:完):体積一定の条件:時間対称な切り口で体積 V = ∫A(s) ds(断面積の積分)。帽子二つで 2π²ℓ³、長さ L の首で 4πℓ²L なので V = 2π²ℓ³ + 4πℓ²L:体積を決めると首の長さが決まる(形の定理 XIII.4-B で残った唯一の自由度)。接合の断面積 4πℓ² は理論がすでに固定している。一方、体積は時間発展では保たれない(帽子の体積は cos³η に比例)。乗数で時間的に固定すると宇宙定数と同じ形の項になり、静的な帽子は Λ = 3/(4ℓ²)、Ω² = 2ℓ² で存在するが、その Λ では首の式 1/r² = Λ + ℓ²/r⁴ に実の解がない:体積一定は初期データの条件としては自然、力学の法則としては首と両立しない。運動学:ダンベルの全体。作用:EYM + 大域的な条件。力学:体積が首の長さを決める -/
alias XV_19_vol_neck_length := CFT.FER.vol_neck_length

/-- XV.19(ダンベル、部（推論欠落）、旧:完):体積一定の条件:時間対称な切り口で体積 V = ∫A(s) ds(断面積の積分)。帽子二つで 2π²ℓ³、長さ L の首で 4πℓ²L なので V = 2π²ℓ³ + 4πℓ²L:体積を決めると首の長さが決まる(形の定理 XIII.4-B で残った唯一の自由度)。接合の断面積 4πℓ² は理論がすでに固定している。一方、体積は時間発展では保たれない(帽子の体積は cos³η に比例)。乗数で時間的に固定すると宇宙定数と同じ形の項になり、静的な帽子は Λ = 3/(4ℓ²)、Ω² = 2ℓ² で存在するが、その Λ では首の式 1/r² = Λ + ℓ²/r⁴ に実の解がない:体積一定は初期データの条件としては自然、力学の法則としては首と両立しない。運動学:ダンベルの全体。作用:EYM + 大域的な条件。力学:体積が首の長さを決める -/
alias XV_19_vol_static_cap := CFT.FER.vol_static_cap

/-- XV.19(ダンベル、部（推論欠落）、旧:完):体積一定の条件:時間対称な切り口で体積 V = ∫A(s) ds(断面積の積分)。帽子二つで 2π²ℓ³、長さ L の首で 4πℓ²L なので V = 2π²ℓ³ + 4πℓ²L:体積を決めると首の長さが決まる(形の定理 XIII.4-B で残った唯一の自由度)。接合の断面積 4πℓ² は理論がすでに固定している。一方、体積は時間発展では保たれない(帽子の体積は cos³η に比例)。乗数で時間的に固定すると宇宙定数と同じ形の項になり、静的な帽子は Λ = 3/(4ℓ²)、Ω² = 2ℓ² で存在するが、その Λ では首の式 1/r² = Λ + ℓ²/r⁴ に実の解がない:体積一定は初期データの条件としては自然、力学の法則としては首と両立しない。運動学:ダンベルの全体。作用:EYM + 大域的な条件。力学:体積が首の長さを決める -/
alias XV_19_vol_no_neck := CFT.FER.vol_no_neck

/-- XV.20(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(1)帽子の上の方程式:質量のない Dirac 場は共形不変で、ℝ × S³ の上の問題になる。S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2(等スピン 1/2、λ = 1/2 が帽子)。λ = 0 で自由なスペクトル ±(n + 3/2)。K = 0 の一重項(ヘッジホッグ)の固有値は 3/2 − 3λ = −(3/2)f で、帽子 f = 0 でちょうど 0:帽子はスファレロンで、フェルミオンのゼロモードをもつ。j = 1/2 では ±√3(演算子の形の導出は標準、外部)。運動学:帽子(ℝ × S³)。作用:Dirac + YM の背景。力学:帽子にゼロモードが一つ -/
alias XV_20_fer_free_plus := CFT.FER.fer_free_plus

/-- XV.20(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(1)帽子の上の方程式:質量のない Dirac 場は共形不変で、ℝ × S³ の上の問題になる。S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2(等スピン 1/2、λ = 1/2 が帽子)。λ = 0 で自由なスペクトル ±(n + 3/2)。K = 0 の一重項(ヘッジホッグ)の固有値は 3/2 − 3λ = −(3/2)f で、帽子 f = 0 でちょうど 0:帽子はスファレロンで、フェルミオンのゼロモードをもつ。j = 1/2 では ±√3(演算子の形の導出は標準、外部)。運動学:帽子(ℝ × S³)。作用:Dirac + YM の背景。力学:帽子にゼロモードが一つ -/
alias XV_20_fer_free_minus := CFT.FER.fer_free_minus

/-- XV.20(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(1)帽子の上の方程式:質量のない Dirac 場は共形不変で、ℝ × S³ の上の問題になる。S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2(等スピン 1/2、λ = 1/2 が帽子)。λ = 0 で自由なスペクトル ±(n + 3/2)。K = 0 の一重項(ヘッジホッグ)の固有値は 3/2 − 3λ = −(3/2)f で、帽子 f = 0 でちょうど 0:帽子はスファレロンで、フェルミオンのゼロモードをもつ。j = 1/2 では ±√3(演算子の形の導出は標準、外部)。運動学:帽子(ℝ × S³)。作用:Dirac + YM の背景。力学:帽子にゼロモードが一つ -/
alias XV_20_fer_hedgehog := CFT.FER.fer_hedgehog

/-- XV.20(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(1)帽子の上の方程式:質量のない Dirac 場は共形不変で、ℝ × S³ の上の問題になる。S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2(等スピン 1/2、λ = 1/2 が帽子)。λ = 0 で自由なスペクトル ±(n + 3/2)。K = 0 の一重項(ヘッジホッグ)の固有値は 3/2 − 3λ = −(3/2)f で、帽子 f = 0 でちょうど 0:帽子はスファレロンで、フェルミオンのゼロモードをもつ。j = 1/2 では ±√3(演算子の形の導出は標準、外部)。運動学:帽子(ℝ × S³)。作用:Dirac + YM の背景。力学:帽子にゼロモードが一つ -/
alias XV_20_fer_hedgehog_zero := CFT.FER.fer_hedgehog_zero

/-- XV.20(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(1)帽子の上の方程式:質量のない Dirac 場は共形不変で、ℝ × S³ の上の問題になる。S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2(等スピン 1/2、λ = 1/2 が帽子)。λ = 0 で自由なスペクトル ±(n + 3/2)。K = 0 の一重項(ヘッジホッグ)の固有値は 3/2 − 3λ = −(3/2)f で、帽子 f = 0 でちょうど 0:帽子はスファレロンで、フェルミオンのゼロモードをもつ。j = 1/2 では ±√3(演算子の形の導出は標準、外部)。運動学:帽子(ℝ × S³)。作用:Dirac + YM の背景。力学:帽子にゼロモードが一つ -/
alias XV_20_fer_triplet := CFT.FER.fer_triplet

/-- XV.20(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(1)帽子の上の方程式:質量のない Dirac 場は共形不変で、ℝ × S³ の上の問題になる。S³ = SU(2) の左不変な枠で D_λ = 2σ·(K + λT) + 3/2(等スピン 1/2、λ = 1/2 が帽子)。λ = 0 で自由なスペクトル ±(n + 3/2)。K = 0 の一重項(ヘッジホッグ)の固有値は 3/2 − 3λ = −(3/2)f で、帽子 f = 0 でちょうど 0:帽子はスファレロンで、フェルミオンのゼロモードをもつ。j = 1/2 では ±√3(演算子の形の導出は標準、外部)。運動学:帽子(ℝ × S³)。作用:Dirac + YM の背景。力学:帽子にゼロモードが一つ -/
alias XV_20_fer_j_half := CFT.FER.fer_j_half

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_susy_factor := CFT.FER.fer_susy_factor

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_cap_partner := CFT.FER.fer_cap_partner

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_tower_d1 := CFT.FER.fer_tower_d1

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_tower_d2 := CFT.FER.fer_tower_d2

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_tower := CFT.FER.fer_tower

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_zero_mode_cap := CFT.FER.fer_zero_mode_cap

/-- XV.21(ダンベル、部（推論欠落）、旧:完(外)):Dirac 場(2)作用への追加と 2 次元への縮約:球対称な部分では、W に依存する質量 m = W/r をもつ 2 次元の Dirac 場になる(縮約の形は外部、規格化は要確認)。共形の枠で帽子は m = cot χ、首は m = 0。(−∂ + m)(∂ + m) = −∂² + m² − m′ で、m = cot χ のとき相方は −∂² − 1(自由):E² = k² − 1、k = 1 がゼロモード ψ = sin χ、k = 2 が ±√3(XV.20 の j = 1/2 と一致)。質量 W/r は赤道で符号を変えるので、ゼロモードは接合の球面に山をもつ(Jackiw–Rebbi 型)。首の上では定数。運動学:帽子・首。作用:Dirac + EYM(縮約)。力学:E² = k² − 1、ゼロモードは接合に局在 -/
alias XV_21_fer_zero_mode_neck := CFT.FER.fer_zero_mode_neck

/-- XV.22(ダンベル、完（連言）の部品、旧:部（推論欠落）、旧:完（単一）/完(外)):Dirac 場(3)首の上のゼロモードと指数:首では W = 0 で、ゲージ場は等スピンの一方向の単極子。等スピン 1/2 の成分は電荷 q = ±1/2 をもち、S² の上の最低の準位は j = q − 1/2 = 0、縮退度 2q = 1(指数 1、Atiyah–Singer、外部)。各成分が AdS₂ の上の質量のない 2 次元のフェルミオンを一つ与え、XV.21 の m = 0 と合う。運動学:首(AdS₂ × S²)。作用:Dirac + YM の背景。力学:指数 1、質量のない 2 次元のフェルミオン -/
alias XV_22_fer_monopole_index := CFT.FER.fer_monopole_index

/-- XV.23(ダンベル、部品完、旧:完（単一）/完):Dirac 場(4)反作用を含む整合性:物質の源を A(r r_uv + r_u r_v + Ω/2 = A)、B(拘束 r_uu − ω_u r_u + B = 0)、D(ω_uv = −2r_uv/r − D)と置くと、保存則 r B_v + B r_v + A_u − ω_u A + r D r_u = 0 が成り立てば拘束は時間発展で保たれる。物質の中身によらない定理で、YM の源はこの保存則をみたす。フェルミオンの源が保存則をみたすことは運動方程式からの一般論(外部)で、成分での確認はしていない。運動学:球対称な EYM + 物質。作用:EH + 物質。力学:保存則があれば拘束は保たれる -/
alias XV_23_fer_constraint_prop := CFT.FER.fer_constraint_prop

/-- XV.23(ダンベル、部品完、旧:完（単一）/完):Dirac 場(4)反作用を含む整合性:物質の源を A(r r_uv + r_u r_v + Ω/2 = A)、B(拘束 r_uu − ω_u r_u + B = 0)、D(ω_uv = −2r_uv/r − D)と置くと、保存則 r B_v + B r_v + A_u − ω_u A + r D r_u = 0 が成り立てば拘束は時間発展で保たれる。物質の中身によらない定理で、YM の源はこの保存則をみたす。フェルミオンの源が保存則をみたすことは運動方程式からの一般論(外部)で、成分での確認はしていない。運動学:球対称な EYM + 物質。作用:EH + 物質。力学:保存則があれば拘束は保たれる -/
alias XV_23_fer_ym_conservation := CFT.FER.fer_ym_conservation

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_unimodular := CFT.GEN.gen_unimodular

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_trace_free := CFT.GEN.gen_trace_free

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_shear := CFT.GEN.gen_shear

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_focusing := CFT.GEN.gen_focusing

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_kn_area := CFT.GEN.gen_kn_area

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_kn_area_ge := CFT.GEN.gen_kn_area_ge

/-- XV.24(ダンベル、部（推論欠落）、旧:完(外)):対称性を仮定しない定式化と、断面の形:2+2 分解 ds² = −2e^f du dv + r² q_AB(…)、det q = det γ。面積を変えない断面の形 q は楕円率 β と向き θ で書け(重力波の二つの偏極)、det q = 1、形の変化率の 2 乗は β̇² + sinh²(2β)θ̇²(形の空間は双曲平面)。拘束には r(β_u² + sinh²(2β)θ_u²) が W_u² と同じ符号で入る(ずれのない場合、Raychaudhuri の式は外部)。丸くない断面で軸に沿って面積が一定の首は回転する場合に存在し(極限 Kerr–Newman、面積 4π(Q² + 2a²) ≥ 4πQ²、等号は a = 0)、軸対称でない断面は剛性の定理で禁じられる(外部)。運動学:一般の計量、回転する首。作用:EH + YM(2+2 分解)。力学:形 (β, θ) は重力波の偏極。丸くない首は回転する首 -/
alias XV_24_gen_kn_round_iff := CFT.GEN.gen_kn_round_iff

/-- XV.25(ダンベル、部（主張が強い）、旧:完):形の変動と体積一定・面積一定:体積の密度の変化率は Λ̇r² + 2Λrṙ = −N(rP_r + ΛP_Λ)(伸縮の生成子 D)。{Λr², D} = 3Λr²、{r², D} = 2r²:体積は D と、面積は P_r/(2r) と対になる。形 (β, θ) は体積にも面積にも現れない。光の方向に面積が一定なら拘束から β_u = 0、sinh(2β)θ_u = 0、W_u = 0:古典的には面積一定は何も動かさない。形の変化率の 2 乗の期待値が正なら面積は縮む向き(零点振動があるかぎり面積は厳密には一定でない)。運動学:ダンベルの全体。作用:EH + YM(正準形式、2+2 分解)。力学:面積一定 = 何も動かない。量子的には保てない -/
alias XV_25_sf_volume_rate := CFT.SF.sf_volume_rate

/-- XV.25(ダンベル、部（主張が強い）、旧:完):形の変動と体積一定・面積一定:体積の密度の変化率は Λ̇r² + 2Λrṙ = −N(rP_r + ΛP_Λ)(伸縮の生成子 D)。{Λr², D} = 3Λr²、{r², D} = 2r²:体積は D と、面積は P_r/(2r) と対になる。形 (β, θ) は体積にも面積にも現れない。光の方向に面積が一定なら拘束から β_u = 0、sinh(2β)θ_u = 0、W_u = 0:古典的には面積一定は何も動かさない。形の変化率の 2 乗の期待値が正なら面積は縮む向き(零点振動があるかぎり面積は厳密には一定でない)。運動学:ダンベルの全体。作用:EH + YM(正準形式、2+2 分解)。力学:面積一定 = 何も動かない。量子的には保てない -/
alias XV_25_sf_weight_volume := CFT.SF.sf_weight_volume

/-- XV.25(ダンベル、部（主張が強い）、旧:完):形の変動と体積一定・面積一定:体積の密度の変化率は Λ̇r² + 2Λrṙ = −N(rP_r + ΛP_Λ)(伸縮の生成子 D)。{Λr², D} = 3Λr²、{r², D} = 2r²:体積は D と、面積は P_r/(2r) と対になる。形 (β, θ) は体積にも面積にも現れない。光の方向に面積が一定なら拘束から β_u = 0、sinh(2β)θ_u = 0、W_u = 0:古典的には面積一定は何も動かさない。形の変化率の 2 乗の期待値が正なら面積は縮む向き(零点振動があるかぎり面積は厳密には一定でない)。運動学:ダンベルの全体。作用:EH + YM(正準形式、2+2 分解)。力学:面積一定 = 何も動かない。量子的には保てない -/
alias XV_25_sf_weight_area := CFT.SF.sf_weight_area

/-- XV.25(ダンベル、部（主張が強い）、旧:完):形の変動と体積一定・面積一定:体積の密度の変化率は Λ̇r² + 2Λrṙ = −N(rP_r + ΛP_Λ)(伸縮の生成子 D)。{Λr², D} = 3Λr²、{r², D} = 2r²:体積は D と、面積は P_r/(2r) と対になる。形 (β, θ) は体積にも面積にも現れない。光の方向に面積が一定なら拘束から β_u = 0、sinh(2β)θ_u = 0、W_u = 0:古典的には面積一定は何も動かさない。形の変化率の 2 乗の期待値が正なら面積は縮む向き(零点振動があるかぎり面積は厳密には一定でない)。運動学:ダンベルの全体。作用:EH + YM(正準形式、2+2 分解)。力学:面積一定 = 何も動かない。量子的には保てない -/
alias XV_25_sf_area_const_rigid := CFT.SF.sf_area_const_rigid

/-- XV.25(ダンベル、部（主張が強い）、旧:完):形の変動と体積一定・面積一定:体積の密度の変化率は Λ̇r² + 2Λrṙ = −N(rP_r + ΛP_Λ)(伸縮の生成子 D)。{Λr², D} = 3Λr²、{r², D} = 2r²:体積は D と、面積は P_r/(2r) と対になる。形 (β, θ) は体積にも面積にも現れない。光の方向に面積が一定なら拘束から β_u = 0、sinh(2β)θ_u = 0、W_u = 0:古典的には面積一定は何も動かさない。形の変化率の 2 乗の期待値が正なら面積は縮む向き(零点振動があるかぎり面積は厳密には一定でない)。運動学:ダンベルの全体。作用:EH + YM(正準形式、2+2 分解)。力学:面積一定 = 何も動かない。量子的には保てない -/
alias XV_25_sf_quantum_focus := CFT.SF.sf_quantum_focus

/-- XV.26(ダンベル、部（主張が強い）、旧:完):垂直に切った断面積がどこでも一定(r = r₀)の時間対称な初期データ:拘束は W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。半径 r₀ は ℓ でなくてもよく、W の折り返しは W² = 1 + r₀/ℓ。r₀ = ℓ では W = 0(首)が不動点で、ほかに孤立した山 W = √2/cosh(x/ℓ) がある。r の時間の 2 階微分の符号を決める量は −2ℓ²W′² ≤ 0:W が軸に沿って変わるところでは面積は縮み始め、一定のままでいられるのは首だけ(周期解の存在は未形式化)。運動学:半径一定の筒。作用:EYM(拘束)。力学:面積一定を保てるのは首だけ -/
alias XV_26_ca_constraint := CFT.CA.ca_constraint

/-- XV.26(ダンベル、部（主張が強い）、旧:完):垂直に切った断面積がどこでも一定(r = r₀)の時間対称な初期データ:拘束は W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。半径 r₀ は ℓ でなくてもよく、W の折り返しは W² = 1 + r₀/ℓ。r₀ = ℓ では W = 0(首)が不動点で、ほかに孤立した山 W = √2/cosh(x/ℓ) がある。r の時間の 2 階微分の符号を決める量は −2ℓ²W′² ≤ 0:W が軸に沿って変わるところでは面積は縮み始め、一定のままでいられるのは首だけ(周期解の存在は未形式化)。運動学:半径一定の筒。作用:EYM(拘束)。力学:面積一定を保てるのは首だけ -/
alias XV_26_ca_turning := CFT.CA.ca_turning

/-- XV.26(ダンベル、部（主張が強い）、旧:完):垂直に切った断面積がどこでも一定(r = r₀)の時間対称な初期データ:拘束は W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。半径 r₀ は ℓ でなくてもよく、W の折り返しは W² = 1 + r₀/ℓ。r₀ = ℓ では W = 0(首)が不動点で、ほかに孤立した山 W = √2/cosh(x/ℓ) がある。r の時間の 2 階微分の符号を決める量は −2ℓ²W′² ≤ 0:W が軸に沿って変わるところでは面積は縮み始め、一定のままでいられるのは首だけ(周期解の存在は未形式化)。運動学:半径一定の筒。作用:EYM(拘束)。力学:面積一定を保てるのは首だけ -/
alias XV_26_ca_neck_fixed := CFT.CA.ca_neck_fixed

/-- XV.26(ダンベル、部（主張が強い）、旧:完):垂直に切った断面積がどこでも一定(r = r₀)の時間対称な初期データ:拘束は W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。半径 r₀ は ℓ でなくてもよく、W の折り返しは W² = 1 + r₀/ℓ。r₀ = ℓ では W = 0(首)が不動点で、ほかに孤立した山 W = √2/cosh(x/ℓ) がある。r の時間の 2 階微分の符号を決める量は −2ℓ²W′² ≤ 0:W が軸に沿って変わるところでは面積は縮み始め、一定のままでいられるのは首だけ(周期解の存在は未形式化)。運動学:半径一定の筒。作用:EYM(拘束)。力学:面積一定を保てるのは首だけ -/
alias XV_26_ca_soliton_deriv := CFT.CA.ca_soliton_deriv

/-- XV.26(ダンベル、部（主張が強い）、旧:完):垂直に切った断面積がどこでも一定(r = r₀)の時間対称な初期データ:拘束は W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。半径 r₀ は ℓ でなくてもよく、W の折り返しは W² = 1 + r₀/ℓ。r₀ = ℓ では W = 0(首)が不動点で、ほかに孤立した山 W = √2/cosh(x/ℓ) がある。r の時間の 2 階微分の符号を決める量は −2ℓ²W′² ≤ 0:W が軸に沿って変わるところでは面積は縮み始め、一定のままでいられるのは首だけ(周期解の存在は未形式化)。運動学:半径一定の筒。作用:EYM(拘束)。力学:面積一定を保てるのは首だけ -/
alias XV_26_ca_soliton := CFT.CA.ca_soliton

/-- XV.26(ダンベル、部（主張が強い）、旧:完):垂直に切った断面積がどこでも一定(r = r₀)の時間対称な初期データ:拘束は W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²)。半径 r₀ は ℓ でなくてもよく、W の折り返しは W² = 1 + r₀/ℓ。r₀ = ℓ では W = 0(首)が不動点で、ほかに孤立した山 W = √2/cosh(x/ℓ) がある。r の時間の 2 階微分の符号を決める量は −2ℓ²W′² ≤ 0:W が軸に沿って変わるところでは面積は縮み始め、一定のままでいられるのは首だけ(周期解の存在は未形式化)。運動学:半径一定の筒。作用:EYM(拘束)。力学:面積一定を保てるのは首だけ -/
alias XV_26_ca_collapse := CFT.CA.ca_collapse

/-- XV.27(ダンベル、部（推論欠落）、旧:完):球対称な EYM–Dirac 系の整合性(成分での確認):共形ゲージで、フェルミオン a(右向き)、b(左向き)、質量 μ = Wν、ν ∝ e^{ω/2}/r。運動方程式 a_v = −iμb、b_u = −iμa。W、r、ω の式に B = 2Re(āb) の項が加わり、拘束に τ/r(τ = ½(a₂a₁_u − a₁a₂_u))が加わる。フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0、τ_v = (μ_uB − μB_u)/4、そしてこの系の源が XV.23 の保存則をみたすこと:Dirac 場を含めても拘束は保たれる。τ の係数はこの整合性から決まる(4 次元からこの 2 次元の作用への縮約は外部)。運動学:球対称な EYM + Dirac。作用:EH + YM + Dirac(縮約)。力学:Dirac 場を入れても拘束は保たれる -/
alias XV_27_sc_number := CFT.SC.sc_number

/-- XV.27(ダンベル、部（推論欠落）、旧:完):球対称な EYM–Dirac 系の整合性(成分での確認):共形ゲージで、フェルミオン a(右向き)、b(左向き)、質量 μ = Wν、ν ∝ e^{ω/2}/r。運動方程式 a_v = −iμb、b_u = −iμa。W、r、ω の式に B = 2Re(āb) の項が加わり、拘束に τ/r(τ = ½(a₂a₁_u − a₁a₂_u))が加わる。フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0、τ_v = (μ_uB − μB_u)/4、そしてこの系の源が XV.23 の保存則をみたすこと:Dirac 場を含めても拘束は保たれる。τ の係数はこの整合性から決まる(4 次元からこの 2 次元の作用への縮約は外部)。運動学:球対称な EYM + Dirac。作用:EH + YM + Dirac(縮約)。力学:Dirac 場を入れても拘束は保たれる -/
alias XV_27_sc_B_u := CFT.SC.sc_B_u

/-- XV.27(ダンベル、部（推論欠落）、旧:完):球対称な EYM–Dirac 系の整合性(成分での確認):共形ゲージで、フェルミオン a(右向き)、b(左向き)、質量 μ = Wν、ν ∝ e^{ω/2}/r。運動方程式 a_v = −iμb、b_u = −iμa。W、r、ω の式に B = 2Re(āb) の項が加わり、拘束に τ/r(τ = ½(a₂a₁_u − a₁a₂_u))が加わる。フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0、τ_v = (μ_uB − μB_u)/4、そしてこの系の源が XV.23 の保存則をみたすこと:Dirac 場を含めても拘束は保たれる。τ の係数はこの整合性から決まる(4 次元からこの 2 次元の作用への縮約は外部)。運動学:球対称な EYM + Dirac。作用:EH + YM + Dirac(縮約)。力学:Dirac 場を入れても拘束は保たれる -/
alias XV_27_sc_tau_v := CFT.SC.sc_tau_v

/-- XV.27(ダンベル、部（推論欠落）、旧:完):球対称な EYM–Dirac 系の整合性(成分での確認):共形ゲージで、フェルミオン a(右向き)、b(左向き)、質量 μ = Wν、ν ∝ e^{ω/2}/r。運動方程式 a_v = −iμb、b_u = −iμa。W、r、ω の式に B = 2Re(āb) の項が加わり、拘束に τ/r(τ = ½(a₂a₁_u − a₁a₂_u))が加わる。フェルミオン数の保存 ∂_v|a|² + ∂_u|b|² = 0、τ_v = (μ_uB − μB_u)/4、そしてこの系の源が XV.23 の保存則をみたすこと:Dirac 場を含めても拘束は保たれる。τ の係数はこの整合性から決まる(4 次元からこの 2 次元の作用への縮約は外部)。運動学:球対称な EYM + Dirac。作用:EH + YM + Dirac(縮約)。力学:Dirac 場を入れても拘束は保たれる -/
alias XV_27_sc_conservation := CFT.SC.sc_conservation

/-- XV.28(ダンベル、部（推論欠落）、旧:完(外)):熱力学(球対称):地平線の近くで r − r₊ = κρ²/2(κ = F′(r₊)/2)と置くと、ユークリッド化した計量 F dτ² + dr²/F は ρ²(κ dτ)² + dρ²。原点で滑らかである条件 κβ = 2π から β = 4π/F′、T = F′/(4π):温度の規則は幾何の条件になる(滑らかさを要請すること自体は外部の原理)。第二法則:見かけの地平線 r_v = 0 の上で、エネルギーの流入 B ≥ 0、r_uv < 0、r_u < 0 なら地平線に沿った半径の変化 (B/r_uv)r_u ≥ 0。第一法則と面積則は XV.17、第三法則(極限で T = 0)は首。運動学:地平線。作用:EH + 物質(球対称)。力学:温度は滑らかさの条件、面積は減らない -/
alias XV_28_sc_cone := CFT.SC.sc_cone

/-- XV.28(ダンベル、部（推論欠落）、旧:完(外)):熱力学(球対称):地平線の近くで r − r₊ = κρ²/2(κ = F′(r₊)/2)と置くと、ユークリッド化した計量 F dτ² + dr²/F は ρ²(κ dτ)² + dρ²。原点で滑らかである条件 κβ = 2π から β = 4π/F′、T = F′/(4π):温度の規則は幾何の条件になる(滑らかさを要請すること自体は外部の原理)。第二法則:見かけの地平線 r_v = 0 の上で、エネルギーの流入 B ≥ 0、r_uv < 0、r_u < 0 なら地平線に沿った半径の変化 (B/r_uv)r_u ≥ 0。第一法則と面積則は XV.17、第三法則(極限で T = 0)は首。運動学:地平線。作用:EH + 物質(球対称)。力学:温度は滑らかさの条件、面積は減らない -/
alias XV_28_sc_cone_flat := CFT.SC.sc_cone_flat

/-- XV.28(ダンベル、部（推論欠落）、旧:完(外)):熱力学(球対称):地平線の近くで r − r₊ = κρ²/2(κ = F′(r₊)/2)と置くと、ユークリッド化した計量 F dτ² + dr²/F は ρ²(κ dτ)² + dρ²。原点で滑らかである条件 κβ = 2π から β = 4π/F′、T = F′/(4π):温度の規則は幾何の条件になる(滑らかさを要請すること自体は外部の原理)。第二法則:見かけの地平線 r_v = 0 の上で、エネルギーの流入 B ≥ 0、r_uv < 0、r_u < 0 なら地平線に沿った半径の変化 (B/r_uv)r_u ≥ 0。第一法則と面積則は XV.17、第三法則(極限で T = 0)は首。運動学:地平線。作用:EH + 物質(球対称)。力学:温度は滑らかさの条件、面積は減らない -/
alias XV_28_sc_temperature := CFT.SC.sc_temperature

/-- XV.28(ダンベル、部（推論欠落）、旧:完(外)):熱力学(球対称):地平線の近くで r − r₊ = κρ²/2(κ = F′(r₊)/2)と置くと、ユークリッド化した計量 F dτ² + dr²/F は ρ²(κ dτ)² + dρ²。原点で滑らかである条件 κβ = 2π から β = 4π/F′、T = F′/(4π):温度の規則は幾何の条件になる(滑らかさを要請すること自体は外部の原理)。第二法則:見かけの地平線 r_v = 0 の上で、エネルギーの流入 B ≥ 0、r_uv < 0、r_u < 0 なら地平線に沿った半径の変化 (B/r_uv)r_u ≥ 0。第一法則と面積則は XV.17、第三法則(極限で T = 0)は首。運動学:地平線。作用:EH + 物質(球対称)。力学:温度は滑らかさの条件、面積は減らない -/
alias XV_28_sc_second_law := CFT.SC.sc_second_law

/-- XV.29(ダンベル、完（連言）の部品、旧:完（単一）/完):球対称な理論の入口のモジュール CFT.SphericalTheory:作用、正準形式、量子の方程式、有名な方程式、Dirac 場、熱力学、ダンベルの形と接合に関するモジュールを一つにまとめて読み込む。三つの運動方程式を一つの定理に束ねた。運動学:球対称な EYM–Dirac の全体。作用:—。力学:一つの入口から読める -/
alias XV_29_spherical_field_equations := CFT.Spherical.spherical_field_equations

-- XV.10(ダンベル、未着手):量子重力の本体:YM の背景ではテンソルのモードがゲージ場のテンソルのモードと混ざる(非等方な応力)。その結合と、線形を超えた量子化。運動学:一般の計量。作用:EH + YM。力学:—(Lean の定理なし:外部定理の引用または未着手)


/-! ## 組立て定理の代表 alias（判定は docs/CLAIM_STATUS_JA.md と同じ） -/

/-- IX.1(完（単一）):代表定理 `CFT.SmoothBridge.first_variation_smooth`。ℝ⁵ 上の C^∞ 関数で、変分はパラメータ方向の偏微分として実現する実関数版 -/
alias IX_1_first_variation_smooth := CFT.SmoothBridge.first_variation_smooth

/-- IX.6(完（単一）):代表定理 `CFT.SmoothBridge.stress_conserved_smooth`。ℝ⁴ 上の C^∞ 関数の実関数版。源のない Maxwell の式のもとでの保存 -/
alias IX_6_stress_conserved_smooth := CFT.SmoothBridge.stress_conserved_smooth

/-- VI.3(完（単一）):代表定理 `CFT.SmoothBridge.static_S3_YM_impossible_smooth`。留保:計量成分から Christoffel 記号・Ricci 成分への同定は型の入力として明示する。開集合上の C^∞ 関数の環で述べる -/
alias VI_3_static_S3_YM_impossible_smooth := CFT.SmoothBridge.static_S3_YM_impossible_smooth

/-- I.1(完（連言）):代表定理 `CFT.QuaternionConventions.quaternion_conventions_and_norm_mul`。規約の列挙とノルムの乗法性の連言 -/
alias I_1_quaternion_conventions_and_norm_mul := CFT.QuaternionConventions.quaternion_conventions_and_norm_mul

/-- IX.3(完（連言）):代表定理 `CFT.BianchiFaradayCharge.bianchi_faraday_charge_conservation`。留保:抽象的な導分体の上の定理であり、実関数の偏微分への橋は未実施 -/
alias IX_3_bianchi_faraday_charge_conservation := CFT.BianchiFaradayCharge.bianchi_faraday_charge_conservation

/-- IX.13(完（連言）):代表定理 `CFT.ThermoAssembly.ground_entropy_from_area_law`。留保:鞍点近似 Z ≈ e^{-I} は定義（入力）。2GM = ℓ の同定のもとで S₀ = πℓ²/G = 4π²/g² -/
alias IX_13_ground_entropy_from_area_law := CFT.ThermoAssembly.ground_entropy_from_area_law

/-- IX.13(完（連言）):代表定理 `CFT.ThermoAssembly.ground_entropy_nonempty`。留保:鞍点近似 Z ≈ e^{-I} は定義（入力）。2GM = ℓ の同定のもとで S₀ = πℓ²/G = 4π²/g² -/
alias IX_13_ground_entropy_nonempty := CFT.ThermoAssembly.ground_entropy_nonempty

/-- IX.21(完（連言）):代表定理 `CFT.ThermoAssembly.hawking_temperature_conical`。留保:円錐の特異点がない周期を温度と読む同定のもと。RN の温度と極限での T = 0 を含む -/
alias IX_21_hawking_temperature_conical := CFT.ThermoAssembly.hawking_temperature_conical

/-- IX.21(完（連言）):代表定理 `CFT.ThermoAssembly.rn_hawking_temperature`。留保:円錐の特異点がない周期を温度と読む同定のもと。RN の温度と極限での T = 0 を含む -/
alias IX_21_rn_hawking_temperature := CFT.ThermoAssembly.rn_hawking_temperature

/-- IX.21(完（連言）):代表定理 `CFT.ThermoAssembly.rn_extremal_temperature_zero`。留保:円錐の特異点がない周期を温度と読む同定のもと。RN の温度と極限での T = 0 を含む -/
alias IX_21_rn_extremal_temperature_zero := CFT.ThermoAssembly.rn_extremal_temperature_zero

/-- IX.24(完（連言）):代表定理 `CFT.ThermoAssembly.magnetic_euclidean_action`。留保:G = 1。磁場の F² の同定と 4 次元積分の組立ては入力として明示する -/
alias IX_24_magnetic_euclidean_action := CFT.ThermoAssembly.magnetic_euclidean_action

/-- XII.6(完（連言）):代表定理 `CFT.CapNeckAssembly.xii6_cap_testB_all_scales`。留保:帽子と首の厳密解の範囲。首は源の項 W(1 − W²) が消えることまでで、一般の時間発展で同定が保たれることは含まない -/
alias XII_6_xii6_cap_testB_all_scales := CFT.CapNeckAssembly.xii6_cap_testB_all_scales

/-- XII.6(完（連言）):代表定理 `CFT.CapNeckAssembly.xii6_neck_testB`。留保:帽子と首の厳密解の範囲。首は源の項 W(1 − W²) が消えることまでで、一般の時間発展で同定が保たれることは含まない -/
alias XII_6_xii6_neck_testB := CFT.CapNeckAssembly.xii6_neck_testB

/-- XIII.4-A(完（連言）):代表定理 `CFT.CapNeckAssembly.xiii4A_full`。留保:球対称・磁気的で W = r′ の類の中でのつなぎ方の一意性。ヌルの前線の上での跳びの値は入力として明示する -/
alias XIII_4_A_xiii4A_full := CFT.CapNeckAssembly.xiii4A_full

/-- XIII.7(完（連言）):代表定理 `CFT.SemiclassicalThroat.semiclassical_quantization`。留保:準位の形（拘束 3π²/g² = n + ½）は入力。そこから ℓ²/G と α の式を導く -/
alias XIII_7_semiclassical_quantization := CFT.SemiclassicalThroat.semiclassical_quantization

/-- XIV.5(完（連言）):代表定理 `CFT.SemiclassicalThroat.throat_bf_oscillation`。留保:有効質量 −1 への同定は入力。モード方程式、BF 下限の破れ、節の無限列を含む -/
alias XIV_5_throat_bf_oscillation := CFT.SemiclassicalThroat.throat_bf_oscillation

/-- XIV.5(完（連言）):代表定理 `CFT.SemiclassicalThroat.throat_mode_antiperiodic`。留保:有効質量 −1 への同定は入力。モード方程式、BF 下限の破れ、節の無限列を含む -/
alias XIV_5_throat_mode_antiperiodic := CFT.SemiclassicalThroat.throat_mode_antiperiodic

/-- XIV.5(完（連言）):代表定理 `CFT.SemiclassicalThroat.throat_mode_zeros`。留保:有効質量 −1 への同定は入力。モード方程式、BF 下限の破れ、節の無限列を含む -/
alias XIV_5_throat_mode_zeros := CFT.SemiclassicalThroat.throat_mode_zeros

/-- XV.3(完（連言）):代表定理 `CFT.SemiclassicalThroat.periodic_antipodal`。留保:両極での正則性を仮定として明示する。周期性と対蹠性を述べる -/
alias XV_3_periodic_antipodal := CFT.SemiclassicalThroat.periodic_antipodal

/-- V.4(部品完):代表定理 `CFT.GaussMass.sin_sq_chi_eq_two_Gm_div_r`。留保:cos χ = r′ の同定と Misner–Sharp 質量の定義が仮定。主張全体を述べる単一の組立て定理はない -/
alias V_4_sin_sq_chi_eq_two_Gm_div_r := CFT.GaussMass.sin_sq_chi_eq_two_Gm_div_r

/-- X.3(部品完):代表定理 `CFT.GaugeConnection.curvature_gaugeTransform`。留保:接続と曲率の同定は定義として採用する。滑らかな行列値関数の版を含む -/
alias X_3_curvature_gaugeTransform := CFT.GaugeConnection.curvature_gaugeTransform

/-- X.3(部品完):代表定理 `CFT.GaugeConnection.curvature_gaugeTransform_smooth`。留保:接続と曲率の同定は定義として採用する。滑らかな行列値関数の版を含む -/
alias X_3_curvature_gaugeTransform_smooth := CFT.GaugeConnection.curvature_gaugeTransform_smooth

/-- XIII.4-C(部品完):代表定理 `CFT.WeylMass.weyl_eq_three_N_div_r_sq_and_flat_iff`。留保:Weyl 不変量の同定は型の外の入力。共形平坦との同値までを示す -/
alias XIII_4_C_weyl_eq_three_N_div_r_sq_and_flat_iff := CFT.WeylMass.weyl_eq_three_N_div_r_sq_and_flat_iff

/-- XV.1(部品完):代表定理 `CFT.ConformalEHDensity.eh_density_conformal_frame`。留保:スカラー曲率の共形変換公式が入力 -/
alias XV_1_eh_density_conformal_frame := CFT.ConformalEHDensity.eh_density_conformal_frame

/-- IX.16(部品完):代表定理 `CFT.SmoothBridge.fluid_energy_smooth`。ℝ⁴ 上の C^∞ 関数の実関数版。留保:保存則の成分形は入力として明示し、単一の組立て定理はない -/
alias IX_16_fluid_energy_smooth := CFT.SmoothBridge.fluid_energy_smooth

/-- IX.16(部品完):代表定理 `CFT.SmoothBridge.fluid_euler_smooth`。ℝ⁴ 上の C^∞ 関数の実関数版。留保:保存則の成分形は入力として明示し、単一の組立て定理はない -/
alias IX_16_fluid_euler_smooth := CFT.SmoothBridge.fluid_euler_smooth

/-- III.5(部品完):代表定理 `CFT.SchwarzschildCurvature.schwarzschild_not_condition_I`。留保:静的球対称計量の断面曲率の公式が入力 -/
alias III_5_schwarzschild_not_condition_I := CFT.SchwarzschildCurvature.schwarzschild_not_condition_I

/-- IX.22(部品完):代表定理 `CFT.EuclideanNeck.euclidean_neck_gauss_curvature`。留保:接続 1 形式の形は定義として入れる。Gauss 曲率 K = −f″/f の成分計算と首への代入まで -/
alias IX_22_euclidean_neck_gauss_curvature := CFT.EuclideanNeck.euclidean_neck_gauss_curvature

/-- IX.25(部品完):代表定理 `CFT.TolmanEhrenfest.neck_tolman_temperature_of_conservation`。留保:保存則の成分形（Christoffel 記号による展開）が仮定 -/
alias IX_25_neck_tolman_temperature_of_conservation := CFT.TolmanEhrenfest.neck_tolman_temperature_of_conservation

/-- X.11-B(部品完):代表定理 `CFT.UniformYM.sphaleron_linearization_coefficient`。留保:一様場の方程式 f″ = 2f(1 − f²) の導出は入力。線形化の係数と成長する解まで -/
alias X_11_B_sphaleron_linearization_coefficient := CFT.UniformYM.sphaleron_linearization_coefficient

/-- X.11-B(部品完):代表定理 `CFT.UniformYM.sphaleron_linearized_solution`。留保:一様場の方程式 f″ = 2f(1 − f²) の導出は入力。線形化の係数と成長する解まで -/
alias X_11_B_sphaleron_linearized_solution := CFT.UniformYM.sphaleron_linearized_solution

/-- XV.2(部品完):代表定理 `CFT.AreaRadius.radius_wave_of_omega`。留保:トレースの方程式 Ω″ = −Ω が仮定 -/
alias XV_2_radius_wave_of_omega := CFT.AreaRadius.radius_wave_of_omega

/-- XV.2(部品完):代表定理 `CFT.AreaRadius.cap_radius_wave`。留保:トレースの方程式 Ω″ = −Ω が仮定 -/
alias XV_2_cap_radius_wave := CFT.AreaRadius.cap_radius_wave

/-- XV.18(部品完):代表定理 `CFT.S3Partition.partition_function_tsum`。留保:モードのエネルギーと縮退度 2(m² − 1) の同定が入力。級数の和の閉じた式まで -/
alias XV_18_partition_function_tsum := CFT.S3Partition.partition_function_tsum

/-- X.8(部品完):代表定理 `CFT.ClaimAssemblyX.closed_density_total_zero`。留保:ハミルトン拘束と Misner–Sharp 質量の微分の形が入力 -/
alias X_8_closed_density_total_zero := CFT.ClaimAssemblyX.closed_density_total_zero

/-- X.8(部品完):代表定理 `CFT.ClaimAssemblyX.cap_equator_eq_neck_mass`。留保:ハミルトン拘束と Misner–Sharp 質量の微分の形が入力 -/
alias X_8_cap_equator_eq_neck_mass := CFT.ClaimAssemblyX.cap_equator_eq_neck_mass

/-- XIII.1(部品完):代表定理 `CFT.CapNeckAssembly.xiii1_cap_neck_same_box`。留保:共形変換の公式と YM の共形不変性の同定が入力 -/
alias XIII_1_xiii1_cap_neck_same_box := CFT.CapNeckAssembly.xiii1_cap_neck_same_box

/-- XIII.1(部品完):代表定理 `CFT.CapNeckAssembly.xiii1_neck_static_and_radius`。留保:共形変換の公式と YM の共形不変性の同定が入力 -/
alias XIII_1_xiii1_neck_static_and_radius := CFT.CapNeckAssembly.xiii1_neck_static_and_radius

/-- XIII.3(部品完):代表定理 `CFT.CapNeckAssembly.xiii3_cap_iff_neck`。留保:Einstein の ηη 成分の式が入力。帽子と首の一致が互いに同値であることまで -/
alias XIII_3_xiii3_cap_iff_neck := CFT.CapNeckAssembly.xiii3_cap_iff_neck

/-- XIII.6(部品完):代表定理 `CFT.CapNeckAssembly.xiii6_minisuperspace_general`。留保:一様な Ω の作用の形が入力 -/
alias XIII_6_xiii6_minisuperspace_general := CFT.CapNeckAssembly.xiii6_minisuperspace_general

/-- XIII.6(部品完):代表定理 `CFT.CapNeckAssembly.xiii6_energy_nonpos`。留保:一様な Ω の作用の形が入力 -/
alias XIII_6_xiii6_energy_nonpos := CFT.CapNeckAssembly.xiii6_energy_nonpos

/-- XV.5(部品完):代表定理 `CFT.ClaimAssemblyXV.xv5_invariant_regular_zero`。留保:不変性の点ごとの微分の消滅が入力。極まで正則なら恒等的に 0 であることまで -/
alias XV_5_xv5_invariant_regular_zero := CFT.ClaimAssemblyXV.xv5_invariant_regular_zero

/-- XV.7(部品完):代表定理 `CFT.ClaimAssemblyXV.xv7_neck_unique_and_invariant`。留保:不変性の点ごとの微分の消滅が入力。首の形の一意性と不変性まで -/
alias XV_7_xv7_neck_unique_and_invariant := CFT.ClaimAssemblyXV.xv7_neck_unique_and_invariant

/-- XV.9:旧い部品 `CFT.ClaimAssemblyXV.xv9_graviton_mode`。すべての時刻で a ≠ 0 と a″ = −a を同時に仮定していて、みたす a がない。見出しは `XV_9_graviton_headline` -/
alias XV_9_xv9_graviton_mode := CFT.ClaimAssemblyXV.xv9_graviton_mode

/-- XI.6(部（推論欠落）):代表定理 `CFT.XI6Lambda.xi6_phase_in_temperature`。留保:FとTの式の導出と実効宇宙定数の同定が入力 -/
alias XI_6_xi6_phase_in_temperature := CFT.XI6Lambda.xi6_phase_in_temperature

/-- XII.3(完（連言）):部品 `CFT.SelfDualCapAssembly.xii3_cap_selfdual_headline`。見出しの定理は `CFT.SelfDual4.xii3_headline` -/
alias XII_3_xii3_cap_selfdual_headline := CFT.SelfDualCapAssembly.xii3_cap_selfdual_headline

/-- XII.4(部（推論欠落）):代表定理 `CFT.XII4NeckAssembly.xii4_neck_rotation_boost_complete`。留保:首の計量の形と曲率・密度の式が入力 -/
alias XII_4_xii4_neck_rotation_boost_complete := CFT.XII4NeckAssembly.xii4_neck_rotation_boost_complete

/-- XV.12(部（推論欠落）):代表定理 `CFT.XV12CanonicalMass.xv12_constraints_iff_mass_eq_and_momentum`。留保:正準形式の導出と拘束の代数が入力 -/
alias XV_12_xv12_constraints_iff_mass_eq_and_momentum := CFT.XV12CanonicalMass.xv12_constraints_iff_mass_eq_and_momentum

/-- XV.15(部（推論欠落）):代表定理 `CFT.XV15Assembly.xv15_slice_mass_const_F`。留保:微分のジェットの式と計量関数への同定が入力 -/
alias XV_15_xv15_slice_mass_const_F := CFT.XV15Assembly.xv15_slice_mass_const_F

/-- XV.16(部（推論欠落）):代表定理 `CFT.JTNeck.xv16_jt_neck_assembly`。留保:密度への縮約と積分の形・Gauss–Bonnetの同定が入力 -/
alias XV_16_xv16_jt_neck_assembly := CFT.JTNeck.xv16_jt_neck_assembly

/-- VI.6:旧い部品 `CFT.PhysInnerUniqueness.physical_inner_product_uniqueness_assembly`（分類定理を仮定に置いた形）。見出しは `VI_6_headline` -/
alias VI_6_physical_inner_product_uniqueness_assembly := CFT.PhysInnerUniqueness.physical_inner_product_uniqueness_assembly

/-- X.3(部品完):代表定理 `CFT.GaugeConnectionSU2LC.gauge_field_connection_su2_levi_civita`。留保:ρの像の全射性と計量同定が入力 -/
alias X_3_gauge_field_connection_su2_levi_civita := CFT.GaugeConnectionSU2LC.gauge_field_connection_su2_levi_civita

/-- XIII.4-B:旧い部品 `CFT.DumbbellC1Seq.dumbbell_c1_infinite_sequence_assembly`（列として並んだ場合の必要条件）。見出しは `XIII_4B_shape_headline` -/
alias XIII_4B_dumbbell_c1_infinite_sequence_assembly := CFT.DumbbellC1Seq.dumbbell_c1_infinite_sequence_assembly

/-- XV.1(部品完):代表定理 `CFT.ConformalFreeField.conformal_frame_separation`。留保:スカラー曲率の共形変換公式とYM密度の同定が入力 -/
alias XV_1_conformal_frame_separation := CFT.ConformalFreeField.conformal_frame_separation

/-- XV.6(完（連言）):部品 `CFT.ConformalKilling.conformal_killing_ansatz_necessity_assembly`。見出しの定理は `CFT.Residual.xv6_headline` -/
alias XV_6_conformal_killing_ansatz_necessity_assembly := CFT.ConformalKilling.conformal_killing_ansatz_necessity_assembly

/-- XV.17(部品完):代表定理 `CFT.XV17Assembly.xv17_first_law_deriv_assembly`。留保:周期の規則から温度が出ることと同定が型外 -/
alias XV_17_xv17_first_law_deriv_assembly := CFT.XV17Assembly.xv17_first_law_deriv_assembly

/-- XV.19(完（連言）):代表定理 `CFT.XV19Assembly.xv19_volume_headline_assembly`。留保:断面積・乗数の同定とcos³η比例の導出は仮定として型に明示 -/
alias XV_19_xv19_volume_headline_assembly := CFT.XV19Assembly.xv19_volume_headline_assembly

/-- XV.24(部品完):代表定理 `CFT.XV24Assembly.xv24_shape_parametrization_shear_trace`。留保:2+2分解と回転する首の存在・剛性が型外 -/
alias XV_24_xv24_shape_parametrization_shear_trace := CFT.XV24Assembly.xv24_shape_parametrization_shear_trace

/-- XV.28(部品完):代表定理 `CFT.XV28Assembly.xv28_thermodynamics_assembly`。留保:ユークリッド化した計量との同定と滑らかさの要請が型外 -/
alias XV_28_xv28_thermodynamics_assembly := CFT.XV28Assembly.xv28_thermodynamics_assembly

/-- III.1(部品完):代表定理 `CFT.IsraelWeakAssembly.timelike_obstructions_identified`。留保:法線応力と Tnn 値の同定の導出が型外 -/
alias III_1_timelike_obstructions_identified := CFT.IsraelWeakAssembly.timelike_obstructions_identified

/-- III.9(部品完):代表定理 `CFT.IsraelWeakAssembly.slice_dumbbell_weak_shellfree`。留保:δ 係数同定の導出と分類の単一連言が型外 -/
alias III_9_slice_dumbbell_weak_shellfree := CFT.IsraelWeakAssembly.slice_dumbbell_weak_shellfree

/-- VII.7(部（推論欠落）):代表定理 `CFT.DiracEigenId.vii7_integer_charge_of_identification`。留保:作用素の同定・m の量子化・完全性が型外 -/
alias VII_7_vii7_integer_charge_of_identification := CFT.DiracEigenId.vii7_integer_charge_of_identification

/-- IX.27(部（推論欠落）):代表定理 `CFT.LiftingSteps.juttner_integral_to_maxwell`。留保:規格化分布への同定が型外 -/
alias IX_27_juttner_integral_to_maxwell := CFT.LiftingSteps.juttner_integral_to_maxwell

/-- XIV.8(部（推論欠落）):代表定理 `CFT.LiftingSteps.no_superposition_open`。留保:場の方程式からの関係式導出が型外 -/
alias XIV_8_no_superposition_open := CFT.LiftingSteps.no_superposition_open

/-- XV.20(部（推論欠落）):代表定理 `CFT.DiracEigenId.xv20_hedgehog_of_identification`。留保:分解の完全性と重複度が型外 -/
alias XV_20_xv20_hedgehog_of_identification := CFT.DiracEigenId.xv20_hedgehog_of_identification

/-- IX.25(部品完):代表定理 `CFT.TolmanEhrenfest.neck_tolman_existence_uniqueness`。留保:成分表示と実際の共変発散の同定が型外 -/
alias IX_25_neck_tolman_existence_uniqueness := CFT.TolmanEhrenfest.neck_tolman_existence_uniqueness

/-- X.11-B(部品完):代表定理 `CFT.UniformYM.sphaleron_linearization_assembly`。留保:一様場の方程式自体の導出と非線形不安定性が型外 -/
alias X_11B_sphaleron_linearization_assembly := CFT.UniformYM.sphaleron_linearization_assembly

/-- XV.2(部品完):代表定理 `CFT.AreaRadiusTrace.trace_solution_radius_wave`。留保:トレース方程式の Einstein 方程式からの導出と一般の Ω(η,χ) の形が型外 -/
alias XV_2_trace_solution_radius_wave := CFT.AreaRadiusTrace.trace_solution_radius_wave

/-- IV.12(部品完):代表定理 `CFT.HjWkbFunction.hj_wkb_wdw_function`。留保:関係式をみたす σ の存在と作用素の順序付けが型外 -/
alias IV_12_hj_wkb_wdw_function := CFT.HjWkbFunction.hj_wkb_wdw_function

/-- XV.1(部品完):代表定理 `CFT.ConformalScalarCurvature.eh_density_conformal_frame_derived`。留保:ジェット値と実際の偏微分の同定、YM 密度の同定が型外 -/
alias XV_1_eh_density_conformal_frame_derived := CFT.ConformalScalarCurvature.eh_density_conformal_frame_derived

/-- III.5(部品完):代表定理 `CFT.SchwarzschildSectionalDerivation.schwarzschild_sectional_derived`。留保:条件 (I) を空間断面の量で読む同定が型外 -/
alias III_5_schwarzschild_sectional_derived := CFT.SchwarzschildSectionalDerivation.schwarzschild_sectional_derived

/-- IX.0(部（推論欠落）):代表定理 `CFT.ReducedVariationConverse.alpha_imp_three_faces`。留保:変分の豊富さの実関数での実現と縮約作用の同定が型外 -/
alias IX_0_alpha_imp_three_faces := CFT.ReducedVariationConverse.alpha_imp_three_faces

/-- X.11(部（推論欠落）):代表定理 `CFT.CapLinearGauge.cap_linear_classification`。留保:線形化方程式の導出と切り口の形への帰着が型外 -/
alias X_11_cap_linear_classification := CFT.CapLinearGauge.cap_linear_classification

/-- X.12(部（推論欠落）):代表定理 `CFT.TwistZeroModeAssembly.zero_mode_unique_both_signs`。留保:4次元系からの縮約の同定と帽子ごとの数え上げが型外 -/
alias X_12_zero_mode_unique_both_signs := CFT.TwistZeroModeAssembly.zero_mode_unique_both_signs

/-- XV.21(部（推論欠落）):代表定理 `CFT.CapDiracPartner.cap_zero_mode_and_tower`。留保:球対称 Dirac 場からの縮約と規格化の同定が型外 -/
alias XV_21_cap_zero_mode_and_tower := CFT.CapDiracPartner.cap_zero_mode_and_tower

/-- II.5:旧い部品 `CFT.Cartan.SecondStageRank12Near.rank12_near`（一点の近傍での単射性）。見出しは `II_5_headline` -/
alias II_5_rank12_near := CFT.Cartan.SecondStageRank12Near.rank12_near

/-- V.1(部（推論欠落）):代表定理 `CFT.ConformalWignerGauge.conformal_correspondence_assembly`。留保:共形共変性の同定と接続の大域的同定が型外 -/
alias V_1_conformal_correspondence_assembly := CFT.ConformalWignerGauge.conformal_correspondence_assembly

/-- VII.1(部（推論欠落）):代表定理 `CFT.MagneticWinding.magnetic_charge_from_winding`。留保:巻き数と磁荷の同定と束の大域的構成が型外 -/
alias VII_1_magnetic_charge_from_winding := CFT.MagneticWinding.magnetic_charge_from_winding

/-- VIII.3(部品完):代表定理 `CFT.EntropyFunctionCritical.entropy_critical_iff_attractor`。留保:臨界点と運動方程式の同値、臨界値と Wald エントロピーの同定が型外 -/
alias VIII_3_entropy_critical_iff_attractor := CFT.EntropyFunctionCritical.entropy_critical_iff_attractor

/-- X.8(部品完):代表定理 `CFT.ClosedSliceMass.closed_dumbbell_total_energy_zero`。留保:³R の表示と拘束そのもの、Misner–Sharp 質量の定義の構成が型外 -/
alias X_8_closed_dumbbell_total_energy_zero := CFT.ClosedSliceMass.closed_dumbbell_total_energy_zero

/-- XIII.1(部品完):代表定理 `CFT.CapNeckBridge.xiii1_cap_neck_scalar_flat`。留保:共形変換公式の導出と YM 応力の跡ゼロの同定が型外 -/
alias XIII_1_cap_neck_scalar_flat := CFT.CapNeckBridge.xiii1_cap_neck_scalar_flat

/-- XIII.3(部品完):代表定理 `CFT.CapNeckBridge.xiii3_eta_all_points_iff`。留保:Einstein の ηη 成分の式と YM 密度の値の導出が型外 -/
alias XIII_3_eta_all_points_iff := CFT.CapNeckBridge.xiii3_eta_all_points_iff

/-- XV.5(部品完):代表定理 `CFT.NeckInvariant.invariant_regular_omega_eq_zero`。留保:生成子の作用の表示が計量・YM 場のゲージ作用から出ることと球対称アンザッツが型外 -/
alias XV_5_invariant_regular_omega_eq_zero := CFT.NeckInvariant.invariant_regular_omega_eq_zero

/-- XV.7(部品完):代表定理 `CFT.NeckInvariant.invariant_omega_eq_neck`。留保:W=0 と a=ℓ は不変性では決まらず場の方程式側の選択が型外、有限の流れと AdS₂ 等長変換の同定も型外 -/
alias XV_7_invariant_omega_eq_neck := CFT.NeckInvariant.invariant_omega_eq_neck

/-- XV.9:旧い部品 `CFT.XV9Graviton.xv9_graviton_general_solution`。すべての時刻で a ≠ 0 と a″ = −a を同時に仮定していて、みたす a がない。見出しは `XV_9_graviton_headline` -/
alias XV_9_graviton_general_solution := CFT.XV9Graviton.xv9_graviton_general_solution

/-- IX.10(部（推論欠落）):代表定理 `CFT.IX10Reduction.spherical_reduction_density_phi`。留保:密度が角度によらない量×sinθ の形であることの導出、全微分を境界項として落とす境界条件が型外。**2026-12-26 差し替え**：微分作用素が実数の上に作用する形で、首の関数にあてはめられない。一般の体の上の定理は次の別名 -/
alias IX_10_spherical_reduction_density_phi := CFT.IX10Reduction.spherical_reduction_density_phi

/-- IX.10(完（連言）):密度の恒等式を一般の体の上で述べた代表定理 -/
alias IX_10_spherical_reduction_density_field := CFT.SphericalReductionField.spherical_reduction_density_field

/-- IX.14:旧い組立て（log Z の形と接合の式を入力とした版）。見出しは `IX_14_headline` -/
alias IX_14_long_neck_schwarzian_assembly := CFT.LongNeckSchwarzian.long_neck_schwarzian_assembly

/-- IX.33(部（推論欠落）):代表定理 `CFT.MagneticCanonical.ix33_canonical_and_condensation`。留保:鞍点支配、Landau 関数の同定、凝縮の力学が型外 -/
alias IX_33_canonical_and_condensation := CFT.MagneticCanonical.ix33_canonical_and_condensation

/-- IX.34:旧い部品（球座標・軸対称の写像の次数）。見出しは `IX_34_headline` -/
alias IX_34_hedgehog_winding_degree := CFT.NoetherWkbDegree.hedgehog_winding_degree

/-- X.1(部品完):代表定理 `CFT.NoetherWkbDegree.noether_charge_constant`。留保:対称性条件を作用・ラグランジアンの不変性から導く段と p=∂L/∂q̇ の同定が型外 -/
alias X_1_noether_charge_constant := CFT.NoetherWkbDegree.noether_charge_constant

/-- X.2(完（連言）):部品 `CFT.NoetherWkbDegree.neck_wavefront_wkb_data`。見出しを述べる定理は `CFT.NeckOptics.x2_full` -/
alias X_2_neck_wavefront_wkb_data := CFT.NoetherWkbDegree.neck_wavefront_wkb_data

/-- X.6(完（連言）):接合の例の一つ `CFT.NonemptyYamabeNeck.nonempty_color_explicit_witness`。全体の対応表は `docs/NONEMPTY_COVERAGE_JA.md`、入口は `CFT.Unification.NonemptyHeadlines` -/
alias X_6_nonempty_color_explicit_witness := CFT.NonemptyYamabeNeck.nonempty_color_explicit_witness

/-- X.10-B(完（連言）):形の揺らぎの二次の項の部品。見出しを述べる定理は `CFT.SphereVar.x10b_curvature_headline`・`x10b_curvature_S9` -/
alias X_10_B_yamabe_nat_degree_classification := CFT.NonemptyYamabeNeck.yamabe_nat_degree_classification

/-- X.13(部（推論欠落）):代表定理 `CFT.NonemptyYamabeNeck.neck_temperature_of_dilaton`。留保:温度と表面重力の関係、Killing ベクトルの構成、lapse の同定が型外。**2026-12-26 差し替え**：A² + B² − C² < 0 の枝が空。`CFT.NeckKillingSigns.neck_killing_signs` に差し替えた -/
alias X_13_neck_temperature_of_dilaton := CFT.NonemptyYamabeNeck.neck_temperature_of_dilaton

/-- XI.5(部（推論欠落）):代表定理 `CFT.DyonHiggsQuantization.xi5_dyon_neck_assembly`。留保:有効ポテンシャル表示の導出、E·B の係数同定とアノマリー式、電場による有効質量ずれの公式が型外 -/
alias XI_5_xi5_dyon_neck_assembly := CFT.DyonHiggsQuantization.xi5_dyon_neck_assembly

/-- XI.7(部（推論欠落）):代表定理 `CFT.DyonHiggsQuantization.xi7_higgs_cap_neck_assembly`。留保:場の方程式の導出、首が重力込み厳密解であること、ポテンシャルの宇宙定数としての同定が型外 -/
alias XI_7_xi7_higgs_cap_neck_assembly := CFT.DyonHiggsQuantization.xi7_higgs_cap_neck_assembly

/-- XV.8（完（連言））の部品：縮約した密度とゲージの数え方。代表定理は `CFT.CapPhase.xv8_local`・`CFT.UniformStates.uniform_states` -/
alias XV_8_xv8_reduced_gauge_assembly := CFT.DyonHiggsQuantization.xv8_reduced_gauge_assembly

/-- XV.10-T:旧い部品 `CFT.MixingLevelEndpoint.mixing_selection_assembly`（表現の分解と結合の消滅を入力とする）。見出しは `XV_10_T_mixing_headline` -/
alias XV_10_T_mixing_selection_assembly := CFT.MixingLevelEndpoint.mixing_selection_assembly

/-- V.2(部（推論欠落）):代表定理 `CFT.MixingLevelEndpoint.levels_assembly`。留保:還元作用素と S³ 上 Dirac 作用素の制限との同定、定義域と L² 帰属が型外 -/
alias V_2_levels_assembly := CFT.MixingLevelEndpoint.levels_assembly

/-- V.5(部（推論欠落）):代表定理 `CFT.MixingLevelEndpoint.endpoint_limit_point_assembly`。留保:Weyl 交代定理と解の存在が入力、端点での κ と係数の同定が型外 -/
alias V_5_endpoint_limit_point_assembly := CFT.MixingLevelEndpoint.endpoint_limit_point_assembly

/-- VII.8-C(部（推論欠落）):代表定理 `CFT.ConvexWzwDensity.convex_weighted_no_massless`。留保:Lichnerowicz 公式と Gauss 方程式の同定、連続な内部空間上の積分への移行が型外 -/
alias VII_8_C_convex_weighted_no_massless := CFT.ConvexWzwDensity.convex_weighted_no_massless

/-- VIII.5(部（推論欠落）):代表定理 `CFT.ConvexWzwDensity.wzw_level_general_convention`。留保:係数の規約選択と弦理論の関係式の同定が入力 -/
alias VIII_5_wzw_level_general_convention := CFT.ConvexWzwDensity.wzw_level_general_convention

/-- IX.29:部品 `CFT.ConvexWzwDensity.ix29_general_energy_temperature`（小正準の温度）。見出しは `IX_29_density_headline` -/
alias IX_29_ix29_general_energy_temperature := CFT.ConvexWzwDensity.ix29_general_energy_temperature

/-- XI.8(部（推論欠落）):代表定理 `CFT.WgcCasimirDirac.xi8_electric_magnetic_wgc_iff`。留保:WGC と Festina Lente は外部の予想、安定条件の導出と宇宙定数の形の同定が入力 -/
alias XI_8_xi8_electric_magnetic_wgc_iff := CFT.WgcCasimirDirac.xi8_electric_magnetic_wgc_iff

/-- XIV.7（完（連言））の部品：二種類の表現の Casimir の範囲は −1/4 だけで出会う。代表定理は `CFT.TwoN.xiv7_headline`・`CFT.TwoN.xiv7_full` -/
alias XIV_7_xiv7_casimir_ranges_meet_only_at_boundary := CFT.WgcCasimirDirac.xiv7_casimir_ranges_meet_only_at_boundary

/-- XV.27(部（推論欠落）):代表定理 `CFT.WgcCasimirDirac.xv27_tau_coefficient_unique`。留保:4次元から2次元作用への縮約の同定が型外 -/
alias XV_27_xv27_tau_coefficient_unique := CFT.WgcCasimirDirac.xv27_tau_coefficient_unique

/-- V.7′（ダンベル、完（連言））の旧い部品。代表定理は `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_beta_density_exists_unique := CFT.BetaNeckEllipsoidClassification.beta_density_exists_unique

/-- V.7-N（ダンベル、完（連言））の旧い部品。代表定理は `CFT.NeckQuantumHeadline.v7n_backreaction` -/
alias V_7_N_neck_backreaction_sign := CFT.BetaNeckEllipsoidClassification.neck_backreaction_sign

/-- VII.4（ダンベル、完（連言））の旧い部品。代表定理は `CFT.EllipsoidSphere.vii4_expansion` -/
alias VII_4_ellipsoid_coeff_strict_local_min := CFT.BetaNeckEllipsoidClassification.ellipsoid_coeff_strict_local_min

/-- VII.8(部（推論欠落）):代表定理 `CFT.PatiSalamEmbeddingNeck.vii8_pati_salam_generation_assembly`。留保:電荷の形と重みと粒子の対応の同定が入力 -/
alias VII_8_vii8_pati_salam_generation_assembly := CFT.PatiSalamEmbeddingNeck.vii8_pati_salam_generation_assembly

/-- VIII.2:旧い組立て（低次の方程式を文字のまま入力とした版）。見出しは `VIII_2_headline` -/
alias VIII_2_viii2_standard_embedding_eom_iff := CFT.PatiSalamEmbeddingNeck.viii2_standard_embedding_eom_iff

/-- IX.15(部（推論欠落）):代表定理 `CFT.PatiSalamEmbeddingNeck.ix15_neck_dimension_assembly`。留保:線形化から AdS₂ 質量を読む同定と行列式の計算が入力 -/
alias IX_15_ix15_neck_dimension_assembly := CFT.PatiSalamEmbeddingNeck.ix15_neck_dimension_assembly

/-- XI.2(部（推論欠落）):代表定理 `CFT.XISignEquality.xi2_extremal_mass_sign_classification`。留保:F⁴ 補正の係数から k の符号を読む同定が入力 -/
alias XI_2_xi2_extremal_mass_sign_classification := CFT.XISignEquality.xi2_extremal_mass_sign_classification

/-- XI.3(部（推論欠落）):代表定理 `CFT.XISignEquality.xi3_expansion_sign_trichotomy`。留保:θ± の計量からの同定と首での θ± = 0 の同定が入力 -/
alias XI_3_xi3_expansion_sign_trichotomy := CFT.XISignEquality.xi3_expansion_sign_trichotomy

/-- XI.4(部（推論欠落）):代表定理 `CFT.XISignEquality.xi4_bf_bound_equality_minimizer`。留保:ansatz の縮約の無矛盾性と min–max の同定が入力 -/
alias XI_4_xi4_bf_bound_equality_minimizer := CFT.XISignEquality.xi4_bf_bound_equality_minimizer

/-- XI.6(部（推論欠落）):代表定理 `CFT.SelfDualPhaseClassification.xi6_temperature_transition_complete`。留保:F と T の式の導出と実効的な負の宇宙定数の同定が入力 -/
alias XI_6_xi6_temperature_transition_complete := CFT.SelfDualPhaseClassification.xi6_temperature_transition_complete

/-- XII.3(完（連言）):部品 `CFT.SelfDualPhaseClassification.xii3_friedmann_iff_selfdual`。見出しの定理は `CFT.SelfDual4.xii3_headline` -/
alias XII_3_xii3_friedmann_iff_selfdual := CFT.SelfDualPhaseClassification.xii3_friedmann_iff_selfdual

/-- XII.4(部（推論欠落）):代表定理 `CFT.SelfDualPhaseClassification.xii4_neck_phase_arg_abs`。留保:首の計量の形とスピン接続・Yang–Mills 場の同定が入力 -/
alias XII_4_xii4_neck_phase_arg_abs := CFT.SelfDualPhaseClassification.xii4_neck_phase_arg_abs

/-- XV.12(部（推論欠落）):代表定理 `CFT.XV12XV13XV15Bridges.xv12_deriv_massFunction_eq_of_constraints`。留保:正準形式の導出と拘束代数の閉包が入力 -/
alias XV_12_xv12_deriv_massFunction_eq_of_constraints := CFT.XV12XV13XV15Bridges.xv12_deriv_massFunction_eq_of_constraints

/-- XV.13(部（推論欠落）):代表定理 `CFT.XV12XV13XV15Bridges.xv13_cap_oscillator_general_solution`。留保:量子化の順序・正則化とアンザッツの導出が入力 -/
alias XV_13_xv13_cap_oscillator_general_solution := CFT.XV12XV13XV15Bridges.xv13_cap_oscillator_general_solution

/-- XV.15(部（推論欠落）):代表定理 `CFT.XV12XV13XV15Bridges.xv15_rn_positive_horizon_iff`。留保:F の計量関数としての同定と Birkhoff の一意性が入力 -/
alias XV_15_xv15_rn_positive_horizon_iff := CFT.XV12XV13XV15Bridges.xv15_rn_positive_horizon_iff

/-- XV.16(部（推論欠落）):代表定理 `CFT.QuantumStressJTZeroMode.xv16_potential_sign_and_slope`。留保:密度への縮約と Gauss–Bonnet・エントロピーとの同定が入力 -/
alias XV_16_xv16_potential_sign_and_slope := CFT.QuantumStressJTZeroMode.xv16_potential_sign_and_slope

/-- V.7（完（連言））の部品：跡を与えた保存則をみたす密度の分類。代表定理は `CFT.CapStress.v7_headline` -/
alias V_7_v7_density_exists_unique := CFT.QuantumStressJTZeroMode.v7_density_exists_unique

/-- VII.7(部（推論欠落）):代表定理 `CFT.QuantumStressJTZeroMode.vii7_half_charge_of_identification`。留保:Dirac 作用素の二乗と還元二階作用素の同定、完全性が入力 -/
alias VII_7_vii7_half_charge_of_identification := CFT.QuantumStressJTZeroMode.vii7_half_charge_of_identification

/-- X.3(完（連言）):代表定理 `CFT.GaugeConnectionFull.gauge_field_connection_force_curvature_full`。留保:接続・曲率の定義と反対称性・捩れなしの仮定が型に明示 -/
alias X_3_gauge_field_connection_force_curvature_full := CFT.GaugeConnectionFull.gauge_field_connection_force_curvature_full

/-- IV.12(完（連言）):代表定理 `CFT.HjWkbSigma.hj_wkb_wdw_with_sigma_exists`。留保:Hamiltonian と作用素の順序付けは定義 -/
alias IV_12_hj_wkb_wdw_with_sigma_exists := CFT.HjWkbSigma.hj_wkb_wdw_with_sigma_exists

/-- XIII.1(完（連言）):代表定理 `CFT.CapNeckFullAssembly.xiii1_full`。留保:共形変換公式と跡零の同定が型に明示 -/
alias XIII_1_xiii1_full := CFT.CapNeckFullAssembly.xiii1_full

/-- III.9(完（連言）):代表定理 `CFT.JunctionClassificationAssembly.junction_classification_assembly`。留保:法線応力と δ 係数の同定が型に明示 -/
alias III_9_junction_classification_assembly := CFT.JunctionClassificationAssembly.junction_classification_assembly

/-- X.1(完（連言）):代表定理 `CFT.noether_from_lagrangian`。留保:Euler–Lagrange 方程式が型に明示 -/
alias X_1_noether_from_lagrangian := CFT.noether_from_lagrangian

/-- VIII.3(完（連言）):代表定理 `CFT.attractor_entropy_assembly`。留保:運動方程式と臨界条件の同値および Wald エントロピーの同定が型に明示 -/
alias VIII_3_attractor_entropy_assembly := CFT.attractor_entropy_assembly

/-- XIII.3(完（連言）):代表定理 `CFT.XIII3EtaAssembly.xiii3_eta_component_full`。留保:幾何側・物質側の表示は仮定として型に明示 -/
alias XIII_3_xiii3_eta_component_full := CFT.XIII3EtaAssembly.xiii3_eta_component_full

/-- XV.5(完（連言）):代表定理 `CFT.XV5InvariantAssembly.xv5_invariant_regular_cap_neck`。留保:δΩ・δW の表示は定義として型に明示 -/
alias XV_5_xv5_invariant_regular_cap_neck := CFT.XV5InvariantAssembly.xv5_invariant_regular_cap_neck

/-- V.2(完（連言）):代表定理 `CFT.V2LevelsAssembly.v2_levels_assembly`。留保:還元した作用素の定義は型に明示 -/
alias V_2_v2_levels_assembly := CFT.V2LevelsAssembly.v2_levels_assembly

/-- VII.1(完（連言）):代表定理 `CFT.VII1Assembly.magnetic_ym_thooft_assembly`。留保:巻き数と磁荷の同定 N = 2q と単位条件が型に明示 -/
alias VII_1_magnetic_ym_thooft_assembly := CFT.VII1Assembly.magnetic_ym_thooft_assembly

/-- XV.17(完（連言）):代表定理 `CFT.XV17Headline.xv17_headline_assembly`。留保:周期の規則は外部の入力 -/
alias XV_17_xv17_headline_assembly := CFT.XV17Headline.xv17_headline_assembly

/-- XV.28(完（連言）):代表定理 `CFT.XV28Headline.xv28_headline_assembly`。留保:線形近似との一致と滑らかさの要請は仮定として型に明示 -/
alias XV_28_xv28_headline_assembly := CFT.XV28Headline.xv28_headline_assembly

/-- I.6(完（連言）):代表定理 `CFT.BerryWignerHeadline.berry_wigner_headline_assembly`。留保:作用と Lorentz 群との同定、運動量行列の同定は主張の外 -/
alias I_6_berry_wigner_headline_assembly := CFT.BerryWignerHeadline.berry_wigner_headline_assembly

/-- IX.15(完（連言）):代表定理 `CFT.NeckWModeAssembly.neck_w_mode_mass_dimension`。留保:μ=−(傾き) の同定は型に明示し、その導出と1ループ行列式は含めない -/
alias IX_15_neck_w_mode_mass_dimension := CFT.NeckWModeAssembly.neck_w_mode_mass_dimension

/-- X.13(完（連言）):代表定理 `CFT.NeckDilatonKilling.neck_temperature_killing_classification`。留保:温度と表面重力の関係と lapse の同定は仮定として型に明示。**2026-12-26 差し替え**：A² + B² − C² < 0 の枝が空。`CFT.NeckKillingSigns.neck_killing_signs` に差し替えた -/
alias X_13_neck_temperature_killing_classification := CFT.NeckDilatonKilling.neck_temperature_killing_classification

/-- X.13(完（連言）):代表定理。温度を仮定せず、A² + B² − C² < 0 では実数の温度がないことまで述べる -/
alias X_13_neck_killing_signs := CFT.NeckKillingSigns.neck_killing_signs

/-- XI.3(完（連言）):代表定理 `CFT.CapExpansion.xi3_marginally_trapped_front_before_collapse`。留保:θ±は面積半径のヌル方向対数微分として与え、計量のヌル膨張との比例係数は含めない -/
alias XI_3_xi3_marginally_trapped_front_before_collapse := CFT.CapExpansion.xi3_marginally_trapped_front_before_collapse

/-- IV.5(完（連言）):代表定理 `CFT.IV5CollapseHeadline.iv5_finite_collapse_headline_assembly`。留保:中心の式・帽子の式の導出と源 W の連立は型外、首の崩壊は含めない -/
alias IV_5_iv5_finite_collapse_headline_assembly := CFT.IV5CollapseHeadline.iv5_finite_collapse_headline_assembly

/-- XV.15(完（連言）):代表定理 `CFT.XV15Headline.xv15_headline_assembly`。留保:ジェットの同定・拘束・物質が消える条件は型に明示し、計量同定と一意性は含めない -/
alias XV_15_xv15_headline_assembly := CFT.XV15Headline.xv15_headline_assembly

/-- XV.16(完（連言）):代表定理 `CFT.XV16Headline.xv16_headline_assembly`。留保:∫R = 4π と無次元質量の同定は型に明示し、密度への縮約とエントロピー同定は含めない -/
alias XV_16_xv16_headline_assembly := CFT.XV16Headline.xv16_headline_assembly

/-- I.2(完（連言）):代表定理 `CFT.HeadlineAssemblyI234.i2_cyclic_fueter_kernel_rank` -/
alias I_2_i2_cyclic_fueter_kernel_rank := CFT.HeadlineAssemblyI234.i2_cyclic_fueter_kernel_rank

/-- I.3(完（連言）):代表定理 `CFT.HeadlineAssemblyI234.i3_rho_su2_lorentz_real_structures` -/
alias I_3_i3_rho_su2_lorentz_real_structures := CFT.HeadlineAssemblyI234.i3_rho_su2_lorentz_real_structures

/-- I.4(完（連言）):代表定理 `CFT.HeadlineAssemblyI234.i4_dirac_projector_quantum_metric`。留保:質量殻の関係と微分の表示は型に明示 -/
alias I_4_i4_dirac_projector_quantum_metric := CFT.HeadlineAssemblyI234.i4_dirac_projector_quantum_metric

/-- IX.17(完（連言）):代表定理 `CFT.Assembly.ix17_cap_radiation_max_radius_friedmann`。留保:尺度関係 ℓ² = 4πG/g² は型に明示 -/
alias IX_17_ix17_cap_radiation_max_radius_friedmann := CFT.Assembly.ix17_cap_radiation_max_radius_friedmann

/-- X.9(完（連言）):代表定理 `CFT.Assembly.x9_common_gaussian_clock`。留保:同期座標と静的座標の同定式は型に明示 -/
alias X_9_x9_common_gaussian_clock := CFT.Assembly.x9_common_gaussian_clock

/-- XII.5(完（連言）):代表定理 `CFT.Assembly.xii5_common_conformal_clock`。留保:座標の同定式と η, χ の範囲は型に明示 -/
alias XII_5_xii5_common_conformal_clock := CFT.Assembly.xii5_common_conformal_clock

/-- XIII.2(完（連言）):代表定理 `CFT.Assembly.headline_seam` -/
alias XIII_2_headline_seam := CFT.Assembly.headline_seam

/-- XIV.2(完（連言）):代表定理 `CFT.Assembly.headline_cylinder_family`。留保:円柱の方程式は型に明示し、解の名称の同定は含めない。**2026-12-26 差し替え**：実数の k を仮定に置くので 2ℓ² < R² の枝が空。次の別名の定理に差し替えた -/
alias XIV_2_headline_cylinder_family := CFT.Assembly.headline_cylinder_family

/-- XIV.2(完（連言）):代表定理。実数の k を仮定しない -/
alias XIV_2_cylinder_family_all := CFT.CylinderNoStatic.cylinder_family

/-- XV.4(完（連言）):代表定理 `CFT.Assembly.headline_uniform_mode_quantization`。留保:準位と障壁の頂上の値の同定は型に明示し、固有値としての扱いは含めない -/
alias XV_4_headline_uniform_mode_quantization := CFT.Assembly.headline_uniform_mode_quantization

/-- III.2(完（連言）):代表定理 `CFT.FrontFlatAssembly.iii2_null_front_assembly`。留保:弱い形の方程式と表示の同定は型に明示 -/
alias III_2_iii2_null_front_assembly := CFT.FrontFlatAssembly.iii2_null_front_assembly

/-- III.6(完（連言）):代表定理 `CFT.FrontFlatAssembly.iii6_flat_limit_assembly`。留保:密度と質量の同定は型に明示 -/
alias III_6_iii6_flat_limit_assembly := CFT.FrontFlatAssembly.iii6_flat_limit_assembly

/-- IV.2(完（連言）):代表定理 `CFT.FrontFlatAssembly.iv2_jump_transport_assembly`。留保:両側の共通値と角の拘束式は型に明示 -/
alias IV_2_iv2_jump_transport_assembly := CFT.FrontFlatAssembly.iv2_jump_transport_assembly

/-- IV.7(完（連言）):代表定理 `CFT.FrontFlatAssembly.iv7_gd_neck_front_assembly`。留保:ヌル曲線は微分の関係で述べる範囲 -/
alias IV_7_iv7_gd_neck_front_assembly := CFT.FrontFlatAssembly.iv7_gd_neck_front_assembly

/-- IV.8(完（連言）):代表定理 `CFT.FrontFlatAssembly.iv8_arrival_cap_lifetime_assembly`。留保:到着時間と帽子の表示は型に明示 -/
alias IV_8_iv8_arrival_cap_lifetime_assembly := CFT.FrontFlatAssembly.iv8_arrival_cap_lifetime_assembly

/-- IX.4(完（連言）):代表定理 `CFT.HeadlineAssemblyYangMillsMassBackreaction.ix4_ym_first_variation_assembly`。留保:ラグランジアンと場の定義は型に明示 -/
alias IX_4_ix4_ym_first_variation_assembly := CFT.HeadlineAssemblyYangMillsMassBackreaction.ix4_ym_first_variation_assembly

/-- X.4(部品完):代表定理 `CFT.HeadlineAssemblyYangMillsMassBackreaction.x4_mass_assembly`。留保:ADM 質量が定義されない節は含めない -/
alias X_4_x4_mass_assembly := CFT.HeadlineAssemblyYangMillsMassBackreaction.x4_mass_assembly

/-- X.11-C(完（連言）):代表定理 `CFT.HeadlineAssemblyYangMillsMassBackreaction.x11c_backreaction_assembly`。留保:場の方程式の形は型に明示 -/
alias X_11_C_x11c_backreaction_assembly := CFT.HeadlineAssemblyYangMillsMassBackreaction.x11c_backreaction_assembly

/-- XI.7-C(完（連言）):代表定理 `CFT.HeadlineAssemblyYangMillsMassBackreaction.xi7c_monopole_partition_assembly` -/
alias XI_7_C_xi7c_monopole_partition_assembly := CFT.HeadlineAssemblyYangMillsMassBackreaction.xi7c_monopole_partition_assembly

/-- XIII.4-D(完（連言）):代表定理 `CFT.HeadlineAssemblyYangMillsMassBackreaction.xiii4d_spin_connection_saturation_assembly`。留保:拘束と共形平坦性は型に明示 -/
alias XIII_4_D_xiii4d_spin_connection_saturation_assembly := CFT.HeadlineAssemblyYangMillsMassBackreaction.xiii4d_spin_connection_saturation_assembly

/-- XV.9-K(完（連言）):代表定理 `CFT.XV9KIXV23XV29Assembly.xv9k_ks_minisuperspace`。留保:拘束の同定は型に明示 -/
alias XV_9_K_xv9k_ks_minisuperspace := CFT.XV9KIXV23XV29Assembly.xv9k_ks_minisuperspace

/-- XV.9-I(部品完):代表定理 `CFT.XV9KIXV23XV29Assembly.xv9i_inversion_action`。留保:W² = 2 の例外がある -/
alias XV_9_I_xv9i_inversion_action := CFT.XV9KIXV23XV29Assembly.xv9i_inversion_action

/-- XV.23(完（連言）):代表定理 `CFT.XV9KIXV23XV29Assembly.xv23_conservation_constraint_propagation`。留保:源の同定と保存則は型に明示 -/
alias XV_23_xv23_conservation_constraint_propagation := CFT.XV9KIXV23XV29Assembly.xv23_conservation_constraint_propagation

/-- XV.29(完（連言）の部品):代表定理 `CFT.XV9KIXV23XV29Assembly.xv29_spherical_theory_entry`。留保:各部門の代表式まで -/
alias XV_29_xv29_spherical_theory_entry := CFT.XV9KIXV23XV29Assembly.xv29_spherical_theory_entry

/-- VII.6(完（連言）):代表定理 `CFT.OddIndexMonopole.vii6_odd_dirac_index_zero`。留保:幾何学的 Dirac 作用素の有限次元模型への同定は型に明示 -/
alias VII_6_vii6_odd_dirac_index_zero := CFT.OddIndexMonopole.vii6_odd_dirac_index_zero

/-- XV.22(完（連言）の部品):代表定理 `CFT.OddIndexMonopole.xv22_neck_monopole_zero_mode_index`。留保:S² Dirac の還元と指数の同定は型に明示 -/
alias XV_22_xv22_neck_monopole_zero_mode_index := CFT.OddIndexMonopole.xv22_neck_monopole_zero_mode_index

/-- X.10(完（連言）の部品):代表定理 `CFT.Ellipsoid54.ellipsoid54_decomposition`。留保:群作用のもとでの既約性と部分群の同定は含めない -/
alias X_10_ellipsoid54_decomposition := CFT.Ellipsoid54.ellipsoid54_decomposition

/-- XIII.4-E(完（連言）の部品):代表定理 `CFT.NeckActionGaussBonnet.neck_action_gauss_bonnet_headline`。留保:一般の多角形領域の Gauss–Bonnet は型に明示 -/
alias XIII_4_E_neck_action_gauss_bonnet_headline := CFT.NeckActionGaussBonnet.neck_action_gauss_bonnet_headline

/-- IX.5(完（連言）):代表定理 `CFT.StrongClaimRange.ix5_headline_assembly`。留保:球対称 Gauss 方程式と遷移関数の同定は型に明示 -/
alias IX_5_ix5_headline_assembly := CFT.StrongClaimRange.ix5_headline_assembly

/-- X.14(完（連言）):代表定理 `CFT.StrongClaimRange.x14_headline_assembly`。留保:hamC・ρ・p_r・³R の定義と厳密解の枝の形は型に明示 -/
alias X_14_x14_headline_assembly := CFT.StrongClaimRange.x14_headline_assembly

/-- II.4(完（連言）の部品):代表定理 `CFT.StrongClaimRange.ii4_headline_assembly`。留保:解の存在・全解の分類は含めない -/
alias II_4_ii4_headline_assembly := CFT.StrongClaimRange.ii4_headline_assembly

/-- X.11-W(完（連言）の部品):代表定理 `CFT.NumericCertification.headline_cap_testfield_spectrum`。留保:Gegenbauer モードへの分解の完全性は含めない -/
alias X_11_W_headline_cap_testfield_spectrum := CFT.NumericCertification.headline_cap_testfield_spectrum

/-- XI.1(完（連言）の部品):代表定理 `CFT.NumericCertification.headline_neck_instability_timescale`。留保:min–max による Rayleigh 商は型に明示 -/
alias XI_1_headline_neck_instability_timescale := CFT.NumericCertification.headline_neck_instability_timescale

/-- XII.8(完（連言）の部品):代表定理 `CFT.NumericCertification.headline_weak_coupling_no_coincidence`。留保:有限 K での厳密固有値は含めない -/
alias XII_8_headline_weak_coupling_no_coincidence := CFT.NumericCertification.headline_weak_coupling_no_coincidence

/-- X.10-D(部（推論欠落）):代表定理 `CFT.UnstartedLayers.quad_form_pos_iff`。留保:還元の導出とモードの同定は含めない -/
alias X_10_D_quad_form_pos_iff := CFT.UnstartedLayers.quad_form_pos_iff

/-- XV.14(部（推論欠落）):代表定理 `CFT.UnstartedLayers.ordering_two_values`。留保:一般解の完全性と順序・正則化の選択は含めない -/
alias XV_14_ordering_two_values := CFT.UnstartedLayers.ordering_two_values

/-- XV.10(部（推論欠落）):代表定理 `CFT.UnstartedLayers.mixing_eigenvalues`。留保:結合の導出と非線形量子化は含めない -/
alias XV_10_mixing_eigenvalues := CFT.UnstartedLayers.mixing_eigenvalues

/-- X.4(完（連言）):代表定理 `CFT.ClosedMassInversionEntry.x4_closed_mass_assembly`。留保:切り口のコンパクト性と面積半径の連続性は型に明示 -/
alias X_4_closed_mass_assembly := CFT.ClosedMassInversionEntry.x4_closed_mass_assembly

/-- XV.9-I(完（連言）):代表定理 `CFT.ClosedMassInversionEntry.xv9i_inversion_exact_range`。修正した主張の形であり、字面の「W ≠ 0 では成り立たず」は W = √2、Ẇ = 0 で成り立たない -/
alias XV_9_I_inversion_exact_range := CFT.ClosedMassInversionEntry.xv9i_inversion_exact_range

/-- XV.29(完（連言）の部品):代表定理 `CFT.ClosedMassInversionEntry.xv29_spherical_entry_assembly`。留保:入口モジュールの構成そのものは含めない -/
alias XV_29_spherical_entry_assembly := CFT.ClosedMassInversionEntry.xv29_spherical_entry_assembly

/-- VII.8(🔒):楕円体変形の可換子 `CFT.BlockOrthogonal.orth_centralizer_eq`。留保:SO(6) ≅ SU(4) 等の同定は含めない -/
alias VII_8_orth_centralizer_eq := CFT.BlockOrthogonal.orth_centralizer_eq

/-- X.10(完（連言）の部品):54 分解の等変性 `CFT.BlockOrthogonal.ellipsoid54_block_equivariance`。留保:各因子の既約性は含めない -/
alias X_10_ellipsoid54_block_equivariance := CFT.BlockOrthogonal.ellipsoid54_block_equivariance

/-- X.7(数値):解析的核 `CFT.NumericWedgeWeylJump.wedge_both_directions_trapped`。留保:寿命の数値は含めない -/
alias X_7_wedge_both_directions_trapped := CFT.NumericWedgeWeylJump.wedge_both_directions_trapped

/-- X.11-D(数値):解析的核 `CFT.NumericWedgeWeylJump.weyl_growth_ratio`。留保:分子の下界は型に明示 -/
alias X_11_D_weyl_growth_ratio := CFT.NumericWedgeWeylJump.weyl_growth_ratio

/-- XIII.4(完（連言）の部品):解析的核 `CFT.NumericWedgeWeylJump.xiii4_no_continuous_jump`。留保:静的な場合は含めない -/
alias XIII_4_no_continuous_jump := CFT.NumericWedgeWeylJump.xiii4_no_continuous_jump

/-- IX.31(完（連言）の部品):Riccati 型不等式からの焦点 `CFT.RiccatiFocusing.raychaudhuri_focusing`。留保:Raychaudhuri 式の幾何的導出と NEC からの Ricci 項の非負性は含めない -/
alias IX_31_raychaudhuri_focusing := CFT.RiccatiFocusing.raychaudhuri_focusing

/-- XIII.4-E(完（連言）の部品):極を持つ扇形の Gauss–Bonnet `CFT.GaussBonnetSectorDegree.gauss_bonnet_sector_disk`。留保:一般領域の Gauss–Bonnet と体積項の密度表示への同定は含めない -/
alias XIII_4_E_gauss_bonnet_sector_disk := CFT.GaussBonnetSectorDegree.gauss_bonnet_sector_disk

/-- IX.34:旧い部品（球座標・軸対称の写像の次数）。見出しは `IX_34_headline` -/
alias IX_34_hedgehog_axisymDegree := CFT.GaussBonnetSectorDegree.hedgehog_axisymDegree

/-- XV.25(完（連言）):修正形の組立て `CFT.XV2526.xv25_headline_assembly`。θ の結論は sinh(2β)θ_u = 0 までであり、量子の節は期待値の正値を前提とする条件付きの形である -/
alias XV_25_headline_assembly := CFT.XV2526.xv25_headline_assembly

/-- XV.26(部（主張が強い）):有効範囲の組立て `CFT.XV2526.xv26_headline_assembly`。留保:r₀ ≠ ℓ での非定数周期解の存在は含めない -/
alias XV_26_headline_assembly := CFT.XV2526.xv26_headline_assembly

/-- X.10-C(旧い部品。見出しを述べる定理は `CFT.SphereVar.x10c_headline`):三次モデルの停留点の排除 `CFT.NumericEllipsoidBM.x10c_headline`。留保:展開係数と剰余の導出は含めない -/
alias X_10_C_headline := CFT.NumericEllipsoidBM.x10c_headline

/-- XIII.5(数値):質量不足の比の区間評価 `CFT.NumericEllipsoidBM.xiii5_headline`。留保:解の存在と漸近形の導出は含めない -/
alias XIII_5_headline := CFT.NumericEllipsoidBM.xiii5_headline

/-- XIV.4(数値):Λ の列の収束の形 `CFT.NumericEllipsoidBM.xiv4_headline`。留保:解の存在と Λ の値の導出は含めない -/
alias XIV_4_headline := CFT.NumericEllipsoidBM.xiv4_headline

/-- XIV.6(数値):喉長の増分の区間評価 `CFT.NumericEllipsoidBM.xiv6_headline`。留保:等差性の導出は含めない -/
alias XIV_6_headline := CFT.NumericEllipsoidBM.xiv6_headline

/-- IX.14:旧い組立て（log Z の形と接合の式を入力とした版）。見出しは `IX_14_headline` -/
alias IX_14_assembly := CFT.SchwarzianThermoJuttnerCore.ix14_schwarzian_thermo_assembly

/-- IX.29:旧い部品 `CFT.SchwarzianThermoJuttnerCore.ix29_density_thermo_assembly`（密度の形を与えた上の熱力学）。見出しは `IX_29_density_headline` -/
alias IX_29_assembly := CFT.SchwarzianThermoJuttnerCore.ix29_density_thermo_assembly

/-- IX.27(🔒):Jüttner 分布の非相対論極限 `CFT.SchwarzianThermoJuttnerCore.ix27_juttner_assembly`。留保:規格化定数の収束は含めない -/
alias IX_27_assembly := CFT.SchwarzianThermoJuttnerCore.ix27_juttner_assembly

/-- XI.5(🔒):有効ポテンシャルの最小点 `CFT.AttractorHawkingPageCore.xi5_attractor_headline`。留保:ポテンシャル表示の導出は含めない -/
alias XI_5_headline := CFT.AttractorHawkingPageCore.xi5_attractor_headline

/-- XI.6(🔒):自由エネルギーの符号と最大値 `CFT.AttractorHawkingPageCore.xi6_hawking_page_headline`。留保:自由エネルギーの式の導出は含めない -/
alias XI_6_headline := CFT.AttractorHawkingPageCore.xi6_hawking_page_headline

/-- XI.2(🔒):極限質量の臨界点と符号 `CFT.AttractorHawkingPageCore.xi2_extremal_attractor_headline`。留保:補正係数の符号の同定は含めない -/
alias XI_2_headline := CFT.AttractorHawkingPageCore.xi2_extremal_attractor_headline

/-- IX.10(🔒):球対称縮約の導出 `CFT.SphericalReductionDerivation.spherical_reduction_derivation`。留保:曲率の表示と密度の同定の入力は型に明示。微分作用素が実数の上に作用する旧い形で、代表は `CFT.ReducedAction.ix10_headline` -/
alias IX_10_spherical_reduction_derivation := CFT.SphericalReductionDerivation.spherical_reduction_derivation

/-- IX.0(🔒):第一変分の対応 `CFT.SphericalReductionDerivation.first_variation_boundary_iff_el_reduced`。留保:変分の豊富さは仮定として明示 -/
alias IX_0_first_variation_reduced := CFT.SphericalReductionDerivation.first_variation_boundary_iff_el_reduced

/-- XV.22(完（連言）の部品):球面 Dirac 還元の組立て `CFT.DiracSphereReduction.sphere_reduction_headline`。留保:球面上の Dirac 作用素そのものとの同定は型に明示 -/
alias XV_22_sphere_reduction_headline := CFT.DiracSphereReduction.sphere_reduction_headline

/-- VII.7(🔒):磁気電荷の量子化 `CFT.DiracSphereReduction.dirac_charge_quantization`。留保:S² Dirac 還元の同定は含めない -/
alias VII_7_dirac_charge_quantization := CFT.DiracSphereReduction.dirac_charge_quantization

/-- X.10(完（連言）の部品):表現の既約性の組立て `CFT.RepresentationIrreducibility.representation_irreducibility_assembly`。留保:SO(6) ≅ SU(4) 等の同定は含めない -/
alias X_10_representation_irreducibility := CFT.RepresentationIrreducibility.representation_irreducibility_assembly

/-- XV.10-T:旧い部品、等変写像に対する Schur 型の結論 `CFT.RepresentationIrreducibility.equivariant_eq_zero_or_bijective`。見出しは `XV_10_T_mixing_headline` -/
alias XV_10_T_equivariant_schur := CFT.RepresentationIrreducibility.equivariant_eq_zero_or_bijective

/-- IV.1(部（推論欠落）):ODE の局所存在 `CFT.OdeWellPosedness.exists_local_solution`。留保:拘束の伝播と拘束をみたす解の存在は含めない -/
alias IV_1_ode_local_existence := CFT.OdeWellPosedness.exists_local_solution

/-- XIV.8(🔒):スカラー線形方程式の大域存在 `CFT.OdeWellPosedness.exists_solution_linear_scalar`。留保:関係式の場の方程式からの導出は含めない -/
alias XIV_8_linear_scalar_existence := CFT.OdeWellPosedness.exists_solution_linear_scalar

/-- XI.7-B:一般の部品。解の延長 `CFT.OdeWellPosedness.IsSolutionOn.exists_extension`。留保:中心の正則性と遠方漸近を狙う大域的な構成は含めない -/
alias XI_7_B_solution_extension := CFT.OdeWellPosedness.IsSolutionOn.exists_extension

/-- XV.26(部（主張が強い）):位相平面の組立て `CFT.RemainingSteps.xv26_phase_portrait_assembly`。留保:半軌道そのものの構成は含めない旧い組立て。周期解の存在は `CFT.ConstantArea.periodic_profile` -/
alias XV_26_phase_portrait := CFT.RemainingSteps.xv26_phase_portrait_assembly

/-- XII.8(完（連言）の部品):有限次元固有値の組立て `CFT.RemainingSteps.xii8_finite_eigen_assembly`。留保:非調和ハミルトニアンのスペクトルと摂動評価は含めない -/
alias XII_8_finite_eigen := CFT.RemainingSteps.xii8_finite_eigen_assembly

/-- XII.8(完（連言）):有限の結合では、どの n ≥ 1 にも厳密な固有値が n + ½ になる結合定数がある -/
alias XII_8_headline := CFT.FiniteCoupling.xii8_headline

/-- IX.31(完（連言）):4 次元の計量と Einstein 方程式・エネルギー条件から、焦点までのアフィンの長さの上限 -/
alias IX_31_nec := CFT.NullSplit.ix31_nec

/-- IX.31(完（連言）):エネルギー条件のもとで、断面がつぶれる点に近づくと膨張率は −∞ に向かう -/
alias IX_31_diverge := CFT.NullSplit.ix31_nec_diverge

/-- II.4(完（連言）の部品):Codazzi 形式ジェットの分類 `CFT.RemainingSteps.ii4_jet_classification_assembly`。留保:ジェットを実際の枠へ積分する段は含めない -/
alias II_4_jet_classification := CFT.RemainingSteps.ii4_jet_classification_assembly

/-- XI.2(完（連言）):F⁴ つきの作用から極限の首まで `CFT.QuarticMaxwell.xi2_headline`。h は外側の極限点 -/
alias XI_2_action_to_neck := CFT.QuarticMaxwell.xi2_headline

/-- XI.5(完（連言）):dyon の首の場の方程式とアトラクター `CFT.DyonNeck.xi5_headline`。アノマリーの式は外部 -/
alias XI_5_neck_field_equations := CFT.DyonNeck.xi5_headline

/-- XV.6(完（連言）):残る座標変換の分類と W² の一意性 `CFT.Residual.xv6_headline`。無限小の変換と磁気的な部分に限る -/
alias XV_6_residual_gauge := CFT.Residual.xv6_headline

/-- XII.3(完（連言）):スピン接続の自己双対の部分と Friedmann の式 `CFT.SelfDual4.xii3_headline`。一様等方な計量に限る -/
alias XII_3_selfdual_connection := CFT.SelfDual4.xii3_headline

/-- XV.9(完（連言）):帽子の上の重力波 `CFT.Graviton.xv9_headline`。非等方な応力の摂動がない場合に限る -/
alias XV_9_graviton_headline := CFT.Graviton.xv9_headline

/-- XV.10-T(完（連言）):重力波とゲージ場の混合 `CFT.Coupled.xv10t_headline`。線形の運動方程式の範囲 -/
alias XV_10_T_mixing_headline := CFT.Coupled.xv10t_headline

/-- IX.29(完（連言）):Schwarzian の状態密度と熱力学 `CFT.SchwEigen.ix29_headline`。C > 0 は入力、固有関数の完全性は含まない -/
alias IX_29_density_headline := CFT.SchwEigen.ix29_headline

/-- XIII.4-B(完（連言）):ダンベルの形の定理 `CFT.DumbbellClock.xiii4b_headline`。質量の形・共形平坦の式・輸送の式は入力 -/
alias XIII_4B_shape_headline := CFT.DumbbellClock.xiii4b_headline

/-- V.7（完（連言））：帽子の上の量子応力と反作用（モードの和から）。代表定理 `CFT.CapStress.v7_headline` -/
alias V_7_headline := CFT.CapStress.v7_headline

/-- V.7（完（連言））：a(η)²(−dη² + dΩ₃) の曲率（Levi-Civita 接続から） -/
alias V_7_curvature := CFT.FRWCurvature.curvature

/-- VI.6(完（連言）):物理的内積の一意性 `CFT.PhysInner.vi6_headline`。交換関係は積分した形で要請する。外部の分類定理は使わない -/
alias VI_6_headline := CFT.PhysInner.vi6_headline

/-- V.7′（完（連言））：メロンの揺らぎと走る結合定数。代表定理 `CFT.MeronHeadline.v7p_headline` -/
alias V_7p_headline := CFT.MeronHeadline.v7p_headline

/-- V.7′（完（連言））：Yang–Mills の作用の二次の変分 -/
alias V_7p_lag_expand := CFT.MeronAction.Fields.lag_expand

/-- V.7-N（完（連言））：首の上の量子応力。代表定理 `CFT.NeckQuantumHeadline.neck_stress`・`v7n_backreaction` -/
alias V_7N_neck_stress := CFT.NeckQuantumHeadline.neck_stress

/-- V.7-N（完（連言））：首の反作用 -/
alias V_7N_backreaction := CFT.NeckQuantumHeadline.v7n_backreaction

/-- VII.4（完（連言））：規格化した最低固有値の展開。係数 99/250 -/
alias VII_4_expansion := CFT.EllipsoidSphere.vii4_expansion

/-- VII.4（完（連言））：丸い球は狭義の局所最小 -/
alias VII_4_local_min := CFT.EllipsoidSphere.vii4_local_min

/-- II.5(完（連言）):第二段階の両立条件と係数行列の階数 `CFT.Cartan.Jet.ii5_headline`。一般の点は、B = 0 の実の点での開かつ稠密の意味 -/
alias II_5_headline := CFT.Cartan.Jet.ii5_headline

/-- XI.1(完（連言）):首の増えるモードの存在と速さ `CFT.NeckGrowth.xi1_headline`。接合で W のゆらぎが 0 という条件はモードの選び方 -/
alias XI_1_headline := CFT.NeckGrowth.xi1_headline

/-- XII.7(完（連言）):帽子の自己双対接続と質量殻・量子半球 `CFT.SelfDualShell.xii7_full`。物理の同一視は主張しない -/
alias XII_7_headline := CFT.SelfDualShell.xii7_full

/-- XIII.4(完（連言）):共形平坦のままでは極値球面の r″ は変わらない `CFT.ConformalEinstein.xiii4_headline` -/
alias XIII_4_headline := CFT.ConformalEinstein.xiii4_headline

/-- XV.22(完（連言）):首の上のゼロモードと指数 `CFT.NeckDirac.xv22_headline`。指数は L² のゼロモードの次元の差 -/
alias XV_22_headline := CFT.NeckDirac.xv22_headline

/-- XV.29(完（連言）):球対称な理論の各部門の束ね `CFT.Spherical.spherical_theory_entry`。仮定と範囲は各定理のもの -/
alias XV_29_headline := CFT.Spherical.spherical_theory_entry

/-- II.4(完（連言）):1 段目の一次方程式の一般解・構造式・第一段階の両立条件（必要条件） `CFT.Cartan.ii4_headline`。計量の存在は含まない -/
alias II_4_headline := CFT.Cartan.ii4_headline

/-- X.10(完（連言）):54 の分解・既約性・対角の su(2) の随伴 3 `CFT.OrthLie.x10_headline`。表現の同定まで -/
alias X_10_headline := CFT.OrthLie.x10_headline

/-- X.10-C(完（連言）):S⁹ の楕円体の全スカラー曲率 `CFT.SphereVar.x10c_headline`。軸の長さが二種類の族 -/
alias X_10_C_curvature_headline := CFT.SphereVar.x10c_headline

/-- X.11-W(完（連言）):帽子の上の試験場 `CFT.CapGeg.x11w_headline`。背景の計量は固定 -/
alias X_11_W_headline := CFT.CapGeg.x11w_headline

/-- XIII.4-E(完（連言）):首のユークリッド作用は角と χ だけで決まる `CFT.NeckPatch.xiii4e_headline`。GHY と角の項は定義 -/
alias XIII_4_E_headline := CFT.NeckPatch.xiii4e_headline

/-- VI.8-A(完（連言）):半古典極限は正の測度で、h = 0 の上にあり流れで不変 `CFT.Semiclassical.limit_measure_full` -/
alias VI_8_limit_measure := CFT.Semiclassical.limit_measure_full

/-- VI.8-A(完（連言）):一様な宇宙での存在 `CFT.Semiclassical.uniform_measure` -/
alias VI_8_uniform_measure := CFT.Semiclassical.uniform_measure

/-- VI.8-B・C(完（連言）):古典の軌道を実現する厳密解と、時計 x の読み方 `CFT.WavePacket.orbit_clock` -/
alias VI_8_orbit_clock := CFT.WavePacket.orbit_clock

/-- VI.8-B(完（連言）):軌道の極限の測度、全体の質量は π `CFT.Semiclassical.orbit_measure` -/
alias VI_8_orbit_measure := CFT.Semiclassical.orbit_measure

/-- IX.14(完（連言）):長い首の Schwarzian の熱力学 `CFT.LongNeck.ix14_headline`。log Z は量子化した Schwarzian の理論で定義 -/
alias IX_14_headline := CFT.LongNeck.ix14_headline

/-- VIII.2(完（連言）):標準埋め込みで O(α′) の方程式の全体が α′ 項のない方程式と同値 `CFT.BdR.viii2_headline`。方程式は出発点に置いた形で、作用からの導出と Ω の変分の寄与は含めない -/
alias VIII_2_headline := CFT.BdR.viii2_headline

/-- VIII.2(完（連言）):Euclid 化した帽子と首での α′ 項の消失とゲージ場の方程式 `CFT.BdR.viii2_dumbbell` -/
alias VIII_2_dumbbell := CFT.BdR.viii2_dumbbell

/-- IX.34(完（連言）):はりねずみの次数 1、π₂(S²) = ℤ、積分・磁束との一致、SU(2)/U(1) = S²（集合として） `CFT.HopfDeg.ix34_headline`。基点は i -/
alias IX_34_headline := CFT.HopfDeg.ix34_headline

/-- XI.7-B(完（連言）):Prasad–Sommerfield の単極子（方程式、滑らかさ、エネルギー 4π）と、重力の結合が十分小さいときの重力入りの解の存在。Higgs のポテンシャル 0。臨界の結合は含まない -/
alias XI_7B_headline := CFT.MonopoleCentre.xi7b_headline

/-- XI.7-B:0 < ε < 10⁻¹⁶ のすべてで、直交座標の全点で方程式をみたす滑らかな解があり、半径 9ε の重みつきの球の中で、σ → 1 となる動径の方程式のただ一つの解 -/
alias XI_7B_explicit := CFT.MonopoleCartesian.exists_unique_explicit

/-- X.14 の補い:角のあるダンベルは、拘束を厳密にみたす C^∞ のダンベルの極限(ℓ = 1、時間対称、初期データだけ) -/
alias X_14_smooth_dumbbell := CFT.SmoothJunction.exists_smooth_dumbbell

/-- X.14 の補い、四元数の形:枠と接続は単位四元数 q と θ = q̄ dq から。捩れ 0 ⟺ W = r′ -/
alias X_14_smooth_dumbbell_quaternion := CFT.QSlice.exists_smooth_dumbbell_quaternion
alias X_14_lock_iff := CFT.QSlice.lock_iff

end CFT.Index
