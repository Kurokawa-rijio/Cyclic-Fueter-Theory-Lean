Depicting Physics in Lean 4 — version 2.0.2

Overview

This archive writes physics in Lean 4, a language a machine can check. Each theorem is proved from its stated assumptions, so it is clear which steps of a calculation are proved and which still rest on inputs. The purpose is to make the algebraic identities, geometric correspondences and field-equation calculations auditable—not to present a completed physical unification.

Version 2.0.2 contains 19266 public theorem and lemma declarations in 1393 modules (version 2.0.1: 18909 in 1368; version 1.4.0: 7243 in 612). This counts declarations, not independent claims: it is the number of `#print axioms` lines in `Audit.lean` (20103), minus the 837 aliases. The whole tree was built in one CI run. Version 2.0.1 was audited in full: all 19743 entries depend only on Lean's standard axioms (propext, Classical.choice, Quot.sound), and none on sorry. The 360 entries added since then are 357 theorems, audited in the partial runs that accompany each change with the same result, and 3 aliases of audited theorems. The modules are listed below with what they close; the additions of the last two versions come first, grouped by result. The labels in some file names (G, Q, F, R, E2, QG, H, L, A1, B1 and Roman numerals) refer to the author's internal list of propositions. Of the 182 items in that list, 169 are recorded as complete, 5 rest on numerical results, and 8 are open or partial.

Added in version 2.0.2

Two more ledger items are complete (IX.14 and VIII.2), and several limitations stated in version 2.0.1 have been removed.

- LongNeckHeadline, SchwarzianBoundaryCurve, SchwarzianDiskCurve, SchwarzianDiskAction, SchwarzianDiskLimit, SchwarzianReparam — the Schwarzian thermodynamics of a long AdS₂ × S² region. With the boundary conditions (speed 1/ε, dilaton φ_r/ε), the action of Jackiw–Teitelboim gravity on the disc tends to S₀ plus the Schwarzian action, with S₀ = πℓ²/G and C = φ_r/(2G). The quantized theory gives E(β) = 3/(2β) + 2π²C/β² and S(T) = S₀ + 4π²CT + (3/2) log T + constant. The boundary conditions are placed by hand, and equivalence with a path integral is not claimed.
- NeckBlackHole, NeckEternal — the embedding of the region, its bifurcation surface, and its form as the near-throat limit of a near-extremal black hole, whose thermodynamics gives the same coupling C.
- BismutFrame, TorsionYangMills, TorsionLowOrder, StandardEmbeddingHeadline — connections with torsion and the standard embedding. For the order-α′ equations taken as a starting point, the whole system is equivalent to the equations without α′ terms, and the gauge-field equation is not an independent condition. The derivation from the heterotic action, and the contribution of varying the torsionful connection, are inputs.
- ConformalFlatYangMills, DumbbellMetric, DumbbellSpinConnection — for a metric U²δ in four dimensions with ΔU = 0 the spin connection satisfies the Yang–Mills equation, applied to the Euclidean closed and AdS₂ × S² regions. These are not solutions of the metric equation of that system.
- MeasureUnique, FlowInvOpen — the semiclassical limit measure is unique for a given limit functional, among measures that are finite over compact sets and carried by the domain; its invariance under the flow no longer needs one compact set common to all points.
- GroundBarrier, GroundLevelBound — every square-integrable level of the uniform Yang–Mills Hamiltonian exceeds ½ at every coupling, so n + ½ is a level for some coupling exactly when n ≥ 1.
- AffineDilation, ClassicalOrbits — the dilation operator on L²((K₀, ∞), dK) in explicit form, and the statement that (K, T) labels the classical orbits with K > K₀ one-to-one.
- NeckHedgehogGauge, NeckHedgehogDirac — the gauge transformation from the hedgehog field to the abelian monopole, and the matching of the two Dirac operators away from the poles.
- NeckGeodesic, EllipsoidRotation — geodesic edges have zero total curvature; rotations of quadratic harmonics correspond to conjugation of symmetric matrices.

Added in version 2.0.1

The additions are grouped by result. A star (*) stands for a family of modules with the same prefix. FILE_GUIDE.md lists every module, and docs/CLAIM_STATUS_JA.md (in Japanese) gives, for each of the 182 ledger items, the theorem names, the exact statement proved and its limitations.

Quaternions, connections and representations

- GaugeConnectionAssembly, GaugeConnectionCurvature, GaugeCurvatureCovariance, SpinConnectionUnique, SpinFrameDerivatives, SpinLieRepresentation — gauge fields as connections, forces as curvature, covariance for smooth fields, and uniqueness of the spin connection.
- BerryWigner* (additions) — the Berry and Wigner connections are not gauge-equivalent, now for smooth gauge transformations and with the Lorentz action.
- Gleason* — steps towards the frame-function form of Gleason's theorem; the full theorem is not claimed.
- GeneralCG*, Q6GeneralSpinComposition, WeightBasisLadderOperators, Sl2Strings — addition of angular momenta for general spins.
- RepresentationIrreducibility, SymmetricUtiyamaInvariant, LovelockAssembly, LovelockFourDimAssembly — irreducibility results and the invariants used to fix the action.

Three-dimensional Cartan frames

- CodazziGeneralSolution — at a point with distinct Ricci eigenvalues, the first-stage linear equations have a general solution given one-to-one by four numbers. This is a pointwise statement; the existence of such a metric is not claimed.
- SecondStage*, RankLowerSemicontinuity — the 21 second-stage equations for 12 unknowns have rank 12 on an open dense set of real points where B = 0, with at most two independent compatibility conditions there. B is written as a quadratic form without cross terms.

Dumbbell geometry and the Einstein–Yang–Mills system

- Dumbbell* (additions), JunctionClassificationAssembly, IsraelNormalStressWeakFormAssembly — time-symmetric slices with W = r′: away from r = 0 and W² = 1, conformal flatness is equivalent to r² + ℓ²r′² = ℓ². All C¹ solutions on the line are r = ℓ cos θ(x/ℓ), where θ runs at unit speed and may rest only at multiples of π; the resting intervals are the AdS₂ × S² pieces. The jump conditions are given in weak form.
- ConformalFlatHeadline, ExtremalSphereValues, StaticConformalFlat, CylinderNoStatic, SuperpositionNoGo — within conformally flat configurations, r″ at the extremal sphere takes only the values 0 and −1/ℓ, so a connected family with continuous r″ cannot pass from one to the other; static magnetic solutions reduce to AdS₂ × S²; the sum of the two conformal factors is never a solution.
- WeylMassAssembly, WeylMassMagneticSelfEnergy — the Weyl invariant equals mass minus magnetic self-energy.
- CapLinearizedEquations, CapLinearClassification, CapOrbitGroup, CapOrbitSolutions, ResidualGauge — linear perturbations of the closed region, the residual coordinate transformations (three conformal Killing vectors forming sl(2, ℝ), and rotations), and the solutions they generate.
- CapGegenbauer, CapTestField — the test field W on the closed region with fixed metric: Gegenbauer modes with ω² = (n + 2)² − 3. Completeness is meant in the sense that a field with all coefficients zero vanishes.
- NeckGrowthMode, NeckGrowthHeadline, NeckCollapseExact — a growing mode of W on the AdS₂ × S² region, vanishing at the junction, constructed by shooting; for L/ℓ ≥ 13/2 it grows by more than a factor e before the collapse. The metric is held fixed.
- HiggsReduction, HiggsNeckStability — stabilization of that region by a Higgs field.
- NullFocusing, NullSplit*, RiccatiFocusing — the Raychaudhuri equation derived from a four-dimensional 2+2 metric without shift, and focusing of light rays from T_uu ≥ 0, which is proved for Yang–Mills fields.
- RotatingNeck* — the rotating counterpart of the AdS₂ × S² geometry.
- WedgeLinear*, R2PhiAuxA*, HorizonValidatedStep, FuchsGoursatCore — linear perturbations in the wedge, further terms of the auxiliary system near the horizon, and a validated step of the evolution.
- EYMD* — the spherically symmetric Einstein–Yang–Mills–Dirac system, reduced from all components of the four-dimensional equations, with propagation of the constraints.

Dirac fields

- S3Dirac*, SphereDirac*, ConformalDirac* — the Dirac operator on S³, its spectrum and eigenfunctions, and conformal covariance.
- MonopoleDirac*, MonopoleZeroMode*, TwistDirac*, NeckFrameDirac, NeckDiracSplit — zero modes on S² in a monopole background, their number 2|q| and chirality sign q. On AdS₂ × S² each isospin component gives one massless two-dimensional fermion. The index is the difference of the dimensions of the zero-mode spaces; the Atiyah–Singer theorem is not used.
- SelfDualCurvature, SelfDualMassShell, SelfDualUniform — the self-dual connection of the closed region, A = c e with c = 1 + iȧ; its curvature is the self-dual part of the spacetime curvature, and its constraints reproduce the Friedmann equation. The match of |c| and arg c with the mass-shell formulas is a correspondence of formulas.
- DiracLimitPoint, DiracLimitPointCap — the limit-point property of the radial operators.
- FoldyWouthuysenStaticField — the Foldy–Wouthuysen transformation in a static external field.

Quantum fields and back-reaction

- ScalarStressCap, DiracStressCap, VectorStressCap, ScalarTraceAnomaly, QuantumStressBackreactionAssembly — the renormalized stress tensor of free conformal fields on the closed region and its back-reaction.
- Meron* — the second variation of the Yang–Mills action around the meron, with the full list of levels and multiplicities.
- TTTensor*, Graviton* — transverse traceless tensors on S³ (eigenvalues −(n² − 3), n ≥ 3, multiplicity 2(n² − 4)), the linearized Einstein equations on the closed region as oscillators of integer frequency, and their Fock space.
- CoupledTensorModes, TensorPerturbation, TensorMixingHeadline, MixingSelection — the selection rules for mixing between gravitational waves and gauge-field perturbations, and the resulting pair of coupled equations.

Ellipsoids, Pati–Salam and the internal space

- Ellipsoid*, SphereFirstVariation, SphereHarmonic* — deformations of spheres. For ellipsoids of S⁹ with two axis lengths, the volume-normalized total scalar curvature is E/E₀ = 1 + (77/540) tr φ² − (11/540) tr φ³ + …, and the round sphere is the only stationary point of this family.
- XTenHeadline, Ellipsoid54Decomposition, OrthogonalLieIrreducible — these deformations form the irreducible 54 of so(10), which splits as (1,1) + (3,3) + (1,20′) + (4,6). The adjoint inside (3,3) is only a candidate for a Higgs field.
- EllipsoidCliffordAlgebra, EllipsoidDirac*, BetaNeckEllipsoidClassification — Dirac operators on deformed spheres.
- PatiSalam*, SpinorSixteen, SpinorPatiSalamDecomposition, Hypercharge* — SO(10) → Pati–Salam and the charges of one generation; the obstruction to an independent hypercharge from SU(2) alone.

Thermodynamics

- Schwarzian* — the Schwarzian system written as H = (p² + e^x)/(2C) and quantized: eigenfunctions, the density ρ(E) = (4C/π²) sinh(2π√(2CE)) obtained from their normalization, and its partition function. The path-integral statement of one-loop exactness is not used, and completeness of the eigenfunctions is not proved. Its derivation from the geometry of a long AdS₂ × S² region was added in version 2.0.2.
- RNEuclideanAction, SchwarzschildEuclideanAction, EntropyAreaAssembly, AttractorEntropyAssembly, HawkingPageAction, XI6HawkingPageLambda — Euclidean actions, entropy and phase comparison. The rule that fixes the period (and with it S = A/4G) enters through the Euclidean method.
- NeckActionGaussBonnet, NeckActionHeadline, NeckPatchGaussBonnet — the Euclidean action of the AdS₂ × S² region with a magnetic field: volume plus boundary term equal (ℓ²/2G)(Σ(π − θ_i) − 2πχ) on regions divided into quadrilaterals. The Gauss–Bonnet formula is proved, not assumed.
- JuttnerMaxwell, TolmanEhrenfest*, UniformYangMills* — relativistic gases, local temperature, and uniform Yang–Mills fields.

Minisuperspace quantum gravity

- UniformEinsteinYangMills, UniformActionWdw, UniformModeStates, UniformFactorization — the Wheeler–DeWitt equation of the uniform universe from the four-dimensional action, its states and its factorizations.
- Affine*, PhysicalInnerProduct*, PhysicalStateUnique, InvariantInnerProductUniqueness — the physical inner product. If the commutation relation holds in integrated form, K̂ > K₀ and the representation is irreducible, it is L²((K₀, ∞), dK) up to unitary equivalence. The classification theorem of Gel’fand and Naimark is not used.
- CanonicalAction, ConstraintAlgebra, ConstraintJets, ConstraintUniqueness — the Hamiltonian and momentum constraints of the spherically symmetric theory from the action, their algebra, and their form as a mass function.
- FiniteCouplingLevel, FiniteWave, ShootingInterval, ShootingLevel, Confining* — the uniform Yang–Mills Hamiltonian p²/(4K) + K(1 − f²)², K = 3π²/g². For every n ≥ 1 there is a coupling at which n + ½ is an exact eigenvalue. This does not select a value of the coupling.

The semiclassical limit

- SemiclassicalWigner, SemiclassicalLimit, SemiclassicalFlow, SemiclassicalExamples — for solutions of ε²G^{AB}∂_A∂_BΨ = UΨ that are locally bounded in L², the Wigner functionals converge along a subsequence as ε → 0, and the limits satisfy the constraint and flow equations. No clock variable is chosen.
- RieszMeasure, VagueLimit, VagueComplex, Husimi*, Measure* — every such limit is integration against a nonnegative measure on phase space, carried by the constraint surface h = 0.
- LipFlow, Moll*, InvMeasure, InvLocal, SemiclassicalFinal — that measure is invariant under the Hamiltonian flow for as long as the flow stays in a compact subset of the domain.
- EigenSystem, EigenEnergy, Packet* , GaussPacket, SemiclassicalClock — in the uniform universe, every classical orbit on h = 0 whose scale factor does not vanish identically is realized by exact solutions; the limit measure is dη along the orbit, with mass π. Conditioning the same solutions on the scale factor x near x_* gives, as ε → 0 and then as the window shrinks, the classical value f(η_*) in each of the two branches.

One theorem for the spherically symmetric theory

- SphericalTheoryEntry — the headline theorems of the sectors (action and field equations, canonical form, uniform quantum states, residual symmetry, known limits, Dirac fields, thermodynamics, geometry, junction) collected in one conjunction. It adds no new content, and the quantum equation of the whole theory is not part of it.

Checks on the statements themselves

- HypothesisType, Nonempty* — for the theorems named in completed ledger items, examples showing that their hypotheses can be satisfied, generated from the types of the theorems.
- ClaimAssembly*, *Assembly, *Headline — theorems that state a whole ledger item in one conjunction.

Quaternions, octonions and the quantum sphere

- Basic — the common imports.
- QuaternionBasics — quaternion conventions i² = j² = k² = ijk = −1, multiplicativity of the norm, the real form ℍ → M₂(ℂ) with det ρ(q) = |q|², and the Hopf map q ↦ q x q̄.
- RealFormsQuantumMetric — the real form ρ is injective with ρ(q̄) = ρ(q)†; unit quaternions go to SU(2); the quantum metric of the mass shell.
- QuaternionCommutantSO4 — the commutant of su(2)_L inside so(4) (left and right multiplication matrices).
- QuaternionMechanics — Kepler motion through the Kustaanheimo–Stiefel map x = q i q̄, and geodesics written with quaternions.
- FueterOperatorSquares — conventions for the quaternionic derivative operators and the formula for their squares.
- FueterFamousEquations — Maxwell's equations as one biquaternionic equation, Vec² = −Δ, the mass shell and the Lorenz gauge in that language.
- CyclicMatrixKernels, CyclicFamilyOperators, FactorizationClosure — the coefficient matrix of the cyclic family of operators: rank, left and right kernels, and its derivation from the operator family.
- OctonionAlgebra — octonions by the Cayley–Dickson construction and their basic identities.
- CayleyFormSplitting — the Cayley 4-form on ℝ⁸ splits 2-forms into eigenvalues 3 and −1, of dimensions 7 and 21.
- SelfDualTwoForms — 2-forms on ℝ⁴ = ℍ split into self-dual and anti-self-dual parts.
- NullFieldNilpotent — an electromagnetic (or Yang–Mills) field is null exactly when the associated 2 × 2 complex matrix is nilpotent.
- LorentzPolarDecomposition — the Lorentz group as rotations times boosts (polar decomposition in SL(2, ℂ)).
- SphereHyperboloidDuality — the quantum sphere and the relativistic hyperboloid are two real slices of one complex quadric, det M(z) = z₀² + z₁² + z₂² + z₃².
- BerryWignerConnections — the Berry and Wigner connections are not gauge-equivalent for E > m.
- OpenHemisphereBijection — Q(p) = (m/E, p/E) is a bijection from ℝ³ onto the open upper hemisphere of S³.
- QuantumSphereHyperboloid — the quantum sphere and the mass-shell hyperboloid in momentum space, and how they meet.
- HyperbolicCurvature — the metric (δ − pp/E²)/m² on momentum space has curvature −1.
- HyperbolicBPSMonopole, HyperbolicBPSMonopoleClosed — the BPS monopole on H³ built from the Berry connection and a Higgs field; the BPS equations hold.
- MonopoleLangevin — the BPS monopole profile and the Langevin function of a classical spin on the sphere.
- GaussMapEmbedding, GaussMapMassAngle — the Gauss map of an embedded surface of revolution, and sin²χ = 2Gm/r derived from it.
- S3ParallelizingTorsion — the parallelizing torsion of S³ = SU(2) from quaternion commutators, and flux quantization.
- TangentBundleWinding — the tangent bundle of S² as the monopole bundle of charge 2: Euler characteristic and first Chern number.
- DiagonalClassNonexistence — no solution in the diagonal class of three-dimensional metrics.
- EllipsoidConformalEigenvalue — the ellipsoid and conformal families agree at second order.
- StrictWindowFlatLimit — the strict window inequality and a nontrivial flat limit.
- WignerRotationHolonomy — the Wigner rotation as the holonomy of a spin connection on the mass shell.

Quantum mechanics from the quaternionic structure

- G1RealStructures — M₂(ℂ) = ℍ ⊗ ℂ with two real structures: one gives SU(2) and the Euclidean slice, the other gives Hermitian matrices and the Minkowski slice.
- Q1CanonicalCommutator — the i in [x, p] = iħ is the central imaginary unit of M₂(ℂ), not one of the quaternion units (all candidates square to −1; the central one is singled out).
- Q2SchrodingerLimit — from the exact Foldy–Wouthuysen form of the Dirac Hamiltonian, through the Pauli equation, to the spin-independent Schrödinger equation.
- Q4FubiniStudy — the natural metric on pure states is the Fubini–Study metric: cos² d(ψ, φ) = |⟨ψ|φ⟩|²/(‖ψ‖²‖φ‖²).
- Q4QuantumGeometricTensor — on CP¹, the real part of the quantum geometric tensor is the Fubini–Study metric and the imaginary part is the Berry curvature.
- Q4BlochSphere — the correspondence between CP¹ and the Bloch sphere; the Fubini–Study distance is half the Bloch angle.
- Q4FubiniStudyCP2 — the Fubini–Study metric tensor of CP² in affine coordinates, as a 2 × 2 matrix.
- Q4QGTGeneral — the quantum geometric tensor on the projective space of any complex inner product space: Hermitian, real part nonnegative, phase invariant, vanishing along ψ.
- Q5BornRule — |⟨ψ|φ⟩|² satisfies the probability axioms on ℂⁿ; on ℂ² it is a function of the Fubini–Study distance only, and among the powers |⟨ψ|φ⟩|^{2k} only k = 1 sums to 1 over a basis. Gleason's theorem is not formalized.
- Q5FSDistanceMetric — the Fubini–Study distance satisfies the triangle inequality and equals the geodesic distance (through the Bloch sphere).
- Q5GeodesicEquation — the Fubini–Study geodesic equation on CP¹, solved by the meridians.
- Q6AngularMomentumSU2 — SU(2) as unit quaternions: the su(2) relations, the Casimir j(j + 1), and the addition of angular momenta in quaternionic form.
- F8SpinStatistics — a 2π rotation acts as −1 on spinors and as +1 in the adjoint representation, and a 4π rotation is the identity. The spin–statistics theorem itself is not formalized.

The hydrogen atom on S³ (Fock's projection)

- Q3HydrogenSO4 — algebraic core: bound states correspond to harmonic polynomials on S³, with SO(4) symmetry.
- Q3FockProjection — algebraic core of harmonicity under the stereographic projection of momentum space.
- Q3SphericalLaplacian — the polynomial core of the eigenvalue equation Δ_{S³}Y = −k(k + 2)Y.
- Q3OperatorCommutators — commutators of the angular-momentum and Runge–Lenz operators on polynomials.
- Q3RotationInvariance — rotation invariance: [R_ij, Δ_{S³}] = 0.
- Q3SphericalLaplacianCoords, Q3SphericalLaplacianAxisym, Q3SphericalLaplacianAxisymCubic — the zonal and axisymmetric forms of Δ_{S³} in hyperspherical coordinates agree with the ambient form (examples up to degree 3).
- Q3SphericalLaplacianPhi, Q3SphericalLaplacianPhiTwo, Q3SphericalLaplacianPhiThree — the full hyperspherical form, checked on all harmonic examples of degree 1 and 2 that depend on φ.
- Q3SphericalLaplacianBridge, Q3SphericalLaplacianClairaut, Q3SphericalLaplacianGlobalC2 — the bridge between the coordinate and ambient forms for general smooth functions, including Clairaut's theorem and its C² hypothesis.
- Q3SphericalLaplacianLBZonal, Q3SphericalLaplacianLBFull — the same operator derived from the Laplace–Beltrami definition on the manifold (zonal case, then general).
- Q3SphericalLaplacianBridgeFull, Q3SphericalLaplacianBridgeFullMain, Q3SphericalLaplacianBridgeFullGlobalC2 — the full bridge for general C² functions.
- Q3FockKernel — the analytic part of Fock's method: the kernel eigenvalue 2π²/(k + 1) and the energies E_n = −1/(2n²).
- Q3LRLConservation, Q3LRLTimeDerivative — conservation of the classical Laplace–Runge–Lenz vector, algebraically and as dA/dt = 0.
- Q3LRLSymmetrization — the symmetrized quantum Runge–Lenz vector tends to the classical one.
- Q3LRLRadialUnit, Q3SliceClairaut, Q3RotGenDeriv, Q3LLCommutator, Q3LSymCommutator, Q3LRLVectorC — derivative and commutator formulas, in a function model, needed for the full quantum vector A′ = sym − mk r̂.
- Q3LRLVectorProperty — A′ is a vector operator, [L_i, A′_j] = iħ ε_ijk A′_k (polynomial model).
- Q3LRLClassicalLimit — A′ tends to the classical vector as ħ → 0 (function model).
- Q3WavePacketMoments, Q3WavePacketSecondMoments — first and second moments of a one-dimensional Gaussian wave packet; the uncertainty relation is saturated.
- Q3WavePacket3D, Q3WavePacket3DSecondMoments, Q3WavePacketCrossMoments — the same in three dimensions, with ⟨L⟩ = x₀ × p₀.
- Q3WavePacketPLExpectation, Q3WavePacketPLExpectation12, Q3WavePacketPLAssembly, Q3WavePacketPLAssembly12, Q3WavePacketPLAssembly2, Q3WavePacketSymVector — closed forms of ⟨p × L⟩ and ⟨sym⟩ on the packet, component by component, assembled into a vector.
- Q3Erf, Q3RadialMean, Q3SphericalMap, Q3RotationFrame, Q3SphericalFubini, Q3UnitVectorMean, Q3UnitVectorMean3D — the closed form of ⟨r̂⟩ for an isotropic packet, through the error function and spherical coordinates.
- Q3AprimaAssembly — ⟨A′⟩ = ⟨sym⟩ − mk⟨r̂⟩ for an isotropic packet, and its limit ħ → 0.
- Q3SymCOperatorId, Q3SymCOperatorId12, Q3SymDiffNorm — the operator behind ⟨sym⟩ is identified, and the operator difference is bounded in L² norm on the packet.
- Q3AprimaUniform — the limit ħ → 0 of ⟨A′⟩ is uniform over the packet family, with an O(ħ²) bound.

Three-dimensional Cartan frames

- MovingFrame — Cartan's moving frame in three dimensions, as algebra on a ring of smooth functions.
- C2FirstStage, FirstStageSolution — first stage of the frame equations for the class with three distinct Ricci eigenvalues, a Codazzi Ricci tensor and constant σ₁, σ₂.
- CoefSplitBj, CoefSplitK0, CoefSplitK1, CoefSplitK2, CoefSplitK3, CoefSplitRow3, CoefSplitRow6, TorsionLeftKernel, TorsionRow3, TorsionRow6, TorsionRows0To2, TorsionRows4To5, TorsionRows7To8, TorsionRows9To11 — the second-stage torsion equations hold on this class, row by row (coefficients split by computer algebra and proved in Lean).
- SecondStageCompatibility, SecondStageRank12 — the second-stage compatibility condition and the rank 12 of its coefficient matrix.
- BjVanishesOnC2 — the quantities B_j vanish on this class.
- BochnerKappaSign — the pointwise consequence of the Bochner identity for κ.
- AlignedNoGo — no solution of this class has eigenvalue gradients along e₀.

Classical physics and general relativity

- VariationMethod — the convention used for every first variation in the archive.
- CurvatureJetAlgebra — Christoffel symbols and curvature from the jet of the metric, in coordinates.
- BianchiSecond — the second Bianchi identity, in gauge-theory form and for the Riemann tensor.
- ContractedBianchiNormal — ∇^a G_ad = 0 at a point in Riemann normal coordinates.
- FrameCoordinateEinstein — frame and coordinate contractions of the Riemann tensor agree.
- CartanEinstein — the nonlinear Einstein equations from the first-order (Cartan–Palatini) action at a point, with and without matter.
- CartanTorsionLorentz — the connection variation vanishes iff the torsion vanishes; Lorentzian signature; correspondence with coordinates.
- GeodesicEquation — the geodesic equation as an Euler–Lagrange equation.
- LinearizedGravity — linearized gravity, gravitational waves and the Newtonian limit.
- ClassicalMechanicsLaws — Kepler's laws, the oscillator and rigid-body energy, as algebra with a time derivation.
- ContinuumFieldLaws — electrostatics and continuum laws, with commuting derivations.
- SpecialRelativityLaws — the mass shell, boosts, velocity addition and the field invariants.
- MaxwellFromAction — Maxwell's equations (Gauss, Ampère, Faraday, charge conservation) and analytical mechanics from an action.
- MaxwellEquationsDerivation — Maxwell's equations from geometry, separating the Bianchi identity from the equations of motion.
- YangMillsVariation — the first variation of the SU(2) Yang–Mills action, and its U(1) reduction.
- GaugeCovariance — A′ = gAg⁻¹ + g d(g⁻¹) gives F′ = gFg⁻¹ in any noncommutative ring with a derivation.
- RelativisticFluidMHD — relativistic fluids and magnetohydrodynamics from the action and the conservation laws.
- ActionFromAxioms — the action is fixed by geometric axioms: uniqueness of the Maxwell term and of the Fierz–Pauli term, and the θ term is a total derivative.
- PeriodicIntegrationByParts — integration by parts without boundary terms for periodic and Dirichlet functions.
- RayleighSchrodingerPerturbation, PerturbationGeneralLevels — second-order Rayleigh–Schrödinger perturbation theory for nondegenerate levels.
- LichnerowiczIndexZero — the index vanishes in odd dimensions and the round S⁹ has no Dirac zero modes (Lichnerowicz).
- CliffordDiracInputs — the inputs D(fψ) = (n/2)fψ + df·ψ and their consequences, proved as theorems.

- G2UnifiedAction — gravity, Yang–Mills and a finite-dimensional Dirac model in one action density: the total first variation vanishes iff each sector's does, giving 8G_{μa} = (T_YM + T_D)_{μa}, the Yang–Mills equations and Dm ψ = mψ. The continuum Dirac action is not varied.
- G3ClassicalLimits — the chain of limits from that action to Newton's gravity, special relativity, Maxwell's equations and Kepler's laws, as one list of theorems.

Characteristic initial-value problems

- WaveCharacteristicData, WaveCharacteristicUniqueness, WaveDataContinuousDependence — the characteristic problem for the linear wave equation: existence, uniqueness and continuous dependence on the data.
- CharacteristicGronwall, CharacteristicUniqueness, CharacteristicDependence — a two-variable characteristic Grönwall inequality, uniqueness and continuous dependence for semilinear systems.
- GoursatExistence — existence for semilinear Goursat problems by a contraction in a weighted norm.
- LinearCharacteristicStability — a stability estimate for the linearized system.
- WaveCharacteristicIntegralEquation, WedgeIterationMap, WedgeRhsLipschitz, WedgeC1Norm, WedgeC1Metric, WedgeDerivContraction, WedgeC1Contraction — local existence for the quasilinear wedge system with r ≥ r₀ > 0 on small characteristic rectangles: integral equation, iteration map, Lipschitz bounds and a C¹ contraction.

The spherically symmetric Einstein–Yang–Mills system

- SphericalTheory — the entry point that imports the spherically symmetric modules.
- SphericalCanonicalAction — the action reduced to two dimensions and its canonical form.
- ReducedActionVariation, ELAlphaMatching — the field equations from the variation of the reduced action, and their match with the equations used elsewhere.
- EinsteinTensorSphericalMetrics, FourDimensionalMatch — the Einstein tensor of spherically symmetric metrics from the Levi-Civita formula; all components of the four-dimensional equations agree with the reduced ones, without symmetric criticality.
- EYMInitialData — the configuration is initial data for SU(2) Einstein–Yang–Mills, and W = r′ is the spin-connection condition.
- UnifiedEquationPhases — the Hamiltonian constraint and its three phases.
- ConstraintPropagation, GoursatEvolutionConstraints — the constraints are preserved by the evolution.
- MinMassFromConstraints — the constraints give ℓ² = 4πG/g² and the minimal mass m ≥ √π M_Pl/g.
- ConformalFrameOmega — the closed and the AdS₂ × S² regions as conformal multiples of the Einstein static universe ℝ × S³; □̂Ω = Ω.
- DumbbellShapeBasics, DumbbellShapeCircle, DumbbellBogomolnyBound — time-symmetric conformally flat slices satisfy r′² ≤ W²; in the equality case r² + ℓ²r′² = ℓ² and the AdS₂ × S² solution is the envelope; the Weyl invariant equals mass minus magnetic self-energy.
- ConstantAreaSlices — data of constant areal radius r₀ obey W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²).
- ShapeFluctuationsAreaVolume, GeneralShapeModes — shape fluctuations of the cross-section, fixed volume and fixed area; the two graviton polarizations.
- SliceGlobalPhases — spherically symmetric slices and their global phases.
- CapNeckIntegrals — integrals over the closed and the AdS₂ × S² regions.
- StaticDumbbellNonexistence, UltrastaticSphereNoGo — no static solution of this shape; the S³ phase is not static without a cosmological constant.
- StaticSmoothnessMap — static solutions with a cosmological constant: no static minimum of r, cylinders with Λ ≤ 1/(4ℓ²), the Einstein static universe with Yang–Mills, and numerically reproduced closed static solutions.
- ThroatIsometrySL2 — the three conformal Killing fields of the rigidity theorem are isometries of the AdS₂ part.
- WavefrontEvolution — wavefronts, collapse and clocks in the double-null equations.
- CapKretschmannBlowup — the collapse of the closed region shown by the Kretschmann invariant.
- NeckThroatCollapse — finite-time collapse of the AdS₂ × S² region, without assuming a differential inequality.
- NeckInstabilityThreshold — the instability time scale of the W mode (m²ℓ² = −1, below the BF bound) and a length threshold.
- NeckDilatonEquation — the dilaton equation and the motion of the two regions.
- HiggsSupportedNeck — the AdS₂ × S² region supported by a Higgs field (Einstein–Yang–Mills–Higgs).
- AttractorNeckRadius — the attractor mechanism fixes the AdS₂ × S² radius.
- NoKillingSpinorCap, NoKillingSpinorCollapse, NoKillingSpinorSymmetric — a collapsing configuration admits no Killing spinor, so it is not BPS; the external inputs are separated.
- FlatLimit — the Schwarzschild field with M = 0 is flat.
- SchwarzschildVacuumSolution, SchwarzschildAnalytic — Schwarzschild in double-null coordinates, verified with analytic derivatives.
- ReissnerNordstromSolution, ReissnerNordstromAnalytic — Reissner–Nordström in double-null coordinates, verified with analytic derivatives.
- BartnikMcKinnonOrigin — the formal origin data used for shooting the Bartnik–McKinnon solutions.
- SphericalDiracThermoClose — consistency with a Dirac field, and thermodynamics, in the spherically symmetric system.
- CompletionNeckDynamics, OmegaCloseItems, OmegaLastItems, OpenItemsSplit — remaining items restated and their provable cores closed (trapped regions, sphaleron direction, back-reacted perturbations).

Junction conditions

- SphericalJunction — the Gauss–Codazzi decomposition and the junction conditions for spherical slices.
- CodazziMomentumConstraint — the Codazzi equation (momentum constraint) for spherical slices.
- IsraelGeneral — the Israel conditions for a general non-null hypersurface.
- IsraelJunctionFromCurvature — the junction conditions derived from the Levi-Civita curvature and the Yang–Mills stress.
- NullShellJunction — the spherically symmetric null junction (Barrabès–Israel) from the distributional Einstein equations.
- NullDiscontinuityStress — the jump of the stress at a null weak discontinuity.
- DistributionalShellEquations — the equations as distributions, with the values on the two sides made explicit.
- DumbbellJunctionNecessity, CapNeckGluing — the junction at the time-symmetric equator: the radius a = ℓ, and the AdS₂ × S² region cannot open to flat space.
- JunctionUniqueness — the junction is unique for magnetic, time-symmetric data of spin-connection type.
- RootJunctionJump — the junction is C¹ but never C²; the constraint allows exactly the two values r″ = 0 and −1/ℓ; the curvature and energy jumps.
- RealFunctionJunction, RealFunctionClosings — the final junction theorems re-proved with real functions; the total energy as Misner–Sharp mass.

The wedge between the two null fronts: existence, uniqueness, energy

- WedgeEYMSystem — the double-null formulation of the spherically symmetric Einstein–Yang–Mills system in the wedge.
- WedgeConstraintPropagation, WedgeTransportODE, WedgeTransportIntegratingFactor, WedgeTransportAnalytic — the constraints propagate by transport, ∂_v C_u = −(r_v/r)C_u, and C_u·r is constant along v.
- WedgeCornerConditions — the corner conditions at the vertex of the wedge, derived from the equations.
- WedgeExistence, WedgeLocalExistenceGeneral — local existence for C¹ characteristic data with r, Ω > 0 at the corner.
- WedgeDifferenceSystem, WedgeDifferenceEnergy, WedgeDifferenceEnergyROm, WedgeDifferenceCoefficientsBounded, WedgeCompactBounds, WedgeUniqueness — uniqueness of C² solutions with r, Ω > 0, by an energy estimate for the difference.
- WedgeDependence — continuous dependence on the C¹ data.
- WedgeContinuation — the obstruction to global extension.
- WedgeEnergyIdentity, WedgeEnergyAnalytic, WedgeEnergyBalance — the energy identity of the W equation and its flux balance on rectangles.
- WedgeMisnerSharpMass, WedgeVacuumReduction — conservation of the Misner–Sharp mass in vacuum, and the vacuum reduction.

Horizons in the wedge

- WedgeGaugeFixing, WedgeCornerScale — gauge fixing and scaling of the characteristic data.
- WedgeOmegaZeroOrder, WedgeLocalNoZero, WedgeContinuationNoZero — the order of the zeros of Ω, and Ω has no zero near the data.
- WedgeCouplingDivergence, KruskalCouplingLimit, KruskalOmegaLimit — the gauge coupling A = Ω/(2r²) diverges where Ω does; the Kruskal-type limits.
- WedgeHorizonClassification, WedgeHorizonCorrespondence — under the correspondence hypothesis, simple zero ⟺ finite temperature and finite proper length to the horizon, double zero ⟺ extremal, T = 0 and AdS₂ × S².
- RNHorizons, RNLogDerivative, RNExtremalDoubleZero, RNExtremalNearHorizon — Reissner–Nordström horizons r± from M and Q, the double zero at extremality, and the near-horizon form.
- WedgeHorizonFirstZero, WedgeHorizonFirstExit, WedgeHorizonRApproach, WedgeHorizonRatioODE, WedgeHorizonRatioLimit, WedgeHorizonRhoCandidate — the first zero of Ω, the approach of r to the horizon, and the candidate reparametrization ρ.
- WedgeHorizonDefectSource, WedgeHorizonDefectSourceDeriv, WedgeHorizonDefectSourceDerivClosed, WedgeHorizonDefectTransport, WedgeHorizonDefectTransportU, WedgeHorizonDefectConstancy, WedgeHorizonDefectPropagation, WedgeHorizonDefectContinuity, WedgeHorizonDefectCorner, WedgeHorizonDefectRemainder, WedgeHorizonDefectRemainderExtremal — the defect of the correspondence satisfies a transport equation; with zero source it is constant along v.
- WedgeHorizonDefectZeroPoint, WedgeHorizonDefectZeroPointData, WedgeHorizonDefectCoeffZeros, WedgeHorizonDefectC1Zero, WedgeHorizonDefectB1W0Zero, WedgeHorizonDefectB1W0Zeros, WedgeHorizonDefectB1W0Deriv, WedgeHorizonDefectB1W0Count, WedgeHorizonDefectB1W0CritSign, WedgeHorizonDefectB1W0CritSignRight, WedgeHorizonDefectB1W0Threshold — the zeros of the defect coefficients, including the quartic P of B₁ at W = 0 and the signs at its critical points.
- WedgeHorizonOmegaTermBound, WedgeHorizonRProductData, WedgeHorizonRProductSign, WedgeHorizonRProductStrict, WedgeHorizonRProductUniform — r_u r_v is negative inside the wedge, with a uniform positive lower bound for its size away from the corner.
- ExtremalLimit, ExtremalThroatLength, NonextremalThroatLength — the extremal limit T → 0; the proper length to the horizon is infinite at extremality and finite otherwise.

- R1ConstraintRegularity — with the constraint C_u transported along the evolution, ∂_u²r is given by an explicit formula; the transport for actual solutions is still taken as a hypothesis.
- R2HorizonCorrespondence — the correspondence hypothesis Ω(u, v) = c·f(ρ(u)): a counterexample to the slice-wise form, a proof that one anchor point fixes c, and the interval version with ρ = r for Reissner–Nordström.
- WedgeHorizonRProductQuant — an explicit lower bound r_u r_v ≥ (4cc′/M²)(u₀v₀)ω² from bounds on the derivatives of W, on rΩ and on Ω.
- WedgeHorizonRProductDataBounds — the constants c′, M and ω computed from the characteristic data.
- WedgeHorizonRProductStrip — the bounds extended to thin strips next to the data surfaces (uniform continuity).
- WedgeHorizonDvWGrowth — ∂_v W on the ray v = 0 in explicit form, with a lower bound.

The wedge with data W ≠ r′

These modules treat junction data for which W = r′ does not hold. D̃ := √2√Ω W − (∂_v r − ∂_u r) is the diagnostic; D̃ = 0 ⟺ W = r′.

- E2GeneralConstraint — for such data the Hamiltonian constraint is linear in r″.
- E2TimeEvolution — at the junction point the breakdown of W = r′ is quantified, and it is confined to the Tolman side.
- E2LightCone — the double-null set-up for the diagnostic D̃, with D̃ = 0 at the corner.
- E2RayODE, E2RayUniqueness — D̃ = 0 on the characteristic ray v = 0 (an ODE and its uniqueness).
- E2RayNeck — D̃ = 0 on the other ray u = 0.
- E2MixedPartials — the symmetry of mixed partial derivatives, reduced to the C² regularity of r.
- E2DiffREquation, E2DiffOmWEquation — the first derivatives (∂_u r, ∂_u W, ∂_u Ω) satisfy a linear Goursat system.
- E2DiffRayData, E2DiffRayDataC1, E2NeckDataUniqueness — the characteristic data of that system, their C¹ regularity, and the explicit form s(v) = −√2 Ω(v) tanh(v/√2) on u = 0.
- E2DiffSystemUniqueness, E2DiffSystemIdentify, E2DiffSystemIdentifyUniq — uniqueness for the differentiated system, and identification of its solution with the actual derivatives.
- E2GoursatUV, E2DiffSystemLipschitz, E2DiffSystemEffBound, E2DiffSystemCoeffCont, E2DiffSystemEffContA, E2DiffSystemEffContAAsm, E2DiffSystemEffContB, E2DiffSystemEffContC, E2DiffSystemApply, E2DiffSystemRect, E2DiffCoeffLipschitz, E2DiffCoeffLipschitzRows12 — existence for the differentiated system: a Goursat existence theorem with (u, v)-dependent right-hand side, Lipschitz and continuity estimates, and localization to rectangles.
- E2DiffRaySolution — existence and uniqueness for the differentiated system with the actual ray data.
- E2DiffIntCand, E2DiffPropagate, E2DiffPropagateR, E2DiffPropagateW, E2DiffPropagateOm, E2DiffVolterra, E2DiffVolterraB1, E2DiffVolterraB23, E2DiffVolterraB23Lip, E2DiffVolterraB4, E2DiffVolterraB4Lip, E2DiffVolterraAsm — the candidate built by integration satisfies the original nonlinear equations (a Volterra system closed by Grönwall).
- E2Uniqueness16c, E2Uniqueness16c2, E2Uniqueness16c3, E2Uniqueness16c4, E2Uniqueness16c5 — uniqueness for the original system, assembled from the steps above.
- E2DtildeDeriv, E2DtildeMonoBridge, E2DtildeNumerator — explicit first derivatives of D̃; the sign D̃ < 0 inside (seen numerically) is reduced to ∂_u D̃ < 0, which remains open.
- E2ZGeR, E2Q1Gronwall — the inequality z ≥ r, and Q₁ = r² + W² − 1 ≤ 0 by Grönwall under stated conditions.

Quantum fields on ℝ × S³

- F1ScalarQuantization — the conformally coupled scalar on ℝ × S³: mode decomposition and the Fock space of a finite mode truncation.
- F1MultiModeFock — the Fock space of finitely many modes, with [a_i, a_j†] = δ_ij and the number operator.
- F2DiracQuantization — the Dirac field on S³: the canonical anticommutation relations of one mode and the two-mode Jordan–Wigner map.
- F2JordanWignerGeneral — the Jordan–Wigner map for N modes: the canonical anticommutation relations follow.
- F2DiracZeta — the Dirac zero-point energy on S³: ω = n + 3/2, and E₀ = 17/960 (Weyl: 17/1920).
- F3MaxwellYMQuantization — the Maxwell field and linearized Yang–Mills on S³: transverse modes ω_n = n with degeneracy 2(n² − 1).
- F3VectorSpectrum — the vector spectrum derived from the left-invariant frame: P² = GD + 2P − C, and curl eigenvalues k and −(k + 2).
- ZetaSpectralValues — ζ(−1) = −1/12 and ζ(−3) = 1/120 from Mathlib; the spectral zeta functions as combinations of Riemann zeta functions; zero-point energies 1/240, 11/120, 11/40 (SU(2) Yang–Mills) and 401/120 (transverse-traceless graviton).
- F4CasimirAnomalyMatch — comparison of the vacuum energy on S³ with the trace anomaly, E = (3/4)a_E in a conformally flat background.
- F4Closure — no rational (α, β) gives E = αa + βc for all fields at once; the scheme dependence is a finite R² counterterm, which shifts the energy by 36π²λ.
- F5ConformalTolman — conformal fields carry no particle creation under the conformal map from ℝ × S³ to the Tolman universe.
- F6HawkingModes — the Planck distribution ⟨n_ω⟩ = 1/(e^{2πω/κ} − 1) from |β/α|² = e^{−2πω/κ} and the bosonic normalization, without the Euclidean period rule.
- F6AnalyticContinuation — the ratio |β/α|² = e^{−2πω/κ} itself, from the analyticity of exp(i(ω/κ) log(−U)) in the lower half of the Kruskal U-plane (principal branch). Identifying the vacuum with this analyticity is a physical input.
- F7RunningCoupling — one-loop running of the SU(2) coupling, b₀ = (11/3)C₂, as coefficient arithmetic, and the running of ℓ² = 4πG/g². (WGC: ℓ²g² = 4πG at every scale holds by definition here; it is not a prediction.)
- F7MeronOneLoop — b₀ = 22/3 from the fluctuation spectrum on the meron background on S³: eigenvalues 2l(l + 1) + 2J(J + 1) − 2, ΔRes = −11/4, b₀ = −(8/3)ΔRes. Inputs are listed below.

Quantum fields on curved backgrounds and black-hole thermodynamics

- FoldyWouthuysenExact, FoldyWouthuysenExpansion, FoldyWouthuysenSecond — the exact Foldy–Wouthuysen transformation of the free Dirac operator, and the expansion to the Pauli equation with its order made explicit.
- S3DiracReduction — the Dirac operator on S³ reduced to the levels 3/2 − 3λ and 3/2 + λ.
- SpinCurvatureS3, SpinCurvatureProduct, SpinCurvatureS2 — spinor curvature identities on S³, S³ × ℝ and S² × ℝ.
- FermionDiracSpectrum — the Dirac spectrum on S³ and the zero modes on the closed region.
- DiracEndpointAsymptotics — endpoint asymptotics of the radial Dirac equation.
- HemisphereDiracHeatKernel — the quantum hemisphere and H³ are conformal; Dirac and heat-kernel results.
- HeatKernelA4Derivation — the heat-kernel coefficient a₄ from Gilkey's formula and finite-dimensional algebra.
- S9DiracPerturbation — second-order perturbation of the Dirac operator on S⁹.
- MonopoleZeroModes, ZeroModeL2Condition — monopole zero modes on S² and the condition for them to be square integrable.
- FRWQuantumStress, QuantumStressBackreaction, TraceAnomalyFRWDensity — the quantum stress of conformal fields on a closed FRW universe from the trace anomaly and conservation, and its back-reaction.
- NeckQuantumStress — the quantum stress on AdS₂ × S² and its back-reaction.
- ModeTimeEvolution — time evolution of a single stable mode.
- BlackHoleThermodynamics — Hawking temperature from the near-horizon form, and the laws of black-hole thermodynamics.
- SchwarzschildTemperature, ReissnerNordstromTemperature — T = 1/(8πM) and T = (r₊ − r₋)/(4πr₊²).
- MagneticChargeThermo — thermodynamics of the magnetically charged configuration.
- KMSFluctuationDissipation — the KMS condition, fluctuation–dissipation for finite systems, and the Planck integral.
- SecondLawPhaseTransitions — Raychaudhuri focusing, the second law, phase transitions, topological defects and trapped surfaces.
- JTFromReduction — the spherical reduction to Jackiw–Teitelboim gravity: ground-state entropy, Schwarzian and one loop.
- SchwarzianDensityEnsembles — the exact Schwarzian density of states, and agreement of microcanonical and canonical ensembles.
- SechFourthIntegral — ∫ 2 sech⁴ x dx = 8/3.

Minisuperspace quantum gravity and the Wheeler–DeWitt equation

- MinisuperspaceNeckAction, MinisuperspaceVariation, MinisuperspaceEulerLagrange, MinisuperspaceBoundaryTerms — the Kantowski–Sachs minisuperspace action from the four-dimensional action: variations, Euler–Lagrange equations, boundary terms and the supermetric.
- CanonicalFormalism — the Lagrangian and canonical forms of the minisuperspace system.
- KantowskiSachsWDW, QuantumSphericalWDW — the Wheeler–DeWitt equation for the spherically symmetric sector.
- NeckWDWReducedPhase — the reduced phase space of the minisuperspace model.
- WDWExactWKB, WDWTwoBranches — Ψ = e^{iaσ/ħ}/σ is an exact solution under both orderings: the WKB series stops at first order.
- WDWSymmetry, WDWComplexSymmetry, WDWAffineVariable, WDWMixedTerm, WDWMixedTermComplex, WDWMixedTermNonSymmetry — symmetry of the Wheeler–DeWitt operator; the mixed term is shown non-symmetric for the weight 1/a by explicit test functions.
- AffineQuantizationInnerProduct, PhysicalBranchAffine, PhysicalInnerProductStates, PhysicalInnerProductIntegral — the physical inner product from the reality conditions; it is a strictly positive explicit integral.
- WDWInternalClock — the scale factor as internal clock: a first-order Schrödinger equation for the exact branches.
- WDWBoundaryConditions, WDWBranchCombination, WDWOutgoingCorrespondence — at the singular boundary Ψ₊(0, b) = 1/σ(b) ≠ 0 with constant flux: tunneling type, not DeWitt or Hartle–Hawking.
- WDWSemiclassical, StationaryPhaseConditions — the semiclassical limit and the conditions for stationary phase.
- WDWWavePacketNonvanishing, WDWWavePacketClosedForm, WDWWavePacketPhase, WDWWavePacketSymmetry, WDWWavePacketDecay, WDWWavePacketDecayExplicit, WDWWavePacketZero, WDWWavePacketZeros, WDWWavePacketZeroUnique, WDWWavePacketZeroSpacing, WDWWavePacketGeneral, WDWWavePacketZerosGeneral, WDWWavePacketZeroSpacingGeneral, WDWWavePacketIntervalMono, WDWWavePacketSineZero, WDWWavePacketSymmetricWeight, WDWWavePacketAsymmetricWeight, WDWWavePacketPolyWeight, WDWWavePacketC1Weight — zeros of Wheeler–DeWitt wave packets: closed forms, decay, location and spacing of zeros, for several weight families and general intervals.
- OmegaQuantumGeometry — the quantum geometry of the conformal factor Ω.

- QG5bBouncePhase — half a period acts as Ω ↦ −Ω times e^{−iπc₀}; requiring the full period to act as the identity gives c₀ ∈ ℤ.
- QG5bCouplingChoice — c₀ = βE; for the Tolman universe (E = 1) the two cases become β ∈ ℤ or β ∈ ℤ + 1/2. The choice is left open.
- QG5bL2Review — the earlier semiclassical quantization with the Yang–Mills zero point included; corrected normalization [f, π] = i/(2β) (see the corrections below).
- QG5bF4ZeroPoint — the zero-point energies inserted into the condition; corrected Yang–Mills value 11/40 and sums 217/60 and 297/80.
- QG5cOmegaParity — even and odd states in Ω exist only for c₀ ∈ ℤ; for c₀ ∈ ℤ + 1/2 the half-period map squares to −1.
- QG5cGravityZeroPoint — the graviton zero point Σ_{n=3}^{N} n(n² − 4) = (N − 2)(N − 1)(N + 2)(N + 3)/4 (cut-off dependent).
- R3GravitonExcitedLevels — excited graviton levels n(m + 1/2) included in the wave packet.
- R3GravitonRenormalized — the cut-off-independent finite graviton contribution by zeta regularization. The frequencies ω = n are an input.
- QG8ClassicalLimit, QG8YMEnergy, QG8WavePacket, QG8Expectation — a Gaussian wave packet with ⟨Ĥ_YM⟩ = ε, so that ⟨a²⟩ follows the classical a = ℓ√ε cos η (uniform case).
- QG10JunctionSmoothing — in a superposition of the two branches, the expectation of the scalar curvature interpolates continuously and monotonically between the two classical values 6/ℓ² and 2/ℓ² at the C¹ junction.
- QG10WavePacketWeight — the branch weight determined by a Gaussian wave packet in the curvature variable.
- QG7bHarmonicProfiles, QG7bTHooftIdentity, QG7bTHooftQuadratic, QG7bMultivarLog — Yang–Mills fields from harmonic profiles ('t Hooft form): the identity F − *F = −η̄(ΔU/U).
- QG7bChainSum, QG7bPoissonFourier, QG7bChainPoisson, QG7bBetaLimits — the periodic chain sum: convergence, the Poisson formula, and the limits β → 0 and β → ∞.
- QG7bPartialFractions, QG7bPartialFractionsLimit, QG7bPartialFractionsUniform, QG7bPartialFractionsUniformLog, QG7bPartialFractionsUniformExp, QG7bPartialFractionsDeriv, QG7bPartialFractionsIntSum — the partial-fraction expansion Σ 1/(w − k) = π cot πw with uniform convergence and term-by-term differentiation.
- QG7cScalarFlat — for g = U²δ with ΔU = 0 the scalar curvature vanishes, so the bulk Einstein–Hilbert term vanishes.
- QG7cMultivarHarmonic, QG7cMultivarBR, QG7cChainSumLap, QG7cChainClosedForm, QG7cRadialOperator, QG7cRadialLap — the four-dimensional Laplacian of the harmonic profiles, finite chain sums and the closed form of U_β vanishes away from the axis.
- QG7cUBetaBridge — U_β assembled into the scalar-flat statement. U_β is not an Einstein–Yang–Mills solution (see below), so it is not a saddle.
- QG7cBoundaryFlux — boundary flux and GHY term of the radial profile: finite at infinity, a 1/ε² divergence at the inner boundary; the logarithmic term is not reproduced in this regularization.
- QG12ConformalFactor — every conformal direction lowers the Euclidean action (bulk second variation −c|∇φ|²), as in Gibbons–Hawking–Perry (1978).
- QG12NegativeModeCount, QG12DisjointBumps, QG12SmoothBump, QG12IntegralOrthogonality, QG12BilinForm, QG12BoundaryInvariance — negative subspaces of every finite dimension, built from smooth bumps with disjoint supports.
- QG12TTModes, QG12RicciBridge, QG12Lichnerowicz — the Ricci tensor of g = U²δ and the Lichnerowicz operator on TT tensors, with the literature dictionary of Gross–Perry–Yaffe (1982). These concern the U_β family and are conditional.
- H1SchwarzianMatch — dictionary between the Schwarzian (Jackiw–Teitelboim) side and the minisuperspace parameters, following Maldacena–Stanford–Yang (2016).
- H1MatterCoupling — the thermal two-point function for the complex dimension Δ = 1/2 + i√3/2 of the unstable Yang–Mills mode.
- H1BilocalAction — the bilocal kernel: symmetry, the zero-temperature and thermal cases, and covariance under composition.
- H2WormholeThroat — the Euclidean wormhole a = ℓ cosh τ is a solution, with minimal radius ℓ, and is the continuation η = iτ of the Tolman solution. Whether the Hilbert space becomes one-dimensional is not addressed.
- H3WModeCondensation — the Breitenlohner–Freedman violation m²ℓ² = −1 and its oscillating modes; candidate end point W = cos χ.
- H3CondensationEndpoint — the double-well potential V(W) = (1 − W²)²/4, the constant solutions, and the kink W = cos χ joining W = ±1.
- QG11LinearWaveEnergy — energy conservation for finitely many modes of the linear wave equation on 𝕋³, the first step toward the general four-dimensional case.

Gauge theory, monopoles and unification

- SelfDualConnection — the self-dual connection A = Γ + iK; its dynamics dc/dη = i(c² − 2c).
- ActionSpinConnection — the gauge group is the quantum sphere SU(2), and the action follows; Λ = 0 and ℓ² = 4πG/g².
- MonopoleBundleChern — Dirac quantization, Chern numbers and the uniform Yang–Mills field on S³.
- AbelianProjection, THooftTensor — Abelian projection by a direction field and the 't Hooft tensor.
- MonopoleDiracGenerations — Dirac zero modes of a monopole on S² and generation counting.
- DomainWallZeroModes — chirality and domain-wall zero modes (Jackiw–Rebbi).
- N1ObstructionBreaking — the representation-theoretic obstruction to electroweak mixing and its resolution.
- S9ToPatiSalam, SO10ChargeUniqueness, BMinusLDirection — from the internal S⁹ to Pati–Salam; the charges of one generation are fixed; the B − L direction.
- GaugeStandardEmbedding, StandardEmbeddingBianchi, StandardEmbeddingEOM — in the standard embedding the right-hand side of the Green–Schwarz Bianchi identity and the α′ terms vanish.
- WZWLevelObstruction — the relation between ℓ² and α′ and the level obstruction for SU(2)_k WZW.
- BFBoundLinearModes — linear modes in AdS₂ and the Breitenlohner–Freedman bound.
- BPSPositivityNoGo — positivity of the supersymmetric Hamiltonian H = Q†Q + QQ†.
- EntropyFunctionAttractor, StringAttractorDilaton — Sen's entropy-function attractor, also with a dilaton.
- WeakGravityWindow — with an adjoint Higgs field the electric and magnetic weak gravity conditions coincide (4πGv² ≤ 1), giving 3/4 ≤ (m_W ℓ)² ≤ 1.
- BridgeCommonClock, BridgeNeckTemperature, BridgeTwistDirac — tests of three proposed bridges: a common clock is refuted; the curvature and temperature of the AdS₂ × S² region; W = r′ as a twist.
- NoetherWkbNeck, UnificationConsistencyChecks — Noether's theorem and consistency checks of the reduced theory.
- FamousEquationsCheck — Birkhoff's theorem, Schwarzschild and other known equations recovered from the system.
- IdeaChecks — the provable parts of several proposed ideas (for example the monopole as orientation statistics, Z = sinh x / x).

Added in version 1.4.0

The 96 modules below were added after version 1.3.0. The first group is the low-energy quantum theory of the Yang–Mills field on the three-sphere, written with the left-invariant form θ = q̄dq of the unit quaternions. The other groups continue the stability analysis of the Tolman universe, the local theory of the spherically symmetric Einstein–Yang–Mills characteristic problem, and the quantum-mechanics foundations.

Quantum theory from the quaternionic three-sphere

- GeometryRederivation — inputs of earlier steps rederived from the quaternions: the Chern–Simons polynomial 4CS(c) = 3c² − c³ from the Maurer–Cartan equation dθ = −θ∧θ and ijk = −1; the Hodge star on Im(ℍ ⊗ ℂ) as multiplication by the central imaginary unit; c ↦ 2 − c as quaternion conjugation composed with a gauge transformation; the Ricci scalar and Hamiltonian constraint of the closed FRW universe from the connection.
- SelfDualFormulasL1 — the self-dual connection c = 1 − i tan η of the closed FRW universe: c²/|c|² = e^{−2iη}, the flow dc/dη = i(c² − 2c), Re(3c² − c³) − 2 = (x − 1)(3y² − (x − 1)² + 3), so Re c = 1 implies Re CS = 1/2 and the converse holds only in the strip |Re c − 1| < √3; the projection ½(1 − iS) onto self-dual forms.
- QG3bParityGauge — for spherically symmetric connections in hedgehog components, the complex conjugate of a self-dual connection equals its parity image; for Yang–Mills fields with W ≠ r′ they differ by exactly 2(W − r′).
- QG9TensorMixing — the minisuperspace with matter and gravitons: the scale factor has the same mass 2β as the uniform Yang–Mills mode; on the meron background the tensor modes of the graviton and of the gauge field mix through a 2×2 matrix with coupling |κ_n| = n from the Casimir operators, eigenvalues n² + ½ + 2x ± √((2x − ½)² + 8xn²) with x = ℓ²/a², decoupling at x → 0, and a threshold x ≥ 45/16 below which the Born–Oppenheimer vacuum is not defined.
- Stage1QuantizationRules — single-valuedness on U(2): every free quantum of the Einstein–Yang–Mills system carries the sign (−1)^{h+1+w} = +1 under the half-period map, so the requirement fixes only one vacuum constant modulo 2 and does not select a regularization scheme; the character squares to one in the constrained form (θ ∈ {0, π}); the matching scale μ* = 2κ/ℓ from the adiabatic phase on the generator of π₁(U(2)); the Ehrenfest defect −6⟨f⟩σ² − 2κ₃ of the uniform mode.
- QuantizationUnitsStage2 — the uniform mode has ω = 2 and zero point 1 in conformal-time units, matching the mode sum; the zero-point sum enters as c₀ = ε_η + (Σ − 1). This corrects an earlier composition that added quantities with different units.
- QG8DiscretePacket — wave packets on the discrete nonnegative spectrum of the minisuperspace Hamiltonian: the relative fluctuation of a²(θ) is independent of θ and tends to zero when the energy spread does.
- Stage4GeometryProofs — for closed FRW with traceless matter, the self-dual flow is equivalent to vanishing scalar curvature; the Euclidean wormhole family A cosh τ + B sinh τ = ℓ√ε cosh(τ − τ₀) with minimal radius ℓ√ε; with Λ = 0 there is no static universe.
- ReviewFollowups — CS(2 − c) = 1 − CS(c); on the line c = 1 + iy the real part of CS is constant and the imaginary part strictly monotone; the Yang–Mills superpotential W(f) = f − f³/3 obtained from CS, with the Bogomolny bound S_E ≥ (8β/3)ΔCS = 8π²/g² attained by f = tanh τ; a Kodama-type state for a stated ordering; the sign (−1)^m of operator orderings across the bounce.
- QuantizationPhaseU2 — the Cayley transform sends conformally compactified Minkowski space to U(2), (η, q) ↦ e^{iη}q; the identification (η + π, −q) is the generator of π₁(U(2)) = ℤ, so the half-period phase is a character e^{iθ} and c₀ ≡ −θ/π (mod 2). Time reversal preserves each sector and does not fix θ.
- ClosedUniverseSinglets — on the closed S³ the integrated constraints set the charges of SU(2)_L × SU(2)_diag and the colour charge to zero; at the one-particle level the singlets are exactly the scale factor and the uniform Yang–Mills mode.
- FermionTorsionAnomaly — fermions couple only to the axial part of the contorsion; the effective Holst coefficient 6(γ² + 1)/γ² vanishes at the self-dual value γ = ±i, so the self-dual action alone cannot balance an axial source; taking the real part gives Einstein–Cartan, 6A² − 6V². A spectral-flow count for the SU(2) global anomaly.
- KappaMeronZeroPoint — the zero-point difference between the meron and the vacuum from the meron spectrum λ = 2l(l + 1) + 2J(J + 1) − 2 by zeta regularization; the scale κ = e^{4ΔΣ/11} ≈ 1.318 (numerical input ΔΣ = 0.7592361).
- ZeroPointProfile — on the family A = κθ, the logarithmic coefficient is −(11/4)V(f) for every f; the l = 0 eigenvalues 6f² − 2, 16κ² − 12κ + 4 and 10 + 6f; the Feynman-gauge and physical spectra agree at f = 0, ±1.
- GaugeInvariantL0 — the nine constant modes reduced to singular values with potential 4Σ(x₁x₂ − x₃)²; all nine have ω² = 4 at the vacuum.
- CDSectorPotential — the 18 lowest modes A = Σθ_L^a C_a + Σθ_R^d D_d: the averaged energy V(c, d), three vacua (winding 0, ±1), two merons of equal height, and parity (c, d) ↦ (−d, −c).
- CDClosureSummary — on this 18-dimensional space: the horizontal metric (orthogonal to gauge orbits) has d-coefficient 1 − κ²/(3(κ² − κ + 1)), giving ω² = 6 at the meron as in the full spectrum; the winding number N_CS = |c|² − 2 det c − |d|² − 2 det d; on the uniform line, 2mV is a perfect square, the action density is (8β/3) dN/dκ, and the tunnelling action is 8β/3 = 8π²/g²; the large gauge transformation maps only one direction at the meron back into the space (15 + 15 − 29 = 1). An exact treatment of the low-mode quantum mechanics with the θ boundary condition is not closed and is recorded as open.

Stability of the Tolman universe

- StaticUniverseInstability — the Einstein static universe in the conformal frame: □̂Ω = Ω − (2/3)ΛΩ³, the static root ΛΩ₀² = 3/2 with Λℓ² = 3/4, and exactly one growing harmonic (k = 0, rate √2) among conformally flat perturbations.
- TolmanMagneticModes — with the metric frozen, spherically symmetric magnetic perturbations of the meron W₀ = cos χ obey −φ″ + (2/sin²χ − 3)φ = ω²φ, so ω² = (n + 2)² − 3 ≥ 1. The uniform growing mode (ω² = −2) lies in the parity-odd sector (the second magnetic function and the radial component): (δW, δW₂, δa_χ) = (0, 2δ sin χ, 2δ). The odd spectrum is (2n + 1)² − 3 and (2n + 4)² − 3; together the two sectors give the meron branch (k + 1)² − 3.
- WedgeLinearization, WedgeLinearConstraint, WedgeLinearOrders — the linearized spherically symmetric Einstein–Yang–Mills system about the Tolman background: its coefficients in closed form, the transport coefficients of the linearized constraints, pure-gauge perturbations (Ω as a weight-(1,1) density), a gauge-fixing condition, and finiteness of all coefficients at the corner.
- BridgeInitialData — time-symmetric initial data for a bridge between the Tolman universe and the Bertotti–Robinson throat region: both ends satisfy the Hamiltonian constraint (³R = 6/ℓ² and 2/ℓ²); for spin-connection data W = r′ the constraint has two separated roots r″ ∈ {0, −sin σ/ℓ} at every point of the closed end, so a smooth bridge needs W ≠ r′; near r = ℓ the linearized constraint is x″ = x/ℓ² (a saddle).
- BridgeConservedQ — if W is fixed by stationarity of the Yang–Mills energy on a fixed time-symmetric slice, the system for (r, r′, W, W′) conserves Q = r(r′² − 1 + KW′² − K(1 − W²)²/(2r²)); Q = 0 for every solution from a regular centre and Q = −2 at r = ℓ, W = 0, so no such solution reaches or approaches that region.
- Stage1FieldsStability — degeneracies of the Dirac field on the quaternionic three-sphere, (n + 1)(n + 2) in the representations (n/2, (n + 1)/2) and ((n + 1)/2, n/2); the curl spectrum and its multiplicities (k + 1)(k + 3), (k + 1)², (k + 1)(k − 1); the parallelogram identity behind the meron spectrum; for even spherical perturbations of the Tolman universe coupled to gravity, a single mode equation with effective frequency above h − 3 (no exponential growth).
- TolmanStabilityClosure — linearization stability conditions of the closed universe are the six charges of the background symmetry SU(2)_L × SU(2)_D (automatic for spherical perturbations, violated by some non-spherical ones); the Weyl density of the spherically symmetric system with Λ, 𝒲 = (3Ω/r³)(2m − (1 − W²)²/r); the explicit growing mode λ² = 2 − k(k + 2) of the Einstein static universe (only k = 0 grows, all modes conformally flat); an energy bound for the parity-odd sector during the collapse.
- ConformalKillingFlows — integral conditions attached to the conformal Killing flows of the Tolman background.

Spherically symmetric Einstein–Yang–Mills: local theory and horizons

- R1ConstraintTransport, R1HatConstraint, R1InteriorAssembly, E2ActualSolutionClosure — constraint propagation applied to the actual local solution: the constraints hold on both characteristic rays and are transported into the interior.
- E2CornerValues, E2ExistenceC2 — corner values of the local solution and a witness of its mixed C² regularity.
- E2DiffLocalize, E2GoursatRect, E2RayDataRect, E2VolterraLocalize, E2NeckResidualLocalize, E2AssembleLocalize, E2DuEqLocalize — the uniqueness and identification argument for the differentiated system restated with hypotheses only on a rectangle.
- WedgeEvolutionMul — the Ω equation multiplied by Ω, which stays meaningful where Ω = 0.
- WedgeHorizonDefectHat, WedgeHorizonConnection — the regular defect Ω·(Ω_u/Ω − g(r)r_u), uniqueness for an ODE on a punctured interval, and continuation of the horizon correspondence across a nondegenerate point (as an implication).
- WedgeHorizonDefectCapSlice, WedgeHorizonDefectMassCharge, WedgeHorizonDefectRank, WedgeHorizonDefectRankBox, R2PointAnchor, L19eGenReference — the source term on the initial ray, its split into Misner–Sharp mass and charge, the Jacobian of (r, W) on the ray and its localization, and a point-anchored form of the correspondence hypothesis.
- R2NoStationaryRegion, R2StationarySource, R2StationarySharp — W cannot be constant on an open set unless the constant is 0 or ±1; the accumulated-source identity behind the absence of stationary regions.
- R2BootstrapIdentities, R2WeightedSourceBound, R2BandEstimates, R2SJointBound, R2SharpJointBound, R2SignChain, R2CapProfiles, R2WuvMono, R2LogOmConcavity, R2OmegaVv, R2PhiHatDomination, R2PhiTwoRegime, R2PhiDiagJoint, R2PhiDiagSplit, R2PhiDiagPrimeSplit, R2PhiDiagSecondSplit, R2PhiVSplit, R2PhiCapRest, R2PhiHatCrossing, R2SubmodularOmega, R2ProfiledRiemann, R2RiemannProfile3, R2RminProfile, R2T1CellBound, R2WProfileFixedPoint, R2SvFarBounds, R2SvFar2, R2SvFar4, R2SvFar5, R2SvFar6, R2SvFar6a, R2SvFar6b, R2SvFar6b4, R2SvFar6b4a, R2SvFar6b4a3, R2SvAssembly — explicit bounds for the solution with data cos²(u/√2) and sech²(v/√2): a bootstrap toward W ∈ [0, 1], r ≤ 1 and Ω ≤ 1, concavity of log Ω in v, Riemann-function positivity, and the assembly of S_v ≥ 0 on stated boxes. The full range remains open; each module header states the box it covers.

Quantum mechanics and fields: foundations

- FoundationFiniteSums — closed forms of the finite sums used by the shell sums and chain estimates.
- F2HarmonicDimension, F2CasimirCommute, IdempotentRankTrace — the dimension (k + 1)² of the harmonics on S³, the Casimir operator commuting with the frame, and rank = trace for idempotents.
- GaugeCurvature — the curvature of A(X_a) = −iλτ_a, with flat vacua at λ = 0, 1 and the meron at λ = 1/2.
- SpinOrbitDegeneracy — the spin–orbit operator σ·L and its degeneracies (restored; an earlier record listed it, but the file was missing).
- Q3OpNormUnbounded — the momentum operators are unbounded on the wave-packet family, so convergence in operator norm fails.
- R3Assembly — the renormalized graviton contribution assembled into the minisuperspace equation.

Index

- Index — aliases that point to the representative theorems.

Inputs that are not proved in Lean

- Version 2.0.1: a completed item means that its stated headline is proved; the limitations written with each item in docs/CLAIM_STATUS_JA.md remain. Most results concern spherically symmetric, conformally flat or spatially uniform configurations.
- Version 2.0.1: the semiclassical theorems assume a constant symmetric matrix G and a family of solutions that is locally bounded in L². The limit measure may be zero in general. The realization of orbits and the clock reading are proved for the uniform universe (one scale factor and one gauge-field mode), for one expansion and recollapse.
- Version 2.0.1: the quantization of the full spherically symmetric theory (the Wheeler–DeWitt equation as a functional equation) and of the theory without symmetry assumptions is not completed.
- Version 2.0.2, open items: the degree of maps S² → S² as an isomorphism onto ℤ, the core solutions with a Higgs field and gravity, the global classification of the phases, well-posedness of the initial value problem, the four-dimensional reduction with flux, and the general solutions and operator ordering of the Wheeler–DeWitt equation. Five items on the junction and on closed static solutions rest on numerical results.
- Version 1.4.0: the numerical values of the zeta-regularized zero points (KappaMeronZeroPoint, ZeroPointProfile) and of the low-mode spectra (GaugeInvariantL0) enter as numbers checked by separate scripts; the eigenfunctions of the magnetic and odd sectors (TolmanMagneticModes) are verified as algebraic identities, while completeness of the spectrum is checked numerically. Decoupling of the odd sector from the metric at linear order is argued from parity and not formalized for all components of the stress tensor.
- F7MeronOneLoop: the Casimir form of the vector operator (checked as a matrix identity for 0 ≤ l ≤ 3.5); the Clebsch–Gordan decomposition; the residue rule (binomial expansion and the pole of the Hurwitz zeta function); the value of the classical energy, (1/(2g²))Σ_{a,i<j}∫(F^a_ij)² = 3π²/g² on the unit S³ (Lean checks only the arithmetic of the coefficient); and the condition that E_cl + E_1loop does not depend on μ when 1/g²(μ) = (b₀/(8π²)) log(μ/Λ), which enters as a hypothesis. The meron background has one negative mode, so the one-loop energy has an imaginary part; the coefficient of log μ, which gives b₀, is local and is not affected.
- The graviton value 401/120 counts physical TT modes only, without gauge or ghost contributions. The frequencies ω = n are an input; whether the background matter shifts them has not been checked against the literature.
- The Funk–Hecke reduction in the hydrogen kernel, and the degeneracy count of the vector harmonics (dimension of the harmonic spaces and a trace).

Corrections relative to earlier records

- Version 2.0.1: the statement that the uniform Yang–Mills levels never coincide with n + ½ holds only for the harmonic approximation at weak coupling. At finite coupling they do coincide for every n ≥ 1 (FiniteCouplingLevel).
- Version 2.0.1: the statement that the volume term of the Euclidean action does not depend on the length of the AdS₂ × S² region is false in general; for a rectangle it is proportional to the length. It is the sum with the boundary term that is independent of the length (NeckActionHeadline).
- Version 2.0.1: the potential of the test field on the closed region is smaller than the one around the vacuum by 3, not larger (CapTestField).
- Version 2.0.1: in the map to the mass shell the sign of the momentum is reversed, mc = m − ip (SelfDualMassShell); the formula for r″ at the extremal sphere had lost a factor sin χ₀ (ConformalFlatHeadline); the time-symmetric closed region traces a half circle, not a full circle, in the (r, ℓW) plane.
- Version 2.0.1: "the adjoint Higgs field is contained in the shape fluctuations" was weakened to "a candidate", since only the representation is identified (XTenHeadline).
- Version 1.4.0: the earlier composition c₀ = β(E + Σ) added the zero-point sum Σ (in conformal-time units) to an energy measured in units of the Hamiltonian divided by β. The consistent form is c₀ = ε_η + (Σ − 1), with ε_η the exact eigenvalue of the uniform mode (QuantizationUnitsStage2; a note was added to QG5bF4ZeroPoint).
- Version 1.4.0: the statement "c̄ = 2 − c if and only if Re CS = 1/2" holds in the forward direction; the converse holds only in the strip |Re c − 1| < √3 (SelfDualFormulasL1).
- The SU(2) Yang–Mills zero-point energy is 11/40 (three colours times 11/120), not 33/40. The sums are 217/60 (EYM) and 297/80 (all fields).
- The minisuperspace Yang–Mills ground-state energy E₀ ≈ 1.1378 was computed with [f, π] = i. The normalization of the action gives [f, π] = i/(2β), and the numbers that depend on E₀ were withdrawn.
- The family of conformally flat metrics U_β²δ is not a solution of the Einstein–Yang–Mills equations (a numerical check gave a nonzero traceless Ricci tensor). The items that use it as a saddle are conditional or on hold; their mathematics—self-duality, Poisson sums, limits and second-variation signs—remains valid as stated.

Corrected theorems were added alongside the old ones, and the old ones are marked in their docstrings.

Wording and audit

The module headers state what each theorem proves and which inputs remain. The additions of versions 2.0.1 and 2.0.2 were checked against their stated headlines by separate AI agents that had not written the proofs; they were not reviewed by independent human experts. Lean verifies each theorem from its declared assumptions and imported results. Formalization does not by itself establish that a physical model, an external theorem or an interpretation is appropriate.

Build

The project targets Lean 4.15.0 and Mathlib v4.15.0. To reproduce the build, install Elan and run `lake update`, `lake exe cache get` and `lake build` from the repository root. `lake env lean Audit.lean` prints the axioms used by each audited theorem.
