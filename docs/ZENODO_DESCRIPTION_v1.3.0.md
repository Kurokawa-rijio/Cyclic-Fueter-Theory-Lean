Depicting Physics in Lean 4 — version 1.3.0

Overview

This archive writes physics in Lean 4, a language a machine can check. Each theorem is proved from its stated assumptions, so it is clear which steps of a calculation are proved and which still rest on inputs. The purpose is to make the algebraic identities, geometric correspondences and field-equation calculations auditable—not to present a completed physical unification.

Version 1.3.0 contains 6328 audited theorem declarations in 518 modules. This counts declarations, not independent claims: it is the number of `#print axioms` lines in `Audit.lean`, minus the 556 aliases in the index module. They build without sorry and without project-specific axioms. The 195 modules added on GitHub after version 1.2.0 are listed below, one line each, with what each one closes. Short consecutive steps of one proof are grouped on one line. 109 of them are new to this Zenodo record. The other 86 were already in the archive file of version 1.2.0 on Zenodo but were not described in its text; they are named at the end of this list, and some of their headers now carry the corrections given below. The labels in the file names (G, Q, F, R, E2, QG, H) refer to the author's internal list of propositions.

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

Symmetric (minisuperspace) quantum gravity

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

General relativity: one action and its limits

- G2UnifiedAction — gravity, Yang–Mills and a finite-dimensional Dirac model in one action density: the total first variation vanishes iff each sector's does, giving 8G_{μa} = (T_YM + T_D)_{μa}, the Yang–Mills equations and Dm ψ = mψ. The continuum Dirac action is not varied.
- G3ClassicalLimits — the chain of limits from that action to Newton's gravity, special relativity, Maxwell's equations and Kepler's laws, as one list of theorems.

The spherically symmetric Einstein–Yang–Mills wedge: data with W ≠ r′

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

Horizons and constraints in the wedge

- R1ConstraintRegularity — with the constraint C_u transported along the evolution, ∂_u²r is given by an explicit formula; the transport for actual solutions is still taken as a hypothesis.
- R2HorizonCorrespondence — the correspondence hypothesis Ω(u, v) = c·f(ρ(u)): a counterexample to the slice-wise form, a proof that one anchor point fixes c, and the interval version with ρ = r for Reissner–Nordström.
- WedgeHorizonRProductQuant — an explicit lower bound r_u r_v ≥ (4cc′/M²)(u₀v₀)ω² from bounds on the derivatives of W, on rΩ and on Ω.
- WedgeHorizonRProductDataBounds — the constants c′, M and ω computed from the characteristic data.
- WedgeHorizonRProductStrip — the bounds extended to thin strips next to the data surfaces (uniform continuity).
- WedgeHorizonDvWGrowth — ∂_v W on the ray v = 0 in explicit form, with a lower bound.

Already in the version 1.2.0 archive on Zenodo (86 of the modules above)

E2DiffIntCand, E2DiffOmWEquation, E2DiffPropagate, E2DiffPropagateR, E2DiffPropagateW, E2DiffREquation, E2DiffRayData, E2DiffRayDataC1, E2DiffRaySolution, E2DiffSystemApply, E2DiffSystemCoeffCont, E2DiffSystemEffBound, E2DiffSystemEffContA, E2DiffSystemEffContAAsm, E2DiffSystemEffContB, E2DiffSystemEffContC, E2DiffSystemIdentify, E2DiffSystemIdentifyUniq, E2DiffSystemLipschitz, E2DiffSystemRect, E2DiffSystemUniqueness, E2GeneralConstraint, E2GoursatUV, E2LightCone, E2MixedPartials, E2RayNeck, E2RayODE, E2RayUniqueness, E2TimeEvolution, H1BilocalAction, H1MatterCoupling, H1SchwarzianMatch, H2WormholeThroat, H3CondensationEndpoint, H3WModeCondensation, QG10JunctionSmoothing, QG10WavePacketWeight, QG12BilinForm, QG12BoundaryInvariance, QG12ConformalFactor, QG12DisjointBumps, QG12IntegralOrthogonality, QG12Lichnerowicz, QG12NegativeModeCount, QG12RicciBridge, QG12SmoothBump, QG12TTModes, QG5bBouncePhase, QG5bCouplingChoice, QG5bF4ZeroPoint, QG5bL2Review, QG5cGravityZeroPoint, QG5cOmegaParity, QG7bBetaLimits, QG7bChainPoisson, QG7bChainSum, QG7bHarmonicProfiles, QG7bMultivarLog, QG7bPartialFractions, QG7bPartialFractionsDeriv, QG7bPartialFractionsIntSum, QG7bPartialFractionsLimit, QG7bPartialFractionsUniform, QG7bPartialFractionsUniformExp, QG7bPartialFractionsUniformLog, QG7bPoissonFourier, QG7bTHooftIdentity, QG7bTHooftQuadratic, QG7cBoundaryFlux, QG7cChainClosedForm, QG7cChainSumLap, QG7cMultivarBR, QG7cMultivarHarmonic, QG7cRadialLap, QG7cRadialOperator, QG7cScalarFlat, QG7cUBetaBridge, QG8ClassicalLimit, QG8Expectation, QG8WavePacket, QG8YMEnergy, R3GravitonExcitedLevels, WedgeHorizonDvWGrowth, WedgeHorizonRProductDataBounds, WedgeHorizonRProductQuant, WedgeHorizonRProductStrip.

Inputs that are not proved in Lean

- F7MeronOneLoop: the Casimir form of the vector operator (checked as a matrix identity for 0 ≤ l ≤ 3.5); the Clebsch–Gordan decomposition; the residue rule (binomial expansion and the pole of the Hurwitz zeta function); the value of the classical energy, (1/(2g²))Σ_{a,i<j}∫(F^a_ij)² = 3π²/g² on the unit S³ (Lean checks only the arithmetic of the coefficient); and the condition that E_cl + E_1loop does not depend on μ when 1/g²(μ) = (b₀/(8π²)) log(μ/Λ), which enters as a hypothesis. The meron background has one negative mode, so the one-loop energy has an imaginary part; the coefficient of log μ, which gives b₀, is local and is not affected.
- The graviton value 401/120 counts physical TT modes only, without gauge or ghost contributions. The frequencies ω = n are an input; whether the background matter shifts them has not been checked against the literature.
- The Funk–Hecke reduction in the hydrogen kernel, and the degeneracy count of the vector harmonics (dimension of the harmonic spaces and a trace).

Corrections relative to earlier records

- The SU(2) Yang–Mills zero-point energy is 11/40 (three colours times 11/120), not 33/40. The sums are 217/60 (EYM) and 297/80 (all fields).
- The minisuperspace Yang–Mills ground-state energy E₀ ≈ 1.1378 was computed with [f, π] = i. The normalization of the action gives [f, π] = i/(2β), and the numbers that depend on E₀ were withdrawn.
- The family of conformally flat metrics U_β²δ is not a solution of the Einstein–Yang–Mills equations (a numerical check gave a nonzero traceless Ricci tensor). The items that use it as a saddle are conditional or on hold; their mathematics—self-duality, Poisson sums, limits and second-variation signs—remains valid as stated.

Corrected theorems were added alongside the old ones, and the old ones are marked in their docstrings.

Wording and audit

The module headers state what each theorem proves and which inputs remain. The additions were not audited by an independent reviewer. Lean verifies each theorem from its declared assumptions and imported results. Formalization does not by itself establish that a physical model, an external theorem or an interpretation is appropriate.

Build

The project targets Lean 4.15.0 and Mathlib v4.15.0. To reproduce the build, install Elan and run `lake update`, `lake exe cache get` and `lake build` from the repository root. `lake env lean Audit.lean` prints the axioms used by each audited theorem.
