# Depicting Physics in Lean 4

**Author:** Ryojiro Kurokawa  
**Version:** v2.0.2 (2026-12-27)  
**Lean toolchain:** `leanprover/lean4:v4.15.0`  
**Mathlib dependency:** `v4.15.0`

日本語の研究状況は [`docs/CLAIM_STATUS_JA.md`](docs/CLAIM_STATUS_JA.md)、用語は [`docs/GLOSSARY_JA.md`](docs/GLOSSARY_JA.md)、作者の作業用の詳しい記録(全項目の定理名と注意)は [`docs/README_JA_full.md`](docs/README_JA_full.md) を参照してください。研究全体の命題帳は作者がリポジトリ外で維持しており、このリポジトリには含まれません。

## Overview

This repository contains Lean 4 formalizations associated with the research program *Cyclic Fueter Theory* (CFT) and the author's claim ledger α-I–α-XV. The code covers quaternionic algebra, matrix and spinor constructions, quantum-geometric identities, Cartan-frame calculations, the reduced Einstein–Yang–Mills (EYM) action and its field equations, curvature and stress tensors computed from metric and connection data, distributional junction conditions, characteristic evolution and constraint propagation, zero-mode calculations, and selected links to WZW and related geometric formulas.

The released version is **v2.0.2** (DOI [10.5281/zenodo.25680670](https://doi.org/10.5281/zenodo.25680670)); this branch may contain later work. That version has 1,393 Lean modules under `CFT/`, with 19,266 public theorem and lemma declarations and 837 aliases; `Audit.lean` contains 20,103 `#print axioms` lines, one for each of them. The whole tree was built in one CI run (52068379973, commit `79d4808`), and the sources contain no `sorry`, `admit`, `native_decide` or `axiom` declaration. Version 2.0.1 was audited in full (run 52041575091: 19,743 entries, all on Lean's standard axioms only, no `sorryAx`). The 360 entries added since then are 357 theorems, audited in the partial runs that accompany each change with the same result, and 3 aliases of audited theorems. The file `audit.txt` in the repository is the dated record of the 2026-12-16 snapshot (9,908 entries) and is not the audit of this version. These are counts of declarations, not of independent results: many are component-by-component identities or auxiliary lemmas. The ledger items, their theorems and their files are listed in chapter order in [`docs/PROOF_INDEX_JA.md`](docs/PROOF_INDEX_JA.md); [`FILE_GUIDE.md`](FILE_GUIDE.md) lists every module. Earlier snapshots: v2.0.1: 18,909 declarations in 1,368 modules; v1.4.0: 7,243 declarations in 612 modules; v1.3.0: 6,328 in 518; v1.2.0: 2,740 in 261; v1.1.1 at its last update: 2,471 in 232; v1.6.1: 1,857 in 169; v0.6.0: 1,873 in 171; v0.5.0: 1,641 in 150; v0.4.0: 1,544 in 141; v0.3.0: 1,216 in 118; v0.2.0: 1,074 in 101.

The 182-item ledger in `docs/CLAIM_STATUS_JA.md` stands at: 171 complete (the stated headline is proved; the limitations written with each item remain), 5 partial, 5 numerical, and 1 marked 🔒 (the step that remains is recorded item by item). These labels are the author's, checked by separate AI agents, and are not peer review.

## What changed in v2.0.2

The additions, the open items and the corrections to earlier statements are described in [`docs/ZENODO_DESCRIPTION_v2.0.2.md`](docs/ZENODO_DESCRIPTION_v2.0.2.md).

## What changed in v2.0.1

The additions, the open items and the corrections to earlier statements are described in [`docs/ZENODO_DESCRIPTION_v2.0.1.md`](docs/ZENODO_DESCRIPTION_v2.0.1.md). The exact statement and the limitations of each ledger item are in [`docs/CLAIM_STATUS_JA.md`](docs/CLAIM_STATUS_JA.md).

The "What changed" sections below are historical records of released snapshots. Their counts and ledger judgments are those of the time and do not describe the current version.

## What changed in v1.4.0

**Low-energy quantum theory of the Yang–Mills field on the quaternionic three-sphere, stability of the Tolman universe, and the local theory of the spherically symmetric wedge.** 96 modules were added relative to v1.3.0. The full description is `docs/ZENODO_DESCRIPTION_v1.4.0.md`; each module header states what is proved and which inputs remain.

- **Quantum theory in the θ = q̄dq setting:**
  - the rational identity (−(c/2)² + (2/3)(c/2)³)/(−1 + 2/3) = (3c² − c³)/4, i.e. the Chern–Simons polynomial 4CS(c) = 3c² − c³ once the Maurer–Cartan coefficients and the c = 2 normalization are supplied as inputs (the differential-form derivation itself is not formalized there) (`Quantum/GeometryRederivation.lean`);
  - the half-period phase as a character of π₁(U(2)) = ℤ through the Cayley transform, c₀ ≡ −θ/π (mod 2) (`Quantum/QuantizationPhaseU2.lean`);
  - physical states as singlets of the closed-universe constraints (`Quantum/ClosedUniverseSinglets.lean`);
  - torsion, the Holst term and the SU(2) global anomaly with fermions (`Quantum/FermionTorsionAnomaly.lean`);
  - the 18 lowest modes: winding number N_CS = |c|² − 2 det c − |d|² − 2 det d, the horizontal metric, and the tunnelling action 8π²/g² as (8β/3)ΔN (`Quantum/CDSectorPotential.lean`, `Quantum/CDClosureSummary.lean`).
- **Tolman universe:** the linearized system about the Tolman background (`Spherical/WedgeLinearization.lean` and companions); magnetic and parity-odd perturbations of the meron, with the uniform growing mode in the odd sector (`Spherical/TolmanMagneticModes.lean`); the Einstein static universe (`Spherical/StaticUniverseInstability.lean`).
- **Wedge:** constraint propagation for the actual local solution, localization of the uniqueness argument to rectangles, and explicit bounds toward W ∈ [0, 1] on stated boxes.
- **Corrections:** the zero-point composition is c₀ = ε_η + (Σ − 1); the converse of "c̄ = 2 − c ⇒ Re CS = 1/2" holds only in a strip.

## What changed in v1.3.0

**Quantum mechanics and quantum fields on the three-sphere, horizon lemmas for the wedge, and symmetric quantum gravity.** 257 modules were added relative to v1.2.0. The full description, with the inputs that remain and the corrections to earlier records, is `docs/ZENODO_DESCRIPTION_v1.3.0.md`; each module header states what is proved and which inputs remain.

- **Quantum mechanics** (G1–G3, Q1–Q6):
  - two real structures on M₂(ℂ) giving the Euclidean and Lorentzian reality conditions;
  - the hydrogen atom through Fock's projection, including the kernel eigenvalue 2π²/(k+1) and E_n = −1/(2n²) (`Quantum/Q3FockKernel.lean`; the Funk–Hecke reduction is an input);
  - the quantum geometric tensor on the projective space of any complex inner product space (`Foundations/Q4QGTGeneral.lean`);
  - Born-rule ingredients (Gleason's theorem not formalized) and composition of small spins.
- **Quantum fields on ℝ × S³** (F1–F8):
  - a multi-mode Fock space (`Quantum/F1MultiModeFock.lean`) and N-mode Jordan–Wigner (`Quantum/F2JordanWignerGeneral.lean`);
  - ζ(−1), ζ(−3) from Mathlib, and spectral zeta functions equal to Riemann-zeta combinations (`Quantum/ZetaSpectralValues.lean`);
  - zero-point energies 1/240, 11/120, 11/40, 401/120 and 17/960 (`Quantum/F2DiracZeta.lean`);
  - the Casimir energy's scheme dependence as a finite R² counterterm (`Quantum/F4Closure.lean`);
  - vector harmonics from the left-invariant frame (`Quantum/F3VectorSpectrum.lean`);
  - the Hawking ratio from analyticity (`Quantum/F6AnalyticContinuation.lean`);
  - b₀ = 22/3 from the fluctuation spectrum on the meron background (`Quantum/F7MeronOneLoop.lean`; three inputs listed in the header).
- **General relativity and the wedge** (R1–R3, E2, `Spherical/WedgeHorizon*`):
  - assembly of constraint transport;
  - a conditional horizon correspondence with a counterexample to the unconditional form, and a classification table and lemmas under that hypothesis;
  - graviton modes on the Tolman universe;
  - partial results on the differentiated characteristic system;
  - Reissner–Nordström horizons from M and Q.
- **Symmetric quantum gravity** (QG1–QG17, H1–H3):
  - self-dual connection dynamics and the reality condition Re CS = 1/2;
  - inner product and time in the uniform case, and comparison with JT gravity;
  - harmonic-profile families, the classical limit at the level of expectation values, and the Schwarzian dictionary.

  The conformally flat family U_β²δ is not an Einstein–Yang–Mills solution, so the items that use it as a saddle are on hold.
- **Other:** Wheeler–DeWitt wave-packet zeros, and finite-mode linear wave energy on 𝕋³ (QG11).
- **Corrections:**
  - the SU(2) Yang–Mills zero point is 11/40, not 33/40;
  - the minisuperspace E₀ normalization uses [f, π] = i/(2β).

  Corrected theorems sit alongside the old ones, which are marked. Not independently reviewed.

## What changed in v1.2.0

**Local well-posedness of the wedge, classical physics from the Fueter geometry, and the nonlinear Einstein equations.** Thirty modules were added relative to `main` (twenty-nine new ones and `Foundations/WedgeC1Contraction.lean` from the v1.1.1 snapshot, which the v1.1.1 count above already includes). The full description is `docs/ZENODO_DESCRIPTION_v1.2.0.md`; a Japanese review summary, with every assumption listed, is `docs/REVIEW_2026-11-18_JA.md`.

- **Wedge evolution:**
  - uniqueness on a rectangle (4-7);
  - continuous dependence on the data (4-8);
  - a Goursat existence theorem by the Banach fixed-point theorem (4-9);
  - local existence and uniqueness for data C¹ on ℝ with r, Ω > 0 at the corner; the solution has r, Ω ≥ r₀ > 0 and is C² in the mixed sense (value, ∂_u, ∂_v, ∂_u∂_v continuous; ∂_u², ∂_v² not included) (4-17, `Spherical/WedgeLocalExistenceGeneral.lean`);
  - a local linearised stability estimate (4-12);
  - the truncated-solution statement behind the continuation obstruction (4-15).

  These are statements about the evolution equations only; the constraints are not included.
- **Classical physics:**
  - curvature from metric jets, the second Bianchi identity, and the contracted Bianchi identity at a point in normal coordinates (the tensoriality step is not formalised);
  - linearised gravity and the Newtonian limit, and the geodesic equation;
  - Kepler, oscillator and rigid body; Navier–Stokes, Bernoulli, elasticity, sound and Coulomb; special relativity;
  - Maxwell's equations imply one biquaternionic Fueter equation D F = −(Iρ + j) (one direction; the converse is not formalised), and quaternionic mechanics (Kustaanheimo–Stiefel, Euler's equations, frame geodesics).
- **Einstein equations:**
  - from the first-order Cartan–Palatini action: G = 0 and 8G = T;
  - torsion-free from the connection variation, and the Koszul formula;
  - Lorentz signature, and gauge covariance of the curvature;
  - frame–coordinate correspondence: stationarity ⇔ coordinate G_{νσ} = 0 (`Foundations/FrameCoordinateEinstein.lean`).
- **Also added:**
  - Wheeler–DeWitt results: integral inner product, internal clock, semiclassical limit, branch correspondence;
  - Reissner–Nordström and Schwarzschild in analytic form, and the extremal near-horizon limit;
  - light parts of the wedge classification (12-8);
  - octonions, the Cayley form, self-dual 2-forms, null fields and the BPS–Langevin correspondence.
- The header wording was revised after an author-side audit; no theorem statement changed. Not independently reviewed.

## What changed in v1.1.1

**Content additions from the foundation proposition set; version numbering reset by the author.** Six modules were added: `Quantum/MinisuperspaceVariation.lean` and `Quantum/MinisuperspaceEulerLagrange.lean` (the minisuperspace partial derivatives completed; the Euler–Lagrange equations proved equivalent to Hamilton's equations in the gauge Ṅ = 0), `Foundations/WaveCharacteristicData.lean` (an explicit model solution of the characteristic wave equation reproducing data on both null faces), `Quantum/ModeTimeEvolution.lean` (stable and unstable single-mode time evolution), `Foundations/PeriodicIntegrationByParts.lean` (periodic integration by parts and Dirichlet symmetry in one dimension), and `Spherical/WedgeEYMSystem.lean` (the wedge Einstein–Yang–Mills system of `numerics/WedgeEvolution.py` formulated as Lean data — unknowns, evolution equations, constraints, characteristic data on the cap and neck faces — with the corner compatibility conditions proved, including the sector value W_u = 1/√2 at the corner).

## What changed in v1.6.1

**Cleanup and renaming only; no mathematical content changed.** The tautological `cyclic_momentum` (hypothesis identical to the conclusion, superseded by `cyclic_from_noether`) was deleted. The two vacuous RealLine final files (`Junction/JunctionFinalRealLine.lean`, `Spherical/EvolutionFinalRealLine.lean`, 14 theorems) were deleted outright after a full-text check confirmed they have no live consumers — the ledger rests on the real-function versions (`rj_*`) — and the superseded `z44_full` was likewise deleted. Ledger item α-XV.11 is graded 完(外) instead of 完 (the variational derivation is by hand; the Lean theorems verify the equations of motion given as hypotheses). All modules were renamed to content-revealing names and grouped into topic folders (`Foundations/`, `Geometry/`, `Junction/`, `Spherical/`, `Quantum/`, `Unification/`, `Cartan/`); theorem names (namespaces) are unchanged, so the ledger, the index aliases and the audit references are unaffected. See `FILE_GUIDE.md` for the old ↔ new name table. The stray `0.3.0` concatenation dump at the repository root was removed, the generator scripts under `scripts/` now use repository-relative paths, deprecated Mathlib names were updated to their current forms, and the five bulk-audited linter classes are disabled in `lakefile.lean` so build logs stay readable. Theorem declarations: 1,857 in 169 modules; index aliases: 556.

## What changed in v0.6.0

**Real-function versions (α-III, α-IV, α-X).** The earlier "RealLine" hypotheses asked for a ring homomorphism out of a field and were therefore vacuous; the affected junction, constraint and mass statements are now proved for real functions with `HasDerivAt` (`CFT.RJ`, `CFT.RR`), and the old theorems are marked as superseded. All formerly partial items are closed, some as negative statements.

**Ω and its quantum geometry (α-XV).** In the conformal frame the area radius solves a flat two-dimensional wave equation and √g R = 6Ω² − 6Ω□̂Ω. Three conformal Killing vectors generate the residual gauge algebra sl(2,ℝ); the neck is the unique invariant configuration. Local constraints leave no local degree of freedom in the conformally flat, spherically symmetric, magnetic sector (one state); an earlier wording that overstated this as a statement about the full constraint algebra was corrected.

**Shape of the dumbbell (α-XIII.4-A–E).** Time-symmetric, conformally flat slices satisfy r′² ≤ W², and in the saturating case W = ±r′ they obey r² + ℓ²r′² = ℓ². The cap r = ℓ sin(x/ℓ) is the regular solution and the neck r = ℓ is the singular solution (the envelope of the caps), so the junction is C¹ and never C². The junction is located by continuity alone, cannot be timelike, and carries a jump [W_u] = 1/(√2ℓ) transported unchanged along null fronts. The Weyl invariant equals 3(2m/r − ℓ²(1 − W²)²/r²) with m the Misner–Sharp mass.

**One action for the spherically symmetric sector (α-XV.11–XV.29).** From S = (1/4G)∫√−h{r²R + 2(∇r)² + 2 − 4ℓ²(∇W)² − 2ℓ²(1 − W²)²/r²} the three field equations follow; the constraints take the mass form M′ = (r′/Λ)H_m + (P_Λ/(rΛ))P_W W′ for any matter; the same pair of constraints reduces to the Friedmann constraint on the cap and to a flat two-dimensional Klein–Gordon equation ∂_σ∂_θΨ = −4c²Ψ on the Kantowski–Sachs (neck) side, where r = ℓ is a fold of the minisuperspace. Limits checked: Birkhoff/Schwarzschild, Reissner–Nordström, JT gravity near the neck (topological coefficient πℓ²/G), the first law with S = A/4, T = F′/4π from smoothness of the Euclidean section, and a second law for the apparent horizon. A two-dimensional Dirac field with mass Wν is included: its sources satisfy the conservation law that makes the constraints propagate. On the cap the Dirac operator D_λ = 2σ·(K + λT) + 3/2 has a zero mode exactly at λ = 1/2 (the cap is the sphaleron), and the reduced problem gives E² = k² − 1. The general solution of the Wheeler–DeWitt equation with W and fermions is not obtained (α-XV.14, not started).

**Volume, area and shape (α-XV.19, XV.24–XV.26).** The volume of a time-symmetric slice is 2π²ℓ³ + 4πℓ²L, so fixing it fixes the neck length; the volume rate is the dilation generator, and the neck length is conjugate to −rṙ. Area-preserving cross-section shapes (β, θ) are the two graviton polarisations, with shear² = β̇² + sinh²(2β)θ̇² entering the null constraint with the same sign as W_u². Constant area along a null direction forces β_u = θ_u = W_u = 0. Constant cross-section area on a slice admits W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²), including the lump W = √2/cosh(x/ℓ) at r₀ = ℓ, but only the neck keeps its area at the next instant.

**Weak gravity conjecture (α-XI.8).** With an adjoint Higgs field the electric WGC for the W boson and the magnetic WGC for the BPS monopole are the same condition 4πGv² ≤ 1; with the neck-stability bound this gives 3/4 ≤ (m_W ℓ)² ≤ 1. The neck exists only for Λ ≤ 1/(4ℓ²) = g²/(16πG), and then stability implies the Festina Lente bound in the form (m_W ℓ)² ≥ √(Λℓ²). The conjectures themselves are external and are not derived; the Festina Lente coefficient is quoted from the literature and should be checked.

**Ideas tested and rejected.** The ledger records negative results as well: Pati–Salam is not selected by the curvature of an ellipsoidal S⁹ (numerics), the fold at the neck is not an Airy turning point, a Regge-type quantisation of corner angles is ill-defined because the junction is null, a dynamically fixed volume is incompatible with the neck, and a static non-round cross-section is excluded (rotating necks are the exception, cited from the literature).

**Scope of checking.** The additions since v0.5.0 were not audited by an independent reviewer. Formulas taken from the literature (the reduction of the four-dimensional Dirac field, the Raychaudhuri equation with shear, tensor-harmonic eigenvalues, Gauss–Bonnet, index theorems, the WGC and Festina Lente bounds, rigidity of extremal horizons) are marked external in the ledger. Numerical statements (growth of the Weyl invariant towards the crunch, wedge collapse, ellipsoid curvature) are not verified by Lean.

**Remaining.** Partial: 0. Not started: 3 (α-X.10-D flux reduction for the shape modes; α-XV.14 general solution and regularisation of the Wheeler–DeWitt equation; α-XV.10 graviton–gauge mixing and quantisation beyond the linear level).

The ledger (`docs/CLAIM_STATUS_JA.md`) now has 182 items in α-I–α-XV (101 complete, 69 complete using a named external theorem or literature, 9 complete in a differential field pending a bridge to real functions, 0 partial, 3 not started). The entry module `CFT/SphericalTheory.lean` imports the modules of the spherically symmetric sector.

### Claims of novelty (v0.6.0)

The following statements are, to the author's knowledge, not stated in this form in the literature the author has consulted. The claim is deliberately weak: no systematic literature review has been carried out, no specialist has confirmed it, and several items are special cases or rearrangements of known results. They are listed so that readers can check them.

(1) *Linear rigidity.* Every linear perturbation of the Einstein–Yang–Mills Tolman universe that preserves spherical symmetry, the magnetic ansatz and conformal flatness is generated by a conformal Killing vector of the Einstein static universe. (2) *Shape of the dumbbell.* Time-symmetric, conformally flat slices satisfy r′² ≤ W²; W = ±r′ is the saturating case, in which r² + ℓ²r′² = ℓ². The cap is the regular solution and the Bertotti–Robinson neck is the singular solution (the envelope of the caps); the junction is fixed by continuity alone, is C¹ and never C², and the Hamiltonian constraint admits exactly the two values 0 and −1/ℓ of r″ there. (3) *Null junction.* A timelike junction is impossible, and the jump [W_u] = 1/(√2ℓ) is transported unchanged along the null fronts. (4) *Weyl invariant.* In this sector the Weyl invariant is 3(2m/r − ℓ²(1 − W²)²/r²), so conformal flatness is the statement that the Misner–Sharp mass equals the magnetic self-energy on every sphere (a special case of the known relation between Weyl curvature and the Misner–Sharp mass). (5) *One pair of constraints.* The same Hamiltonian and momentum constraints reduce to the Friedmann constraint on the cap and to a flat two-dimensional Klein–Gordon equation on the Kantowski–Sachs side, where the neck r = ℓ is a fold of the minisuperspace, invariant under r → ℓ²/r; the neck length is conjugate to −rṙ. Minisuperspace quantisation of Reissner–Nordström interiors is known; the reading in terms of the dumbbell is what is claimed. (6) *Constant-area data.* Time-symmetric data of constant areal radius r₀ obey W′² = (1 − ℓ²(1 − W²)²/r₀²)/(2ℓ²), with the lump W = √2/cosh(x/ℓ) at r₀ = ℓ; only the neck keeps its area at the next instant. (7) *Weak gravity conjecture.* With an adjoint Higgs field the electric condition for the W boson and the magnetic condition for the BPS monopole coincide (4πGv² ≤ 1); together with the neck-stability bound they give 3/4 ≤ (m_W ℓ)² ≤ 1, and for Λ ≤ g²/(16πG) stability implies the Festina Lente bound in the form used here. (8) *Formalisation.* The spherically symmetric Einstein–Yang–Mills–Dirac sector is machine-checked in Lean 4 from one reduced action through the constraints, known limits and thermodynamic relations.

Not claimed as new: the cap and neck solutions themselves, the reduced action, the canonical form and mass function, JT gravity near the neck, black-hole thermodynamics, the sphaleron zero mode, and the weak gravity and Festina Lente conjectures. Several results of v0.6.0 re-derive, inside the single reduced action, statements already present in earlier versions (the S³ Dirac levels 3/2 − 3λ and 3/2 + λ, the conical-regularity temperature, the JT reduction, the neck minisuperspace, the bound Λ ≤ 1/(4ℓ²)).

## What changed in v0.5.0

**Bridges (α-X.9, X.12, X.13).** *Common clock:* in Gaussian normal time from the initial slice the cap's crunch (central proper time ℓ) and the neck's focal time (πℓ/2) are distinct events; an earlier identification η = t/ℓ is a coordinate coincidence (`CFT.BridgeClock.two_events`). *Twist:* with W = r′, the spin connection and the gauge field cancel on the spin–isospin singlet; with an adjoint Yukawa coupling the zero modes on the singlet are exp(∓∫m); for m ≥ 0 each is suppressed by e^{−2m₀x} on the opposite cap (`CFT.TwistDirac.twist_zero_modes_iff`, `twist_cap_localization`; the static 3D energy operator is a definition, and the Callias index is not used). *Neck temperature:* the JT dilaton selects a Killing vector; an invariant splits the cases into three classes; a² − 1/ℓ² = (2πT_loc)² (Deser–Levin form).

**Root review (α-X.14, I.8).** The cap–neck junction is C¹ but not C²: ³R jumps from 6/ℓ² to 2/ℓ², the energy density by a factor 3, and the radial pressure changes sign. The Hamiltonian constraint is quadratic in r″ and has exactly the two roots 0 (neck) and −1/ℓ (cap) at the junction, so gluing the exact cap and neck solutions cannot be C² (a general C² statement would need ODE uniqueness, not formalised). If the lock W = r′ (zero torsion) is dropped, the constraint admits C^∞ dumbbell data converging to this one (neck radius 1, time-symmetric initial data only; r in C¹, W uniformly, r″ bounded; `CFT.SmoothJunction.exists_smooth_dumbbell`). The slice metric, torsion, curvature and field strength are computed from a unit quaternion q and θ = q̄ dq (`CFT.QSlice`). *Duality:* for M(z) = z₀ + i z·σ, det M = z₀² + z·z; the real slice is SU(2) (S³), the imaginary slice is Hermitian with Minkowski determinant (H³); the quantum hemisphere is the hemisphere model of H³ and its equator lies at the hyperboloid's infinity.

**New pillar (α-XII): polar decomposition and the self-dual connection.** Every element of SL(2,ℂ) is uniquely a rotation (SU(2)) times a boost (positive Hermitian), with existence and uniqueness proved. The sphere and the hyperboloid meet only at the identity. With A = Γ + iK the cap has c = 1 + iȧ, the curvature coefficient c² − 2c = −|c|² is real, Friedmann ⇒ |c|² = (8πG/3)ρa², and the phase is conformal time. The neck is rotation (S², monopole) × boost (AdS₂). On the exact cap and neck the Yang–Mills field equals the real part of A at all times (test B, restricted to these solutions; in general evolution "YM = Re A" is a postulate). The cap's self-dual connection has the form of the v6 mass shell and Gudermann angle (the physical reading is marked as interpretation). The "phase clock" (XII.5) is classified as partial, since in Gaussian time the end events differ (X.9).

**Conformal frame (α-XIII).** The cap Ω = ℓ cos η and the neck Ω = ℓ/sin u are conformal multiples of the Einstein static universe ℝ × S³, and both solve □̂Ω = Ω (the trace of the Einstein equations with traceless Yang–Mills stress; the conformal-transformation formula is external). The junction jump is a seam in Ω″. The ηη components give ℓ² = 4πG/g² on both. Minisuperspace: S = (3π/4G)∫(Ω² − Ω̇²)dη, every solution has period 2π, and the energy balance with the Yang–Mills energy 3π²/g² is equivalent to ℓ² = 4πG/g². A semiclassical quantisation gives the candidate ℓ²/ℓ_P² = 4(n + ½)/(3π), α = 3π/(4n + 2). Operator ordering, quantisation of the Yang–Mills field and the minisuperspace truncation are not assessed, so this is classified as partial. Numerically, a static conformally flat smooth interpolation fails (partial). With Weyl curvature, the Bartnik–McKinnon sequence approaches a smooth core plus an infinitely long throat of radius exactly ℓ (external: Breitenlohner–Forgács–Maison; numerics reproduce b_n = 0.4537, 0.6517, 0.6970, 0.7048, 0.7062).

**Smoothness map (α-XIV).** *No static throat:* in static EYM + Λ, at r′ = 0 one has r″ = −2W′²/r ≤ 0. *Cylinders (necks) with W = 0:* Λ = 1/R² − 1/R⁴ ≤ 1/(4ℓ²), with equality iff R = √2ℓ (the ultracold limit of magnetic Reissner–Nordström–de Sitter, Minkowski₂ × S²). Λ = 0 gives AdS₂ × S² of radius ℓ. *Einstein static universe + Yang–Mills* is an exact solution with radius √2ℓ and Λ = 3/(4ℓ²). *Closed smooth static solutions* (cosmological Bartnik–McKinnon analogues; external: Volkov et al. 1996, hep-th/9605089) are reproduced numerically up to n = 10, agreeing to six digits for n ≤ 5. They are cigar-shaped, the middle approaches the √2ℓ cylinder, and the length added per step approaches π√2ℓ. The literature reports these static solutions to be unstable. *Throat:* in the AdS₂ throat the Yang–Mills mode violates the Breitenlohner–Freedman bound (e^{−s/2}cos(√3 s/2)); numerically the BM mass deficit scales as 1 − M_n ∝ e^{−πn/√3} and the throat grows by π/√3 ℓ per step. *Negative results:* the sum of the cap and neck conformal factors violates the null energy condition near the poles (theorem for the null–null component) and cannot be realised by a Yang–Mills field elsewhere (numerics). The relation between the classical node number and the quantum n is open.

**Independent audit (2026-11-06).** A second agent audited every addition since v0.4.0. It found no `sorry`, found that all new theorems depend only on the standard axioms, and re-derived the encoded formulas by hand. It also found that three index aliases of v0.4.0 items had been redirected by a name collision during regeneration. These were restored, and the index generator now checks every v0.4.0 alias against its original target. It further found an inconsistency between α-XII.5 and α-X.9 (XII.5 lowered to partial) and scope/wording issues, all of which were fixed.

**Remaining.** Partial: 10 (the RealLine bridge items α-III.1, III.2, III.9, IV.2 and α-X.6; α-XII.5 phase clock; α-XII.8 test C; α-XIII.4; α-XIV.7; α-XIV.8). Not started: 7 (α-X.7, X.8, X.10, X.11, XI.5–XI.7).

The ledger (`docs/CLAIM_STATUS_JA.md`) now has 134 items: 62 complete, 46 complete using a named external theorem or literature, 9 complete (bridge), 10 partial, 7 not started. Numerical results quoted there are not verified by Lean; the Python scripts are in `numerics/`.

## What changed in v0.4.0

**Ledger restructured: kinematics → action → dynamics.** The research program is summarised by one sentence: *the dumbbell is kinematics; putting in an action produces dynamics.* The ledger (`docs/CLAIM_STATUS_JA.md`, Japanese) now has 107 items in α-I–α-XI. Each item records the kinematics (which part of the dumbbell — quantum hemisphere/cap, hyperbolic neck, junction/front, internal space — and which quantity), the action that is put in, and the dynamics derived from it. Items are grouped as *kinematics* (geometry alone), *dumbbell* (an action applied to dumbbell quantities), and *general* (standard physics checked in Lean, not specific to the dumbbell). A new label, *complete (bridge)*, marks theorems computed with abstract derivations whose algebra is complete but whose reading as real functions awaits the RealLine bridge. `CFT/Index.lean` gives each item aliases to its representative theorems, with the kinematics/action/dynamics in the docstrings.

**Independent audit and corrections (2026-11-04/05).** A reviewer who had not seen the work audited 40 items as a sceptical theoretical physicist. All recomputed Lean algebra was correct, but 11 classifications were lowered; each point was then fixed. Physics corrections: the neck is magnetically charged, so its Euclidean action is now computed from the magnetic Maxwell term, I = β(M + ΦQ)/2 = β(M − TS) (canonical ensemble at fixed magnetic charge), instead of the electric form (α-IX.24); the phase comparison uses the magnetic canonical ensemble instead of Hawking–Page, which needs a cosmological constant (α-IX.33). Strengthened results include: the JT dilaton on the neck solved in the neck coordinates (α-IX.14); the true quadratic form of the neck's W mode shown to be negative for long necks via a Liouville transform and the comparison 1/sin²u ≥ 1/u², with growth-rate bound λ² ≥ (3/4 − π²/16)e^{2(L/ℓ−4)}/π² (α-XI.1); at first order the ellipsoidal deformation of S⁹ is a diffeomorphism plus a conformal change, so the normalised Killing-spinor eigenvalue is critical (α-VII.4); a convex ellipsoid has positive scalar curvature, so the internal Dirac operator has no kernel (α-VII.8-C, a negative result); and the second Foldy–Wouthuysen step leaves the even part unchanged to order 1/m², with the Darwin and spin–orbit commutators computed as operators (α-V.1).

**Consequences of the action (α-IX–α-XI).** Electromagnetism, particles, fluids and MHD, the JT/Schwarzian reduction of the neck, black-hole thermodynamics, KMS and fluctuation–dissipation for finite systems, focusing, Tolman–Ehrenfest, and the weak-gravity-conjecture-related items are formalised at the scopes stated in the ledger.

**Supporting the neck with a Higgs field (α-XI.4).** With an adjoint Higgs field the neck (W = 0, H = v) remains an exact solution with the same radius ℓ² = 4πG/g². The W mode has mass m²ℓ² = −1 + m_W²ℓ² (m_W = gv). By the Breitenlohner–Freedman bound and a Hardy-type inequality, ∫(f′² − f²/(4 sin²u)) = ∫ sin u (h′² + h²/4) ≥ 0 with f = √(sin u) h, the neck has no growing mode for any length if m_W²ℓ² ≥ 3/4, i.e. v ≥ √(3/16π) M_Pl ≈ 0.244 M_Pl (the min–max principle is cited).

**Replacing citations and weak checks by the dumbbell's own geometry.**
- *Global classification (α-II.3).* For the spherically symmetric slices that the dumbbell needs, the citation of the general classification theorem is replaced by a proof. The S³ phase has the unique solution r = r(0)cos(s/ℓ) + ℓr′(0)sin(s/ℓ), with amplitude ℓ (so r ≤ ℓ) and r′² = 1 at the poles (no conical singularity); the flat phase is linear; the neck is r = ℓ. The general non-symmetric case still cites the external theorem.
- *Four-dimensional Einstein equations on the neck (α-IX.11).* From the Ricci eigenvalues (−1, −1, 1, 1)/ℓ², R = 0, and all four components of G = 8πG T hold if and only if ℓ² = 4πG/g².
- *Cap and neck share one scale (α-IX.17).* The cap a = ℓ cos η satisfies a′² + a² = (8πG/3)ρa⁴ = ℓ², so the maximal cap radius equals the neck radius.
- *Tolman–Ehrenfest on the neck (α-IX.25).* The hydrostatic equation is derived from ∇_μT^μ_x = 0 and the Christoffel symbols of the static metric; on the neck T = T₀/cosh(x/ℓ).
- *Euclidean neck (α-IX.32, reformulated).* The dumbbell's Euclidean neck is not a compact H²/Γ, so ergodicity is no longer claimed. Instead, geodesic deviation J = cosh(s/ℓ) ≥ e^{s/ℓ}/2 gives Lyapunov exponent 1/ℓ.
- *Killing spinors (α-VIII.7).* The no-go is proved with hypotheses restricted to the cap region.
- *Schwarzian density of states (α-IX.29).* From the exact density ∝ sinh(2π√(2CE)), 1/T = 4π²C coth x/x; the correction to the leading term is exponentially small for x ≫ 1, and the relative difference from the canonical ensemble is 3/(4π²CT). The Laplace transform is computed exactly, and the form of the density is obtained from the normalisation of the eigenfunctions ψ_s of H = (p² + e^x)/(2C), scaled so that ψ_s/ψ_0 → 1 as x → +∞, with the level spacing π/L taken as part of the definition; completeness of the eigenfunctions and the equivalence with the path integral are not included.
- *Quantum back-reaction on the cap (α-V.7′).* The sum of the two back-reaction terms is conserved; on the cap X = ℓ²/a⁴, and the ratio to the classical radiation is −2g²β_gℓ⁴/a⁴, growing toward the crunch.
- *Higher-derivative corrections (α-XI.2).* Extremality is written as a critical point of M(r) (attractor form): p² = r² + 5k/r⁴ and M = r + 2k/r⁵ < p for 4k < r⁶; the neck becomes thinner. The Wald-entropy correction is cited.

**Remaining.** Partial: 5 (the RealLine bridge items α-III.1, III.2, III.9, IV.2, and the non-emptiness item α-X.6 that depends on it). Not started: 8 (α-X.7 numerics; α-X.8–X.11 global consistency: total energy of the closed dumbbell, the junction clocks, the origin of the Higgs field in the internal space, stability of the cap; α-XI.5–XI.7: dyonic neck, effective negative cosmological constant, the cap with the Higgs field).

## What changed in v0.3.0

Seventeen new or extended modules (142 theorems) close ten items of α-I–α-VIII at the scopes stated in `docs/CLAIM_STATUS_JA.md`:

- **Static S³ (α-VI.3).** R = 6/ℓ² for the ultrastatic metric is computed from the Levi-Civita formula, the four-dimensional Yang–Mills stress is shown to be traceless for any field strength, and the static EYM configuration is shown to be impossible without a cosmological constant (`CFT.VIStatic.static_S3_YM_impossible`).
- **Hypercharge obstruction (α-VII.3).** The commutant of L(su(2)) in so(4) is exactly R(su(2)) (`CFT.VIIComm.commutant_so4`).
- **Minisuperspace and Wheeler–DeWitt (α-IV.12, α-VI.4, α-VI.6, α-VI.8).** The reduced Lagrangian is derived from the 4D action; the total derivative is cancelled exactly by the GHY term; the normalisation c = L_x/(2G) and the regularity of the Legendre map are proved. The WKB series terminates at order ħ, so Ψ = e^{iaσ/ħ}/σ is an exact solution on Q > 0, for both momentum branches and for both the "momenta to the right" and the Laplace–Beltrami orderings. The physical inner product is fixed, up to unitary equivalence, by the affine-group (canonical group) quantisation of the reduced phase space (explicit representation, group law, unitarity, commutator; given the requirements P1–P3, with the commutation relation in integrated form, uniqueness of the nonzero irreducible representation is proved in Lean without the Gel'fand–Naimark classification; inner products related by a bounded intertwiner agree up to a positive constant). The semiclassical limit checks all hypotheses of the stationary-phase theorem (support C > C_min(b), existence, non-degeneracy and uniqueness of the stationary point).
- **Dirac levels on S³ (α-V.2).** The left-invariant frame, the vector-field bracket, the Koszul coefficients and the spin term (3i/2)·1 give D = 3/2 + λΣσ⊗σ on the 4-dimensional invariant subspace, with the full spectrum 3/2 + λ (triplet) and 3/2 − 3λ (singlet).
- **Maxwell from the action and the tangent bundle (α-VII.1).** Bianchi identity and equations of motion are separated; the charged-W bundle of the hedgehog is identified with T^{1,0}S² as a complex line bundle (topological isomorphism, c₁ = χ(S²) = 2).
- **Quantum stress on the cap (α-V.7).** For conformal spectator fields in the conformal vacuum (renormalisation with b = 0), the energy density on closed FRW is derived from the trace anomaly and conservation: ρ = κ₁/a⁴ + (3ħa_E/8π²)X², unique up to κ/a⁴ (`CFT.Anomaly.rho_unique`).
- **Charges (α-VII.8).** The lowest Dirac eigenspace on S⁹ (16-dimensional, Camporesi–Higuchi) and the existing charge assignment are counted as complete; masslessness/chirality is a separate open item VII.8-C.

**Correction (RealLine).** The six "final" theorems that use `RealLine` (`timelike_final`, `color_final`, `slice_final`, `null_final`, `wave_jump_final`, `cap_crunch_final`) combine a field `S` with ring-homomorphism evaluations and continuity. In that setting every element is constant on the interval, so these theorems apply only to constant fields, and some have inconsistent hypotheses. The underlying algebraic identities and the real-function theorems are unaffected. Items α-III.1, III.2, III.9 and IV.2 are therefore reclassified as partial until the bridge is rebuilt on a commutative ring with point evaluations (planned as the last task). In v1.6.1 the six final theorems and their two files were deleted (verified to have no live consumers); the real-function versions are the live statements.

**New open items.** α-VII.8-C (massless chiral modes from an internal Dirac operator) and α-V.7′ (back-reaction of the SU(2) quantum fluctuations, where a β-function term ∝ F² enters the trace).

## What changed in v0.2.0

- **Field equations from the action, without symmetric criticality.** The first variation of the reduced EH + GHY + YM action reproduces the five reduced field equations (`el_iff_alpha`). New in this version, all 16 components of the four-dimensional Einstein tensor (computed from the Levi-Civita formula) and all 12 components of the Yang–Mills equations (with F = dA + A∧A) are computed for the spherically symmetric ansatz in synchronous gauge and shown to be equivalent to the same five equations (`CFT.S2M.full_4d_iff_alpha`, `CFT.S2M.palais_free`). Palais' principle of symmetric criticality is therefore not needed for this ansatz.
- **Junctions as distributional EYM equations.** A δ-coefficient lemma proved by integration by parts (`delta_coeff_weighted`) turns the second-derivative terms of the curvature into surface terms. For the dumbbell, a timelike junction surface needs both a gravitational shell and a colour surface current (`timelike_final`, `color_final`); a null front carries no shell and no colour current (`null_final`), while the dumbbell's front carries a weak discontinuity [W_u] ≠ 0 (`dumbbell_front`); a spacelike slice has shell density σ = −[R_x]/(4πG R₀) (`slice_final`). *(The RealLine final theorems named here were deleted in v1.6.1; the junction statements stand in their real-function versions, the `rj_*` theorems of `CFT/Junction/RealFunctionJunction.lean`.)*
- **Evolution.** Outside the fronts the solution is exact: the caps are closed radiation FRW universes and the neck is AdS₂ × S². The wedge between the fronts is posed as a characteristic (Goursat) problem whose constraints are proved to propagate (`constraint_prop_from_eqs`); [W_u] is constant along a front (the RealLine `wave_jump_final` was deleted in v1.6.1; the live statement is its real-function version, see `CFT/Index.lean`). Along the cap centre a(η) = ℓ cos η and the Kretschmann scalar K = 24ℓ⁴/a⁸ diverges as η → π/2 (the real-function `cap_crunch`; the RealLine `cap_crunch_final` was deleted in v1.6.1, and `cap_unique`/`kret_blowup` stand), at central proper time ℓ < πℓ/2 (`cap_proper_time`, `t_sing_lt`). The neck does not collapse: its synchronous time πℓ/2 is the edge of the domain of dependence, not a curvature singularity.
- **Shape and mass.** The minimal mass m ≥ √π M_Pl/g is derived from the constraints, an untrapped exterior, the dominant energy condition, and the neck's EYM constraint, with ℓ² = 4πG/g² derived rather than assumed (`min_mass_from_constraints`). The Gauss map of the embedded slice is defined from an explicit profile immersion (`AlphaV_GaussMap`).
- **Dependency checks.** `DepCheck.lean` reports separately which constants a theorem's *proof* uses and which appear in its *statement*, so that final theorems can be checked to call the intended lemmas rather than assume their conclusions (`review/DepCheckOutput.txt`).

## Important scope statement (historical record for v0.4.0; the counts below are not current)

Lean checks that each theorem follows from its formalized assumptions. It does not automatically validate whether those assumptions correctly model a physical system, whether an imported theorem applies to the research setting, or whether a numerical result is an exact solution of the field equations.

The author-maintained status ledger (2026-11-05) classified the 107 items of α-I–α-XI as follows. This section is kept as a historical record of the v0.4.0 scope; the current ledger is the 182-item table in `docs/CLAIM_STATUS_JA.md` at its stated baseline date, and neither should be read as a current-status claim beyond its date:

| Status | Count (v0.4.0, 107 items) | Meaning |
|---|---:|---|
| Complete | 50 | The Lean theorems show the item as stated |
| Complete (external) | 35 | Complete at the stated scope, using a named, established external theorem whose hypotheses are checked |
| Complete (bridge) | 9 | The algebra is complete in a differential field; the reading as real functions awaits the RealLine bridge |
| Partial | 5 | The Lean statement is weaker than the full claim |
| Conditional | 0 | A key hypothesis that is not a known theorem remains assumed |
| Not formalized as stated | 0 | The formalized object differs from the ledger claim |
| Not started | 8 | Not yet computed |

By category: kinematics 12 (all complete), dumbbell 69 (57 complete, 4 partial, 8 not started), general 25 (all complete), and 1 partial item (non-emptiness) outside the categories. For comparison, v0.3.0 had 88 items (51 complete, 7 partial, 2 conditional, 3 not formalized, 25 not started). These are **author-maintained research classifications**, not peer-review results.

Specific limits of the present formalization:

- Junction results assume that each side is C² up to the surface, with matching traces on the surface; jumps of normal derivatives are kept as independent data.
- Local well-posedness of the characteristic initial-value problem (Goursat problem) and uniqueness of smooth EYM solutions in their domain of dependence (Choquet-Bruhat) are cited classical theorems. Global continuation of the solution in the wedge between the fronts is **not** claimed.
- The 4D component match is carried out in synchronous gauge (lapse 1, zero shift). The lapse and shift variations (the constraints) are retained on the reduced-action side.
- `W = r'` is a condition on time-symmetric initial data; it is not established as a dynamically invariant sector of the full EYM system.
- The general (non-spherically-symmetric) classification still cites the CIS theorem; masslessness and chirality do not come from the kernel of the internal Dirac operator (α-VII.8-C). Open items are listed in `docs/CLAIM_STATUS_JA.md`.

## Build

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root:

```bash
lake update
lake exe cache get
lake build
```

The `lean-toolchain` file pins Lean 4.15.0 and `lakefile.lean` uses Mathlib tag `v4.15.0`. The author's build used a local Mathlib checkout at the same tag (commit `9837ca9d65d9de6fad1ef4381750ca688774e608`); its log is `docs/archive/build_2026-10-21k.log`. Some modules (`CFT/Cartan/SS*`) need several GB of memory each; on a small machine build them one at a time.

To run the axiom audit and the dependency checks after building:

```bash
lake env lean Audit.lean      # #print axioms for every public theorem and alias listed in Audit.lean
                              # (Audit.lean is generated by scripts/GenerateAuditIndex.py; rerun it after
                              # adding modules instead of appending entries by hand)
lake env lean DepCheck.lean   # proof and statement dependencies; output recorded in review/DepCheckOutput.txt
```

Recorded audit result for the current unreleased snapshot (2026-12-16, local split run as described in the Overview; not a CI run and not independently reviewed): 9,908 entries, distribution as in the Overview, recorded in `audit.txt`.

Recorded audit result for v0.6.0: CI run 43169895622 (full `lake build` and `lake env lean Audit.lean`, success): 2421 entries (every public theorem and the 556 index aliases), of which 2396 depend only on Lean's standard axioms [propext, Classical.choice, Quot.sound], 12 on [propext, Quot.sound], 10 on [propext], and 3 on no axioms; no `sorryAx`.

Recorded audit result for v0.5.0 (CI run 42150846298, full `lake build` and `lake env lean Audit.lean`, success): 1973 entries (every public theorem and the 340 index aliases), of which 1954 depend only on Lean's standard axioms [propext, Classical.choice, Quot.sound], 12 on [propext, Quot.sound], 4 on [propext], and 3 on no axioms; no `sorryAx`. The workflow printed every line of the audit to the CI log, and at that time `audit.txt` was copied from that log; it has since been overwritten by later audit output and no longer holds the v0.5.0 result. All 97 theorems added since v0.4.0 depend only on the standard axioms.

Recorded audit result for v0.4.0 (CI run 41971954045, full `lake build` and `lake env lean Audit.lean`, success): 1780 entries (every public theorem and the 244 index aliases), of which 1761 depend only on Lean's standard axioms [propext, Classical.choice, Quot.sound], 12 on [propext, Quot.sound], 4 on [propext], and 3 on no axioms; no `sorryAx`. At that time `audit.txt` held this result: the CI log records the counts and every non-standard line, and the remaining lines are the standard ones.

Recorded audit result for v0.3.0: 1216 theorems, of which 1202 depend only on Lean's standard axioms [propext, Classical.choice, Quot.sound], 7 on [propext, Quot.sound], 4 on [propext], and 3 on no axioms. At that time `audit.txt` held the v0.2.0 output for the 1074 unchanged theorems followed by the CI output (run 41331208469) for the 142 new ones; the full `lake build` and the complete audit of `Audit.lean` were also run together in CI (run 41374173874, success, no `sorryAx`). There is no `sorry` and no project-specific `axiom`. The GitHub Actions workflow runs the same audit after the build and reports the counts in the job summary.

A GitHub Actions workflow under `.github/workflows/lean.yml` builds the project on pushes and pull requests.

## Repository layout

- `CFT/` — Lean modules grouped by the α claim families and supporting calculations. Modules named `AlphaS1_*`–`AlphaS5_*` and `AlphaS2_4DMatch` are the staged rebuild of 2026-10-21 (action, equations, shapes, junctions, evolution).
- `CFT.lean` — umbrella module importing every module.
- `Audit.lean`, `audit.txt`, `audit_raw_v0.2.0.txt` — axiom audit source and output.
- `DepCheck.lean` — dependency checks for the final theorems.
- `review/` — claim ledgers, the 2026-10-21 per-item audit table (`audit_table_2026-10-21.md`), stage audits, patch notes, and dependency-check output. Older files in this folder are kept as history and contain older counts.
- `docs/CLAIM_STATUS_JA.md` — 182-item status ledger, re-graded as described in the Overview (complete-single 35, complete-conjunction 6, components-complete 23, partial 105, numerical 10, not started 3); the former 179-complete total is history.
- `docs/GLOSSARY_JA.md` — glossary of the terms used in the ledger. The proposition book for the whole research program is maintained by the author outside this repository.
- `CFT/Index.lean` — index of the ledger: aliases of the representative theorems.
- `docs/README_JA_full.md` — the author's full working record in Japanese (theorem names and notes for every item).
- `docs/archive/` — historical README and build logs.
- `scripts/` — SymPy scripts that generated the large component identities (see `scripts/README.md`). They are not needed to build the project.

## Reproducibility and external results

Some claims explicitly rely on external mathematical input, such as cited classification theorems or the local well-posedness theorem above. Such dependencies are stated in the relevant Lean modules, in `docs/README_JA_full.md`, and in `review/audit_table_2026-10-21.md`. The formal code should be read together with those assumptions and the per-claim status ledger.

## License

MIT License, matching the license declared on the project's Zenodo records. See `LICENSE`.
