Overview

Cyclic Fueter Theory develops a geometric construction that starts from quaternionic Fueter-type operators and their complex matrix and spinor representations. This Lean 4 archive formalizes selected calculations from that program. The purpose is to make the algebraic identities, geometric correspondences, and field-equation calculations auditable—not to present a completed physical unification.

Version 1.3.0 contains 6328 audited theorem declarations in 518 modules. This is a count of declarations, not of independent claims; it is the number of `#print axioms` lines in `Audit.lean` minus the 556 aliases in the index module, which restate existing theorems under ledger names. All of them build without sorry or project-specific axioms. The descriptions of versions 1.2.0 and earlier (docs/ZENODO_DESCRIPTION_v1.2.0.md and before) remain valid for the content they describe; this text lists what is new.

The item labels below (G1–G3, Q1–Q6, F1–F8, R1–R3, E2, QG1–QG17, H1–H3) refer to the author's internal list of propositions; the corresponding modules carry the same labels in their names or headers. Each module header states what is proved and which inputs remain. These statements describe the scope of the formalization; they are not independent certification of the corresponding research claims.

New in version 1.3.0

1. Quantum mechanics on the quaternionic structure (items G1–G3, Q1–Q6).

- Two real structures on M₂(ℂ) = ℍ ⊗ ℂ (the quaternionic one, and its composition with quaternion conjugation). They give the Euclidean and Lorentzian reality conditions (G1).
- The combined gravity–Yang–Mills–Dirac action is assembled, together with a chain of limits to Newtonian mechanics, special relativity, Maxwell theory and general relativity (G2, G3). This is at the level of assembly; the analytic limits are not formalized.
- The origin of the i in [x, p] = iħ within the complex structures of ℍ ⊗ ℂ (Q1). The nonrelativistic expansion Dirac → Pauli → Schrödinger, at the level of coefficients (Q2).
- Hydrogen atom through Fock's projection (Q3).
  - Proved: the SO(4) algebra, the Laplace–Runge–Lenz vector, and harmonic polynomials on S³.
  - Proved: the analytic step of Fock's integral equation.
    - the chordal-distance identity |ξ − ξ′|² S S′ = 4p₀²|p − p′|²;
    - conformality of the stereographic map, with derivative, so d³p = (S/2p₀)³ dΩ;
    - the kernel 1/|ξ − ξ′|² has eigenvalue 2π²/(k + 1), obtained from Chebyshev polynomials of the second kind and a Dirichlet-kernel identity;
    - hence p₀ = 1/n and E_n = −1/(2n²).
  - Input, not proved: the reduction of S³ integrals of zonal functions to the polar angle (the Funk–Hecke step).
- Quantum geometric tensor Q_ψ(u, v) on the projective space of an arbitrary complex inner product space (Q4). It covers every CPⁿ, and infinite dimensions.
  - Q is well defined on projective space and is Hermitian.
  - Its real part is the Fubini–Study metric, symmetric and nonnegative (from Cauchy–Schwarz).
  - Its imaginary part, the Berry curvature, is antisymmetric.
  - Great circles have unit speed and realize the Fubini–Study distance.
- Born-rule ingredients on ℂⁿ and the Fubini–Study distance (Q5). Gleason's theorem is not formalized.
- SU(2) through quaternions and composition of small spins (Q6).

2. Quantum fields on ℝ × S³ (items F1–F8).

- An algebraic Fock space for any number of modes, realized as multivariate polynomials (F1).
  - All canonical commutation relations.
  - Number and Hamiltonian spectra.
  - Matrix elements showing that a† is adjoint to a in the Bargmann–Fock inner product.
- The Jordan–Wigner construction for N fermionic modes, with all canonical anticommutation relations (F2).
- ζ(−1) = −1/12 and ζ(−3) = 1/120, derived from Mathlib's Riemann zeta function and Bernoulli numbers. In their region of convergence, the spectral zeta functions of the conformal scalar, the Maxwell field, the transverse-traceless graviton on the Tolman universe, and the Dirac field equal combinations of Riemann zeta functions. The resulting zero-point energies are:
  - conformal scalar: 1/240;
  - Maxwell field: 11/120;
  - SU(2) Yang–Mills: 11/40;
  - transverse-traceless graviton on the Tolman universe: 401/120;
  - Dirac field: 17/960, using the odd-integer zeta (1 − 2^{−s})ζ(s); the Weyl field is half of this, 17/1920.
- Casimir energy and trace anomaly (F4).
  - No linear relation E = α·a + β·c holds simultaneously for the scalar, Weyl and vector fields.
  - The scheme dependence is exactly that of a finite counterterm λ∫√g R², which shifts the energy on the Einstein static universe by 36π²λ and leaves the trace unchanged.
- Vector harmonics on S³ from the left-invariant frame (F3). The frame satisfies [X_a, X_b] = 2ε_abc X_c and is built from right multiplication by quaternion units.
  - With P f = X × f, the commutation relations alone give P² = GD + 2P − C, PG = 2G, DP = 2D and curl ∘ G = 0.
  - On divergence-free forms with Casimir −k(k + 2), curl² + 2 curl − k(k + 2) = 0, so the curl eigenvalues are k and −(k + 2).
  - The degeneracy 2(n² − 1) follows, with the dimension of the harmonic spaces and a trace as inputs.
- Conformal fields carry no particle creation under the map to the Tolman universe (F5).
- The Hawking ratio |β/α|² = e^{−2πω/κ}, from the analyticity of the mode exp(i(ω/κ) log(−U)) in the lower half of the Kruskal U-plane (principal branch, with the boundary limit) (F6). The identification of the vacuum with this analyticity is a physical input.
- The one-loop coefficient b₀ = 22/3 for SU(2), from the spectrum of the fluctuation operators on the meron background on S³, without Feynman rules (F7).
  - The curvature of the background is [2D₁, 2D₂] = 4(2D₃) − 2A₃.
  - The scalar operator −¼Σ(2X + A)² is reduced to Casimirs in Lean.
  - Both the scalar and the vector operator have eigenvalues 2l(l + 1) + 2J(J + 1) − 2, with exactly one negative mode.
  - The residue of the spectral zeta function at s = −1/2 changes by −11/4 relative to the vacuum, and b₀ = −(8/3)·(−11/4).
  - Inputs, not proved in Lean:
    - the Casimir form of the vector operator, checked as a matrix identity for 0 ≤ l ≤ 3.5;
    - the Clebsch–Gordan decomposition;
    - the residue rule (binomial expansion and the pole of the Hurwitz zeta function).
- The sign of a 2π rotation in SU(2) (F8). The spin–statistics theorem itself is not formalized.

3. General relativity and the spherically symmetric Einstein–Yang–Mills system (items R1–R3, E2; wedge modules).

- Assembly of the transport of the constraint C_u along the evolution (R1). The bridge to actual solutions remains open.
- A conditional proof of the horizon-correspondence hypothesis Ω(u, v) = c·f(ρ(u)), with a counterexample to the unconditional form (R2). Under that hypothesis, a classification table of wedge solutions by the order of the zeros of Ω, and many supporting lemmas on the defect, transport, zero points and approach rates near horizons.
- Transverse-traceless graviton modes on the Tolman universe (ω = n, n ≥ 3, degeneracy 2(n² − 4)), with their renormalized zero-point contribution (R3).
- Further results on the differentiated characteristic system and partial uniqueness for general data (E2; the sign lemmas needed to close it remain open).
- Reissner–Nordström horizons constructed from M and Q.

4. Symmetric (minisuperspace) quantum gravity (items QG1–QG17).

- Dynamics of the self-dual connection: dc/dη = i(c² − 2c).
- The reality condition, equivalent to Re CS(c) = 1/2 with CS(c) = (3c² − c³)/4.
- The inner product, and time from the geometry, in the uniform case.
- Comparison of the AdS₂ × S² sector with Jackiw–Teitelboim gravity.
- Harmonic-profile families and the expectation-value form of the classical limit; the relative fluctuation remains open.
- Ingredients for the quantization condition and its scale dependence.
- The Schwarzian side: the parameter dictionary, the thermal two-point function and the bilocal kernel (H1).

The family of conformally flat metrics U_β²δ studied here (QG7b) is not a solution of the Einstein–Yang–Mills equations. A numerical check gave a nonzero traceless Ricci tensor for the 't Hooft-type field, and the half 't Hooft-type field also fails. The items that use that family as a saddle (QG12, QG14, QG16) are therefore conditional or on hold; the module headers say so. Their mathematics—self-duality, Poisson sums, limits, and second-variation signs—remains valid as stated.

5. Other additions.

- Zeros of Wheeler–DeWitt wave packets for several weight families and general intervals.
- Energy conservation for finitely many linearized wave modes on 𝕋³, the first step toward the general four-dimensional case (QG11).

Corrections relative to earlier records

- The SU(2) Yang–Mills zero-point energy is 11/40 (three colours times 11/120), not 33/40. The sums are 217/60 (EYM) and 297/80 (all fields).
- The minisuperspace Yang–Mills ground-state energy E₀ ≈ 1.1378 was computed with [f, π] = i. The normalization of the action gives [f, π] = i/(2β), and the numbers that depend on E₀ were withdrawn.

Corrected theorems were added alongside the old ones, and the old ones are marked in their docstrings.

Wording and audit

The module headers state what each theorem proves and which inputs remain. The additions in this version were not audited by an independent reviewer. Lean verifies each theorem from its declared assumptions and imported results. Formalization does not by itself establish that a physical model, an external theorem, or an interpretation is appropriate.

Build

The project targets Lean 4.15.0 and Mathlib v4.15.0. To reproduce the build, install Elan and run `lake update`, `lake exe cache get`, and `lake build` from the repository root. `lake env lean Audit.lean` prints the axioms used by each audited theorem.
