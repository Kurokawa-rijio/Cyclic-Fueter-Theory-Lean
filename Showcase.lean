import CFT

/-!
# Showcase: selected results, printed in plain English

Run with

    lake env lean Showcase.lean

after `lake build`. For each topic this file prints a short description of the
physics, then the theorem as Lean states it, the axioms it depends on, and a
verdict. Where a value is a computable rational number, it is also evaluated.

Nothing here proves anything new: every theorem named below is proved in the
`CFT` library and audited in `Audit.lean`. This file only prints them.
-/

open Lean Elab Command Meta

namespace Showcase

/-- A horizontal rule of 72 copies of `c`. -/
def rule (c : Char) : String := String.mk (List.replicate 72 c)

/-- Break `s` into lines of at most `w` characters, each starting with `indent`. -/
def wrap (s : String) (w : Nat := 68) (indent : String := "  ") : String := Id.run do
  let mut lines : Array String := #[]
  let mut cur := ""
  for word in s.splitOn " " do
    if cur.isEmpty then
      cur := word
    else if cur.length + 1 + word.length ≤ w then
      cur := cur ++ " " ++ word
    else
      lines := lines.push cur
      cur := word
  if !cur.isEmpty then
    lines := lines.push cur
  return "\n".intercalate (lines.toList.map (fun l => indent ++ l))

/-- The axioms that every theorem of the library is allowed to use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

end Showcase

/-- `#showcase_title "text"` prints a banner. -/
elab "#showcase_title " t:str : command => do
  logInfo s!"{Showcase.rule '='}\n{t.getString}\n{Showcase.rule '='}"

/-- `#showcase_topic "n" "title" "description"` prints a topic heading and its description. -/
elab "#showcase_topic " n:str t:str d:str : command => do
  logInfo s!"\n{Showcase.rule '-'}\n{n.getString}. {t.getString}\n{Showcase.rule '-'}\nWhat it says\n{Showcase.wrap d.getString}"

/-- `#showcase_check name` prints the statement of a theorem, its axioms and a verdict. -/
elab "#showcase_check " id:ident : command => do
  let n := id.getId
  let some ci := (← getEnv).find? n | throwError m!"unknown constant {n}"
  let stmt ← liftTermElabM <| ppExpr ci.type
  let axs ← collectAxioms n
  let nonstd := axs.toList.filter (fun a => !Showcase.standardAxioms.contains a)
  let axStr := if axs.isEmpty then "none" else ", ".intercalate (axs.toList.map toString)
  let verdict :=
    if nonstd.isEmpty then "PROVED  (no sorry; standard axioms only)"
    else s!"CHECK   (other axioms: {nonstd})"
  let stmtStr := (toString stmt).replace "\n" "\n      "
  logInfo s!"\nLean theorem  {n}\n  Statement\n      {stmtStr}\n  Axioms      {axStr}\n  Result      {verdict}"

#showcase_title "Depicting Physics in Lean 4 — selected results (version 1.3.0)"

#showcase_topic "1" "The Schrödinger equation as the slow limit of the Dirac equation"
  "The energy of a free relativistic particle, E = √(p²c² + m²c⁴), is expanded in powers of p/(mc). The first term is the rest energy mc², the second is the Schrödinger kinetic energy p²/(2m), and the third is the first relativistic correction −p⁴/(8m³c²). Lean checks the expansion as an exact identity. Removing the rest energy by a phase factor turns the equation iψ' = Eψ into the same equation with the rest energy added; Lean checks the algebra of this step (the derivative of the exponential itself is not formalized here)."
#showcase_check CFT.Q2.expansion_trunc2
#showcase_check CFT.Q2.schrodinger_phase_shift

#showcase_topic "2" "Where the i in [x, p] = iħ comes from"
  "Write the quaternions as 2 × 2 complex matrices. The three quaternion units and the central element all square to −1, but only the central element commutes with every matrix. That central element is the imaginary unit of quantum mechanics."
#showcase_check CFT.Q1.q1_identification

#showcase_topic "3" "The Born rule"
  "For unit vectors in ℂ², the probability |⟨ψ|φ⟩|² equals cos² of the Fubini–Study distance between the two states. Among the powers |⟨ψ|φ⟩|^{2k}, only k = 1 gives probabilities that add up to one over every basis. (Gleason's theorem is not formalized.)"
#showcase_check CFT.Q5.bornProb_eq_cos_sq_fsDist
#showcase_check CFT.Q5.pow_assignment_unique

#showcase_topic "4" "The hydrogen atom on the three-sphere (Fock's method)"
  "Fock mapped momentum space onto the three-sphere S³. The integral kernel of the Coulomb problem then has eigenvalue 2π²/(k + 1) on the harmonics of degree k, and the bound-state energies are E_n = −1/(2n²) in atomic units, with n = k + 1."
#showcase_check CFT.Q3Kernel.kernel_eigenvalue
#showcase_check CFT.Q3Kernel.fock_energy
#eval IO.println s!"\n  Evaluated   E_n for n = 1, …, 5:  {(List.range 5).map (fun k => (-1 : ℚ) / (2 * ((k : ℚ) + 1) ^ 2))}"

#showcase_topic "5" "Vacuum energies on the three-sphere"
  "The zero-point energy of a field on the unit S³ is a divergent sum over modes. Zeta-function regularization replaces it by values of the Riemann zeta function, ζ(−1) = −1/12 and ζ(−3) = 1/120, taken here from Mathlib's Bernoulli numbers. The results: conformal scalar 1/240, Maxwell field 11/120, SU(2) Yang–Mills 11/40, Dirac field 17/960, and the physical transverse-traceless graviton modes 401/120 (with the graviton frequencies taken as an input)."
#showcase_check CFT.ZetaValues.riemannZeta_neg_one_val
#showcase_check CFT.ZetaValues.ym_zp
#showcase_check CFT.F2Zeta.dirac_zp
#showcase_check CFT.ZetaValues.graviton_zp
#eval IO.println s!"\n  Evaluated   scalar {CFT.F4.ecasScalar},  Maxwell {CFT.F4.ecasVector},  Yang–Mills {CFT.F4.ecasYM},  Weyl {CFT.F4.ecasWeyl},  graviton {CFT.F4.ecasGraviton}"

#showcase_topic "6" "Asymptotic freedom from the meron background"
  "On the meron background on S³, the fluctuation operators have eigenvalues 2l(l + 1) + 2J(J + 1) − 2. The change in the residue of their spectral zeta function is ΔRes = −11/4, and b₀ = −(8/3)ΔRes = 22/3, the one-loop coefficient of pure SU(2) Yang–Mills. The Casimir form of the vector operator, the Clebsch–Gordan decomposition, the residue rule, the classical energy 3π²/g² and the requirement that the energy not depend on the scale μ are inputs."
#showcase_check CFT.F7Meron.delta_residue
#showcase_check CFT.F7Meron.b0_from_meron
#eval IO.println s!"\n  Evaluated   ΔRes = {(CFT.F7Meron.resL1Meron - CFT.F7Meron.resL0Meron) - (CFT.F7Meron.resL1Vac - CFT.F7Meron.resL0Vac)},  b₀ = {CFT.F7.b0General 2 (1 / 2) 0 (1 / 2) 0}"

#showcase_topic "7" "Hawking radiation"
  "If the ratio of the Bogoliubov coefficients is |β/α|² = e^{−2πω/κ}, the occupation number of each mode is the Planck distribution 1/(e^{2πω/κ} − 1). For the Schwarzschild black hole this gives the Hawking temperature T = 1/(8πM)."
#showcase_check CFT.F6.occupation_eq_planck
#showcase_check CFT.Thermo.schwarzschild_hawking

#showcase_topic "8" "Einstein's equations from an action"
  "In the first-order (Cartan–Palatini) form, the action is stationary under every variation of the frame exactly when the Einstein tensor vanishes, at a point and for a curvature with the symmetries of the Riemann tensor."
#showcase_check CFT.CartanEinstein.einstein_iff_stationary

#showcase_topic "9" "Maxwell's equations and charge conservation"
  "The Euler–Lagrange equations of the Maxwell action are Gauss's and Ampère's laws. When they hold, the current is conserved: Σ ∂_ν J^ν = 0."
#showcase_check CFT.Classical.charge_conservation

#showcase_topic "10" "Kepler motion"
  "For motion under an inverse-square force, the energy ½v² − k/r is constant in time."
#showcase_check CFT.Mechanics.kepler_energy

#showcase_topic "11" "An exact solution of the Wheeler–DeWitt equation"
  "For the minisuperspace model of quantum cosmology, the WKB wave function with amplitude 1/√Q and phase √Q solves the Wheeler–DeWitt equation exactly: the WKB series stops at first order."
#showcase_check CFT.WKB.wdw_exact_sqrt

#eval IO.println s!"\n{Showcase.rule '='}\nAll theorems above are proved in the CFT library. The full audit of every theorem is printed by `lake env lean Audit.lean` (see audit.txt).\n{Showcase.rule '='}"
