/-
  F2-5.2 : gauge curvature and flat vacua.

  The identity from the subdivided book F2-5.2. With the gauge field
  A(X_a) = -i * lam * tau_a (tau_a = Pauli matrices, lam = 0 and 1 are the
  vacua, lam = 1/2 is the meron):
    [A_a, A_b] - 2 * eps_abc * A_c = 2 * i * lam * (1 - lam) * eps_abc * tau_c.
  The  book record ("gauge_frame_curvature added, unbuilt") was found
  to be a phantom record on  (no such theorem in S3DiracReduction.lean);
  this module rebuilds it from the Pauli multiplication table in CFT.SpinOrbit.

  Convention note. S3DiracReduction's gaugeTerm uses A(X_a) = +i * lam * sigma_a
  (with D = -i * sum sigma_a (X_a + ... + A(X_a))). This module follows the
  subdivided book's convention A_a = -i * lam * tau_a; the curvature form
  2 * i * lam * (1 - lam) is the one for the -i * lam convention (checked
  separately in sympy: with +i * lam the result would be -2 * i * lam * (1 + lam)).
  The three cyclic pairs (0,1,2), (1,2,0), (2,0,1) have eps = +1; for a = b both
  sides vanish trivially.
-/
import CFT.Quantum.SpinOrbitDegeneracy

namespace CFT.Quantum.GaugeCurvature

open Matrix CFT.SpinOrbit

/-- The gauge field A(X_a) = -i * lam * tau_a. tau_a is CFT.SpinOrbit.pauli. -/
noncomputable def gaugeA (lam : ℂ) (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I * lam) • pauli a

/-- Scalar part of a product: A_a * A_b = (-lam^2) • (tau_a * tau_b). -/
theorem gaugeA_mul (lam : ℂ) (a b : Fin 3) :
    gaugeA lam a * gaugeA lam b = (-(lam ^ 2)) • (pauli a * pauli b) := by
  have hI : (-Complex.I * lam) * (-Complex.I * lam) = -(lam ^ 2) := by
    have h1 : (-Complex.I * lam) * (-Complex.I * lam)
        = (Complex.I * Complex.I) * (lam * lam) := by ring
    rw [h1, Complex.I_mul_I]
    ring
  simp only [gaugeA, smul_mul_smul_comm, hI]

/-- Commutator piece: [A_0, A_1] = -2 * i * lam^2 * tau_2. -/
theorem gaugeA_comm_01 (lam : ℂ) :
    gaugeA lam 0 * gaugeA lam 1 - gaugeA lam 1 * gaugeA lam 0
      = (-2 * Complex.I * lam ^ 2) • pauli 2 := by
  rw [gaugeA_mul, gaugeA_mul, pauli_mul_xy, pauli_mul_yx,
    smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Commutator piece: [A_1, A_2] = -2 * i * lam^2 * tau_0. -/
theorem gaugeA_comm_12 (lam : ℂ) :
    gaugeA lam 1 * gaugeA lam 2 - gaugeA lam 2 * gaugeA lam 1
      = (-2 * Complex.I * lam ^ 2) • pauli 0 := by
  rw [gaugeA_mul, gaugeA_mul, pauli_mul_yz, pauli_mul_zy,
    smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Commutator piece: [A_2, A_0] = -2 * i * lam^2 * tau_1. -/
theorem gaugeA_comm_20 (lam : ℂ) :
    gaugeA lam 2 * gaugeA lam 0 - gaugeA lam 0 * gaugeA lam 2
      = (-2 * Complex.I * lam ^ 2) • pauli 1 := by
  rw [gaugeA_mul, gaugeA_mul, pauli_mul_zx, pauli_mul_xz,
    smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- F2-5.2, curvature identity for the cyclic pair (0,1,2). -/
theorem gauge_curvature_01 (lam : ℂ) :
    gaugeA lam 0 * gaugeA lam 1 - gaugeA lam 1 * gaugeA lam 0
      - (2 : ℂ) • gaugeA lam 2
      = (2 * Complex.I * lam * (1 - lam)) • pauli 2 := by
  rw [gaugeA_comm_01]
  simp only [gaugeA, smul_smul, ← sub_smul]
  congr 1
  ring

/-- F2-5.2, curvature identity for the cyclic pair (1,2,0). -/
theorem gauge_curvature_12 (lam : ℂ) :
    gaugeA lam 1 * gaugeA lam 2 - gaugeA lam 2 * gaugeA lam 1
      - (2 : ℂ) • gaugeA lam 0
      = (2 * Complex.I * lam * (1 - lam)) • pauli 0 := by
  rw [gaugeA_comm_12]
  simp only [gaugeA, smul_smul, ← sub_smul]
  congr 1
  ring

/-- F2-5.2, curvature identity for the cyclic pair (2,0,1). -/
theorem gauge_curvature_20 (lam : ℂ) :
    gaugeA lam 2 * gaugeA lam 0 - gaugeA lam 0 * gaugeA lam 2
      - (2 : ℂ) • gaugeA lam 1
      = (2 * Complex.I * lam * (1 - lam)) • pauli 1 := by
  rw [gaugeA_comm_20]
  simp only [gaugeA, smul_smul, ← sub_smul]
  congr 1
  ring

/-- The gauge field vanishes at the vacuum lam = 0. -/
theorem gaugeA_zero (a : Fin 3) : gaugeA 0 a = 0 := by
  simp [gaugeA]

/-- F2-5.2, flatness at the vacuum lam = 0 (cyclic pair (0,1,2)). -/
theorem gauge_curvature_flat_zero :
    gaugeA 0 0 * gaugeA 0 1 - gaugeA 0 1 * gaugeA 0 0 - (2 : ℂ) • gaugeA 0 2 = 0 := by
  rw [gauge_curvature_01]
  simp

/-- F2-5.2, flatness at the vacuum lam = 1 (cyclic pair (0,1,2)). -/
theorem gauge_curvature_flat_one :
    gaugeA 1 0 * gaugeA 1 1 - gaugeA 1 1 * gaugeA 1 0 - (2 : ℂ) • gaugeA 1 2 = 0 := by
  rw [gauge_curvature_01]
  simp

end CFT.Quantum.GaugeCurvature
