/-
  楕円体の対称性の群 S(O(4) × O(6)) の Lie 環が stab であること

  X ∈ stab ⇔ すべての t で exp(tX) が直交行列で楕円体を保つ（`mem_stab_iff_exp`）。
  したがって `EllipsoidSymmetry.stab` は、楕円体を保つ直交変換の一径数部分群の生成元の全体である。
-/
import CFT.Unification.EllipsoidSymmetryAlgebra
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace CFT.EllipsoidSymmetry -- VII.8（SO(10) → Pati–Salam、一世代の電荷）

open Matrix CFT CFT.BlockOrthogonal

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem hasDerivAt_exp_zero (X : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

/-- exp(tY) exp(tX) = 1 がすべての t で成り立てば Y + X = 0。 -/
theorem add_eq_zero_of_exp {Y X : A}
    (h : ∀ t : ℝ, NormedSpace.exp ℝ (t • Y) * NormedSpace.exp ℝ (t • X) = 1) : Y + X = 0 := by
  have hp := (hasDerivAt_exp_zero Y).mul (hasDerivAt_exp_zero X)
  simp only [h, zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at hp
  exact hp.unique (hasDerivAt_const (0 : ℝ) (1 : A))

/-- exp(tX) が D とすべての t で可換なら X は D と可換。 -/
theorem commute_of_exp {X D : A}
    (h : ∀ t : ℝ, NormedSpace.exp ℝ (t • X) * D = D * NormedSpace.exp ℝ (t • X)) :
    X * D = D * X := by
  have h1 := (hasDerivAt_exp_zero X).mul_const D
  have h2 := (hasDerivAt_exp_zero X).const_mul D
  simp only [h] at h1
  exact h1.unique h2

end General

theorem matrix_add_eq_zero_of_exp {Y X : Matrix V V ℝ}
    (h : ∀ t : ℝ, NormedSpace.exp ℝ (t • Y) * NormedSpace.exp ℝ (t • X) = 1) : Y + X = 0 := by
  letI : NormedRing (Matrix V V ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix V V ℝ) := Matrix.linftyOpNormedAlgebra
  exact add_eq_zero_of_exp h

theorem matrix_commute_of_exp {X M : Matrix V V ℝ}
    (h : ∀ t : ℝ, NormedSpace.exp ℝ (t • X) * M = M * NormedSpace.exp ℝ (t • X)) :
    X * M = M * X := by
  letI : NormedRing (Matrix V V ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix V V ℝ) := Matrix.linftyOpNormedAlgebra
  exact commute_of_exp h

/-- stab は楕円体を保つ直交変換の一径数部分群の生成元の全体（Lie 環）。 -/
theorem mem_stab_iff_exp {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (X : Matrix V V ℝ) :
    X ∈ stab ρ ↔ ∀ t : ℝ, NormedSpace.exp ℝ (t • X) ∈ Matrix.orthogonalGroup V ℝ ∧
      ∀ x ∈ ellipsoid ρ, NormedSpace.exp ℝ (t • X) *ᵥ x ∈ ellipsoid ρ := by
  constructor
  · rintro ⟨hX, cX⟩ t
    have hO : NormedSpace.exp ℝ (t • X) ∈ Matrix.orthogonalGroup V ℝ := by
      rw [orth_iff_transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul, hX, smul_neg,
        ← Matrix.exp_add_of_commute ℝ (-(t • X)) (t • X) (Commute.neg_left (Commute.refl _)),
        neg_add_cancel,
        NormedSpace.exp_zero]
    refine ⟨hO, (ellipsoid_symmetry_iff hρ hρ1 hO).2 ?_⟩
    have hc : Commute (D ρ) (t • X) := Commute.smul_right cX.symm t
    exact (hc.exp_right ℝ).symm
  · intro h
    refine ⟨?_, ?_⟩
    · refine eq_neg_of_add_eq_zero_left (matrix_add_eq_zero_of_exp fun t => ?_)
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
      exact orth_transpose_mul (h t).1
    · exact matrix_commute_of_exp fun t => (ellipsoid_symmetry_iff hρ hρ1 (h t).1).1 (h t).2

end CFT.EllipsoidSymmetry
