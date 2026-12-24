/-
  楕円体の対称性の群 S(O(4) × O(6)) の Lie 環が stab であること

  X ∈ stab ⇔ すべての t で exp(tX) が直交行列で楕円体を保つ（`mem_stab_iff_exp`）。
  したがって `EllipsoidSymmetry.stab` は、楕円体を保つ直交変換の一径数部分群の生成元の全体である。
-/
import CFT.Unification.EllipsoidSymmetryAlgebra
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace CFT.EllipsoidSymmetry -- VII.8

open Matrix CFT CFT.BlockOrthogonal

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem hasDerivAt_exp_zero (X : Matrix V V ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- stab は楕円体を保つ直交変換の一径数部分群の生成元の全体（Lie 環）。 -/
theorem mem_stab_iff_exp {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (X : Matrix V V ℝ) :
    X ∈ stab ρ ↔ ∀ t : ℝ, NormedSpace.exp ℝ (t • X) ∈ Matrix.orthogonalGroup V ℝ ∧
      ∀ x ∈ ellipsoid ρ, NormedSpace.exp ℝ (t • X) *ᵥ x ∈ ellipsoid ρ := by
  constructor
  · rintro ⟨hX, cX⟩ t
    have hO : NormedSpace.exp ℝ (t • X) ∈ Matrix.orthogonalGroup V ℝ := by
      rw [orth_iff_transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul, hX, smul_neg,
        ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl _)), neg_add_cancel,
        NormedSpace.exp_zero]
    refine ⟨hO, (ellipsoid_symmetry_iff hρ hρ1 hO).2 ?_⟩
    have hc : Commute (D ρ) (t • X) := Commute.smul_right cX.symm t
    exact (hc.exp_right ℝ).symm
  · intro h
    have hd := hasDerivAt_exp_zero X
    refine ⟨?_, ?_⟩
    · have hdt : HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • Xᵀ)) Xᵀ 0 :=
        hasDerivAt_exp_zero Xᵀ
      have hp := hdt.mul hd
      have hf : (fun t : ℝ => NormedSpace.exp ℝ (t • Xᵀ) * NormedSpace.exp ℝ (t • X))
          = fun _ => (1 : Matrix V V ℝ) := by
        funext t
        rw [← Matrix.transpose_smul, Matrix.exp_transpose]
        exact orth_transpose_mul (h t).1
      rw [hf] at hp
      have h0 := hp.unique (hasDerivAt_const (0 : ℝ) (1 : Matrix V V ℝ))
      rw [zero_smul, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero, mul_one, one_mul] at h0
      exact eq_neg_of_add_eq_zero_left h0
    · have h1 := hd.mul_const (D ρ)
      have h2 := hd.const_mul (D ρ)
      have hf : (fun t : ℝ => NormedSpace.exp ℝ (t • X) * D ρ)
          = fun t : ℝ => D ρ * NormedSpace.exp ℝ (t • X) := by
        funext t
        exact (ellipsoid_symmetry_iff hρ hρ1 (h t).1).1 (h t).2
      rw [hf] at h1
      exact h1.unique h2

end CFT.EllipsoidSymmetry
