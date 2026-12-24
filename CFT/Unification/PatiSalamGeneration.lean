/-
  VII.8 の見出し：SO(10) → Pati–Salam と一世代の電荷

  S⁹ の等長群 O(10) から、楕円体の対称性の Lie 環 su(4) ⊕ su(2)_L ⊕ su(2)_R、
  16 次元スピノル表現の分解 (4, 2, 1) ⊕ (4̄, 1, 2)、電荷の作用素
    Q = T₃L + T₃R + (B − L)/2（so(10) の元の作用 −iσ(X)）
  の固有値の表までを、一つの Lie 環の同型と一つの線形同型のもとで述べる（`vii8_headline`）。

  * 電荷の作用素は so(10) の具体的な元 BLgen、T3Lgen、T3Rgen、Qgen の作用で、同型のもとで
    su(4) の i·diag(1/3, 1/3, 1/3, −1)、su(2)_L と su(2)_R の (i/2)·diag(1, −1) に対応する。
  * B − L の向きは、色の su(3) ⊂ su(4) と可換な su(4) の元が i·diag(1/3, 1/3, 1/3, −1) の
    実数倍に限ることから決まる（`color_centralizer`）。規格化はレプトンの値 −1 で決める。
  * 粒子の名前（`Particle`）をつけることは、電荷の値の一致による定義である。
  * SU(4) → SO(6) などの群の段の被覆は使わない。ゲージ場と電荷の表は Lie 環とその表現の微分だけで決まる。
-/
import CFT.Unification.SpinorPatiSalamDecomposition
import CFT.Unification.EllipsoidSymmetryExp
import CFT.Unification.SO10ChargeUniqueness

namespace CFT.PatiSalamGeneration -- VII.8：SO(10) → Pati–Salam と一世代の電荷

open Matrix CFT CFT.BlockOrthogonal CFT.PatiSalamLie CFT.SpinLie CFT.Spinor16 CFT.SpinorPatiSalam
open CFT.EllipsoidSymmetry (patiSalam stab stabEquiv ellipsoid Sph gdist)

/-! ### 電荷の生成元 -/

/-- B − L = −(2/3)(w₀ + w₁ + w₂) の生成元 -/
noncomputable def BLgen : Matrix V V ℝ := (-(2 / 3) : ℝ) • (Jp 0 + Jp 1 + Jp 2)
/-- T₃L = (w₃ + w₄)/2 の生成元 -/
noncomputable def T3Lgen : Matrix V V ℝ := (1 / 2 : ℝ) • (Jp 3 + Jp 4)
/-- T₃R = (w₃ − w₄)/2 の生成元 -/
noncomputable def T3Rgen : Matrix V V ℝ := (1 / 2 : ℝ) • (Jp 3 - Jp 4)
/-- Q = T₃L + T₃R + (B − L)/2 の生成元 -/
noncomputable def Qgen : Matrix V V ℝ := T3Lgen + T3Rgen + (1 / 2 : ℝ) • BLgen

/-- 超電荷 Y = T₃R + (B − L)/2 の生成元 -/
noncomputable def Ygen : Matrix V V ℝ := T3Rgen + (1 / 2 : ℝ) • BLgen

theorem J_inl_mem (ρ : ℝ) (i j : Fin 4) : J (Sum.inl i) (Sum.inl j) ∈ stab ρ := by
  have hs := (LieAlgebra.Orthogonal.mem_so V ℝ _).1 (J_mem (Sum.inl i) (Sum.inl j))
  have h : (J (Sum.inl i) (Sum.inl j) : Matrix V V ℝ)
      = blockDiag (J (Sum.inl i) (Sum.inl j) : Matrix V V ℝ).toBlocks₁₁ (J (Sum.inl i) (Sum.inl j) : Matrix V V ℝ).toBlocks₂₂ := by
    refine eq_blockDiag_of_cross_zero ?_ ?_ <;>
      (ext a b
       simp [SpinLie.J, stdBasisMatrix, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁])
  refine ⟨hs, ?_⟩
  rw [h]
  exact blockDiag_commute_ellipsoidDeform ρ _ _

theorem J_inr_mem (ρ : ℝ) (i j : Fin 6) : J (Sum.inr i) (Sum.inr j) ∈ stab ρ := by
  have hs := (LieAlgebra.Orthogonal.mem_so V ℝ _).1 (J_mem (Sum.inr i) (Sum.inr j))
  have h : (J (Sum.inr i) (Sum.inr j) : Matrix V V ℝ)
      = blockDiag (J (Sum.inr i) (Sum.inr j) : Matrix V V ℝ).toBlocks₁₁ (J (Sum.inr i) (Sum.inr j) : Matrix V V ℝ).toBlocks₂₂ := by
    refine eq_blockDiag_of_cross_zero ?_ ?_ <;>
      (ext a b
       simp [SpinLie.J, stdBasisMatrix, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁])
  refine ⟨hs, ?_⟩
  rw [h]
  exact blockDiag_commute_ellipsoidDeform ρ _ _

theorem BLgen_mem (ρ : ℝ) : BLgen ∈ stab ρ :=
  (stab ρ).smul_mem _ ((stab ρ).add_mem ((stab ρ).add_mem (J_inr_mem ρ 0 1) (J_inr_mem ρ 2 3))
    (J_inr_mem ρ 4 5))

theorem T3Lgen_mem (ρ : ℝ) : T3Lgen ∈ stab ρ :=
  (stab ρ).smul_mem _ ((stab ρ).add_mem (J_inl_mem ρ 0 1) (J_inl_mem ρ 2 3))

theorem T3Rgen_mem (ρ : ℝ) : T3Rgen ∈ stab ρ :=
  (stab ρ).smul_mem _ ((stab ρ).sub_mem (J_inl_mem ρ 0 1) (J_inl_mem ρ 2 3))

theorem Qgen_mem (ρ : ℝ) : Qgen ∈ stab ρ :=
  (stab ρ).add_mem ((stab ρ).add_mem (T3Lgen_mem ρ) (T3Rgen_mem ρ))
    ((stab ρ).smul_mem _ (BLgen_mem ρ))

/-- su(4) の B − L の元 i·diag(1/3, 1/3, 1/3, −1) -/
noncomputable def blMat : Matrix (Fin 4) (Fin 4) ℂ :=
  cmat 0 !![1 / 3, 0, 0, 0; 0, 1 / 3, 0, 0; 0, 0, 1 / 3, 0; 0, 0, 0, -1]

/-- su(2) の T₃ の元 (i/2)·diag(1, −1) -/
noncomputable def t3Mat : Matrix (Fin 2) (Fin 2) ℂ := cmat 0 !![1 / 2, 0; 0, -(1 / 2)]

theorem BLgen_l01 : BLgen.toBlocks₁₁ 0 1 = 0 := by
  show BLgen (Sum.inl 0) (Sum.inl 1) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_l02 : BLgen.toBlocks₁₁ 0 2 = 0 := by
  show BLgen (Sum.inl 0) (Sum.inl 2) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_l03 : BLgen.toBlocks₁₁ 0 3 = 0 := by
  show BLgen (Sum.inl 0) (Sum.inl 3) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_l12 : BLgen.toBlocks₁₁ 1 2 = 0 := by
  show BLgen (Sum.inl 1) (Sum.inl 2) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_l13 : BLgen.toBlocks₁₁ 1 3 = 0 := by
  show BLgen (Sum.inl 1) (Sum.inl 3) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_l23 : BLgen.toBlocks₁₁ 2 3 = 0 := by
  show BLgen (Sum.inl 2) (Sum.inl 3) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r01 : BLgen.toBlocks₂₂ 0 1 = -(2 / 3) := by
  show BLgen (Sum.inr 0) (Sum.inr 1) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r02 : BLgen.toBlocks₂₂ 0 2 = 0 := by
  show BLgen (Sum.inr 0) (Sum.inr 2) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r03 : BLgen.toBlocks₂₂ 0 3 = 0 := by
  show BLgen (Sum.inr 0) (Sum.inr 3) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r04 : BLgen.toBlocks₂₂ 0 4 = 0 := by
  show BLgen (Sum.inr 0) (Sum.inr 4) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r05 : BLgen.toBlocks₂₂ 0 5 = 0 := by
  show BLgen (Sum.inr 0) (Sum.inr 5) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r12 : BLgen.toBlocks₂₂ 1 2 = 0 := by
  show BLgen (Sum.inr 1) (Sum.inr 2) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r13 : BLgen.toBlocks₂₂ 1 3 = 0 := by
  show BLgen (Sum.inr 1) (Sum.inr 3) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r14 : BLgen.toBlocks₂₂ 1 4 = 0 := by
  show BLgen (Sum.inr 1) (Sum.inr 4) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r15 : BLgen.toBlocks₂₂ 1 5 = 0 := by
  show BLgen (Sum.inr 1) (Sum.inr 5) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r23 : BLgen.toBlocks₂₂ 2 3 = -(2 / 3) := by
  show BLgen (Sum.inr 2) (Sum.inr 3) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r24 : BLgen.toBlocks₂₂ 2 4 = 0 := by
  show BLgen (Sum.inr 2) (Sum.inr 4) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r25 : BLgen.toBlocks₂₂ 2 5 = 0 := by
  show BLgen (Sum.inr 2) (Sum.inr 5) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r34 : BLgen.toBlocks₂₂ 3 4 = 0 := by
  show BLgen (Sum.inr 3) (Sum.inr 4) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r35 : BLgen.toBlocks₂₂ 3 5 = 0 := by
  show BLgen (Sum.inr 3) (Sum.inr 5) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem BLgen_r45 : BLgen.toBlocks₂₂ 4 5 = -(2 / 3) := by
  show BLgen (Sum.inr 4) (Sum.inr 5) = _
  simp [BLgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_l01 : T3Lgen.toBlocks₁₁ 0 1 = 1 / 2 := by
  show T3Lgen (Sum.inl 0) (Sum.inl 1) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_l02 : T3Lgen.toBlocks₁₁ 0 2 = 0 := by
  show T3Lgen (Sum.inl 0) (Sum.inl 2) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_l03 : T3Lgen.toBlocks₁₁ 0 3 = 0 := by
  show T3Lgen (Sum.inl 0) (Sum.inl 3) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_l12 : T3Lgen.toBlocks₁₁ 1 2 = 0 := by
  show T3Lgen (Sum.inl 1) (Sum.inl 2) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_l13 : T3Lgen.toBlocks₁₁ 1 3 = 0 := by
  show T3Lgen (Sum.inl 1) (Sum.inl 3) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_l23 : T3Lgen.toBlocks₁₁ 2 3 = 1 / 2 := by
  show T3Lgen (Sum.inl 2) (Sum.inl 3) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r01 : T3Lgen.toBlocks₂₂ 0 1 = 0 := by
  show T3Lgen (Sum.inr 0) (Sum.inr 1) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r02 : T3Lgen.toBlocks₂₂ 0 2 = 0 := by
  show T3Lgen (Sum.inr 0) (Sum.inr 2) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r03 : T3Lgen.toBlocks₂₂ 0 3 = 0 := by
  show T3Lgen (Sum.inr 0) (Sum.inr 3) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r04 : T3Lgen.toBlocks₂₂ 0 4 = 0 := by
  show T3Lgen (Sum.inr 0) (Sum.inr 4) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r05 : T3Lgen.toBlocks₂₂ 0 5 = 0 := by
  show T3Lgen (Sum.inr 0) (Sum.inr 5) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r12 : T3Lgen.toBlocks₂₂ 1 2 = 0 := by
  show T3Lgen (Sum.inr 1) (Sum.inr 2) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r13 : T3Lgen.toBlocks₂₂ 1 3 = 0 := by
  show T3Lgen (Sum.inr 1) (Sum.inr 3) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r14 : T3Lgen.toBlocks₂₂ 1 4 = 0 := by
  show T3Lgen (Sum.inr 1) (Sum.inr 4) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r15 : T3Lgen.toBlocks₂₂ 1 5 = 0 := by
  show T3Lgen (Sum.inr 1) (Sum.inr 5) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r23 : T3Lgen.toBlocks₂₂ 2 3 = 0 := by
  show T3Lgen (Sum.inr 2) (Sum.inr 3) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r24 : T3Lgen.toBlocks₂₂ 2 4 = 0 := by
  show T3Lgen (Sum.inr 2) (Sum.inr 4) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r25 : T3Lgen.toBlocks₂₂ 2 5 = 0 := by
  show T3Lgen (Sum.inr 2) (Sum.inr 5) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r34 : T3Lgen.toBlocks₂₂ 3 4 = 0 := by
  show T3Lgen (Sum.inr 3) (Sum.inr 4) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r35 : T3Lgen.toBlocks₂₂ 3 5 = 0 := by
  show T3Lgen (Sum.inr 3) (Sum.inr 5) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Lgen_r45 : T3Lgen.toBlocks₂₂ 4 5 = 0 := by
  show T3Lgen (Sum.inr 4) (Sum.inr 5) = _
  simp [T3Lgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_l01 : T3Rgen.toBlocks₁₁ 0 1 = 1 / 2 := by
  show T3Rgen (Sum.inl 0) (Sum.inl 1) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_l02 : T3Rgen.toBlocks₁₁ 0 2 = 0 := by
  show T3Rgen (Sum.inl 0) (Sum.inl 2) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_l03 : T3Rgen.toBlocks₁₁ 0 3 = 0 := by
  show T3Rgen (Sum.inl 0) (Sum.inl 3) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_l12 : T3Rgen.toBlocks₁₁ 1 2 = 0 := by
  show T3Rgen (Sum.inl 1) (Sum.inl 2) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_l13 : T3Rgen.toBlocks₁₁ 1 3 = 0 := by
  show T3Rgen (Sum.inl 1) (Sum.inl 3) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_l23 : T3Rgen.toBlocks₁₁ 2 3 = -(1 / 2) := by
  show T3Rgen (Sum.inl 2) (Sum.inl 3) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r01 : T3Rgen.toBlocks₂₂ 0 1 = 0 := by
  show T3Rgen (Sum.inr 0) (Sum.inr 1) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r02 : T3Rgen.toBlocks₂₂ 0 2 = 0 := by
  show T3Rgen (Sum.inr 0) (Sum.inr 2) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r03 : T3Rgen.toBlocks₂₂ 0 3 = 0 := by
  show T3Rgen (Sum.inr 0) (Sum.inr 3) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r04 : T3Rgen.toBlocks₂₂ 0 4 = 0 := by
  show T3Rgen (Sum.inr 0) (Sum.inr 4) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r05 : T3Rgen.toBlocks₂₂ 0 5 = 0 := by
  show T3Rgen (Sum.inr 0) (Sum.inr 5) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r12 : T3Rgen.toBlocks₂₂ 1 2 = 0 := by
  show T3Rgen (Sum.inr 1) (Sum.inr 2) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r13 : T3Rgen.toBlocks₂₂ 1 3 = 0 := by
  show T3Rgen (Sum.inr 1) (Sum.inr 3) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r14 : T3Rgen.toBlocks₂₂ 1 4 = 0 := by
  show T3Rgen (Sum.inr 1) (Sum.inr 4) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r15 : T3Rgen.toBlocks₂₂ 1 5 = 0 := by
  show T3Rgen (Sum.inr 1) (Sum.inr 5) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r23 : T3Rgen.toBlocks₂₂ 2 3 = 0 := by
  show T3Rgen (Sum.inr 2) (Sum.inr 3) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r24 : T3Rgen.toBlocks₂₂ 2 4 = 0 := by
  show T3Rgen (Sum.inr 2) (Sum.inr 4) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r25 : T3Rgen.toBlocks₂₂ 2 5 = 0 := by
  show T3Rgen (Sum.inr 2) (Sum.inr 5) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r34 : T3Rgen.toBlocks₂₂ 3 4 = 0 := by
  show T3Rgen (Sum.inr 3) (Sum.inr 4) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r35 : T3Rgen.toBlocks₂₂ 3 5 = 0 := by
  show T3Rgen (Sum.inr 3) (Sum.inr 5) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]
theorem T3Rgen_r45 : T3Rgen.toBlocks₂₂ 4 5 = 0 := by
  show T3Rgen (Sum.inr 4) (Sum.inr 5) = _
  simp [T3Rgen, Jp, px, py, SpinLie.J, stdBasisMatrix]

theorem f6_BLgen : f6 BLgen.toBlocks₂₂ = blMat := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [f6, cmat_re, cmat_im, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
      i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
      BLgen_r01, BLgen_r02, BLgen_r03, BLgen_r04, BLgen_r05, BLgen_r12, BLgen_r13, BLgen_r14, BLgen_r15, BLgen_r23, BLgen_r24, BLgen_r25, BLgen_r34, BLgen_r35, BLgen_r45] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem fL_BLgen : fL BLgen.toBlocks₁₁ = 0 := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fL, cmat_re, cmat_im, rL_00, rL_01, rL_10, rL_11,
      iL_00, iL_01, iL_10, iL_11,
      BLgen_l01, BLgen_l02, BLgen_l03, BLgen_l12, BLgen_l13, BLgen_l23] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem fR_BLgen : fR BLgen.toBlocks₁₁ = 0 := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fR, cmat_re, cmat_im, rR_00, rR_01, rR_10, rR_11,
      iR_00, iR_01, iR_10, iR_11,
      BLgen_l01, BLgen_l02, BLgen_l03, BLgen_l12, BLgen_l13, BLgen_l23] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem f6_T3Lgen : f6 T3Lgen.toBlocks₂₂ = 0 := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [f6, cmat_re, cmat_im, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
      i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
      T3Lgen_r01, T3Lgen_r02, T3Lgen_r03, T3Lgen_r04, T3Lgen_r05, T3Lgen_r12, T3Lgen_r13, T3Lgen_r14, T3Lgen_r15, T3Lgen_r23, T3Lgen_r24, T3Lgen_r25, T3Lgen_r34, T3Lgen_r35, T3Lgen_r45] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem fL_T3Lgen : fL T3Lgen.toBlocks₁₁ = t3Mat := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fL, cmat_re, cmat_im, rL_00, rL_01, rL_10, rL_11,
      iL_00, iL_01, iL_10, iL_11,
      T3Lgen_l01, T3Lgen_l02, T3Lgen_l03, T3Lgen_l12, T3Lgen_l13, T3Lgen_l23] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem fR_T3Lgen : fR T3Lgen.toBlocks₁₁ = 0 := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fR, cmat_re, cmat_im, rR_00, rR_01, rR_10, rR_11,
      iR_00, iR_01, iR_10, iR_11,
      T3Lgen_l01, T3Lgen_l02, T3Lgen_l03, T3Lgen_l12, T3Lgen_l13, T3Lgen_l23] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem f6_T3Rgen : f6 T3Rgen.toBlocks₂₂ = 0 := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [f6, cmat_re, cmat_im, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
      i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
      T3Rgen_r01, T3Rgen_r02, T3Rgen_r03, T3Rgen_r04, T3Rgen_r05, T3Rgen_r12, T3Rgen_r13, T3Rgen_r14, T3Rgen_r15, T3Rgen_r23, T3Rgen_r24, T3Rgen_r25, T3Rgen_r34, T3Rgen_r35, T3Rgen_r45] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem fL_T3Rgen : fL T3Rgen.toBlocks₁₁ = 0 := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fL, cmat_re, cmat_im, rL_00, rL_01, rL_10, rL_11,
      iL_00, iL_01, iL_10, iL_11,
      T3Rgen_l01, T3Rgen_l02, T3Rgen_l03, T3Rgen_l12, T3Rgen_l13, T3Rgen_l23] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

theorem fR_T3Rgen : fR T3Rgen.toBlocks₁₁ = t3Mat := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fR, cmat_re, cmat_im, rR_00, rR_01, rR_10, rR_11,
      iR_00, iR_01, iR_10, iR_11,
      T3Rgen_l01, T3Rgen_l02, T3Rgen_l03, T3Rgen_l12, T3Rgen_l13, T3Rgen_l23] <;>
    norm_num [blMat, t3Mat, cmat, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]

/-! ### 粒子の名前と電荷の表 -/

/-- 一世代の左手 Weyl 場の名前（ν^c を含む） -/
inductive Particle
  | uL | dL | nuL | eL | dc | uc | ec | nuc
  deriving DecidableEq

/-- 標準模型の電荷 (6Q, 3(B − L), 4T₃L, 4T₃R)。名前は電荷の値で定義する。 -/
def Particle.charges : Particle → ℤ × ℤ × ℤ × ℤ
  | .uL => (4, 1, 2, 0)
  | .dL => (-2, 1, -2, 0)
  | .nuL => (0, -3, 2, 0)
  | .eL => (-6, -3, -2, 0)
  | .dc => (2, -1, 0, 2)
  | .uc => (-4, -1, 0, -2)
  | .ec => (6, 3, 0, 2)
  | .nuc => (0, 3, 0, -2)

/-- (4, 2, 1) ⊕ (4̄, 1, 2) の基底と場の対応（0, 1, 2 は色、3 はレプトン） -/
def particle : C → Particle
  | Sum.inl (3, 0) => .nuL
  | Sum.inl (3, 1) => .eL
  | Sum.inl (_, 0) => .uL
  | Sum.inl (_, 1) => .dL
  | Sum.inr (3, 0) => .ec
  | Sum.inr (3, 1) => .nuc
  | Sum.inr (_, 0) => .dc
  | Sum.inr (_, 1) => .uc

/-- 状態の 2 倍の重みのリスト（`CFT.SO10.signs` の形） -/
def el (s : S) : List ℤ := [ew 0 s, ew 1 s, ew 2 s, ew 3 s, ew 4 s]

/-- C の元の一覧 -/
def clist : List C :=
  [Sum.inl (0, 0), Sum.inl (0, 1), Sum.inl (1, 0), Sum.inl (1, 1), Sum.inl (2, 0), Sum.inl (2, 1),
    Sum.inl (3, 0), Sum.inl (3, 1), Sum.inr (0, 0), Sum.inr (0, 1), Sum.inr (1, 0), Sum.inr (1, 1),
    Sum.inr (2, 0), Sum.inr (2, 1), Sum.inr (3, 0), Sum.inr (3, 1)]

theorem clist_complete : clist.Nodup ∧ ∀ c : C, c ∈ clist := by
  constructor
  · first
      | decide +kernel
      | simp [clist]
  · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> revert a b <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      refine forall_fin2 ?_ ?_ <;> simp [clist]

/-- 既存の 16 個の符号 `signs` は、カイラリティ +1 の状態の重みである。 -/
theorem signs_perm : (clist.map fun c => el (code c)).Perm CFT.SO10.signs := by decide +kernel

theorem charges_particle : ∀ c : C, CFT.SO10.charges (el (code c)) = (particle c).charges := by
  decide +kernel

theorem particle_perm : (clist.map fun c => (particle c).charges).Perm CFT.SO10.oneGeneration := by
  decide +kernel

theorem charges_el (s : S) : CFT.SO10.charges (el s)
    = (3 * ew 3 s - (ew 0 s + ew 1 s + ew 2 s), -(ew 0 s + ew 1 s + ew 2 s),
      ew 3 s + ew 4 s, ew 3 s - ew 4 s) := rfl

theorem op_BL (ψ : S → ℂ) (s : S) :
    op BLgen ψ s = ((CFT.SO10.charges (el s)).2.1 : ℂ) / 3 * ψ s := by
  rw [BLgen, op_smul_apply, op_add, op_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply,
    Pi.add_apply, cartan_apply, cartan_apply, cartan_apply, charges_el]
  push_cast
  ring

theorem op_T3L (ψ : S → ℂ) (s : S) :
    op T3Lgen ψ s = ((CFT.SO10.charges (el s)).2.2.1 : ℂ) / 4 * ψ s := by
  rw [T3Lgen, op_smul_apply, op_add, LinearMap.add_apply, Pi.add_apply, cartan_apply, cartan_apply,
    charges_el]
  push_cast
  ring

theorem op_T3R (ψ : S → ℂ) (s : S) :
    op T3Rgen ψ s = ((CFT.SO10.charges (el s)).2.2.2 : ℂ) / 4 * ψ s := by
  rw [T3Rgen, op_smul_apply, op_sub, LinearMap.sub_apply, Pi.sub_apply, cartan_apply, cartan_apply,
    charges_el]
  push_cast
  ring

theorem op_Q (ψ : S → ℂ) (s : S) :
    op Qgen ψ s = ((CFT.SO10.charges (el s)).1 : ℂ) / 6 * ψ s := by
  rw [Qgen, op_add, op_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply,
    op_smul_apply, op_T3L, op_T3R, op_BL, charges_el]
  push_cast
  ring

/-- Q = T₃L + T₃R + (B − L)/2（作用素の等式）。 -/
theorem op_Q_eq (ψ : S → ℂ) :
    op Qgen ψ = op T3Lgen ψ + op T3Rgen ψ + (1 / 2 : ℂ) • op BLgen ψ := by
  funext s
  simp only [Qgen, op_add, LinearMap.add_apply, Pi.add_apply, op_smul_apply, Pi.smul_apply,
    smul_eq_mul]
  first
    | (push_cast; done)
    | (push_cast; rfl)
    | (push_cast; ring)

theorem op_Y (ψ : S → ℂ) (s : S) :
    op Ygen ψ s = (((CFT.SO10.charges (el s)).2.2.2 : ℂ) / 4
      + ((CFT.SO10.charges (el s)).2.1 : ℂ) / 6) * ψ s := by
  rw [Ygen, op_add, LinearMap.add_apply, Pi.add_apply, op_smul_apply, op_T3R, op_BL]
  push_cast
  ring

/-- Y = T₃R + (B − L)/2、Q = T₃L + Y（作用素の等式）。 -/
theorem op_Y_eq (ψ : S → ℂ) :
    op Ygen ψ = op T3Rgen ψ + (1 / 2 : ℂ) • op BLgen ψ ∧ op Qgen ψ = op T3Lgen ψ + op Ygen ψ := by
  have h : op Ygen ψ = op T3Rgen ψ + (1 / 2 : ℂ) • op BLgen ψ := by
    funext s
    simp only [Ygen, op_add, LinearMap.add_apply, Pi.add_apply, op_smul_apply, Pi.smul_apply,
      smul_eq_mul]
    first
      | (push_cast; done)
      | (push_cast; rfl)
      | (push_cast; ring)
  exact ⟨h, by rw [op_Q_eq, h, add_assoc]⟩

/-- 作用素 −iσ(X) は 16 を保つ。 -/
theorem op_mem (X : Matrix V V ℝ) {ψ : S → ℂ} (hψ : ψ ∈ sixteen) : op X ψ ∈ sixteen :=
  sixteen.smul_mem _ (sixteen_invariant X hψ)

theorem W_diag {X : Matrix V V ℝ} {v : S → ℂ} (h : ∀ ψ s, op X ψ s = v s * ψ s) (ψ : S → ℂ) (c : C) :
    W (op X ψ) c = v (code c) * W ψ c := by
  rw [W_apply, W_apply, h]
  ring

/-- 16 の基底の状態は電荷の同時固有状態で、固有値は一世代の場の電荷である。 -/
theorem charge_table (ψ : S → ℂ) (c : C) :
    W (op Qgen ψ) c = ((particle c).charges.1 : ℂ) / 6 * W ψ c ∧
    W (op BLgen ψ) c = ((particle c).charges.2.1 : ℂ) / 3 * W ψ c ∧
    W (op T3Lgen ψ) c = ((particle c).charges.2.2.1 : ℂ) / 4 * W ψ c ∧
    W (op T3Rgen ψ) c = ((particle c).charges.2.2.2 : ℂ) / 4 * W ψ c := by
  rw [← charges_particle]
  exact ⟨W_diag (v := fun s => ((CFT.SO10.charges (el s)).1 : ℂ) / 6) op_Q ψ c,
    W_diag (v := fun s => ((CFT.SO10.charges (el s)).2.1 : ℂ) / 3) op_BL ψ c,
    W_diag (v := fun s => ((CFT.SO10.charges (el s)).2.2.1 : ℂ) / 4) op_T3L ψ c,
    W_diag (v := fun s => ((CFT.SO10.charges (el s)).2.2.2 : ℂ) / 4) op_T3R ψ c⟩

/-- 標準模型の一世代の電荷の表 (T₃L, T₃R, B − L, Y, Q)（左手 Weyl 場、c は反粒子） -/
def Particle.qn : Particle → ℚ × ℚ × ℚ × ℚ × ℚ
  | .uL => (1 / 2, 0, 1 / 3, 1 / 6, 2 / 3)
  | .dL => (-1 / 2, 0, 1 / 3, 1 / 6, -1 / 3)
  | .nuL => (1 / 2, 0, -1, -1 / 2, 0)
  | .eL => (-1 / 2, 0, -1, -1 / 2, -1)
  | .dc => (0, 1 / 2, -1 / 3, 1 / 3, 1 / 3)
  | .uc => (0, -1 / 2, -1 / 3, -2 / 3, -2 / 3)
  | .ec => (0, 1 / 2, 1, 1, 1)
  | .nuc => (0, -1 / 2, 1, 0, 0)

theorem qn_charges (p : Particle) :
    p.qn = ((p.charges.2.2.1 : ℚ) / 4, (p.charges.2.2.2 : ℚ) / 4, (p.charges.2.1 : ℚ) / 3,
      (p.charges.2.2.2 : ℚ) / 4 + (p.charges.2.1 : ℚ) / 6, (p.charges.1 : ℚ) / 6) := by
  cases p <;> norm_num [Particle.qn, Particle.charges]

/-- 五つの電荷の作用素の固有値の表：so(10) の元の作用から計算した値が `Particle.qn` に等しい。 -/
theorem charge_table_qn (ψ : S → ℂ) (c : C) :
    W (op T3Lgen ψ) c = ((particle c).qn.1 : ℂ) * W ψ c ∧
    W (op T3Rgen ψ) c = ((particle c).qn.2.1 : ℂ) * W ψ c ∧
    W (op BLgen ψ) c = ((particle c).qn.2.2.1 : ℂ) * W ψ c ∧
    W (op Ygen ψ) c = ((particle c).qn.2.2.2.1 : ℂ) * W ψ c ∧
    W (op Qgen ψ) c = ((particle c).qn.2.2.2.2 : ℂ) * W ψ c := by
  obtain ⟨hQ, hB, hL, hR⟩ := charge_table ψ c
  have hY := W_diag (v := fun s => ((CFT.SO10.charges (el s)).2.2.2 : ℂ) / 4
    + ((CFT.SO10.charges (el s)).2.1 : ℂ) / 6) op_Y ψ c
  have hY' : W (op Ygen ψ) c = (((particle c).charges.2.2.2 : ℂ) / 4
      + ((particle c).charges.2.1 : ℂ) / 6) * W ψ c := by
    rw [← charges_particle]
    exact hY
  have q1 : (particle c).qn.1 = ((particle c).charges.2.2.1 : ℚ) / 4 := by rw [qn_charges]
  have q2 : (particle c).qn.2.1 = ((particle c).charges.2.2.2 : ℚ) / 4 := by rw [qn_charges]
  have q3 : (particle c).qn.2.2.1 = ((particle c).charges.2.1 : ℚ) / 3 := by rw [qn_charges]
  have q4 : (particle c).qn.2.2.2.1 = ((particle c).charges.2.2.2 : ℚ) / 4
    + ((particle c).charges.2.1 : ℚ) / 6 := by rw [qn_charges]
  have q5 : (particle c).qn.2.2.2.2 = ((particle c).charges.1 : ℚ) / 6 := by rw [qn_charges]
  rw [hL, hR, hB, hY', hQ, q1, q2, q3, q4, q5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (push_cast; try ring)

/-! ### 色の su(3) と B − L の一意性 -/

/-- 色の埋め込み su(3) → su(4)（左上の 3 × 3） -/
def cEmb (B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![B 0 0, B 0 1, B 0 2, 0; B 1 0, B 1 1, B 1 2, 0; B 2 0, B 2 1, B 2 2, 0; 0, 0, 0, 0]

theorem cEmb_00 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 0 0 = B 0 0 := rfl
theorem cEmb_01 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 0 1 = B 0 1 := rfl
theorem cEmb_02 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 0 2 = B 0 2 := rfl
theorem cEmb_03 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 0 3 = 0 := rfl
theorem cEmb_10 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 1 0 = B 1 0 := rfl
theorem cEmb_11 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 1 1 = B 1 1 := rfl
theorem cEmb_12 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 1 2 = B 1 2 := rfl
theorem cEmb_13 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 1 3 = 0 := rfl
theorem cEmb_20 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 2 0 = B 2 0 := rfl
theorem cEmb_21 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 2 1 = B 2 1 := rfl
theorem cEmb_22 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 2 2 = B 2 2 := rfl
theorem cEmb_23 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 2 3 = 0 := rfl
theorem cEmb_30 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 3 0 = 0 := rfl
theorem cEmb_31 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 3 1 = 0 := rfl
theorem cEmb_32 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 3 2 = 0 := rfl
theorem cEmb_33 (B : Matrix (Fin 3) (Fin 3) ℂ) : cEmb B 3 3 = 0 := rfl

theorem cEmb_mem {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B ∈ su 3) : cEmb B ∈ su 4 := by
  refine ⟨?_, ?_⟩
  · have h : ∀ a b, star (B b a) = -B a b := fun a b => congrFun (congrFun hB.1 a) b
    ext a b
    revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply,
        cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33, h, star_zero, neg_zero]
  · have h := hB.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, cEmb_00, cEmb_11, cEmb_22, cEmb_33,
      add_zero]
    exact h

theorem cEmb_lie (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    cEmb (A * B - B * A) = cEmb A * cEmb B - cEmb B * cEmb A := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
      cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33] <;> ring

/-- 色の作用：クォークの三つ組は 3、反クォークは 3̄（複素共役）、レプトンと反レプトンは 1。 -/
theorem color_action (B : Matrix (Fin 3) (Fin 3) ℂ) (Ψ : C → ℂ) (b : Fin 2) :
    (∀ a : Fin 3, rep (cEmb B, (0, 0)) Ψ (Sum.inl (a.castSucc, b))
        = ∑ a' : Fin 3, B a a' * Ψ (Sum.inl (a'.castSucc, b))) ∧
    rep (cEmb B, (0, 0)) Ψ (Sum.inl (3, b)) = 0 ∧
    (∀ a : Fin 3, rep (cEmb B, (0, 0)) Ψ (Sum.inr (a.castSucc, b))
        = ∑ a' : Fin 3, star (B a a') * Ψ (Sum.inr (a'.castSucc, b))) ∧
    rep (cEmb B, (0, 0)) Ψ (Sum.inr (3, b)) = 0 := by
  have e0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
  have e1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
  have e2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    have h : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases h with rfl | rfl | rfl <;>
      simp only [rep_l, Fin.sum_univ_four, Fin.sum_univ_three, e0, e1, e2,
        cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33, Matrix.zero_apply, zero_mul, add_zero, Finset.sum_const_zero]
  · simp only [rep_l, Fin.sum_univ_four,
      cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33, Matrix.zero_apply, zero_mul, add_zero, Finset.sum_const_zero]
  · intro a
    have h : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases h with rfl | rfl | rfl <;>
      simp only [rep_r, Fin.sum_univ_four, Fin.sum_univ_three, e0, e1, e2,
        cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33, Matrix.zero_apply, star_zero, zero_mul, add_zero, Finset.sum_const_zero]
  · simp only [rep_r, Fin.sum_univ_four,
      cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33, Matrix.zero_apply, star_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- su(3) の元 -/
def b01 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0;
      -1, 0, 0;
      0, 0, 0]

theorem b01_00 : b01 0 0 = 0 := rfl
theorem b01_01 : b01 0 1 = 1 := rfl
theorem b01_02 : b01 0 2 = 0 := rfl
theorem b01_10 : b01 1 0 = -1 := rfl
theorem b01_11 : b01 1 1 = 0 := rfl
theorem b01_12 : b01 1 2 = 0 := rfl
theorem b01_20 : b01 2 0 = 0 := rfl
theorem b01_21 : b01 2 1 = 0 := rfl
theorem b01_22 : b01 2 2 = 0 := rfl

theorem b01_mem : b01 ∈ su 3 := by
  have hf : ∀ p : Fin 3 → Prop, p 0 → p 1 → p 2 → ∀ a, p a := fun p h0 h1 h2 a =>
    match a with
    | 0 => h0
    | 1 => h1
    | 2 => h2
  refine ⟨?_, ?_⟩
  · ext a b
    revert a b
    refine hf _ ?_ ?_ ?_ <;> refine hf _ ?_ ?_ ?_ <;>
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, b01_00, b01_01, b01_02, b01_10, b01_11, b01_12, b01_20, b01_21, b01_22,
        star_zero, star_one, star_neg, neg_zero, neg_neg]
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, b01_00, b01_11, b01_22, add_zero]

/-- su(3) の元 -/
def b12 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
      0, 0, 1;
      0, -1, 0]

theorem b12_00 : b12 0 0 = 0 := rfl
theorem b12_01 : b12 0 1 = 0 := rfl
theorem b12_02 : b12 0 2 = 0 := rfl
theorem b12_10 : b12 1 0 = 0 := rfl
theorem b12_11 : b12 1 1 = 0 := rfl
theorem b12_12 : b12 1 2 = 1 := rfl
theorem b12_20 : b12 2 0 = 0 := rfl
theorem b12_21 : b12 2 1 = -1 := rfl
theorem b12_22 : b12 2 2 = 0 := rfl

theorem b12_mem : b12 ∈ su 3 := by
  have hf : ∀ p : Fin 3 → Prop, p 0 → p 1 → p 2 → ∀ a, p a := fun p h0 h1 h2 a =>
    match a with
    | 0 => h0
    | 1 => h1
    | 2 => h2
  refine ⟨?_, ?_⟩
  · ext a b
    revert a b
    refine hf _ ?_ ?_ ?_ <;> refine hf _ ?_ ?_ ?_ <;>
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, b12_00, b12_01, b12_02, b12_10, b12_11, b12_12, b12_20, b12_21, b12_22,
        star_zero, star_one, star_neg, neg_zero, neg_neg]
  · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, b12_00, b12_11, b12_22, add_zero]

theorem blMat_00 : blMat 0 0 = (⟨0, 1 / 3⟩ : ℂ) := rfl
theorem blMat_01 : blMat 0 1 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_02 : blMat 0 2 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_03 : blMat 0 3 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_10 : blMat 1 0 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_11 : blMat 1 1 = (⟨0, 1 / 3⟩ : ℂ) := rfl
theorem blMat_12 : blMat 1 2 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_13 : blMat 1 3 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_20 : blMat 2 0 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_21 : blMat 2 1 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_22 : blMat 2 2 = (⟨0, 1 / 3⟩ : ℂ) := rfl
theorem blMat_23 : blMat 2 3 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_30 : blMat 3 0 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_31 : blMat 3 1 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_32 : blMat 3 2 = (⟨0, 0⟩ : ℂ) := rfl
theorem blMat_33 : blMat 3 3 = (⟨0, -1⟩ : ℂ) := rfl

theorem blMat_mem : blMat ∈ su 4 := by
  rw [← f6_BLgen]
  exact f6_mem _

/-- su(4) の中で色の su(3) と可換な元は i·diag(1/3, 1/3, 1/3, −1) の実数倍に限る。
レプトンの成分を −1 とする規格化（A₃₃ = −i）で B − L がただ一つに決まる。 -/
theorem color_centralizer {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ su 4) :
    (∀ B ∈ su 3, A * cEmb B = cEmb B * A) ↔ ∃ t : ℝ, A = t • blMat := by
  constructor
  · intro h
    have h1 := h b01 b01_mem
    have h2 := h b12 b12_mem
    have k1 : ∀ i j, (A * cEmb b01) i j = (cEmb b01 * A) i j := fun i j => by rw [h1]
    have k2 : ∀ i j, (A * cEmb b12) i j = (cEmb b12 * A) i j := fun i j => by rw [h2]
    have k131 := k1 3 1
    have k130 := k1 3 0
    have k103 := k1 0 3
    have k113 := k1 1 3
    have k101 := k1 0 1
    have k102 := k1 0 2
    have k120 := k1 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four,
      cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33,
      b01_00, b01_01, b01_02, b01_10, b01_11, b01_12, b01_20, b01_21, b01_22, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      one_mul, mul_neg, neg_mul] at k131 k130 k103 k113 k101 k102 k120
    have k231 := k2 3 1
    have k213 := k2 1 3
    have k212 := k2 1 2
    have k202 := k2 0 2
    have k201 := k2 0 1
    have k210 := k2 1 0
    have k220 := k2 2 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four,
      cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33,
      b12_00, b12_01, b12_02, b12_10, b12_11, b12_12, b12_20, b12_21, b12_22, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      one_mul, mul_neg, neg_mul] at k231 k213 k212 k202 k201 k210 k220
    have z30 : A 3 0 = 0 := by linear_combination k131
    have z31 : A 3 1 = 0 := by linear_combination -k130
    have z13 : A 1 3 = 0 := by linear_combination -k103
    have z03 : A 0 3 = 0 := by linear_combination k113
    have z32 : A 3 2 = 0 := by linear_combination -k231
    have z23 : A 2 3 = 0 := by linear_combination -k213
    have d1 : A 1 1 = A 0 0 := by linear_combination -k101
    have d2 : A 2 2 = A 1 1 := by linear_combination -k212
    have z12 : A 1 2 = 0 := by linear_combination -k102
    have z21 : A 2 1 = 0 := by linear_combination -k120
    have z01 : A 0 1 = 0 := by linear_combination k202
    have z02 : A 0 2 = 0 := by linear_combination -k201
    have z20 : A 2 0 = 0 := by linear_combination -k210
    have z10 : A 1 0 = 0 := by linear_combination k220
    have r0 := su_re hA 0 0
    have ht := hA.2
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four] at ht
    have d3 : A 3 3 = -3 * A 0 0 := by linear_combination ht - 2 * d1 - d2
    have a0 : A 0 0 = ((A 0 0).im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
        linarith
      · simp
    have e1 : (⟨0, 1 / 3⟩ : ℂ) = Complex.I / 3 := by
      rw [Complex.mk_eq_add_mul_I]
      push_cast
      ring
    have e2 : (⟨0, -1⟩ : ℂ) = -Complex.I := by
      rw [Complex.mk_eq_add_mul_I]
      push_cast
      ring
    have e3 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    refine ⟨3 * (A 0 0).im, ?_⟩
    generalize (A 0 0).im = t at a0 ⊢
    ext a b
    revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.smul_apply, Complex.real_smul, blMat_00, blMat_01, blMat_02, blMat_03, blMat_10, blMat_11, blMat_12, blMat_13, blMat_20, blMat_21, blMat_22, blMat_23, blMat_30, blMat_31, blMat_32, blMat_33, e1, e2, e3,
        z30, z31, z13, z03, z32, z23, z12, z21, z01, z02, z20, z10, d3, d2, d1, a0] <;>
      first
        | (push_cast; done)
        | (push_cast; ring)
  · rintro ⟨t, rfl⟩ B _
    ext a b
    revert a b
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four, Complex.real_smul,
        cEmb_00, cEmb_01, cEmb_02, cEmb_03, cEmb_10, cEmb_11, cEmb_12, cEmb_13, cEmb_20, cEmb_21, cEmb_22, cEmb_23, cEmb_30, cEmb_31, cEmb_32, cEmb_33,
        blMat_00, blMat_01, blMat_02, blMat_03, blMat_10, blMat_11, blMat_12, blMat_13, blMat_20, blMat_21, blMat_22, blMat_23, blMat_30, blMat_31, blMat_32, blMat_33, show (⟨0, 0⟩ : ℂ) = 0 from rfl] <;>
      ring

/-- B − L の規格化：色と可換でレプトンの成分が −i なら blMat に等しい。 -/
theorem BL_unique {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ su 4)
    (hc : ∀ B ∈ su 3, A * cEmb B = cEmb B * A) (hl : A 3 3 = -Complex.I) : A = blMat := by
  obtain ⟨t, rfl⟩ := (color_centralizer hA).1 hc
  have h := congrArg Complex.im hl
  rw [Matrix.smul_apply, blMat_33, Complex.smul_im, Complex.neg_im, Complex.I_im, smul_eq_mul] at h
  have ht : t = 1 := by
    have h' : t * -1 = -1 := h
    linarith
  rw [ht, one_smul]

/-! ### 見出しの定理 -/

/-- VII.8 の見出し。ρ > 0、ρ ≠ 1 のとき：
(1) S⁹ の等長写像は O(10) の元の作用に限る。
(2) SO(10) の中で楕円体を保つ元は diag(A, B)、A ∈ O(4)、B ∈ O(6)、det A = det B = ±1
    （SO(4) × SO(6) より大きい）。
(3) その Lie 環 stab（一径数部分群 exp(tX) が楕円体を保つ X の全体）は so(4) ⊕ so(6) で、
    so(10) の 45 次元の中の 21 次元。
(4) so(6) ≅ su(4)、so(4) ≅ su(2) ⊕ su(2)。
(5) 10 個の G_i は Clifford の関係式をみたし、σ は so(10) の忠実な表現、カイラリティ +1 の空間は
    16 次元で so(10) の作用で保たれ、同時固有値（重み）は既存の 16 個の符号 `signs` の半分。
(6) 一つの Lie 環の同型 Φ : stab ≅ su(4) ⊕ su(2)_L ⊕ su(2)_R と一つの線形同型 U のもとで、
    16 = (4, 2, 1) ⊕ (4̄, 1, 2)。
(7) B − L、T₃L、T₃R の生成元は Φ で i·diag(1/3,1/3,1/3,−1)、(i/2)diag(1,−1) に移り、
    Y = T₃R + (B − L)/2、Q = T₃L + Y の作用素を含む五つの電荷の同時固有値は一世代の表
    `Particle.qn` に一致する。
(8) 色の su(3) の作用で、クォークは 3、反クォークは 3̄、レプトンは 1。B − L は色と可換な su(4) の
    元としてレプトンの値 −1 の規格化で一意。
粒子の名前（`Particle`）は電荷の値による定義である。 -/
theorem vii8_headline {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    (∀ f : Sph EllipsoidSymmetry.V → Sph EllipsoidSymmetry.V, (∀ x y, gdist (f x) (f y) = gdist x y) ↔
      ∃! O : Matrix EllipsoidSymmetry.V EllipsoidSymmetry.V ℝ, O ∈ Matrix.orthogonalGroup EllipsoidSymmetry.V ℝ ∧ ∀ x, (f x).1 = O *ᵥ x.1) ∧
    (∀ O : Matrix EllipsoidSymmetry.V EllipsoidSymmetry.V ℝ,
      (O ∈ Matrix.specialOrthogonalGroup EllipsoidSymmetry.V ℝ ∧ ∀ x ∈ ellipsoid ρ, O *ᵥ x ∈ ellipsoid ρ) ↔
        ∃ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ B ∈ Matrix.orthogonalGroup (Fin 6) ℝ,
          ((A.det = 1 ∧ B.det = 1) ∨ (A.det = -1 ∧ B.det = -1)) ∧ O = blockDiag A B) ∧
    ((∀ X : Matrix EllipsoidSymmetry.V EllipsoidSymmetry.V ℝ, X ∈ stab ρ ↔
        ∀ t : ℝ, NormedSpace.exp ℝ (t • X) ∈ Matrix.orthogonalGroup EllipsoidSymmetry.V ℝ ∧
          ∀ x ∈ ellipsoid ρ, NormedSpace.exp ℝ (t • X) *ᵥ x ∈ ellipsoid ρ) ∧
      (∀ X : Matrix EllipsoidSymmetry.V EllipsoidSymmetry.V ℝ, X ∈ stab ρ ↔ ∃ P ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ,
        ∃ M ∈ LieAlgebra.Orthogonal.so (Fin 6) ℝ, X = blockDiag P M) ∧
      Module.finrank ℝ (LieAlgebra.Orthogonal.so EllipsoidSymmetry.V ℝ) = 45 ∧ Module.finrank ℝ (stab ρ) = 21) ∧
    (Nonempty (LieAlgebra.Orthogonal.so (Fin 6) ℝ ≃ₗ⁅ℝ⁆ su 4) ∧
      Nonempty (LieAlgebra.Orthogonal.so (Fin 4) ℝ ≃ₗ⁅ℝ⁆ su2su2)) ∧
    (IsClifford G ∧ Function.Injective (spinHom isClifford_G) ∧
      Module.finrank ℂ sixteen = 16 ∧
      (∀ X : Matrix V V ℝ, ∀ ψ ∈ sixteen, spinLin G X ψ ∈ sixteen) ∧
      (∀ ψ ∈ sixteen, ψ ≠ 0 → ∀ w : Fin 5 → ℂ, (∀ k, op (Jp k) ψ = w k • ψ) →
        ∃ s, el s ∈ CFT.SO10.signs ∧ (∀ k, w k = ((ew k s : ℤ) : ℂ) / 2) ∧
          ∀ t, t ≠ s → ψ t = 0) ∧
      (clist.map fun c => el (code c)).Perm CFT.SO10.signs) ∧
    (∃ (Φ : stab ρ ≃ₗ⁅ℝ⁆ patiSalam) (U : sixteen ≃ₗ[ℂ] (C → ℂ)),
      (∀ (X : stab ρ) (ψ : sixteen),
        U ⟨spinLin G X.1 ψ.1, sixteen_invariant X.1 ψ.2⟩ = rep (Φ X).1 (U ψ)) ∧
      (Φ ⟨BLgen, BLgen_mem ρ⟩).1 = (blMat, (0, 0)) ∧
      (Φ ⟨T3Lgen, T3Lgen_mem ρ⟩).1 = (0, (t3Mat, 0)) ∧
      (Φ ⟨T3Rgen, T3Rgen_mem ρ⟩).1 = (0, (0, t3Mat)) ∧
      ∀ (ψ : sixteen) (c : C),
        U ⟨op T3Lgen ψ.1, op_mem T3Lgen ψ.2⟩ c = ((particle c).qn.1 : ℂ) * U ψ c ∧
        U ⟨op T3Rgen ψ.1, op_mem T3Rgen ψ.2⟩ c = ((particle c).qn.2.1 : ℂ) * U ψ c ∧
        U ⟨op BLgen ψ.1, op_mem BLgen ψ.2⟩ c = ((particle c).qn.2.2.1 : ℂ) * U ψ c ∧
        U ⟨op Ygen ψ.1, op_mem Ygen ψ.2⟩ c = ((particle c).qn.2.2.2.1 : ℂ) * U ψ c ∧
        U ⟨op Qgen ψ.1, op_mem Qgen ψ.2⟩ c = ((particle c).qn.2.2.2.2 : ℂ) * U ψ c) ∧
    ((∀ ψ, op Qgen ψ = op T3Lgen ψ + op T3Rgen ψ + (1 / 2 : ℂ) • op BLgen ψ) ∧
      (∀ ψ, op Ygen ψ = op T3Rgen ψ + (1 / 2 : ℂ) • op BLgen ψ ∧
        op Qgen ψ = op T3Lgen ψ + op Ygen ψ) ∧
      (clist.map fun c => (particle c).charges).Perm CFT.SO10.oneGeneration) ∧
    ((∀ (B : Matrix (Fin 3) (Fin 3) ℂ) (Ψ : C → ℂ) (b : Fin 2),
      (∀ a : Fin 3, rep (cEmb B, (0, 0)) Ψ (Sum.inl (a.castSucc, b))
          = ∑ a' : Fin 3, B a a' * Ψ (Sum.inl (a'.castSucc, b))) ∧
      rep (cEmb B, (0, 0)) Ψ (Sum.inl (3, b)) = 0 ∧
      (∀ a : Fin 3, rep (cEmb B, (0, 0)) Ψ (Sum.inr (a.castSucc, b))
          = ∑ a' : Fin 3, star (B a a') * Ψ (Sum.inr (a'.castSucc, b))) ∧
      rep (cEmb B, (0, 0)) Ψ (Sum.inr (3, b)) = 0) ∧
      ∀ A ∈ su 4, ((∀ B ∈ su 3, A * cEmb B = cEmb B * A) ∧ A 3 3 = -Complex.I) ↔ A = blMat) := by
  refine ⟨EllipsoidSymmetry.sphere_isometry_iff, EllipsoidSymmetry.ellipsoid_symmetry_SO hρ hρ1,
    ⟨EllipsoidSymmetry.mem_stab_iff_exp hρ hρ1, EllipsoidSymmetry.stab_iff_block hρ1,
      EllipsoidSymmetry.finrank_so10, EllipsoidSymmetry.finrank_stab hρ1⟩,
    ⟨⟨so6EquivSu4⟩, ⟨so4EquivSu2Su2⟩⟩,
    ⟨isClifford_G, spinHom_injective isClifford_G, finrank_sixteen,
      fun X ψ hψ => sixteen_invariant X hψ, ?_, signs_perm⟩,
    ⟨stabEquiv hρ1, sixteenEquiv, ?_, ?_, ?_, ?_, fun ψ c => charge_table_qn ψ.1 c⟩,
    ⟨op_Q_eq, op_Y_eq, particle_perm⟩, ⟨color_action, ?_⟩⟩
  · intro ψ hψ h0 w hw
    obtain ⟨s, h1, h2, h3⟩ := weight_spaces h0 w hw
    refine ⟨s, ?_, h1, h2⟩
    have hs := h3 hψ
    have hmem : el s ∈ clist.map fun c => el (code c) := by
      rw [List.mem_map]
      obtain ⟨a, b, c, d, e⟩ := s
      exact ⟨dec (a, b, c, d, e), clist_complete.2 _, by rw [code_dec a b c d e hs]⟩
    exact signs_perm.subset hmem
  · intro X ψ
    have h := EllipsoidSymmetry.stab_block hρ1 X.2
    rw [EllipsoidSymmetry.stabEquiv_apply, sixteenEquiv_apply, sixteenEquiv_apply]
    show W (spinLin G X.1 ψ.1) = _
    rw [← intertwine (EllipsoidSymmetry.stab_skew₁₁ X.2) (EllipsoidSymmetry.stab_skew₂₂ X.2), ← h]
  · rw [EllipsoidSymmetry.stabEquiv_apply]
    show (f6 BLgen.toBlocks₂₂, (fL BLgen.toBlocks₁₁, fR BLgen.toBlocks₁₁)) = _
    rw [f6_BLgen, fL_BLgen, fR_BLgen]
  · rw [EllipsoidSymmetry.stabEquiv_apply]
    show (f6 T3Lgen.toBlocks₂₂, (fL T3Lgen.toBlocks₁₁, fR T3Lgen.toBlocks₁₁)) = _
    rw [f6_T3Lgen, fL_T3Lgen, fR_T3Lgen]
  · rw [EllipsoidSymmetry.stabEquiv_apply]
    show (f6 T3Rgen.toBlocks₂₂, (fL T3Rgen.toBlocks₁₁, fR T3Rgen.toBlocks₁₁)) = _
    rw [f6_T3Rgen, fL_T3Rgen, fR_T3Rgen]
  · intro A hA
    constructor
    · rintro ⟨h1, h2⟩
      exact BL_unique hA h1 h2
    · rintro rfl
      refine ⟨(color_centralizer hA).2 ⟨1, (one_smul ℝ _).symm⟩, ?_⟩
      rw [blMat_33]
      apply Complex.ext <;> simp

end CFT.PatiSalamGeneration
