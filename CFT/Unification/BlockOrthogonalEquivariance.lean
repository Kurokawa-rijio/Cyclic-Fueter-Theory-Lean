/-
  楕円体変形と可換な直交行列の同定と、対称トレースレス空間の
  ブロック分解の等変性。

  添字を α ⊕ β と分け、楕円体変形を diag(ρ, …, ρ, 1, …, 1)（ρ ≠ 1）
  とする。これと可換な行列は非対角ブロックが消え、ブロック対角行列
  diag(A, B) の形に限る。したがって可換な直交行列の集合は
  O(α) × O(β) のブロック対角埋め込みと集合として一致する。
  行列式 1 の場合（SO(α ⊕ β) の中での可換子）は、det A · det B = 1、
  すなわち (det A, det B) = (1, 1) または (−1, −1) の組に限る。
  SO(α) × SO(β) はその真部分集合であり、可換子そのものではない。

  対称トレースレス行列のブロック分解
  （α = Fin 4、β = Fin 6 では 54 = 9 + 24 + 20 + 1）の各直和因子は、
  ブロック対角直交行列 diag(A, B) による共役で保たれる：
  9 の因子は A₀ ↦ A A₀ Aᵀ、24 の因子は B₀ ↦ A B₀ Bᵀ、
  20 の因子は C₀ ↦ B C₀ Bᵀ、1 の因子（トレースの差）は不変である。
  これが分解の等変性である。群作用のもとでの各因子の既約性や
  SO(4) ≅ SU(2) × SU(2)、SO(6) ≅ SU(4) の同定はここでは構成しない。
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CFT.Unification.Ellipsoid54Decomposition

namespace CFT.BlockOrthogonal

open Matrix CFT.Ellipsoid54

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ### 実直交行列の基本形 -/

theorem star_eq_transpose (A : Matrix α α ℝ) : star A = Aᵀ := by
  ext i j
  simp [Matrix.star_apply, Matrix.transpose_apply]

theorem orth_iff_transpose_mul {A : Matrix α α ℝ} :
    A ∈ Matrix.orthogonalGroup α ℝ ↔ Aᵀ * A = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff', star_eq_transpose]

theorem orth_iff_mul_transpose {A : Matrix α α ℝ} :
    A ∈ Matrix.orthogonalGroup α ℝ ↔ A * Aᵀ = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff, star_eq_transpose]

theorem orth_transpose_mul {A : Matrix α α ℝ}
    (hA : A ∈ Matrix.orthogonalGroup α ℝ) : Aᵀ * A = 1 :=
  orth_iff_transpose_mul.mp hA

theorem orth_mul_transpose {A : Matrix α α ℝ}
    (hA : A ∈ Matrix.orthogonalGroup α ℝ) : A * Aᵀ = 1 :=
  orth_iff_mul_transpose.mp hA

/-- 直交行列の行列式は 1 または −1。 -/
theorem det_eq_one_or_neg_one_of_orth {A : Matrix α α ℝ}
    (hA : A ∈ Matrix.orthogonalGroup α ℝ) : A.det = 1 ∨ A.det = -1 := by
  have h : A.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det (orth_transpose_mul hA)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    rw [sq]
    exact h1
  exact sq_eq_one_iff.mp h

/-! ### ブロック対角行列 -/

/-- ブロック対角行列 diag(A, B)。 -/
def blockDiag (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks A 0 0 B

theorem blockDiag_mul (A C : Matrix α α ℝ) (B D : Matrix β β ℝ) :
    blockDiag A B * blockDiag C D = blockDiag (A * C) (B * D) := by
  simp [blockDiag, Matrix.fromBlocks_multiply]

theorem blockDiag_transpose (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (blockDiag A B)ᵀ = blockDiag Aᵀ Bᵀ := by
  simp [blockDiag, Matrix.fromBlocks_transpose]

theorem det_blockDiag (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (blockDiag A B).det = A.det * B.det :=
  Matrix.det_fromBlocks_zero₂₁ A 0 B

/-- ブロック対角行列が直交であるのは、各ブロックが直交であるときに限る。 -/
theorem orth_blockDiag_iff {A : Matrix α α ℝ} {B : Matrix β β ℝ} :
    blockDiag A B ∈ Matrix.orthogonalGroup (α ⊕ β) ℝ ↔
      A ∈ Matrix.orthogonalGroup α ℝ ∧ B ∈ Matrix.orthogonalGroup β ℝ := by
  rw [orth_iff_transpose_mul, orth_iff_transpose_mul, orth_iff_transpose_mul,
    blockDiag_transpose, blockDiag_mul]
  constructor
  · intro h
    have h' : blockDiag (Aᵀ * A) (Bᵀ * B) = blockDiag 1 1 := by
      rw [h]
      simp [blockDiag, Matrix.fromBlocks_one]
    simp only [blockDiag, Matrix.fromBlocks_inj, eq_self_iff_true, and_true,
      true_and] at h'
    exact ⟨h'.1, h'.2⟩
  · rintro ⟨hA, hB⟩
    rw [hA, hB]
    simp [blockDiag, Matrix.fromBlocks_one]

/-- SO(α) × SO(β) のブロック対角埋め込みは SO(α ⊕ β) に入る。 -/
theorem specialOrth_blockDiag_of {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup α ℝ)
    (hB : B ∈ Matrix.specialOrthogonalGroup β ℝ) :
    blockDiag A B ∈ Matrix.specialOrthogonalGroup (α ⊕ β) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hA hB ⊢
  exact ⟨orth_blockDiag_iff.mpr ⟨hA.1, hB.1⟩, by rw [det_blockDiag, hA.2, hB.2, mul_one]⟩

/-! ### 楕円体変形との可換性 -/

/-- 楕円体変形 diag(ρ, …, ρ, 1, …, 1)。 -/
def ellipsoidDeform (ρ : ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  blockDiag (ρ • 1) 1

theorem ellipsoidDeform_eq_diagonal (ρ : ℝ) :
    ellipsoidDeform (α := α) (β := β) ρ
      = Matrix.diagonal (Sum.elim (fun _ => ρ) (fun _ => 1)) := by
  ext (i | i) (j | j) <;>
    simp [ellipsoidDeform, blockDiag, Matrix.fromBlocks, Matrix.diagonal,
      Matrix.one_apply] <;>
    split <;> simp_all

/-- 楕円体変形（ρ ≠ 1）と可換であることは、非対角ブロックが
消えることと同値である。 -/
theorem commute_ellipsoidDeform_iff_cross_zero {ρ : ℝ} (hρ : ρ ≠ 1)
    (X : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    X * ellipsoidDeform ρ = ellipsoidDeform ρ * X ↔
      X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 := by
  rw [ellipsoidDeform_eq_diagonal]
  constructor
  · intro h
    constructor
    · ext i j
      have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr] at hij
      show X (Sum.inl i) (Sum.inr j) = 0
      have h0 : (ρ - 1) * X (Sum.inl i) (Sum.inr j) = 0 := by
        linear_combination -hij
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hρ)
    · ext i j
      have hij := congrFun (congrFun h (Sum.inr i)) (Sum.inl j)
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr] at hij
      show X (Sum.inr i) (Sum.inl j) = 0
      have h0 : (ρ - 1) * X (Sum.inr i) (Sum.inl j) = 0 := by
        linear_combination hij
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hρ)
  · rintro ⟨h12, h21⟩
    have e12 : ∀ i j, X (Sum.inl i) (Sum.inr j) = 0 := by
      intro i j
      have := congrFun (congrFun h12 i) j
      simpa [Matrix.toBlocks₁₂] using this
    have e21 : ∀ i j, X (Sum.inr i) (Sum.inl j) = 0 := by
      intro i j
      have := congrFun (congrFun h21 i) j
      simpa [Matrix.toBlocks₂₁] using this
    ext (i | i) (j | j) <;>
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Sum.elim_inl, Sum.elim_inr, e12, e21, mul_comm]

/-- 非対角ブロックが消える行列は、その対角ブロックのブロック対角行列である。 -/
theorem eq_blockDiag_of_cross_zero {X : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (h12 : X.toBlocks₁₂ = 0) (h21 : X.toBlocks₂₁ = 0) :
    X = blockDiag X.toBlocks₁₁ X.toBlocks₂₂ := by
  have h := Matrix.fromBlocks_toBlocks X
  rw [h12, h21] at h
  exact h.symm

theorem blockDiag_commute_ellipsoidDeform (ρ : ℝ)
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    blockDiag A B * ellipsoidDeform ρ = ellipsoidDeform ρ * blockDiag A B := by
  simp only [ellipsoidDeform, blockDiag_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul]

/-- 楕円体変形（ρ ≠ 1）と可換な直交行列の集合は、O(α) × O(β) の
ブロック対角埋め込みと集合として一致する。α = Fin 4、β = Fin 6 では
O(4) × O(6) 型である。 -/
theorem orth_centralizer_eq {ρ : ℝ} (hρ : ρ ≠ 1) :
    {X : Matrix (α ⊕ β) (α ⊕ β) ℝ |
        X ∈ Matrix.orthogonalGroup (α ⊕ β) ℝ ∧
          X * ellipsoidDeform ρ = ellipsoidDeform ρ * X}
      = {X : Matrix (α ⊕ β) (α ⊕ β) ℝ |
          ∃ A ∈ Matrix.orthogonalGroup α ℝ,
            ∃ B ∈ Matrix.orthogonalGroup β ℝ, X = blockDiag A B} := by
  ext X
  constructor
  · rintro ⟨hX, hcomm⟩
    obtain ⟨h12, h21⟩ := (commute_ellipsoidDeform_iff_cross_zero hρ X).mp hcomm
    have hXeq : X = blockDiag X.toBlocks₁₁ X.toBlocks₂₂ :=
      eq_blockDiag_of_cross_zero h12 h21
    rw [hXeq] at hX
    obtain ⟨hA, hB⟩ := orth_blockDiag_iff.mp hX
    exact ⟨X.toBlocks₁₁, hA, X.toBlocks₂₂, hB, hXeq⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact ⟨orth_blockDiag_iff.mpr ⟨hA, hB⟩, blockDiag_commute_ellipsoidDeform ρ A B⟩

/-- SO(α ⊕ β) の中で楕円体変形（ρ ≠ 1）と可換な行列の集合は、
det A · det B = 1 を満たすブロック対角直交行列 diag(A, B) の集合と
一致する。行列式の組は (1, 1) または (−1, −1) であり、
SO(α) × SO(β) だけでは足りない。 -/
theorem specialOrth_centralizer_eq {ρ : ℝ} (hρ : ρ ≠ 1) :
    {X : Matrix (α ⊕ β) (α ⊕ β) ℝ |
        X ∈ Matrix.specialOrthogonalGroup (α ⊕ β) ℝ ∧
          X * ellipsoidDeform ρ = ellipsoidDeform ρ * X}
      = {X : Matrix (α ⊕ β) (α ⊕ β) ℝ |
          ∃ A ∈ Matrix.orthogonalGroup α ℝ,
            ∃ B ∈ Matrix.orthogonalGroup β ℝ,
              ((A.det = 1 ∧ B.det = 1) ∨ (A.det = -1 ∧ B.det = -1)) ∧
                X = blockDiag A B} := by
  ext X
  constructor
  · rintro ⟨hX, hcomm⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hX
    have hmem : X ∈ {Y : Matrix (α ⊕ β) (α ⊕ β) ℝ |
        ∃ A ∈ Matrix.orthogonalGroup α ℝ,
          ∃ B ∈ Matrix.orthogonalGroup β ℝ, Y = blockDiag A B} := by
      rw [← orth_centralizer_eq hρ]
      exact ⟨hX.1, hcomm⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := hmem
    have hdet : A.det * B.det = 1 := by
      rw [← det_blockDiag]
      exact hX.2
    refine ⟨A, hA, B, hB, ?_, rfl⟩
    rcases det_eq_one_or_neg_one_of_orth hA with hA1 | hA1 <;>
      rcases det_eq_one_or_neg_one_of_orth hB with hB1 | hB1
    · exact Or.inl ⟨hA1, hB1⟩
    · rw [hA1, hB1] at hdet; norm_num at hdet
    · rw [hA1, hB1] at hdet; norm_num at hdet
    · exact Or.inr ⟨hA1, hB1⟩
  · rintro ⟨A, hA, B, hB, hdet, rfl⟩
    refine ⟨?_, blockDiag_commute_ellipsoidDeform ρ A B⟩
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨orth_blockDiag_iff.mpr ⟨hA, hB⟩, ?_⟩
    rw [det_blockDiag]
    rcases hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- SO(4) × SO(6) のブロック対角埋め込みは、楕円体変形と可換な
SO(10)（添字 Fin 4 ⊕ Fin 6）の部分集合である。 -/
theorem so4_so6_subset_centralizer {ρ : ℝ} :
    {X : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ |
        ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
          ∃ B ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ, X = blockDiag A B}
      ⊆ {X : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ |
          X ∈ Matrix.specialOrthogonalGroup (Fin 4 ⊕ Fin 6) ℝ ∧
            X * ellipsoidDeform ρ = ellipsoidDeform ρ * X} := by
  rintro X ⟨A, hA, B, hB, rfl⟩
  exact ⟨specialOrth_blockDiag_of hA hB, blockDiag_commute_ellipsoidDeform ρ A B⟩

/-! ### ブロック分解の各因子の不変性 -/

theorem conj_blockDiag_fromBlocks₁₁ (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (A₀ : Matrix α α ℝ) :
    blockDiag A B * Matrix.fromBlocks A₀ 0 0 0 * (blockDiag A B)ᵀ
      = Matrix.fromBlocks (A * A₀ * Aᵀ) 0 0 0 := by
  simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

theorem conj_blockDiag_fromBlocks₁₂ (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (B₀ : Matrix α β ℝ) :
    blockDiag A B * Matrix.fromBlocks 0 B₀ B₀ᵀ 0 * (blockDiag A B)ᵀ
      = Matrix.fromBlocks 0 (A * B₀ * Bᵀ) (A * B₀ * Bᵀ)ᵀ 0 := by
  simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem conj_blockDiag_fromBlocks₂₂ (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (C₀ : Matrix β β ℝ) :
    blockDiag A B * Matrix.fromBlocks 0 0 0 C₀ * (blockDiag A B)ᵀ
      = Matrix.fromBlocks 0 0 0 (B * C₀ * Bᵀ) := by
  simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- トレースの差の因子はブロック対角直交共役で不変である。 -/
theorem conj_blockDiag_scalar_summand {m k : ℕ} {t : ℝ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    blockDiag A B
        * Matrix.fromBlocks ((t / m) • 1) 0 0 (-(t / k) • 1)
        * (blockDiag A B)ᵀ
      = Matrix.fromBlocks ((t / m) • 1) 0 0 (-(t / k) • 1) := by
  have hA' := orth_mul_transpose hA
  have hB' := orth_mul_transpose hB
  simp [blockDiag, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    smul_mul_assoc, mul_smul_comm, neg_smul, hA', hB']

/-- ブロック分解の等変性。対称トレースレス行列は四つの因子の和に
分解し、ブロック対角直交行列 diag(A, B) による共役は各因子を保ち、
因子ごとに A₀ ↦ A A₀ Aᵀ、B₀ ↦ A B₀ Bᵀ、C₀ ↦ B C₀ Bᵀ と作用し、
トレースの差 t は不変である。m = 4、k = 6 では
54 = 9 + 24 + 20 + 1 の分解の等変性である。 -/
theorem blockDecomp_equivariant {m k : ℕ} (hm : (m : ℝ) ≠ 0) (hk : (k : ℝ) ≠ 0)
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (M : ↥(symmTracelessSubmodule (Fin m ⊕ Fin k))) :
    ∃ A₀ ∈ symmTracelessSubmodule (Fin m), ∃ B₀ : Matrix (Fin m) (Fin k) ℝ,
      ∃ C₀ ∈ symmTracelessSubmodule (Fin k), ∃ t : ℝ,
        M.1 = Matrix.fromBlocks A₀ 0 0 0
            + Matrix.fromBlocks 0 B₀ B₀ᵀ 0
            + Matrix.fromBlocks 0 0 0 C₀
            + Matrix.fromBlocks ((t / m) • 1) 0 0 (-(t / k) • 1)
          ∧ blockDiag A B * M.1 * (blockDiag A B)ᵀ
            = Matrix.fromBlocks (A * A₀ * Aᵀ) 0 0 0
              + Matrix.fromBlocks 0 (A * B₀ * Bᵀ) (A * B₀ * Bᵀ)ᵀ 0
              + Matrix.fromBlocks 0 0 0 (B * C₀ * Bᵀ)
              + Matrix.fromBlocks ((t / m) • 1) 0 0 (-(t / k) • 1)
          ∧ A * A₀ * Aᵀ ∈ symmTracelessSubmodule (Fin m)
          ∧ B * C₀ * Bᵀ ∈ symmTracelessSubmodule (Fin k) := by
  set p := blockDecompEquiv m k hm hk M with hp
  have key : ∀ q, ((blockDecompEquiv m k hm hk).symm q).1
      = Matrix.fromBlocks (q.1.1 + (q.2.2.2 / m) • 1) q.2.1 q.2.1ᵀ
          (q.2.2.1.1 - (q.2.2.2 / k) • 1) := fun q => rfl
  have hM : M.1 = Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
      (p.2.2.1.1 - (p.2.2.2 / k) • 1) := by
    have h := congrArg Subtype.val ((blockDecompEquiv m k hm hk).left_inv M)
    have h' : ((blockDecompEquiv m k hm hk).symm p).1 = M.1 := h
    rw [key p] at h'
    exact h'.symm
  have hdecomp : M.1 = Matrix.fromBlocks p.1.1 0 0 0
      + Matrix.fromBlocks 0 p.2.1 p.2.1ᵀ 0
      + Matrix.fromBlocks 0 0 0 p.2.2.1.1
      + Matrix.fromBlocks ((p.2.2.2 / m) • 1) 0 0 (-(p.2.2.2 / k) • 1) := by
    rw [hM]
    simp only [Matrix.fromBlocks_add]
    rw [Matrix.fromBlocks_inj]
    refine ⟨by module, by module, by module, by module⟩
  refine ⟨p.1.1, p.1.2, p.2.1, p.2.2.1.1, p.2.2.1.2, p.2.2.2, hdecomp, ?_,
    symmTraceless_conj_mem (orth_transpose_mul hA) p.1.2,
    symmTraceless_conj_mem (orth_transpose_mul hB) p.2.2.1.2⟩
  rw [hdecomp]
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [conj_blockDiag_fromBlocks₁₁, conj_blockDiag_fromBlocks₁₂,
    conj_blockDiag_fromBlocks₂₂, conj_blockDiag_scalar_summand hA hB]

/-- 54 = 9 + 24 + 20 + 1 の分解の等変性（m = 4、k = 6）。 -/
theorem ellipsoid54_block_equivariance
    {A : Matrix (Fin 4) (Fin 4) ℝ} {B : Matrix (Fin 6) (Fin 6) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin 6) ℝ)
    (M : ↥(symmTracelessSubmodule (Fin 4 ⊕ Fin 6))) :
    ∃ A₀ ∈ symmTracelessSubmodule (Fin 4), ∃ B₀ : Matrix (Fin 4) (Fin 6) ℝ,
      ∃ C₀ ∈ symmTracelessSubmodule (Fin 6), ∃ t : ℝ,
        M.1 = Matrix.fromBlocks A₀ 0 0 0
            + Matrix.fromBlocks 0 B₀ B₀ᵀ 0
            + Matrix.fromBlocks 0 0 0 C₀
            + Matrix.fromBlocks ((t / 4) • 1) 0 0 (-(t / 6) • 1)
          ∧ blockDiag A B * M.1 * (blockDiag A B)ᵀ
            = Matrix.fromBlocks (A * A₀ * Aᵀ) 0 0 0
              + Matrix.fromBlocks 0 (A * B₀ * Bᵀ) (A * B₀ * Bᵀ)ᵀ 0
              + Matrix.fromBlocks 0 0 0 (B * C₀ * Bᵀ)
              + Matrix.fromBlocks ((t / 4) • 1) 0 0 (-(t / 6) • 1)
          ∧ A * A₀ * Aᵀ ∈ symmTracelessSubmodule (Fin 4)
          ∧ B * C₀ * Bᵀ ∈ symmTracelessSubmodule (Fin 6) :=
  by simpa using blockDecomp_equivariant (by norm_num) (by norm_num) hA hB M

end CFT.BlockOrthogonal
