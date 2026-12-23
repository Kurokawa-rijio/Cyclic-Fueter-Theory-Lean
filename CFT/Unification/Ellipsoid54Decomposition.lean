/-
  楕円体変形の空間（対称トレースレス 54）の線形代数としての分解。

  S⁹ の楕円体変形は ℝ¹⁰ 上の対称トレースレス行列の空間で記述され、その次元は
  54 である。ℝ¹⁰ = ℝ⁴ ⊕ ℝ⁶ と分けると、対称トレースレス行列は
  4×4 対称トレースレス部分（次元 9）、4×6 非対角ブロック（次元 24）、
  6×6 対称トレースレス部分（次元 20）、トレースの差を表すスカラー（次元 1）
  に一意に分解する。これは Pati–Salam 部分群のもとでの
  54 = (1,1) + (3,3) + (1,20′) + (4,6) という分解の、ベクトル空間としての直和分解である。さらに (3,3) に対応する 9 次元空間は
  3×3 行列の空間と同一視でき、スカラー（次元 1）・反対称行列（次元 3）・
  対称トレースレス行列（次元 5）に分解する。反対称 3×3 行列の空間は
  外積のベクトルとして ℝ³ と同型であり、これが対角 SU(2) の随伴 3 である。

  ここで証明するのは上記のベクトル空間の分解・次元・一意性と、
  直交行列による共役で各部分空間が保たれることまでである。
  群作用のもとでの既約性や、SO(4) ≅ SU(2)×SU(2)、SO(6) ≅ SU(4) といった
  同定そのものは構成していない。各直和因子への (1,1)、(3,3)、(1,20′)、(4,6)
  というラベルは定義として明示し、表現としての同定はそのラベルの側に置く。
-/
import Mathlib.Tactic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin
import Mathlib.LinearAlgebra.CrossProduct

namespace CFT.Ellipsoid54

open Matrix

/-! ### 対称行列・対称トレースレス行列・反対称行列の空間 -/

/-- 対称行列のなす部分空間。 -/
def symmSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ = A}
  add_mem' := by
    intro A B hA hB
    show (A + B)ᵀ = A + B
    rw [Matrix.transpose_add, hA, hB]
  zero_mem' := by simp
  smul_mem' := by
    intro c A hA
    show (c • A)ᵀ = c • A
    rw [Matrix.transpose_smul, hA]

/-- 対称トレースレス行列のなす部分空間。楕円体変形の空間は ι = Fin 10 の場合。 -/
def symmTracelessSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ = A ∧ Matrix.trace A = 0}
  add_mem' := by
    rintro A B ⟨hA, htA⟩ ⟨hB, htB⟩
    exact ⟨by rw [Matrix.transpose_add, hA, hB],
      by rw [Matrix.trace_add, htA, htB, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := by
    intro c A ⟨hA, htA⟩
    exact ⟨by rw [Matrix.transpose_smul, hA], by simp [Matrix.trace_smul, htA]⟩

/-- 反対称行列のなす部分空間。 -/
def skewSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | Aᵀ = -A}
  add_mem' := by
    intro A B hA hB
    show (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c A hA
    show (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

theorem mem_symmTracelessSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    A ∈ symmTracelessSubmodule ι ↔ Aᵀ = A ∧ Matrix.trace A = 0 :=
  Iff.rfl

/-- 反対称行列のトレースは 0。 -/
theorem trace_eq_zero_of_mem_skew {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ skewSubmodule ι) : Matrix.trace A = 0 := by
  have h : Matrix.trace A = -Matrix.trace A := by
    have h1 : Matrix.trace Aᵀ = Matrix.trace (-A) := by rw [hA]
    rwa [Matrix.trace_transpose, Matrix.trace_neg] at h1
  linarith

/-! ### 対称行列の次元：n(n+1)/2 -/

/-- 対称行列は、添字の順序によらない成分の族、すなわち `Sym2 ι → ℝ` と同一視できる。 -/
noncomputable def symmEquivPi (ι : Type*) : ↥(symmSubmodule ι) ≃ₗ[ℝ] (Sym2 ι → ℝ) where
  toFun A := Sym2.lift ⟨fun i j => A.1 i j, fun i j => by
    have h : A.1ᵀ = A.1 := A.2
    have hij := congrFun (congrFun h j) i
    simpa [Matrix.transpose_apply] using hij⟩
  invFun F := ⟨fun i j => F s(i, j), by
    show (fun i j => F s(i, j))ᵀ = fun i j => F s(i, j)
    ext i j
    show F s(j, i) = F s(i, j)
    exact congrArg F Sym2.eq_swap⟩
  map_add' A B := by
    funext s
    obtain ⟨⟨i, j⟩, rfl⟩ := Quot.exists_rep s
    rfl
  map_smul' c A := by
    funext s
    obtain ⟨⟨i, j⟩, rfl⟩ := Quot.exists_rep s
    rfl
  left_inv A := by
    apply Subtype.ext
    ext i j
    rfl
  right_inv F := by
    funext s
    obtain ⟨⟨i, j⟩, rfl⟩ := Quot.exists_rep s
    rfl

/-- 対称行列の空間の次元は、添字の個数を n として n(n+1)/2 = (n+1 choose 2)。 -/
theorem finrank_symmSubmodule (ι : Type*) [Fintype ι] :
    Module.finrank ℝ ↥(symmSubmodule ι) = Nat.choose (Fintype.card ι + 1) 2 := by
  rw [(symmEquivPi ι).finrank_eq, Module.finrank_pi, Sym2.card]

/-- 対称行列の上でのトレース汎関数。 -/
noncomputable def traceOnSymm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ↥(symmSubmodule ι) →ₗ[ℝ] ℝ :=
  (Matrix.traceLinearMap ι ℝ ℝ).comp (symmSubmodule ι).subtype

theorem traceOnSymm_apply (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ↥(symmSubmodule ι)) : traceOnSymm ι A = Matrix.trace A.1 :=
  rfl

/-- トレースは対称行列の上で全射（単位行列のスカラー倍で任意の値が取れる）。 -/
theorem traceOnSymm_surjective (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Function.Surjective (traceOnSymm ι) := by
  intro r
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨(r / Fintype.card ι) • (1 : Matrix ι ι ℝ), by
    show ((r / Fintype.card ι) • (1 : Matrix ι ι ℝ))ᵀ = _
    rw [Matrix.transpose_smul, Matrix.transpose_one]⟩, ?_⟩
  rw [traceOnSymm_apply]
  simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, div_mul_cancel₀ r hcard]

/-- 対称トレースレス行列は、対称行列の上のトレース汎関数の核である。 -/
noncomputable def symmTracelessEquivKer (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ↥(symmTracelessSubmodule ι) ≃ₗ[ℝ] ↥(LinearMap.ker (traceOnSymm ι)) where
  toFun A := ⟨⟨A.1, A.2.1⟩, A.2.2⟩
  invFun A := ⟨A.1.1, A.1.2, A.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- 対称トレースレス行列の空間の次元は n(n+1)/2 − 1（n ≥ 1）。 -/
theorem finrank_symmTracelessSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    Module.finrank ℝ ↥(symmTracelessSubmodule ι)
      = Nat.choose (Fintype.card ι + 1) 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (traceOnSymm ι)
  rw [LinearMap.range_eq_top.mpr (traceOnSymm_surjective ι)] at h
  have htop : Module.finrank ℝ ↥(⊤ : Submodule ℝ ℝ) = 1 := by simp
  have hsymm := finrank_symmSubmodule ι
  have heq : Module.finrank ℝ ↥(symmTracelessSubmodule ι)
      = Module.finrank ℝ ↥(LinearMap.ker (traceOnSymm ι)) :=
    LinearEquiv.finrank_eq (symmTracelessEquivKer ι)
  omega

/-- n×n 対称トレースレス行列の次元は n(n+1)/2 − 1。 -/
theorem finrank_symmTraceless_fin (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin n)) = n * (n + 1) / 2 - 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [finrank_symmTracelessSubmodule, Fintype.card_fin, Nat.choose_two_right]
  congr 1
  rw [show n + 1 - 1 = n from rfl, Nat.mul_comm]

/-- 10×10 対称トレースレス行列の空間は 54 次元。S⁹ の楕円体変形の空間。 -/
theorem finrank_symmTraceless_fin10 :
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 10)) = 54 := by
  rw [finrank_symmTraceless_fin 10 (by norm_num)]

/-- 4×4 対称トレースレス行列の空間は 9 次元。 -/
theorem finrank_symmTraceless_fin4 :
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 4)) = 9 := by
  rw [finrank_symmTraceless_fin 4 (by norm_num)]

/-- 6×6 対称トレースレス行列の空間は 20 次元。 -/
theorem finrank_symmTraceless_fin6 :
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 6)) = 20 := by
  rw [finrank_symmTraceless_fin 6 (by norm_num)]

/-- 3×3 対称トレースレス行列の空間は 5 次元。 -/
theorem finrank_symmTraceless_fin3 :
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 3)) = 5 := by
  rw [finrank_symmTraceless_fin 3 (by norm_num)]

/-- 4×6 行列の空間は 24 次元。 -/
theorem finrank_matrix_fin4_fin6 :
    Module.finrank ℝ (Matrix (Fin 4) (Fin 6) ℝ) = 24 := by
  simp [Module.finrank_matrix]

/-! ### ブロック分解：ℝ⁴ ⊕ ℝ⁶ に沿った 54 = 9 + 24 + 20 + 1 -/

theorem toBlocks₁₁_transpose {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hM : Mᵀ = M) : M.toBlocks₁₁ᵀ = M.toBlocks₁₁ := by
  ext i j
  have h := congrFun (congrFun hM (Sum.inl j)) (Sum.inl i)
  simp only [Matrix.transpose_apply, Matrix.toBlocks₁₁, Matrix.of_apply] at h ⊢
  exact h.symm

theorem toBlocks₂₂_transpose {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hM : Mᵀ = M) : M.toBlocks₂₂ᵀ = M.toBlocks₂₂ := by
  ext i j
  have h := congrFun (congrFun hM (Sum.inr j)) (Sum.inr i)
  simp only [Matrix.transpose_apply, Matrix.toBlocks₂₂, Matrix.of_apply] at h ⊢
  exact h.symm

theorem toBlocks₁₂_transpose {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℝ}
    (hM : Mᵀ = M) : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
  ext i j
  have h := congrFun (congrFun hM (Sum.inl j)) (Sum.inr i)
  simp only [Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
    Matrix.of_apply] at h ⊢
  exact h.symm

theorem toBlocks₁₁_add {α β : Type*} (M N : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (M + N).toBlocks₁₁ = M.toBlocks₁₁ + N.toBlocks₁₁ := by
  ext i j
  rfl

theorem toBlocks₁₂_add {α β : Type*} (M N : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (M + N).toBlocks₁₂ = M.toBlocks₁₂ + N.toBlocks₁₂ := by
  ext i j
  rfl

theorem toBlocks₂₂_add {α β : Type*} (M N : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (M + N).toBlocks₂₂ = M.toBlocks₂₂ + N.toBlocks₂₂ := by
  ext i j
  rfl

theorem toBlocks₁₁_smul {α β : Type*} (c : ℝ) (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (c • M).toBlocks₁₁ = c • M.toBlocks₁₁ := by
  ext i j
  rfl

theorem toBlocks₁₂_smul {α β : Type*} (c : ℝ) (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (c • M).toBlocks₁₂ = c • M.toBlocks₁₂ := by
  ext i j
  rfl

theorem toBlocks₂₂_smul {α β : Type*} (c : ℝ) (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    (c • M).toBlocks₂₂ = c • M.toBlocks₂₂ := by
  ext i j
  rfl

/-- トレースは対角ブロックのトレースの和。 -/
theorem trace_eq_trace_toBlocks {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℝ) :
    Matrix.trace M = Matrix.trace M.toBlocks₁₁ + Matrix.trace M.toBlocks₂₂ := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.toBlocks₁₁,
    Matrix.toBlocks₂₂]

theorem trace_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  rw [trace_eq_trace_toBlocks]
  simp

/-- ブロック分解。対称トレースレス行列 [[A, B], [Bᵀ, C]]（A は m×m、C は k×k）は
A₀ = A − (tr A/m)·1（対称トレースレス）、B、C₀ = C + (tr A/k)·1（対称トレースレス）、
t = tr A（トレースの差）に一意に分解する。逆は A = A₀ + (t/m)·1、C = C₀ − (t/k)·1。
m = 4、k = 6 では次元 9 + 24 + 20 + 1 = 54 の分解になる。 -/
noncomputable def blockDecompEquiv (m k : ℕ) (hm : (m : ℝ) ≠ 0) (hk : (k : ℝ) ≠ 0) :
    ↥(symmTracelessSubmodule (Fin m ⊕ Fin k)) ≃ₗ[ℝ]
      ↥(symmTracelessSubmodule (Fin m)) × Matrix (Fin m) (Fin k) ℝ ×
        ↥(symmTracelessSubmodule (Fin k)) × ℝ where
  toFun M :=
    (⟨M.1.toBlocks₁₁ - (Matrix.trace M.1.toBlocks₁₁ / m) • 1, by
      constructor
      · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          toBlocks₁₁_transpose M.2.1]
      · simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hm, sub_self]⟩,
     M.1.toBlocks₁₂,
     ⟨M.1.toBlocks₂₂ + (Matrix.trace M.1.toBlocks₁₁ / k) • 1, by
      constructor
      · rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
          toBlocks₂₂_transpose M.2.1]
      · have htr : Matrix.trace M.1.toBlocks₁₁ + Matrix.trace M.1.toBlocks₂₂ = 0 := by
          rw [← trace_eq_trace_toBlocks]
          exact M.2.2
        simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hk]
        linarith⟩,
     Matrix.trace M.1.toBlocks₁₁)
  invFun p :=
    ⟨Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
        (p.2.2.1.1 - (p.2.2.2 / k) • 1), by
      constructor
      · rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_one, p.1.2.1, Matrix.transpose_transpose,
          Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          p.2.2.1.2.1]
      · simp [trace_fromBlocks, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_one, p.1.2.2, p.2.2.1.2.2, div_mul_cancel₀ _ hm,
          div_mul_cancel₀ _ hk]⟩
  map_add' M N := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply Subtype.ext
      show (M.1 + N.1).toBlocks₁₁ - (Matrix.trace (M.1 + N.1).toBlocks₁₁ / m) • 1
          = (M.1.toBlocks₁₁ - (Matrix.trace M.1.toBlocks₁₁ / m) • 1)
            + (N.1.toBlocks₁₁ - (Matrix.trace N.1.toBlocks₁₁ / m) • 1)
      simp only [toBlocks₁₁_add, Matrix.trace_add, add_div, add_smul]
      module
    · show (M.1 + N.1).toBlocks₁₂ = M.1.toBlocks₁₂ + N.1.toBlocks₁₂
      exact toBlocks₁₂_add M.1 N.1
    · apply Subtype.ext
      show (M.1 + N.1).toBlocks₂₂ + (Matrix.trace (M.1 + N.1).toBlocks₁₁ / k) • 1
          = (M.1.toBlocks₂₂ + (Matrix.trace M.1.toBlocks₁₁ / k) • 1)
            + (N.1.toBlocks₂₂ + (Matrix.trace N.1.toBlocks₁₁ / k) • 1)
      simp only [toBlocks₁₁_add, toBlocks₂₂_add, Matrix.trace_add, add_div, add_smul]
      module
    · show Matrix.trace (M.1 + N.1).toBlocks₁₁
          = Matrix.trace M.1.toBlocks₁₁ + Matrix.trace N.1.toBlocks₁₁
      rw [toBlocks₁₁_add, Matrix.trace_add]
  map_smul' c M := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply Subtype.ext
      show (c • M.1).toBlocks₁₁ - (Matrix.trace (c • M.1).toBlocks₁₁ / m) • 1
          = c • (M.1.toBlocks₁₁ - (Matrix.trace M.1.toBlocks₁₁ / m) • 1)
      simp only [toBlocks₁₁_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
      module
    · show (c • M.1).toBlocks₁₂ = c • M.1.toBlocks₁₂
      exact toBlocks₁₂_smul c M.1
    · apply Subtype.ext
      show (c • M.1).toBlocks₂₂ + (Matrix.trace (c • M.1).toBlocks₁₁ / k) • 1
          = c • (M.1.toBlocks₂₂ + (Matrix.trace M.1.toBlocks₁₁ / k) • 1)
      simp only [toBlocks₁₁_smul, toBlocks₂₂_smul, Matrix.trace_smul, smul_eq_mul,
        mul_div_assoc]
      module
    · show Matrix.trace (c • M.1).toBlocks₁₁ = c * Matrix.trace M.1.toBlocks₁₁
      rw [toBlocks₁₁_smul, Matrix.trace_smul, smul_eq_mul]
  left_inv M := by
    apply Subtype.ext
    show Matrix.fromBlocks
        ((M.1.toBlocks₁₁ - (Matrix.trace M.1.toBlocks₁₁ / m) • 1)
          + (Matrix.trace M.1.toBlocks₁₁ / m) • 1)
        M.1.toBlocks₁₂ M.1.toBlocks₁₂ᵀ
        ((M.1.toBlocks₂₂ + (Matrix.trace M.1.toBlocks₁₁ / k) • 1)
          - (Matrix.trace M.1.toBlocks₁₁ / k) • 1) = M.1
    rw [sub_add_cancel, add_sub_cancel_right, toBlocks₁₂_transpose M.2.1]
    exact Matrix.fromBlocks_toBlocks M.1
  right_inv p := by
    have ht : Matrix.trace (p.1.1 + (p.2.2.2 / m) • 1) = p.2.2.2 := by
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, p.1.2.2,
        div_mul_cancel₀ _ hm]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply Subtype.ext
      show (Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
            (p.2.2.1.1 - (p.2.2.2 / k) • 1)).toBlocks₁₁
          - (Matrix.trace (Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
            (p.2.2.1.1 - (p.2.2.2 / k) • 1)).toBlocks₁₁ / m) • 1 = p.1.1
      simp only [Matrix.toBlocks_fromBlocks₁₁, ht]
      exact add_sub_cancel_right _ _
    · show (Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
          (p.2.2.1.1 - (p.2.2.2 / k) • 1)).toBlocks₁₂ = p.2.1
      exact Matrix.toBlocks_fromBlocks₁₂ _ _ _ _
    · apply Subtype.ext
      show (Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
            (p.2.2.1.1 - (p.2.2.2 / k) • 1)).toBlocks₂₂
          + (Matrix.trace (Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
            (p.2.2.1.1 - (p.2.2.2 / k) • 1)).toBlocks₁₁ / k) • 1 = p.2.2.1.1
      simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.toBlocks_fromBlocks₁₁, ht]
      exact sub_add_cancel _ _
    · show Matrix.trace (Matrix.fromBlocks (p.1.1 + (p.2.2.2 / m) • 1) p.2.1 p.2.1ᵀ
          (p.2.2.1.1 - (p.2.2.2 / k) • 1)).toBlocks₁₁ = p.2.2.2
      simp only [Matrix.toBlocks_fromBlocks₁₁]
      exact ht

/-! ### 添字の付け替えと直交共役 -/

theorem trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℝ) : Matrix.trace (Matrix.reindex e e A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun j => A j j)

/-- 添字の付け替えは対称トレースレス行列の空間を保つ。 -/
noncomputable def symmTracelessReindexEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    ↥(symmTracelessSubmodule ι) ≃ₗ[ℝ] ↥(symmTracelessSubmodule κ) where
  toFun A := ⟨Matrix.reindex e e A.1, by
    constructor
    · rw [Matrix.transpose_reindex, A.2.1]
    · rw [trace_reindex, A.2.2]⟩
  invFun A := ⟨Matrix.reindex e.symm e.symm A.1, by
    constructor
    · rw [Matrix.transpose_reindex, A.2.1]
    · rw [trace_reindex, A.2.2]⟩
  map_add' A B := by
    apply Subtype.ext
    ext i j
    rfl
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    rfl
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  right_inv A := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Fin 10 の対称トレースレス行列の空間は、ℝ⁴ ⊕ ℝ⁶ のブロック分解の因子と同型：
9 次元（4×4 対称トレースレス）× 24 次元（4×6 ブロック）×
20 次元（6×6 対称トレースレス）× 1 次元（トレースの差）。 -/
noncomputable def ellipsoid54Equiv :
    ↥(symmTracelessSubmodule (Fin 10)) ≃ₗ[ℝ]
      ↥(symmTracelessSubmodule (Fin 4)) × Matrix (Fin 4) (Fin 6) ℝ ×
        ↥(symmTracelessSubmodule (Fin 6)) × ℝ :=
  (symmTracelessReindexEquiv finSumFinEquiv.symm).trans
    (blockDecompEquiv 4 6 (by norm_num) (by norm_num))

/-- 直交行列による共役は対称トレースレス行列の空間を保つ。
SO(10) が 54 の空間に作用することの、作用の well-definedness の部分。 -/
theorem symmTraceless_conj_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g A : Matrix ι ι ℝ} (hg : gᵀ * g = 1)
    (hA : A ∈ symmTracelessSubmodule ι) :
    g * A * gᵀ ∈ symmTracelessSubmodule ι := by
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1,
      Matrix.mul_assoc]
  · have h : Matrix.trace (g * A * gᵀ) = Matrix.trace A := by
      rw [Matrix.trace_mul_cycle, hg, Matrix.one_mul]
    rw [h, hA.2]

/-- 直交行列による共役は反対称行列の空間を保つ。 -/
theorem skew_conj_mem {ι : Type*} [Fintype ι] {g A : Matrix ι ι ℝ}
    (hA : A ∈ skewSubmodule ι) : g * A * gᵀ ∈ skewSubmodule ι := by
  show (g * A * gᵀ)ᵀ = -(g * A * gᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]


/-! ### (3,3) = 1 + 3 + 5：3×3 行列の分解 -/

/-- スカラー行列のなす部分空間。 -/
def scalarSubmodule (ι : Type*) [DecidableEq ι] : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {A | ∃ c : ℝ, A = c • 1}
  add_mem' := by
    intro A B hA hB
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨a + b, by rw [ha, hb, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    intro c A hA
    obtain ⟨a, ha⟩ := hA
    exact ⟨c * a, by rw [ha, smul_smul]⟩

/-- スカラー行列の空間は ℝ と同型（係数への写像はトレースを次元で割ったもの）。 -/
noncomputable def scalarEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ℝ ≃ₗ[ℝ] ↥(scalarSubmodule ι) where
  toFun c := ⟨c • 1, c, rfl⟩
  invFun A := Matrix.trace A.1 / Fintype.card ι
  map_add' a b := by
    apply Subtype.ext
    show (a + b) • (1 : Matrix ι ι ℝ) = a • 1 + b • 1
    rw [add_smul]
  map_smul' c a := by
    apply Subtype.ext
    show (c * a) • (1 : Matrix ι ι ℝ) = c • (a • 1)
    rw [smul_smul]
  left_inv c := by
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    show Matrix.trace (c • (1 : Matrix ι ι ℝ)) / Fintype.card ι = c
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_div_assoc,
      div_self hcard, mul_one]
  right_inv A := by
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    obtain ⟨c, hc⟩ := A.2
    apply Subtype.ext
    show (Matrix.trace A.1 / Fintype.card ι) • (1 : Matrix ι ι ℝ) = A.1
    rw [hc, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_div_assoc,
      div_self hcard, mul_one]

theorem finrank_scalar_fin3 :
    Module.finrank ℝ ↥(scalarSubmodule (Fin 3)) = 1 := by
  have heq : Module.finrank ℝ ℝ
      = Module.finrank ℝ ↥(scalarSubmodule (Fin 3)) :=
    LinearEquiv.finrank_eq (scalarEquiv (Fin 3))
  rw [Module.finrank_self] at heq
  exact heq.symm

/-- 外積の行列。v に対して w ↦ v × w を与える反対称行列。 -/
def crossMatrix (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

theorem crossMatrix_mem_skew (v : Fin 3 → ℝ) :
    crossMatrix v ∈ skewSubmodule (Fin 3) := by
  show (crossMatrix v)ᵀ = -crossMatrix v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, Matrix.transpose_apply]

/-- 外積行列の作用は外積そのもの。 -/
theorem crossMatrix_mulVec (v w : Fin 3 → ℝ) :
    crossMatrix v *ᵥ w = crossProduct v w := by
  ext i
  fin_cases i <;>
    simp [crossMatrix, crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons] <;> ring

/-- 反対称 3×3 行列の空間は ℝ³ と同型。A ↦ (A₂₁, A₀₂, A₁₀) が逆写像で、
これは外積のベクトルへの対応であり、対角 SU(2) の随伴 3 の実体である。 -/
noncomputable def skewFin3Equiv :
    ↥(skewSubmodule (Fin 3)) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![A.1 2 1, A.1 0 2, A.1 1 0]
  invFun v := ⟨crossMatrix v, crossMatrix_mem_skew v⟩
  map_add' A B := by
    ext i
    fin_cases i <;> rfl
  map_smul' c A := by
    ext i
    fin_cases i <;> rfl
  left_inv A := by
    have hentry : ∀ i j : Fin 3, A.1 i j = -A.1 j i := by
      intro i j
      have h : A.1ᵀ = -A.1 := A.2
      have hij := congrFun (congrFun h j) i
      simpa [Matrix.transpose_apply] using hij
    have hdiag : ∀ i : Fin 3, A.1 i i = 0 := by
      intro i
      have h := hentry i i
      linarith
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossMatrix] <;>
      linarith [hentry 0 1, hentry 0 2, hentry 1 2, hdiag 0, hdiag 1, hdiag 2]
  right_inv v := by
    ext i
    fin_cases i <;>
      simp [crossMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons]

theorem finrank_skew_fin3 :
    Module.finrank ℝ ↥(skewSubmodule (Fin 3)) = 3 := by
  have heq : Module.finrank ℝ ↥(skewSubmodule (Fin 3))
      = Module.finrank ℝ (Fin 3 → ℝ) :=
    LinearEquiv.finrank_eq skewFin3Equiv
  rw [heq, Module.finrank_pi, Fintype.card_fin]

/-- 3×3 行列のスカラー部分 (tr A / 3)·1。 -/
noncomputable def mat3ScalarPart (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.trace A / 3) • 1

/-- 3×3 行列の反対称部分 (A − Aᵀ)/2。 -/
noncomputable def mat3SkewPart (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

/-- 3×3 行列の対称トレースレス部分 (A + Aᵀ)/2 − (tr A / 3)·1。 -/
noncomputable def mat3SymmPart (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ) - (Matrix.trace A / 3) • 1

theorem mat3ScalarPart_mem (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mat3ScalarPart A ∈ scalarSubmodule (Fin 3) :=
  ⟨Matrix.trace A / 3, rfl⟩

theorem mat3SkewPart_mem (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mat3SkewPart A ∈ skewSubmodule (Fin 3) := by
  show (mat3SkewPart A)ᵀ = -mat3SkewPart A
  simp only [mat3SkewPart, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose]
  module

theorem mat3SymmPart_mem (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mat3SymmPart A ∈ symmTracelessSubmodule (Fin 3) := by
  constructor
  · show (mat3SymmPart A)ᵀ = mat3SymmPart A
    simp only [mat3SymmPart, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_one]
    module
  · show Matrix.trace (mat3SymmPart A) = 0
    simp only [mat3SymmPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_transpose, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring

/-- 分解の存在：A = (tr A/3)·1 + (A − Aᵀ)/2 + ((A + Aᵀ)/2 − (tr A/3)·1)。 -/
theorem mat3_eq_parts (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A = mat3ScalarPart A + mat3SkewPart A + mat3SymmPart A := by
  simp only [mat3ScalarPart, mat3SkewPart, mat3SymmPart]
  module

/-- 分解の一意性：スカラー + 反対称 + 対称トレースレスへの分解は上のものに限る。 -/
theorem mat3_parts_unique {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    {S T : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S ∈ skewSubmodule (Fin 3)) (hT : T ∈ symmTracelessSubmodule (Fin 3))
    (hA : A = c • 1 + S + T) :
    c = Matrix.trace A / 3 ∧ S = mat3SkewPart A ∧ T = mat3SymmPart A := by
  have htr : Matrix.trace A = 3 * c := by
    rw [hA]
    simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      trace_eq_zero_of_mem_skew hS, hT.2, smul_eq_mul]
    ring
  have htrans : Aᵀ = c • 1 - S + T := by
    rw [hA, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, hS, hT.1]
    module
  refine ⟨by rw [htr]; ring, ?_, ?_⟩
  · show S = (1 / 2 : ℝ) • (A - Aᵀ)
    rw [htrans, hA]
    module
  · show T = (1 / 2 : ℝ) • (A + Aᵀ) - (Matrix.trace A / 3) • 1
    rw [htrans, htr, hA]
    module

/-- (3,3) の分解：3×3 行列の空間はスカラー（1 次元）× 反対称（3 次元）×
対称トレースレス（5 次元）と同型。9 = 1 + 3 + 5。 -/
noncomputable def mat3DecompEquiv :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ]
      ↥(scalarSubmodule (Fin 3)) × ↥(skewSubmodule (Fin 3)) ×
        ↥(symmTracelessSubmodule (Fin 3)) where
  toFun A := (⟨mat3ScalarPart A, mat3ScalarPart_mem A⟩,
    ⟨mat3SkewPart A, mat3SkewPart_mem A⟩, ⟨mat3SymmPart A, mat3SymmPart_mem A⟩)
  invFun p := p.1.1 + p.2.1.1 + p.2.2.1
  map_add' A B := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext
    · show mat3ScalarPart (A + B) = mat3ScalarPart A + mat3ScalarPart B
      simp only [mat3ScalarPart, Matrix.trace_add, add_div, add_smul]
    · show mat3SkewPart (A + B) = mat3SkewPart A + mat3SkewPart B
      simp only [mat3SkewPart, Matrix.transpose_add]
      module
    · show mat3SymmPart (A + B) = mat3SymmPart A + mat3SymmPart B
      simp only [mat3SymmPart, Matrix.trace_add, Matrix.transpose_add, add_div,
        add_smul]
      module
  map_smul' c A := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext
    · show mat3ScalarPart (c • A) = c • mat3ScalarPart A
      simp only [mat3ScalarPart, Matrix.trace_smul, smul_eq_mul, mul_div_assoc,
        smul_smul]
    · show mat3SkewPart (c • A) = c • mat3SkewPart A
      simp only [mat3SkewPart, Matrix.transpose_smul]
      module
    · show mat3SymmPart (c • A) = c • mat3SymmPart A
      simp only [mat3SymmPart, Matrix.trace_smul, Matrix.transpose_smul, smul_eq_mul,
        mul_div_assoc]
      module
  left_inv A := by
    show mat3ScalarPart A + mat3SkewPart A + mat3SymmPart A = A
    exact (mat3_eq_parts A).symm
  right_inv p := by
    obtain ⟨c, hc⟩ := p.1.2
    have h := mat3_parts_unique (A := p.1.1 + p.2.1.1 + p.2.2.1) (c := c)
      (S := p.2.1.1) (T := p.2.2.1) p.2.1.2 p.2.2.2 (by rw [hc])
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Subtype.ext
    · show mat3ScalarPart (p.1.1 + p.2.1.1 + p.2.2.1) = p.1.1
      show (Matrix.trace (p.1.1 + p.2.1.1 + p.2.2.1) / 3) • 1 = p.1.1
      rw [← h.1, hc]
    · show mat3SkewPart (p.1.1 + p.2.1.1 + p.2.2.1) = p.2.1.1
      exact h.2.1.symm
    · show mat3SymmPart (p.1.1 + p.2.1.1 + p.2.2.1) = p.2.2.1
      exact h.2.2.symm

/-! ### 組立て：54 の分解と随伴 3 -/

/-- Pati–Salam 分解 54 = (1,1) + (3,3) + (1,20′) + (4,6) の直和因子のラベル。
ここではラベルと次元を定義として置く。因子の実体はブロック分解の因子であり、
群作用のもとでの既約性や SO(4) ≅ SU(2)×SU(2)、SO(6) ≅ SU(4) の同定は
このラベルの側の主張であって、ここでは構成していない。 -/
inductive PatiSalamSummand where
  | singlet
  | threeThree
  | twentyPrime
  | fourSix
deriving DecidableEq, Repr

/-- 各因子の Pati–Salam 表現としてのラベル。 -/
def PatiSalamSummand.label : PatiSalamSummand → String
  | .singlet => "(1,1)"
  | .threeThree => "(3,3)"
  | .twentyPrime => "(1,20')"
  | .fourSix => "(4,6)"

/-- 各因子の次元。 -/
def PatiSalamSummand.dim : PatiSalamSummand → ℕ
  | .singlet => 1
  | .threeThree => 9
  | .twentyPrime => 20
  | .fourSix => 24

/-- ラベルの次元はブロック分解の因子の次元と一致する：
(1,1) はトレースの差のスカラー、(3,3) は 4×4 対称トレースレス部分、
(1,20′) は 6×6 対称トレースレス部分、(4,6) は 4×6 非対角ブロック。 -/
theorem patiSalamSummand_dims :
    PatiSalamSummand.singlet.dim = Module.finrank ℝ ℝ ∧
    PatiSalamSummand.threeThree.dim
      = Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 4)) ∧
    PatiSalamSummand.twentyPrime.dim
      = Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 6)) ∧
    PatiSalamSummand.fourSix.dim
      = Module.finrank ℝ (Matrix (Fin 4) (Fin 6) ℝ) := by
  simp [PatiSalamSummand.dim, finrank_symmTraceless_fin4, finrank_symmTraceless_fin6,
    finrank_matrix_fin4_fin6]

/-- 見出しの組立て。S⁹ の楕円体変形の空間（10×10 対称トレースレス行列、54 次元）は
9 + 24 + 20 + 1 のブロック分解を持ち、(3,3) に対応する 9 次元因子は
3×3 行列として 1 + 3 + 5 に分解し、その 3 次元因子は反対称行列の空間で
ℝ³（外積のベクトル）と同型である。これが随伴 Higgs の入る随伴 3 の実体である。
証明の範囲はベクトル空間の分解・次元・一意性と直交共役による不変性までで、
群作用のもとでの既約性と Pati–Salam 同定そのものはラベルとして明示した。 -/
theorem ellipsoid54_decomposition :
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 10)) = 54 ∧
    Nonempty (↥(symmTracelessSubmodule (Fin 10)) ≃ₗ[ℝ]
      ↥(symmTracelessSubmodule (Fin 4)) × Matrix (Fin 4) (Fin 6) ℝ ×
        ↥(symmTracelessSubmodule (Fin 6)) × ℝ) ∧
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 4)) = 9 ∧
    Module.finrank ℝ (Matrix (Fin 4) (Fin 6) ℝ) = 24 ∧
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 6)) = 20 ∧
    Nonempty (Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ]
      ↥(scalarSubmodule (Fin 3)) × ↥(skewSubmodule (Fin 3)) ×
        ↥(symmTracelessSubmodule (Fin 3))) ∧
    Module.finrank ℝ ↥(scalarSubmodule (Fin 3)) = 1 ∧
    Module.finrank ℝ ↥(skewSubmodule (Fin 3)) = 3 ∧
    Module.finrank ℝ ↥(symmTracelessSubmodule (Fin 3)) = 5 ∧
    Nonempty (↥(skewSubmodule (Fin 3)) ≃ₗ[ℝ] (Fin 3 → ℝ)) ∧
    (54 : ℕ) = 1 + 9 + 20 + 24 ∧ (9 : ℕ) = 1 + 3 + 5 :=
  ⟨finrank_symmTraceless_fin10, ⟨ellipsoid54Equiv⟩, finrank_symmTraceless_fin4,
    finrank_matrix_fin4_fin6, finrank_symmTraceless_fin6, ⟨mat3DecompEquiv⟩,
    finrank_scalar_fin3, finrank_skew_fin3, finrank_symmTraceless_fin3,
    ⟨skewFin3Equiv⟩, by norm_num, by norm_num⟩


end CFT.Ellipsoid54
