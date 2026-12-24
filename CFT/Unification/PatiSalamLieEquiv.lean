/-
  so(6) ≅ su(4)、so(4) ≅ su(2) ⊕ su(2)（実 Lie 環の同型の具体的な構成）

  su(n) = {A ∈ M_n(ℂ) | A* = −A、tr A = 0}（実 Lie 環、`su`）。
  Clifford の生成子の双線形 ¼ Σ M_ij g_i g_j をカイラリティの固有空間に制限したものを、
  成分で書き下した実線形写像
    f6 : so(6) → su(4)（4 次元のスピノル表現）、
    fL, fR : so(4) → su(2)（自己双対・反自己双対の部分）
  が括弧を保ち、具体的な逆写像 g6、g4 を持つことを示す。
    * `so6EquivSu4 : so(6) ≃ₗ⁅ℝ⁆ su(4)`
    * `so4EquivSu2Su2 : so(4) ≃ₗ⁅ℝ⁆ su(2) ⊕ su(2)`
  スピノル表現との一致は SpinorPatiSalamDecomposition で示す。
-/
import CFT.Unification.SpinLieRepresentation
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace CFT.PatiSalamLie -- VII.8（SO(10) → Pati–Salam、一世代の電荷）

open Matrix CFT

noncomputable section

/-- su(n)：反 Hermite でトレース 0 の複素行列のなす実 Lie 環。 -/
def su (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  add_mem' := by
    rintro A B ⟨hA, tA⟩ ⟨hB, tB⟩
    exact ⟨by rw [Matrix.conjTranspose_add, hA, hB, neg_add], by
      rw [Matrix.trace_add, tA, tB, add_zero]⟩
  zero_mem' := ⟨by rw [Matrix.conjTranspose_zero, neg_zero], Matrix.trace_zero _ _⟩
  smul_mem' := by
    rintro c A ⟨hA, tA⟩
    exact ⟨by rw [Matrix.conjTranspose_smul, hA, star_trivial, smul_neg], by
      rw [Matrix.trace_smul, tA, smul_zero]⟩
  lie_mem' := by
    rintro A B ⟨hA, tA⟩ ⟨hB, tB⟩
    refine ⟨?_, ?_⟩
    · rw [Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hA, hB, neg_mul_neg, neg_mul_neg, neg_sub]
    · rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem mem_su {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A ∈ su n ↔ Aᴴ = -A ∧ A.trace = 0 := Iff.rfl

theorem skew_diag {ι : Type*} {M : Matrix ι ι ℝ} (hM : Mᵀ = -M) (i : ι) : M i i = 0 := by
  have h := congrFun (congrFun hM i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

theorem su_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ su n) (a b : Fin n) :
    (A b a).re = -(A a b).re := by
  have h := congrArg Complex.re (congrFun (congrFun hA.1 a) b)
  simpa [Matrix.conjTranspose_apply] using h

theorem su_im {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ su n) (a b : Fin n) :
    (A b a).im = (A a b).im := by
  have h := congrArg Complex.im (congrFun (congrFun hA.1 a) b)
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_im,
    Complex.neg_im] at h
  linarith

theorem su_mk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hre : ∀ a b, (A b a).re = -(A a b).re)
    (him : ∀ a b, (A b a).im = (A a b).im) (ht : A.trace = 0) : A ∈ su n := by
  refine ⟨?_, ht⟩
  ext a b
  apply Complex.ext
  · simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
      Complex.neg_re, hre a b]
  · simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_im,
      Complex.neg_im, him a b]

/-- 実部と虚部の行列から複素行列を作る -/
def cmat {n : ℕ} (r i : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b => (⟨r a b, i a b⟩ : ℂ)

theorem cmat_re {n : ℕ} (r i : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (cmat r i a b).re = r a b := rfl

theorem cmat_im {n : ℕ} (r i : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    (cmat r i a b).im = i a b := rfl

theorem forall_fin4 {p : Fin 4 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) : ∀ a, p a
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

theorem forall_fin6 {p : Fin 6 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4)
    (h5 : p 5) : ∀ a, p a
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5

theorem forall_fin2 {p : Fin 2 → Prop} (h0 : p 0) (h1 : p 1) : ∀ a, p a
  | 0 => h0
  | 1 => h1

/-! ### so(6) → su(4) -/

def r6 (M : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, (-M 0 2 - M 1 3) / 2, (M 0 4 + M 1 5) / 2, (M 2 4 - M 3 5) / 2;
      (M 0 2 + M 1 3) / 2, 0, (-M 2 4 - M 3 5) / 2, (M 0 4 - M 1 5) / 2;
      (-M 0 4 - M 1 5) / 2, (M 2 4 + M 3 5) / 2, 0, (M 0 2 - M 1 3) / 2;
      (-M 2 4 + M 3 5) / 2, (-M 0 4 + M 1 5) / 2, (-M 0 2 + M 1 3) / 2, 0]

theorem r6_00 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 0 0 = 0 := rfl
theorem r6_01 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 0 1 = (-M 0 2 - M 1 3) / 2 := rfl
theorem r6_02 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 0 2 = (M 0 4 + M 1 5) / 2 := rfl
theorem r6_03 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 0 3 = (M 2 4 - M 3 5) / 2 := rfl
theorem r6_10 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 1 0 = (M 0 2 + M 1 3) / 2 := rfl
theorem r6_11 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 1 1 = 0 := rfl
theorem r6_12 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 1 2 = (-M 2 4 - M 3 5) / 2 := rfl
theorem r6_13 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 1 3 = (M 0 4 - M 1 5) / 2 := rfl
theorem r6_20 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 2 0 = (-M 0 4 - M 1 5) / 2 := rfl
theorem r6_21 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 2 1 = (M 2 4 + M 3 5) / 2 := rfl
theorem r6_22 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 2 2 = 0 := rfl
theorem r6_23 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 2 3 = (M 0 2 - M 1 3) / 2 := rfl
theorem r6_30 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 3 0 = (-M 2 4 + M 3 5) / 2 := rfl
theorem r6_31 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 3 1 = (-M 0 4 + M 1 5) / 2 := rfl
theorem r6_32 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 3 2 = (-M 0 2 + M 1 3) / 2 := rfl
theorem r6_33 (M : Matrix (Fin 6) (Fin 6) ℝ) : r6 M 3 3 = 0 := rfl

def i6 (M : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(M 0 1 - M 2 3 - M 4 5) / 2, (-M 0 3 + M 1 2) / 2, (M 0 5 - M 1 4) / 2, (M 2 5 + M 3 4) / 2;
      (-M 0 3 + M 1 2) / 2, (-M 0 1 + M 2 3 - M 4 5) / 2, (-M 2 5 + M 3 4) / 2, (M 0 5 + M 1 4) / 2;
      (M 0 5 - M 1 4) / 2, (-M 2 5 + M 3 4) / 2, (-M 0 1 - M 2 3 + M 4 5) / 2, (M 0 3 + M 1 2) / 2;
      (M 2 5 + M 3 4) / 2, (M 0 5 + M 1 4) / 2, (M 0 3 + M 1 2) / 2, (M 0 1 + M 2 3 + M 4 5) / 2]

theorem i6_00 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 0 0 = (M 0 1 - M 2 3 - M 4 5) / 2 := rfl
theorem i6_01 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 0 1 = (-M 0 3 + M 1 2) / 2 := rfl
theorem i6_02 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 0 2 = (M 0 5 - M 1 4) / 2 := rfl
theorem i6_03 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 0 3 = (M 2 5 + M 3 4) / 2 := rfl
theorem i6_10 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 1 0 = (-M 0 3 + M 1 2) / 2 := rfl
theorem i6_11 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 1 1 = (-M 0 1 + M 2 3 - M 4 5) / 2 := rfl
theorem i6_12 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 1 2 = (-M 2 5 + M 3 4) / 2 := rfl
theorem i6_13 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 1 3 = (M 0 5 + M 1 4) / 2 := rfl
theorem i6_20 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 2 0 = (M 0 5 - M 1 4) / 2 := rfl
theorem i6_21 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 2 1 = (-M 2 5 + M 3 4) / 2 := rfl
theorem i6_22 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 2 2 = (-M 0 1 - M 2 3 + M 4 5) / 2 := rfl
theorem i6_23 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 2 3 = (M 0 3 + M 1 2) / 2 := rfl
theorem i6_30 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 3 0 = (M 2 5 + M 3 4) / 2 := rfl
theorem i6_31 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 3 1 = (M 0 5 + M 1 4) / 2 := rfl
theorem i6_32 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 3 2 = (M 0 3 + M 1 2) / 2 := rfl
theorem i6_33 (M : Matrix (Fin 6) (Fin 6) ℝ) : i6 M 3 3 = (M 0 1 + M 2 3 + M 4 5) / 2 := rfl

/-- so(6) → su(4) -/
def f6 (M : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 4) (Fin 4) ℂ := cmat (r6 M) (i6 M)

/-- su(4) → so(6)（f6 の逆） -/
def g6 (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
    !![0, (A 0 0).im + (A 3 3).im, (A 2 3).re - (A 0 1).re, (A 2 3).im - (A 0 1).im, (A 0 2).re + (A 1 3).re, (A 0 2).im + (A 1 3).im;
      -((A 0 0).im + (A 3 3).im), 0, (A 0 1).im + (A 2 3).im, -(A 0 1).re - (A 2 3).re, (A 1 3).im - (A 0 2).im, (A 0 2).re - (A 1 3).re;
      -((A 2 3).re - (A 0 1).re), -((A 0 1).im + (A 2 3).im), 0, -(A 0 0).im - (A 2 2).im, (A 0 3).re - (A 1 2).re, (A 0 3).im - (A 1 2).im;
      -((A 2 3).im - (A 0 1).im), -(-(A 0 1).re - (A 2 3).re), -(-(A 0 0).im - (A 2 2).im), 0, (A 0 3).im + (A 1 2).im, -(A 0 3).re - (A 1 2).re;
      -((A 0 2).re + (A 1 3).re), -((A 1 3).im - (A 0 2).im), -((A 0 3).re - (A 1 2).re), -((A 0 3).im + (A 1 2).im), 0, -(A 0 0).im - (A 1 1).im;
      -((A 0 2).im + (A 1 3).im), -((A 0 2).re - (A 1 3).re), -((A 0 3).im - (A 1 2).im), -(-(A 0 3).re - (A 1 2).re), -(-(A 0 0).im - (A 1 1).im), 0]

theorem g6_00 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 0 0 = 0 := rfl
theorem g6_01 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 0 1 = (A 0 0).im + (A 3 3).im := rfl
theorem g6_02 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 0 2 = (A 2 3).re - (A 0 1).re := rfl
theorem g6_03 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 0 3 = (A 2 3).im - (A 0 1).im := rfl
theorem g6_04 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 0 4 = (A 0 2).re + (A 1 3).re := rfl
theorem g6_05 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 0 5 = (A 0 2).im + (A 1 3).im := rfl
theorem g6_10 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 1 0 = -((A 0 0).im + (A 3 3).im) := rfl
theorem g6_11 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 1 1 = 0 := rfl
theorem g6_12 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 1 2 = (A 0 1).im + (A 2 3).im := rfl
theorem g6_13 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 1 3 = -(A 0 1).re - (A 2 3).re := rfl
theorem g6_14 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 1 4 = (A 1 3).im - (A 0 2).im := rfl
theorem g6_15 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 1 5 = (A 0 2).re - (A 1 3).re := rfl
theorem g6_20 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 2 0 = -((A 2 3).re - (A 0 1).re) := rfl
theorem g6_21 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 2 1 = -((A 0 1).im + (A 2 3).im) := rfl
theorem g6_22 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 2 2 = 0 := rfl
theorem g6_23 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 2 3 = -(A 0 0).im - (A 2 2).im := rfl
theorem g6_24 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 2 4 = (A 0 3).re - (A 1 2).re := rfl
theorem g6_25 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 2 5 = (A 0 3).im - (A 1 2).im := rfl
theorem g6_30 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 3 0 = -((A 2 3).im - (A 0 1).im) := rfl
theorem g6_31 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 3 1 = -(-(A 0 1).re - (A 2 3).re) := rfl
theorem g6_32 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 3 2 = -(-(A 0 0).im - (A 2 2).im) := rfl
theorem g6_33 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 3 3 = 0 := rfl
theorem g6_34 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 3 4 = (A 0 3).im + (A 1 2).im := rfl
theorem g6_35 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 3 5 = -(A 0 3).re - (A 1 2).re := rfl
theorem g6_40 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 4 0 = -((A 0 2).re + (A 1 3).re) := rfl
theorem g6_41 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 4 1 = -((A 1 3).im - (A 0 2).im) := rfl
theorem g6_42 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 4 2 = -((A 0 3).re - (A 1 2).re) := rfl
theorem g6_43 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 4 3 = -((A 0 3).im + (A 1 2).im) := rfl
theorem g6_44 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 4 4 = 0 := rfl
theorem g6_45 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 4 5 = -(A 0 0).im - (A 1 1).im := rfl
theorem g6_50 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 5 0 = -((A 0 2).im + (A 1 3).im) := rfl
theorem g6_51 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 5 1 = -((A 0 2).re - (A 1 3).re) := rfl
theorem g6_52 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 5 2 = -((A 0 3).im - (A 1 2).im) := rfl
theorem g6_53 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 5 3 = -(-(A 0 3).re - (A 1 2).re) := rfl
theorem g6_54 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 5 4 = -(-(A 0 0).im - (A 1 1).im) := rfl
theorem g6_55 (A : Matrix (Fin 4) (Fin 4) ℂ) : g6 A 5 5 = 0 := rfl

/-! ### so(4) → su(2) ⊕ su(2) -/

def rL (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, (-M 0 2 + M 1 3) / 2;
      (M 0 2 - M 1 3) / 2, 0]

theorem rL_00 (M : Matrix (Fin 4) (Fin 4) ℝ) : rL M 0 0 = 0 := rfl
theorem rL_01 (M : Matrix (Fin 4) (Fin 4) ℝ) : rL M 0 1 = (-M 0 2 + M 1 3) / 2 := rfl
theorem rL_10 (M : Matrix (Fin 4) (Fin 4) ℝ) : rL M 1 0 = (M 0 2 - M 1 3) / 2 := rfl
theorem rL_11 (M : Matrix (Fin 4) (Fin 4) ℝ) : rL M 1 1 = 0 := rfl

def iL (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(M 0 1 + M 2 3) / 2, (M 0 3 + M 1 2) / 2;
      (M 0 3 + M 1 2) / 2, (-M 0 1 - M 2 3) / 2]

theorem iL_00 (M : Matrix (Fin 4) (Fin 4) ℝ) : iL M 0 0 = (M 0 1 + M 2 3) / 2 := rfl
theorem iL_01 (M : Matrix (Fin 4) (Fin 4) ℝ) : iL M 0 1 = (M 0 3 + M 1 2) / 2 := rfl
theorem iL_10 (M : Matrix (Fin 4) (Fin 4) ℝ) : iL M 1 0 = (M 0 3 + M 1 2) / 2 := rfl
theorem iL_11 (M : Matrix (Fin 4) (Fin 4) ℝ) : iL M 1 1 = (-M 0 1 - M 2 3) / 2 := rfl

def rR (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, (-M 0 2 - M 1 3) / 2;
      (M 0 2 + M 1 3) / 2, 0]

theorem rR_00 (M : Matrix (Fin 4) (Fin 4) ℝ) : rR M 0 0 = 0 := rfl
theorem rR_01 (M : Matrix (Fin 4) (Fin 4) ℝ) : rR M 0 1 = (-M 0 2 - M 1 3) / 2 := rfl
theorem rR_10 (M : Matrix (Fin 4) (Fin 4) ℝ) : rR M 1 0 = (M 0 2 + M 1 3) / 2 := rfl
theorem rR_11 (M : Matrix (Fin 4) (Fin 4) ℝ) : rR M 1 1 = 0 := rfl

def iR (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(M 0 1 - M 2 3) / 2, (-M 0 3 + M 1 2) / 2;
      (-M 0 3 + M 1 2) / 2, (-M 0 1 + M 2 3) / 2]

theorem iR_00 (M : Matrix (Fin 4) (Fin 4) ℝ) : iR M 0 0 = (M 0 1 - M 2 3) / 2 := rfl
theorem iR_01 (M : Matrix (Fin 4) (Fin 4) ℝ) : iR M 0 1 = (-M 0 3 + M 1 2) / 2 := rfl
theorem iR_10 (M : Matrix (Fin 4) (Fin 4) ℝ) : iR M 1 0 = (-M 0 3 + M 1 2) / 2 := rfl
theorem iR_11 (M : Matrix (Fin 4) (Fin 4) ℝ) : iR M 1 1 = (-M 0 1 + M 2 3) / 2 := rfl

/-- so(4) → su(2)_L -/
def fL (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ := cmat (rL M) (iL M)

/-- so(4) → su(2)_R -/
def fR (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℂ := cmat (rR M) (iR M)

/-- su(2) ⊕ su(2) → so(4)（(fL, fR) の逆） -/
def g4 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, (A 0 0).im + (B 0 0).im, -(A 0 1).re - (B 0 1).re, (A 0 1).im - (B 0 1).im;
      -((A 0 0).im + (B 0 0).im), 0, (A 0 1).im + (B 0 1).im, (A 0 1).re - (B 0 1).re;
      -(-(A 0 1).re - (B 0 1).re), -((A 0 1).im + (B 0 1).im), 0, (A 0 0).im - (B 0 0).im;
      -((A 0 1).im - (B 0 1).im), -((A 0 1).re - (B 0 1).re), -((A 0 0).im - (B 0 0).im), 0]

theorem g4_00 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 0 0 = 0 := rfl
theorem g4_01 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 0 1 = (A 0 0).im + (B 0 0).im := rfl
theorem g4_02 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 0 2 = -(A 0 1).re - (B 0 1).re := rfl
theorem g4_03 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 0 3 = (A 0 1).im - (B 0 1).im := rfl
theorem g4_10 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 1 0 = -((A 0 0).im + (B 0 0).im) := rfl
theorem g4_11 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 1 1 = 0 := rfl
theorem g4_12 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 1 2 = (A 0 1).im + (B 0 1).im := rfl
theorem g4_13 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 1 3 = (A 0 1).re - (B 0 1).re := rfl
theorem g4_20 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 2 0 = -(-(A 0 1).re - (B 0 1).re) := rfl
theorem g4_21 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 2 1 = -((A 0 1).im + (B 0 1).im) := rfl
theorem g4_22 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 2 2 = 0 := rfl
theorem g4_23 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 2 3 = (A 0 0).im - (B 0 0).im := rfl
theorem g4_30 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 3 0 = -((A 0 1).im - (B 0 1).im) := rfl
theorem g4_31 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 3 1 = -((A 0 1).re - (B 0 1).re) := rfl
theorem g4_32 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 3 2 = -((A 0 0).im - (B 0 0).im) := rfl
theorem g4_33 (A B : Matrix (Fin 2) (Fin 2) ℂ) : g4 A B 3 3 = 0 := rfl

theorem f6_mem (M : Matrix (Fin 6) (Fin 6) ℝ) : f6 M ∈ su 4 := by
  refine su_mk ?_ ?_ ?_
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [f6, cmat_re, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33] <;> ring
  · refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [f6, cmat_im, i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33] <;> ring
  · apply Complex.ext <;>
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Complex.add_re,
        Complex.add_im, Complex.zero_re, Complex.zero_im, f6, cmat_re, cmat_im,
        r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
    i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33] <;> ring

theorem f6_add (M N : Matrix (Fin 6) (Fin 6) ℝ) : f6 (M + N) = f6 M + f6 N := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, f6, cmat_re, cmat_im,
      r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
    i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33] <;> ring

theorem f6_smul (c : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) : f6 (c • M) = c • f6 M := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, f6, cmat_re,
      cmat_im, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
    i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33] <;> ring

set_option maxHeartbeats 4000000 in
/-- f6 は括弧を保つ。 -/
theorem f6_lie {M N : Matrix (Fin 6) (Fin 6) ℝ} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    f6 (M * N - N * M) = f6 M * f6 N - f6 N * f6 M := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m40 : M 4 0 = -M 0 4 := SpinLie.skew_apply hM 0 4
  have m50 : M 5 0 = -M 0 5 := SpinLie.skew_apply hM 0 5
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m41 : M 4 1 = -M 1 4 := SpinLie.skew_apply hM 1 4
  have m51 : M 5 1 = -M 1 5 := SpinLie.skew_apply hM 1 5
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m42 : M 4 2 = -M 2 4 := SpinLie.skew_apply hM 2 4
  have m52 : M 5 2 = -M 2 5 := SpinLie.skew_apply hM 2 5
  have m33 : M 3 3 = 0 := skew_diag hM 3
  have m43 : M 4 3 = -M 3 4 := SpinLie.skew_apply hM 3 4
  have m53 : M 5 3 = -M 3 5 := SpinLie.skew_apply hM 3 5
  have m44 : M 4 4 = 0 := skew_diag hM 4
  have m54 : M 5 4 = -M 4 5 := SpinLie.skew_apply hM 4 5
  have m55 : M 5 5 = 0 := skew_diag hM 5
  have n00 : N 0 0 = 0 := skew_diag hN 0
  have n10 : N 1 0 = -N 0 1 := SpinLie.skew_apply hN 0 1
  have n20 : N 2 0 = -N 0 2 := SpinLie.skew_apply hN 0 2
  have n30 : N 3 0 = -N 0 3 := SpinLie.skew_apply hN 0 3
  have n40 : N 4 0 = -N 0 4 := SpinLie.skew_apply hN 0 4
  have n50 : N 5 0 = -N 0 5 := SpinLie.skew_apply hN 0 5
  have n11 : N 1 1 = 0 := skew_diag hN 1
  have n21 : N 2 1 = -N 1 2 := SpinLie.skew_apply hN 1 2
  have n31 : N 3 1 = -N 1 3 := SpinLie.skew_apply hN 1 3
  have n41 : N 4 1 = -N 1 4 := SpinLie.skew_apply hN 1 4
  have n51 : N 5 1 = -N 1 5 := SpinLie.skew_apply hN 1 5
  have n22 : N 2 2 = 0 := skew_diag hN 2
  have n32 : N 3 2 = -N 2 3 := SpinLie.skew_apply hN 2 3
  have n42 : N 4 2 = -N 2 4 := SpinLie.skew_apply hN 2 4
  have n52 : N 5 2 = -N 2 5 := SpinLie.skew_apply hN 2 5
  have n33 : N 3 3 = 0 := skew_diag hN 3
  have n43 : N 4 3 = -N 3 4 := SpinLie.skew_apply hN 3 4
  have n53 : N 5 3 = -N 3 5 := SpinLie.skew_apply hN 3 5
  have n44 : N 4 4 = 0 := skew_diag hN 4
  have n54 : N 5 4 = -N 4 5 := SpinLie.skew_apply hN 4 5
  have n55 : N 5 5 = 0 := skew_diag hN 5
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_six, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, f6, cmat_re, cmat_im,
      r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
    i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
      m00, m10, m20, m30, m40, m50, m11, m21, m31, m41, m51, m22, m32, m42, m52, m33, m43, m53, m44, m54, m55,
      n00, n10, n20, n30, n40, n50, n11, n21, n31, n41, n51, n22, n32, n42, n52, n33, n43, n53, n44, n54, n55] <;> ring

theorem fL_mem (M : Matrix (Fin 4) (Fin 4) ℝ) : fL M ∈ su 2 := by
  refine su_mk ?_ ?_ ?_
  · refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp only [fL, cmat_re, rL_00, rL_01, rL_10, rL_11] <;> ring
  · refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp only [fL, cmat_im, iL_00, iL_01, iL_10, iL_11] <;> ring
  · apply Complex.ext <;>
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re,
        Complex.add_im, Complex.zero_re, Complex.zero_im, fL, cmat_re, cmat_im,
        rL_00, rL_01, rL_10, rL_11,
    iL_00, iL_01, iL_10, iL_11] <;> ring

theorem fL_add (M N : Matrix (Fin 4) (Fin 4) ℝ) : fL (M + N) = fL M + fL N := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, fL, cmat_re, cmat_im,
      rL_00, rL_01, rL_10, rL_11,
    iL_00, iL_01, iL_10, iL_11] <;> ring

theorem fL_smul (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : fL (c • M) = c • fL M := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, fL, cmat_re,
      cmat_im, rL_00, rL_01, rL_10, rL_11,
    iL_00, iL_01, iL_10, iL_11] <;> ring

set_option maxHeartbeats 4000000 in
/-- fL は括弧を保つ。 -/
theorem fL_lie {M N : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    fL (M * N - N * M) = fL M * fL N - fL N * fL M := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m33 : M 3 3 = 0 := skew_diag hM 3
  have n00 : N 0 0 = 0 := skew_diag hN 0
  have n10 : N 1 0 = -N 0 1 := SpinLie.skew_apply hN 0 1
  have n20 : N 2 0 = -N 0 2 := SpinLie.skew_apply hN 0 2
  have n30 : N 3 0 = -N 0 3 := SpinLie.skew_apply hN 0 3
  have n11 : N 1 1 = 0 := skew_diag hN 1
  have n21 : N 2 1 = -N 1 2 := SpinLie.skew_apply hN 1 2
  have n31 : N 3 1 = -N 1 3 := SpinLie.skew_apply hN 1 3
  have n22 : N 2 2 = 0 := skew_diag hN 2
  have n32 : N 3 2 = -N 2 3 := SpinLie.skew_apply hN 2 3
  have n33 : N 3 3 = 0 := skew_diag hN 3
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, fL, cmat_re, cmat_im,
      rL_00, rL_01, rL_10, rL_11,
    iL_00, iL_01, iL_10, iL_11,
      m00, m10, m20, m30, m11, m21, m31, m22, m32, m33,
      n00, n10, n20, n30, n11, n21, n31, n22, n32, n33] <;> ring

theorem fR_mem (M : Matrix (Fin 4) (Fin 4) ℝ) : fR M ∈ su 2 := by
  refine su_mk ?_ ?_ ?_
  · refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp only [fR, cmat_re, rR_00, rR_01, rR_10, rR_11] <;> ring
  · refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp only [fR, cmat_im, iR_00, iR_01, iR_10, iR_11] <;> ring
  · apply Complex.ext <;>
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re,
        Complex.add_im, Complex.zero_re, Complex.zero_im, fR, cmat_re, cmat_im,
        rR_00, rR_01, rR_10, rR_11,
    iR_00, iR_01, iR_10, iR_11] <;> ring

theorem fR_add (M N : Matrix (Fin 4) (Fin 4) ℝ) : fR (M + N) = fR M + fR N := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.add_apply, Complex.add_re, Complex.add_im, fR, cmat_re, cmat_im,
      rR_00, rR_01, rR_10, rR_11,
    iR_00, iR_01, iR_10, iR_11] <;> ring

theorem fR_smul (c : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) : fR (c • M) = c • fR M := by
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, fR, cmat_re,
      cmat_im, rR_00, rR_01, rR_10, rR_11,
    iR_00, iR_01, iR_10, iR_11] <;> ring

set_option maxHeartbeats 4000000 in
/-- fR は括弧を保つ。 -/
theorem fR_lie {M N : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ = -M) (hN : Nᵀ = -N) :
    fR (M * N - N * M) = fR M * fR N - fR N * fR M := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m33 : M 3 3 = 0 := skew_diag hM 3
  have n00 : N 0 0 = 0 := skew_diag hN 0
  have n10 : N 1 0 = -N 0 1 := SpinLie.skew_apply hN 0 1
  have n20 : N 2 0 = -N 0 2 := SpinLie.skew_apply hN 0 2
  have n30 : N 3 0 = -N 0 3 := SpinLie.skew_apply hN 0 3
  have n11 : N 1 1 = 0 := skew_diag hN 1
  have n21 : N 2 1 = -N 1 2 := SpinLie.skew_apply hN 1 2
  have n31 : N 3 1 = -N 1 3 := SpinLie.skew_apply hN 1 3
  have n22 : N 2 2 = 0 := skew_diag hN 2
  have n32 : N 3 2 = -N 2 3 := SpinLie.skew_apply hN 2 3
  have n33 : N 3 3 = 0 := skew_diag hN 3
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, fR, cmat_re, cmat_im,
      rR_00, rR_01, rR_10, rR_11,
    iR_00, iR_01, iR_10, iR_11,
      m00, m10, m20, m30, m11, m21, m31, m22, m32, m33,
      n00, n10, n20, n30, n11, n21, n31, n22, n32, n33] <;> ring

theorem g6_f6 {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : Mᵀ = -M) : g6 (f6 M) = M := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m40 : M 4 0 = -M 0 4 := SpinLie.skew_apply hM 0 4
  have m50 : M 5 0 = -M 0 5 := SpinLie.skew_apply hM 0 5
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m41 : M 4 1 = -M 1 4 := SpinLie.skew_apply hM 1 4
  have m51 : M 5 1 = -M 1 5 := SpinLie.skew_apply hM 1 5
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m42 : M 4 2 = -M 2 4 := SpinLie.skew_apply hM 2 4
  have m52 : M 5 2 = -M 2 5 := SpinLie.skew_apply hM 2 5
  have m33 : M 3 3 = 0 := skew_diag hM 3
  have m43 : M 4 3 = -M 3 4 := SpinLie.skew_apply hM 3 4
  have m53 : M 5 3 = -M 3 5 := SpinLie.skew_apply hM 3 5
  have m44 : M 4 4 = 0 := skew_diag hM 4
  have m54 : M 5 4 = -M 4 5 := SpinLie.skew_apply hM 4 5
  have m55 : M 5 5 = 0 := skew_diag hM 5
  ext a b
  revert a b
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [g6_00, g6_01, g6_02, g6_03, g6_04, g6_05, g6_10, g6_11, g6_12, g6_13, g6_14, g6_15, g6_20, g6_21, g6_22, g6_23, g6_24, g6_25, g6_30, g6_31, g6_32, g6_33, g6_34, g6_35, g6_40, g6_41, g6_42, g6_43, g6_44, g6_45, g6_50, g6_51, g6_52, g6_53, g6_54, g6_55,
      f6, cmat_re, cmat_im, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
      i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
      m00, m10, m20, m30, m40, m50, m11, m21, m31, m41, m51, m22, m32, m42, m52, m33, m43, m53, m44, m54, m55] <;> ring

theorem g6_skew (A : Matrix (Fin 4) (Fin 4) ℂ) : (g6 A)ᵀ = -g6 A := by
  ext a b
  revert a b
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply,
      g6_00, g6_01, g6_02, g6_03, g6_04, g6_05, g6_10, g6_11, g6_12, g6_13, g6_14, g6_15, g6_20, g6_21, g6_22, g6_23, g6_24, g6_25, g6_30, g6_31, g6_32, g6_33, g6_34, g6_35, g6_40, g6_41, g6_42, g6_43, g6_44, g6_45, g6_50, g6_51, g6_52, g6_53, g6_54, g6_55] <;> ring

theorem f6_g6 {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A ∈ su 4) : f6 (g6 A) = A := by
  have ar00 := su_re hA 0 0
  have ar01 := su_re hA 0 1
  have ai01 := su_im hA 0 1
  have ar02 := su_re hA 0 2
  have ai02 := su_im hA 0 2
  have ar03 := su_re hA 0 3
  have ai03 := su_im hA 0 3
  have ar11 := su_re hA 1 1
  have ar12 := su_re hA 1 2
  have ai12 := su_im hA 1 2
  have ar13 := su_re hA 1 3
  have ai13 := su_im hA 1 3
  have ar22 := su_re hA 2 2
  have ar23 := su_re hA 2 3
  have ai23 := su_im hA 2 3
  have ar33 := su_re hA 3 3
  have atr := congrArg Complex.im hA.2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Complex.add_im, Complex.zero_im] at atr
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> apply Complex.ext <;>
    simp only [f6, cmat_re, cmat_im, r6_00, r6_01, r6_02, r6_03, r6_10, r6_11, r6_12, r6_13, r6_20, r6_21, r6_22, r6_23, r6_30, r6_31, r6_32, r6_33,
      i6_00, i6_01, i6_02, i6_03, i6_10, i6_11, i6_12, i6_13, i6_20, i6_21, i6_22, i6_23, i6_30, i6_31, i6_32, i6_33,
      g6_00, g6_01, g6_02, g6_03, g6_04, g6_05, g6_10, g6_11, g6_12, g6_13, g6_14, g6_15, g6_20, g6_21, g6_22, g6_23, g6_24, g6_25, g6_30, g6_31, g6_32, g6_33, g6_34, g6_35, g6_40, g6_41, g6_42, g6_43, g6_44, g6_45, g6_50, g6_51, g6_52, g6_53, g6_54, g6_55] <;> linarith

theorem g4_fLR {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : Mᵀ = -M) : g4 (fL M) (fR M) = M := by
  have m00 : M 0 0 = 0 := skew_diag hM 0
  have m10 : M 1 0 = -M 0 1 := SpinLie.skew_apply hM 0 1
  have m20 : M 2 0 = -M 0 2 := SpinLie.skew_apply hM 0 2
  have m30 : M 3 0 = -M 0 3 := SpinLie.skew_apply hM 0 3
  have m11 : M 1 1 = 0 := skew_diag hM 1
  have m21 : M 2 1 = -M 1 2 := SpinLie.skew_apply hM 1 2
  have m31 : M 3 1 = -M 1 3 := SpinLie.skew_apply hM 1 3
  have m22 : M 2 2 = 0 := skew_diag hM 2
  have m32 : M 3 2 = -M 2 3 := SpinLie.skew_apply hM 2 3
  have m33 : M 3 3 = 0 := skew_diag hM 3
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [g4_00, g4_01, g4_02, g4_03, g4_10, g4_11, g4_12, g4_13, g4_20, g4_21, g4_22, g4_23, g4_30, g4_31, g4_32, g4_33,
      fL, fR, cmat_re, cmat_im, rL_00, rL_01, rL_10, rL_11,
      iL_00, iL_01, iL_10, iL_11,
      rR_00, rR_01, rR_10, rR_11,
      iR_00, iR_01, iR_10, iR_11,
      m00, m10, m20, m30, m11, m21, m31, m22, m32, m33] <;> ring

theorem g4_skew (A B : Matrix (Fin 2) (Fin 2) ℂ) : (g4 A B)ᵀ = -g4 A B := by
  ext a b
  revert a b
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply,
      g4_00, g4_01, g4_02, g4_03, g4_10, g4_11, g4_12, g4_13, g4_20, g4_21, g4_22, g4_23, g4_30, g4_31, g4_32, g4_33] <;> ring

theorem fL_g4 {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ su 2) (hB : B ∈ su 2) :
    fL (g4 A B) = A := by
  have ar00 := su_re hA 0 0
  have ar01 := su_re hA 0 1
  have ai01 := su_im hA 0 1
  have ar11 := su_re hA 1 1
  have atr := congrArg Complex.im hA.2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_im, Complex.zero_im] at atr
  have br00 := su_re hB 0 0
  have br01 := su_re hB 0 1
  have bi01 := su_im hB 0 1
  have br11 := su_re hB 1 1
  have btr := congrArg Complex.im hB.2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_im, Complex.zero_im] at btr
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fL, cmat_re, cmat_im, rL_00, rL_01, rL_10, rL_11,
      iL_00, iL_01, iL_10, iL_11,
      g4_00, g4_01, g4_02, g4_03, g4_10, g4_11, g4_12, g4_13, g4_20, g4_21, g4_22, g4_23, g4_30, g4_31, g4_32, g4_33] <;> linarith

theorem fR_g4 {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ su 2) (hB : B ∈ su 2) :
    fR (g4 A B) = B := by
  have ar00 := su_re hA 0 0
  have ar01 := su_re hA 0 1
  have ai01 := su_im hA 0 1
  have ar11 := su_re hA 1 1
  have atr := congrArg Complex.im hA.2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_im, Complex.zero_im] at atr
  have br00 := su_re hB 0 0
  have br01 := su_re hB 0 1
  have bi01 := su_im hB 0 1
  have br11 := su_re hB 1 1
  have btr := congrArg Complex.im hB.2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_im, Complex.zero_im] at btr
  ext a b
  revert a b
  refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;> apply Complex.ext <;>
    simp only [fR, cmat_re, cmat_im, rR_00, rR_01, rR_10, rR_11,
      iR_00, iR_01, iR_10, iR_11,
      g4_00, g4_01, g4_02, g4_03, g4_10, g4_11, g4_12, g4_13, g4_20, g4_21, g4_22, g4_23, g4_30, g4_31, g4_32, g4_33] <;> linarith

/-! ### Lie 環の同型 -/

theorem so_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (X : LieAlgebra.Orthogonal.so ι ℝ) :
    (X.1)ᵀ = -X.1 := (LieAlgebra.Orthogonal.mem_so ι ℝ X.1).1 X.2

/-- so(6) ≅ su(4)（実 Lie 環の同型）。 -/
def so6EquivSu4 : LieAlgebra.Orthogonal.so (Fin 6) ℝ ≃ₗ⁅ℝ⁆ su 4 where
  toFun M := ⟨f6 M.1, f6_mem M.1⟩
  map_add' M N := Subtype.ext (f6_add M.1 N.1)
  map_smul' c M := Subtype.ext (f6_smul c M.1)
  map_lie' := by
    intro M N
    exact Subtype.ext (f6_lie (so_iff M) (so_iff N))
  invFun A := ⟨g6 A.1, (LieAlgebra.Orthogonal.mem_so (Fin 6) ℝ _).2 (g6_skew A.1)⟩
  left_inv M := Subtype.ext (g6_f6 (so_iff M))
  right_inv A := Subtype.ext (f6_g6 A.2)

/-- su(2) ⊕ su(2)（行列の組のなす Lie 環） -/
def su2su2 : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {p | p.1 ∈ su 2 ∧ p.2 ∈ su 2}
  add_mem' h k := ⟨(su 2).add_mem h.1 k.1, (su 2).add_mem h.2 k.2⟩
  zero_mem' := ⟨(su 2).zero_mem, (su 2).zero_mem⟩
  smul_mem' c _ h := ⟨(su 2).smul_mem c h.1, (su 2).smul_mem c h.2⟩
  lie_mem' h k := ⟨(su 2).lie_mem h.1 k.1, (su 2).lie_mem h.2 k.2⟩

/-- so(4) ≅ su(2) ⊕ su(2)（実 Lie 環の同型、自己双対と反自己双対の部分）。 -/
def so4EquivSu2Su2 : LieAlgebra.Orthogonal.so (Fin 4) ℝ ≃ₗ⁅ℝ⁆ su2su2 where
  toFun M := ⟨(fL M.1, fR M.1), ⟨fL_mem M.1, fR_mem M.1⟩⟩
  map_add' M N := Subtype.ext (Prod.ext (fL_add M.1 N.1) (fR_add M.1 N.1))
  map_smul' c M := Subtype.ext (Prod.ext (fL_smul c M.1) (fR_smul c M.1))
  map_lie' := by
    intro M N
    exact Subtype.ext (Prod.ext (fL_lie (so_iff M) (so_iff N)) (fR_lie (so_iff M) (so_iff N)))
  invFun A := ⟨g4 A.1.1 A.1.2,
    (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ _).2 (g4_skew A.1.1 A.1.2)⟩
  left_inv M := Subtype.ext (g4_fLR (so_iff M))
  right_inv A := Subtype.ext (Prod.ext (fL_g4 A.2.1 A.2.2) (fR_g4 A.2.1 A.2.2))

theorem so6EquivSu4_apply (M : LieAlgebra.Orthogonal.so (Fin 6) ℝ) :
    (so6EquivSu4 M).1 = f6 M.1 := rfl

theorem so4EquivSu2Su2_apply (M : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    (so4EquivSu2Su2 M).1 = (fL M.1, fR M.1) := rfl

end

end CFT.PatiSalamLie
