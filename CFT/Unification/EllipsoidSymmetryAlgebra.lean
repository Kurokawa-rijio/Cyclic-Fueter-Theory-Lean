/-
  S⁹ の等長群 O(10)、楕円体の線形の対称性 O(4) × O(6)、その Lie 環

    * `sphere_isometry_iff`：単位球面の写像 f が大円の距離 arccos⟨x, y⟩ を保つ
      ⇔ f(x) = O x となる直交行列 O がただ一つある（どの有限の添字でも）
    * `ellipsoid_eq_image`：楕円体 Σ_{R⁴} x_i²/ρ² + Σ_{R⁶} x_j² = 1 は S⁹ の像 D(S⁹)
      （D = diag(ρ, ρ, ρ, ρ, 1, …, 1)）
    * `ellipsoid_symmetry_iff`：直交行列 O が楕円体を保つ ⇔ O D = D O ⇔ O = diag(A, B)
      （A ∈ O(4)、B ∈ O(6)）。SO(10) の中では det A = det B = ±1 で、SO(4) × SO(6) だけではない
    * `stab`：so(10) の中で D と可換な元のなす Lie 環。`stab_iff_block` で so(4) ⊕ so(6) の形
    * `finrank_so10`、`finrank_stab`：次元は 45 と 6 + 15 = 21
    * `stabEquiv`：stab ≅ su(4) ⊕ su(2) ⊕ su(2)（実 Lie 環の同型）
-/
import CFT.Unification.PatiSalamLieEquiv
import CFT.Unification.BlockOrthogonalEquivariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace CFT.EllipsoidSymmetry -- VII.8（SO(10) → Pati–Salam、一世代の電荷）

open Matrix CFT CFT.BlockOrthogonal CFT.PatiSalamLie CFT.Ellipsoid54

section Sphere

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 単位球面 -/
abbrev Sph (ι : Type*) [Fintype ι] : Type _ := {x : ι → ℝ // x ⬝ᵥ x = 1}

/-- 大円の距離 -/
noncomputable def gdist (x y : Sph ι) : ℝ := Real.arccos (x.1 ⬝ᵥ y.1)

theorem mulVec_e (M : Matrix ι ι ℝ) (k l : ι) : (M *ᵥ Pi.single l 1) k = M k l := by
  rw [Matrix.mulVec_single]
  exact mul_one _

theorem e_unit (l : ι) : (Pi.single l 1 : ι → ℝ) ⬝ᵥ Pi.single l 1 = 1 := by
  rw [dotProduct_single, Pi.single_eq_same, mul_one]

theorem orth_dot {O : Matrix ι ι ℝ} (hO : O ∈ Matrix.orthogonalGroup ι ℝ) (x y : ι → ℝ) :
    (O *ᵥ x) ⬝ᵥ (O *ᵥ y) = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    orth_transpose_mul hO, Matrix.one_mulVec]

theorem unit_dot_le {x y : ι → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    -1 ≤ x ⬝ᵥ y ∧ x ⬝ᵥ y ≤ 1 := by
  have h1 : 0 ≤ (x + y) ⬝ᵥ (x + y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 ≤ (x - y) ⬝ᵥ (x - y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc : y ⬝ᵥ x = x ⬝ᵥ y := dotProduct_comm _ _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, hx, hy, hc] at h1 h2
  constructor <;> linarith

/-- 球面の等長写像は直交行列に限る：f が大円の距離を保つ ⇔ f(x) = O x（O は直交行列でただ一つ）。 -/
theorem sphere_isometry_iff (f : Sph ι → Sph ι) :
    (∀ x y, gdist (f x) (f y) = gdist x y) ↔
      ∃! O : Matrix ι ι ℝ, O ∈ Matrix.orthogonalGroup ι ℝ ∧ ∀ x, (f x).1 = O *ᵥ x.1 := by
  constructor
  · intro h
    have hd : ∀ x y, (f x).1 ⬝ᵥ (f y).1 = x.1 ⬝ᵥ y.1 := fun x y => by
      obtain ⟨a1, a2⟩ := unit_dot_le (f x).2 (f y).2
      obtain ⟨b1, b2⟩ := unit_dot_le x.2 y.2
      exact (Real.arccos_inj a1 a2 b1 b2).1 (h x y)
    let O : Matrix ι ι ℝ := Matrix.of fun k l => (f ⟨Pi.single l 1, e_unit l⟩).1 k
    have hOO : Oᵀ * O = 1 := by
      ext k l
      have h1 := hd ⟨Pi.single k 1, e_unit k⟩ ⟨Pi.single l 1, e_unit l⟩
      have h2 : (Oᵀ * O) k l = (f ⟨Pi.single k 1, e_unit k⟩).1 ⬝ᵥ (f ⟨Pi.single l 1, e_unit l⟩).1 :=
        rfl
      rw [h2, h1, dotProduct_single, mul_one, Matrix.one_apply]
      show (Pi.single k 1 : ι → ℝ) l = _
      rw [Pi.single_apply]
      by_cases hkl : k = l
      · rw [if_pos hkl, if_pos hkl.symm]
      · rw [if_neg hkl, if_neg (Ne.symm hkl)]
    have hO : O ∈ Matrix.orthogonalGroup ι ℝ := orth_iff_transpose_mul.2 hOO
    refine ⟨O, ⟨hO, fun x => ?_⟩, ?_⟩
    · have h3 : Oᵀ *ᵥ (f x).1 = x.1 := by
        funext l
        have h1 := hd ⟨Pi.single l 1, e_unit l⟩ x
        have h2 : (Oᵀ *ᵥ (f x).1) l = (f ⟨Pi.single l 1, e_unit l⟩).1 ⬝ᵥ (f x).1 := rfl
        rw [h2, h1, dotProduct_comm, dotProduct_single, mul_one]
      calc (f x).1 = (1 : Matrix ι ι ℝ) *ᵥ (f x).1 := (Matrix.one_mulVec _).symm
        _ = O *ᵥ (Oᵀ *ᵥ (f x).1) := by rw [Matrix.mulVec_mulVec, orth_mul_transpose hO]
        _ = O *ᵥ x.1 := by rw [h3]
    · rintro O' ⟨_, hO'⟩
      ext k l
      have h1 := congrFun (hO' ⟨Pi.single l 1, e_unit l⟩) k
      rw [mulVec_e] at h1
      exact h1.symm
  · rintro ⟨O, ⟨hO, hf⟩, _⟩ x y
    unfold gdist
    rw [hf, hf, orth_dot hO]

end Sphere

/-- R¹⁰ = R⁴ ⊕ R⁶ の添字 -/
abbrev V : Type := Fin 4 ⊕ Fin 6

/-- 楕円体変形 D = diag(ρ, ρ, ρ, ρ, 1, …, 1) -/
noncomputable def D (ρ : ℝ) : Matrix V V ℝ := ellipsoidDeform (α := Fin 4) (β := Fin 6) ρ

/-- 楕円体 Σ_{R⁴} x_i²/ρ² + Σ_{R⁶} x_j² = 1 -/
def ellipsoid (ρ : ℝ) : Set (V → ℝ) :=
  {x | (∑ i, x (Sum.inl i) ^ 2) / ρ ^ 2 + ∑ j, x (Sum.inr j) ^ 2 = 1}

theorem D_mulVec (ρ : ℝ) (x : V → ℝ) :
    D ρ *ᵥ x = Sum.elim (fun i => ρ * x (Sum.inl i)) (fun j => x (Sum.inr j)) := by
  funext k
  rw [D, ellipsoidDeform_eq_diagonal, Matrix.mulVec_diagonal]
  rcases k with k | k
  · rfl
  · exact one_mul _

theorem dot_self (x : V → ℝ) :
    x ⬝ᵥ x = ∑ i, x (Sum.inl i) ^ 2 + ∑ j, x (Sum.inr j) ^ 2 := by
  show ∑ k, x k * x k = _
  rw [Fintype.sum_sum_type]
  simp only [sq]

theorem D_mem_iff {ρ : ℝ} (hρ : ρ ≠ 0) (y : V → ℝ) : D ρ *ᵥ y ∈ ellipsoid ρ ↔ y ⬝ᵥ y = 1 := by
  rw [dot_self, D_mulVec]
  show (∑ i, (ρ * y (Sum.inl i)) ^ 2) / ρ ^ 2 + ∑ j, y (Sum.inr j) ^ 2 = 1 ↔ _
  have h : (∑ i, (ρ * y (Sum.inl i)) ^ 2) / ρ ^ 2 = ∑ i, y (Sum.inl i) ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
    field_simp
  rw [h]

theorem D_surj {ρ : ℝ} (hρ : ρ ≠ 0) (x : V → ℝ) : ∃ y, D ρ *ᵥ y = x := by
  refine ⟨Sum.elim (fun i => ρ⁻¹ * x (Sum.inl i)) (fun j => x (Sum.inr j)), ?_⟩
  rw [D_mulVec]
  funext k
  rcases k with k | k
  · show ρ * (ρ⁻¹ * x (Sum.inl k)) = x (Sum.inl k)
    rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  · rfl

/-- 楕円体は S⁹ の D による像。 -/
theorem ellipsoid_eq_image {ρ : ℝ} (hρ : ρ ≠ 0) :
    ellipsoid ρ = (fun y => D ρ *ᵥ y) '' {y | y ⬝ᵥ y = 1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := D_surj hρ x
    exact ⟨y, (D_mem_iff hρ y).1 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (D_mem_iff hρ y).2 hy

/-- 楕円体の二次形式の重み -/
noncomputable def wt (ρ : ℝ) : V → ℝ := Sum.elim (fun _ => 1 / ρ ^ 2) (fun _ => 1)

/-- 楕円体の双線形形式 -/
noncomputable def bf (ρ : ℝ) (x y : V → ℝ) : ℝ := ∑ k, wt ρ k * x k * y k

theorem mem_ellipsoid_iff (ρ : ℝ) (x : V → ℝ) : x ∈ ellipsoid ρ ↔ bf ρ x x = 1 := by
  have h : bf ρ x x = (∑ i, x (Sum.inl i) ^ 2) / ρ ^ 2 + ∑ j, x (Sum.inr j) ^ 2 := by
    have a1 : ∑ i : Fin 4, wt ρ (Sum.inl i) * x (Sum.inl i) * x (Sum.inl i)
        = (∑ i, x (Sum.inl i) ^ 2) / ρ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      show 1 / ρ ^ 2 * x (Sum.inl i) * x (Sum.inl i) = _
      ring
    have a2 : ∑ i : Fin 6, wt ρ (Sum.inr i) * x (Sum.inr i) * x (Sum.inr i)
        = ∑ i, x (Sum.inr i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      show 1 * x (Sum.inr i) * x (Sum.inr i) = _
      ring
    rw [bf, Fintype.sum_sum_type, a1, a2]
  rw [h]
  rfl

theorem bf_add (ρ : ℝ) (x y : V → ℝ) :
    bf ρ (x + y) (x + y) = bf ρ x x + 2 * bf ρ x y + bf ρ y y := by
  simp only [bf, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem bf_smul (ρ c : ℝ) (x : V → ℝ) : bf ρ (c • x) (c • x) = c ^ 2 * bf ρ x x := by
  simp only [bf, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem wt_pos {ρ : ℝ} (hρ : 0 < ρ) (k : V) : 0 < wt ρ k := by
  rcases k with k | k
  · show 0 < 1 / ρ ^ 2
    positivity
  · exact one_pos

theorem bf_nonneg {ρ : ℝ} (hρ : 0 < ρ) (x : V → ℝ) : 0 ≤ bf ρ x x :=
  Finset.sum_nonneg fun k _ => by
    have := (wt_pos hρ k).le
    rw [mul_assoc]
    exact mul_nonneg this (mul_self_nonneg _)

theorem bf_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : V → ℝ} (h : bf ρ x x = 0) : x = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
    rw [mul_assoc]
    exact mul_nonneg (wt_pos hρ k).le (mul_self_nonneg _))).1 h
  funext k
  have h2 := h1 k (Finset.mem_univ k)
  rw [mul_assoc] at h2
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (wt_pos hρ k).ne')

/-- 楕円体を保つ直交行列は D と可換で、逆も成り立つ。 -/
theorem ellipsoid_symmetry_iff {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) {O : Matrix V V ℝ}
    (hO : O ∈ Matrix.orthogonalGroup V ℝ) :
    (∀ x ∈ ellipsoid ρ, O *ᵥ x ∈ ellipsoid ρ) ↔ O * D ρ = D ρ * O := by
  constructor
  · intro h
    have hq : ∀ x, bf ρ (O *ᵥ x) (O *ᵥ x) = bf ρ x x := by
      intro x
      by_cases h0 : bf ρ x x = 0
      · rw [bf_eq_zero hρ h0, Matrix.mulVec_zero]
      · have hp : 0 < bf ρ x x := lt_of_le_of_ne (bf_nonneg hρ x) (Ne.symm h0)
        have hs : (Real.sqrt (bf ρ x x))⁻¹ ^ 2 = (bf ρ x x)⁻¹ := by
          rw [inv_pow, Real.sq_sqrt hp.le]
        have h1 : (Real.sqrt (bf ρ x x))⁻¹ • x ∈ ellipsoid ρ := by
          rw [mem_ellipsoid_iff, bf_smul, hs, inv_mul_cancel₀ h0]
        have h2 := h _ h1
        rw [Matrix.mulVec_smul, mem_ellipsoid_iff, bf_smul, hs] at h2
        field_simp at h2
        linarith
    have hb : ∀ x y, bf ρ (O *ᵥ x) (O *ᵥ y) = bf ρ x y := by
      intro x y
      have h1 := hq (x + y)
      rw [Matrix.mulVec_add, bf_add, bf_add, hq x, hq y] at h1
      linarith
    have he : ∀ k l, wt ρ k * O k l = wt ρ l * O k l := by
      intro k l
      have h1 := hb (Pi.single l 1) (Oᵀ *ᵥ Pi.single k 1)
      rw [Matrix.mulVec_mulVec, orth_mul_transpose hO, Matrix.one_mulVec] at h1
      have h2 : bf ρ (O *ᵥ Pi.single l 1) (Pi.single k 1) = wt ρ k * O k l := by
        rw [bf, Finset.sum_eq_single k, mulVec_e, Pi.single_eq_same, mul_one]
        · intro b _ hb'
          rw [Pi.single_eq_of_ne hb', mul_zero]
        · intro h'
          exact absurd (Finset.mem_univ k) h'
      have h3 : bf ρ (Pi.single l 1) (Oᵀ *ᵥ Pi.single k 1) = wt ρ l * O k l := by
        rw [bf, Finset.sum_eq_single l, mulVec_e, Pi.single_eq_same, mul_one,
          Matrix.transpose_apply]
        · intro b _ hb'
          rw [Pi.single_eq_of_ne hb', mul_zero, zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ l) h'
      rw [← h2, ← h3, h1]
    have hw : (1 / ρ ^ 2 : ℝ) ≠ 1 := by
      intro h1
      rw [div_eq_iff (by positivity), one_mul] at h1
      have h2 : (ρ - 1) * (ρ + 1) = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact hρ1 (by linarith)
      · linarith
    refine (commute_ellipsoidDeform_iff_cross_zero hρ1 O).2 ⟨?_, ?_⟩
    · ext i j
      show O (Sum.inl i) (Sum.inr j) = 0
      have h1 : 1 / ρ ^ 2 * O (Sum.inl i) (Sum.inr j) = 1 * O (Sum.inl i) (Sum.inr j) :=
        he (Sum.inl i) (Sum.inr j)
      have h2 : (1 / ρ ^ 2 - 1) * O (Sum.inl i) (Sum.inr j) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hw)
    · ext i j
      show O (Sum.inr i) (Sum.inl j) = 0
      have h1 : 1 * O (Sum.inr i) (Sum.inl j) = 1 / ρ ^ 2 * O (Sum.inr i) (Sum.inl j) :=
        he (Sum.inr i) (Sum.inl j)
      have h2 : (1 / ρ ^ 2 - 1) * O (Sum.inr i) (Sum.inl j) = 0 := by linear_combination -h1
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hw)
  · intro h x hx
    obtain ⟨y, rfl⟩ := D_surj hρ.ne' x
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, D_mem_iff hρ.ne', orth_dot hO]
    exact (D_mem_iff hρ.ne' y).1 hx

/-- O(10) の中の楕円体の対称性は O(4) × O(6)。 -/
theorem ellipsoid_symmetry_O {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (O : Matrix V V ℝ) :
    (O ∈ Matrix.orthogonalGroup V ℝ ∧ ∀ x ∈ ellipsoid ρ, O *ᵥ x ∈ ellipsoid ρ) ↔
      ∃ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ B ∈ Matrix.orthogonalGroup (Fin 6) ℝ,
        O = blockDiag A B := by
  have h := Set.ext_iff.1 (orth_centralizer_eq (α := Fin 4) (β := Fin 6) hρ1) O
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨hO, hE⟩
    exact ⟨hO, (ellipsoid_symmetry_iff hρ hρ1 hO).1 hE⟩
  · rintro ⟨hO, hE⟩
    exact ⟨hO, (ellipsoid_symmetry_iff hρ hρ1 hO).2 hE⟩

theorem orth_det {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A ∈ Matrix.orthogonalGroup n ℝ) : A.det = 1 ∨ A.det = -1 := by
  have h1 := congrArg Matrix.det (orth_transpose_mul hA)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact mul_self_eq_one_iff.1 h1

/-- ブロック対角行列の行列式。大きいほうの添字 ι は m ⊕ n と同一視できる任意の型で、
有限性と等号判定の証拠を ι のものだけで述べる。 -/
theorem det_block {ι m n : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ⊕ n ≃ ι) (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (O : Matrix ι ι ℝ) (hO : ∀ i j, O (e i) (e j) = Matrix.fromBlocks A 0 0 B i j) :
    O.det = A.det * B.det := by
  have h1 : O.submatrix e e = Matrix.fromBlocks A 0 0 B := Matrix.ext hO
  rw [← Matrix.det_submatrix_equiv_self e O, h1, Matrix.det_fromBlocks_zero₂₁]

/-- SO(10) の中の楕円体の対称性は S(O(4) × O(6))：行列式の組は (1, 1) と (−1, −1)。 -/
theorem ellipsoid_symmetry_SO {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (O : Matrix V V ℝ) :
    (O ∈ Matrix.specialOrthogonalGroup V ℝ ∧ ∀ x ∈ ellipsoid ρ, O *ᵥ x ∈ ellipsoid ρ) ↔
      ∃ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∃ B ∈ Matrix.orthogonalGroup (Fin 6) ℝ,
        ((A.det = 1 ∧ B.det = 1) ∨ (A.det = -1 ∧ B.det = -1)) ∧
          O = BlockOrthogonal.blockDiag A B := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rintro ⟨⟨hO, hd⟩, hE⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := (ellipsoid_symmetry_O hρ hρ1 O).1 ⟨hO, hE⟩
    have hdet : O.det = A.det * B.det :=
      det_block (ι := V) (m := Fin 4) (n := Fin 6) (Equiv.refl V) A B O
        fun i j => congrFun (congrFun hAB i) j
    rw [hdet] at hd
    refine ⟨A, hA, B, hB, ?_, hAB⟩
    rcases orth_det hA with h1 | h1
    · left
      rw [h1, one_mul] at hd
      exact ⟨h1, hd⟩
    · right
      rw [h1] at hd
      exact ⟨h1, by linarith⟩
  · rintro ⟨A, hA, B, hB, hd, hAB⟩
    have h := (ellipsoid_symmetry_O hρ hρ1 O).2 ⟨A, hA, B, hB, hAB⟩
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    have hdet : O.det = A.det * B.det :=
      det_block (ι := V) (m := Fin 4) (n := Fin 6) (Equiv.refl V) A B O
        fun i j => congrFun (congrFun hAB i) j
    rw [hdet]
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, one_mul]
    · rw [h1, h2, neg_mul_neg, one_mul]

/-! ### Lie 環の段 -/

/-- 楕円体の対称性の Lie 環：so(10) の中で D と可換な元 -/
noncomputable def stab (ρ : ℝ) : LieSubalgebra ℝ (Matrix V V ℝ) where
  carrier := {X | Xᵀ = -X ∧ X * D ρ = D ρ * X}
  add_mem' := by
    rintro X Y ⟨hX, cX⟩ ⟨hY, cY⟩
    exact ⟨by rw [Matrix.transpose_add, hX, hY, neg_add], by rw [add_mul, mul_add, cX, cY]⟩
  zero_mem' := ⟨by rw [Matrix.transpose_zero, neg_zero], by rw [zero_mul, mul_zero]⟩
  smul_mem' := by
    rintro c X ⟨hX, cX⟩
    exact ⟨by rw [Matrix.transpose_smul, hX, smul_neg], by rw [smul_mul_assoc, mul_smul_comm, cX]⟩
  lie_mem' := by
    rintro X Y ⟨hX, cX⟩ ⟨hY, cY⟩
    refine ⟨?_, ?_⟩
    · rw [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX, hY,
        neg_mul_neg, neg_mul_neg, neg_sub]
    · have h1 : X * Y * D ρ = D ρ * (X * Y) := by rw [mul_assoc, cY, ← mul_assoc, cX, mul_assoc]
      have h2 : Y * X * D ρ = D ρ * (Y * X) := by rw [mul_assoc, cX, ← mul_assoc, cY, mul_assoc]
      rw [Ring.lie_def, sub_mul, mul_sub, h1, h2]

theorem mem_stab (ρ : ℝ) (X : Matrix V V ℝ) : X ∈ stab ρ ↔ Xᵀ = -X ∧ X * D ρ = D ρ * X := Iff.rfl

theorem blockDiag_mem_stab (ρ : ℝ) {P : Matrix (Fin 4) (Fin 4) ℝ} {M : Matrix (Fin 6) (Fin 6) ℝ}
    (hP : Pᵀ = -P) (hM : Mᵀ = -M) : blockDiag P M ∈ stab ρ := by
  refine ⟨?_, blockDiag_commute_ellipsoidDeform ρ P M⟩
  rw [BlockOrthogonal.blockDiag_transpose, hP, hM, BlockOrthogonal.blockDiag,
    BlockOrthogonal.blockDiag, Matrix.fromBlocks_neg, neg_zero, neg_zero]

theorem stab_block {ρ : ℝ} (hρ1 : ρ ≠ 1) {X : Matrix V V ℝ} (hX : X ∈ stab ρ) :
    X = blockDiag X.toBlocks₁₁ X.toBlocks₂₂ := by
  obtain ⟨h12, h21⟩ := (commute_ellipsoidDeform_iff_cross_zero hρ1 X).1 hX.2
  exact eq_blockDiag_of_cross_zero h12 h21

theorem stab_skew₁₁ {ρ : ℝ} {X : Matrix V V ℝ} (hX : X ∈ stab ρ) :
    (X.toBlocks₁₁)ᵀ = -X.toBlocks₁₁ := by
  ext i j
  exact congrFun (congrFun hX.1 (Sum.inl i)) (Sum.inl j)

theorem stab_skew₂₂ {ρ : ℝ} {X : Matrix V V ℝ} (hX : X ∈ stab ρ) :
    (X.toBlocks₂₂)ᵀ = -X.toBlocks₂₂ := by
  ext i j
  exact congrFun (congrFun hX.1 (Sum.inr i)) (Sum.inr j)

/-- 楕円体の対称性の Lie 環は so(4) ⊕ so(6)（ブロック対角）。 -/
theorem stab_iff_block {ρ : ℝ} (hρ1 : ρ ≠ 1) (X : Matrix V V ℝ) :
    X ∈ stab ρ ↔ ∃ P ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ,
      ∃ M ∈ LieAlgebra.Orthogonal.so (Fin 6) ℝ, X = blockDiag P M := by
  constructor
  · intro hX
    exact ⟨_, (LieAlgebra.Orthogonal.mem_so _ _ _).2 (stab_skew₁₁ hX), _,
      (LieAlgebra.Orthogonal.mem_so _ _ _).2 (stab_skew₂₂ hX), stab_block hρ1 hX⟩
  · rintro ⟨P, hP, M, hM, rfl⟩
    exact blockDiag_mem_stab ρ ((LieAlgebra.Orthogonal.mem_so _ _ _).1 hP)
      ((LieAlgebra.Orthogonal.mem_so _ _ _).1 hM)

/-! ### 次元 -/

/-- 反対称化 A ↦ A − Aᵀ -/
def skewMap (ι : Type*) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun A := A - Aᵀ
  map_add' A B := by
    show A + B - (A + B)ᵀ = (A - Aᵀ) + (B - Bᵀ)
    rw [Matrix.transpose_add]
    abel
  map_smul' c A := by
    show c • A - (c • A)ᵀ = c • (A - Aᵀ)
    rw [Matrix.transpose_smul, smul_sub]

/-- so(n) の次元 + 対称行列の次元 = n²。 -/
theorem finrank_so_add (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Module.finrank ℝ (LieAlgebra.Orthogonal.so ι ℝ) + (Fintype.card ι + 1).choose 2
      = Fintype.card ι * Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (skewMap ι)
  have hk : LinearMap.ker (skewMap ι) = symmSubmodule ι := by
    ext A
    rw [LinearMap.mem_ker]
    show A - Aᵀ = 0 ↔ Aᵀ = A
    rw [sub_eq_zero, eq_comm]
  have hr : LinearMap.range (skewMap ι) = (LieAlgebra.Orthogonal.so ι ℝ).toSubmodule := by
    ext A
    rw [LinearMap.mem_range, LieSubalgebra.mem_toSubmodule, LieAlgebra.Orthogonal.mem_so]
    constructor
    · rintro ⟨B, rfl⟩
      show (B - Bᵀ)ᵀ = -(B - Bᵀ)
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    · intro hA
      refine ⟨(1 / 2 : ℝ) • A, ?_⟩
      show (1 / 2 : ℝ) • A - ((1 / 2 : ℝ) • A)ᵀ = A
      rw [Matrix.transpose_smul, hA]
      module
  rw [hk, hr, finrank_symmSubmodule, Module.finrank_matrix, Module.finrank_self, mul_one] at h
  exact h

theorem finrank_so10 : Module.finrank ℝ (LieAlgebra.Orthogonal.so V ℝ) = 45 := by
  have h := finrank_so_add V
  have hc : Fintype.card V = 10 := by decide
  have h2 : (10 + 1).choose 2 = 55 := by decide
  rw [hc, h2] at h
  omega

theorem finrank_so6 : Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin 6) ℝ) = 15 := by
  have h := finrank_so_add (Fin 6)
  have h2 : (6 + 1).choose 2 = 21 := by decide
  rw [Fintype.card_fin, h2] at h
  omega

theorem finrank_so4 : Module.finrank ℝ (LieAlgebra.Orthogonal.so (Fin 4) ℝ) = 6 := by
  have h := finrank_so_add (Fin 4)
  have h2 : (4 + 1).choose 2 = 10 := by decide
  rw [Fintype.card_fin, h2] at h
  omega

/-- ブロックへの線形同型 stab ≃ so(4) × so(6) -/
noncomputable def stabBlocks {ρ : ℝ} (hρ1 : ρ ≠ 1) :
    stab ρ ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 4) ℝ × LieAlgebra.Orthogonal.so (Fin 6) ℝ where
  toFun X := (⟨X.1.toBlocks₁₁, (LieAlgebra.Orthogonal.mem_so _ _ _).2 (stab_skew₁₁ X.2)⟩,
    ⟨X.1.toBlocks₂₂, (LieAlgebra.Orthogonal.mem_so _ _ _).2 (stab_skew₂₂ X.2)⟩)
  map_add' X Y := rfl
  map_smul' c X := rfl
  invFun p := ⟨blockDiag p.1.1 p.2.1, blockDiag_mem_stab ρ (so_iff p.1) (so_iff p.2)⟩
  left_inv X := Subtype.ext (stab_block hρ1 X.2).symm
  right_inv p := rfl

/-- 楕円体の対称性の Lie 環の次元は 6 + 15 = 21。 -/
theorem finrank_stab {ρ : ℝ} (hρ1 : ρ ≠ 1) : Module.finrank ℝ (stab ρ) = 21 := by
  rw [(stabBlocks hρ1).finrank_eq, Module.finrank_prod, finrank_so4, finrank_so6]

/-! ### Pati–Salam の Lie 環 -/

/-- su(4) ⊕ su(2)_L ⊕ su(2)_R（行列の三つ組のなす実 Lie 環） -/
def patiSalam : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ ×
    (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) where
  carrier := {p | p.1 ∈ su 4 ∧ p.2.1 ∈ su 2 ∧ p.2.2 ∈ su 2}
  add_mem' h k := ⟨(su 4).add_mem h.1 k.1, (su 2).add_mem h.2.1 k.2.1, (su 2).add_mem h.2.2 k.2.2⟩
  zero_mem' := ⟨(su 4).zero_mem, (su 2).zero_mem, (su 2).zero_mem⟩
  smul_mem' c _ h := ⟨(su 4).smul_mem c h.1, (su 2).smul_mem c h.2.1, (su 2).smul_mem c h.2.2⟩
  lie_mem' h k := ⟨(su 4).lie_mem h.1 k.1, (su 2).lie_mem h.2.1 k.2.1, (su 2).lie_mem h.2.2 k.2.2⟩

theorem toBlocks₁₁_blockDiag (P : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) :
    (blockDiag P M).toBlocks₁₁ = P := rfl

theorem toBlocks₂₂_blockDiag (P : Matrix (Fin 4) (Fin 4) ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) :
    (blockDiag P M).toBlocks₂₂ = M := rfl

theorem lie_blocks {ρ : ℝ} (hρ1 : ρ ≠ 1) {X Y : Matrix V V ℝ} (hX : X ∈ stab ρ) (hY : Y ∈ stab ρ) :
    (X * Y - Y * X).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ - Y.toBlocks₁₁ * X.toBlocks₁₁ ∧
      (X * Y - Y * X).toBlocks₂₂ = X.toBlocks₂₂ * Y.toBlocks₂₂ - Y.toBlocks₂₂ * X.toBlocks₂₂ := by
  have h : X * Y - Y * X = blockDiag (X.toBlocks₁₁ * Y.toBlocks₁₁ - Y.toBlocks₁₁ * X.toBlocks₁₁)
      (X.toBlocks₂₂ * Y.toBlocks₂₂ - Y.toBlocks₂₂ * X.toBlocks₂₂) := by
    conv_lhs => rw [stab_block hρ1 hX, stab_block hρ1 hY, blockDiag_mul, blockDiag_mul]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact sub_zero _
    · exact sub_zero _
    · rfl
  rw [h]
  exact ⟨rfl, rfl⟩

/-- 楕円体の対称性の Lie 環 ≅ su(4) ⊕ su(2)_L ⊕ su(2)_R（実 Lie 環の同型）。 -/
noncomputable def stabEquiv {ρ : ℝ} (hρ1 : ρ ≠ 1) : stab ρ ≃ₗ⁅ℝ⁆ patiSalam where
  toFun X := ⟨(f6 X.1.toBlocks₂₂, (fL X.1.toBlocks₁₁, fR X.1.toBlocks₁₁)),
    ⟨f6_mem _, fL_mem _, fR_mem _⟩⟩
  map_add' X Y := Subtype.ext (Prod.ext (f6_add _ _) (Prod.ext (fL_add _ _) (fR_add _ _)))
  map_smul' c X := Subtype.ext (Prod.ext (f6_smul c _) (Prod.ext (fL_smul c _) (fR_smul c _)))
  map_lie' := by
    intro X Y
    obtain ⟨h1, h2⟩ := lie_blocks hρ1 X.2 Y.2
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact (congrArg f6 h2).trans (f6_lie (stab_skew₂₂ X.2) (stab_skew₂₂ Y.2))
    · exact (congrArg fL h1).trans (fL_lie (stab_skew₁₁ X.2) (stab_skew₁₁ Y.2))
    · exact (congrArg fR h1).trans (fR_lie (stab_skew₁₁ X.2) (stab_skew₁₁ Y.2))
  invFun p := ⟨blockDiag (g4 p.1.2.1 p.1.2.2) (g6 p.1.1),
    blockDiag_mem_stab ρ (g4_skew _ _) (g6_skew _)⟩
  left_inv X := by
    apply Subtype.ext
    show blockDiag (g4 (fL X.1.toBlocks₁₁) (fR X.1.toBlocks₁₁)) (g6 (f6 X.1.toBlocks₂₂)) = X.1
    rw [g4_fLR (stab_skew₁₁ X.2), g6_f6 (stab_skew₂₂ X.2)]
    exact (stab_block hρ1 X.2).symm
  right_inv p := Subtype.ext (Prod.ext (f6_g6 p.2.1)
    (Prod.ext (fL_g4 p.2.2.1 p.2.2.2) (fR_g4 p.2.2.1 p.2.2.2)))

theorem stabEquiv_apply {ρ : ℝ} (hρ1 : ρ ≠ 1) (X : stab ρ) :
    (stabEquiv hρ1 X).1 = (f6 X.1.toBlocks₂₂, (fL X.1.toBlocks₁₁, fR X.1.toBlocks₁₁)) := rfl

end CFT.EllipsoidSymmetry
