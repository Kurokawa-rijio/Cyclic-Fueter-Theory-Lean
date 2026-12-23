/-
  直交群の表現の既約性、ブロック分解に対する Schur 型の結論、
  対角 SU(2) の随伴への等変射影。

  証明の核は符号反転・置換・平面反射という具体的な直交行列である。
  符号反転との差は座標・行・列を分離し、置換は分離した成分を任意の
  位置へ移す。これにより標準表現、長方形ブロック A X Bᵀ、
  対称トレースレス表現、反対称表現の不変部分空間が 0 か全体である
  ことが従う。対称トレースレス表現では、非対角成分の分離に加えて
  45 度の平面反射が非対角対 Eᵢⱼ + Eⱼᵢ と対角差 Eᵢᵢ − Eⱼⱼ を
  互いに移すことを使う。

  54 = 9 + 24 + 20 + 1 のブロック作用については、各ブロックの
  既約性と、中心の符号 (−1, 1) が 24 のブロックだけを反転させる
  ことから、不変部分空間がブロックの和であることを導く。
  ここで直交群は O(4) × O(6) であり、SO(4) × SO(6) への制限や
  SO(4) ≅ SU(2) × SU(2)、SO(6) ≅ SU(4) の同定は主張しない。
  楕円体変形の可換子がブロック対角 O(4) × O(6) 型であることは
  既存の同定を再掲する。

  対角 SU(2) の随伴 3 については、3×3 行列の反対称部分への射影を
  明示し、直交共役に対する等変性を証明する。反対称行列と ℝ³ の
  同一視のもとでこの作用が det(R) • (R v) であることの同定は、
  仮定として型に明示した条件付きの形で述べる。

  SU(2)_L × SU(2)_R の多重項の混合については、等変写像に対する
  Schur 型の結論（0 か同型か）を一般形で証明する。TT テンソルと
  ゲージ場の摂動が既約多重項に分解すること自体は入力として
  型に明示し、ここでは構成しない。
-/
import Mathlib.Tactic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Prod
import CFT.Unification.BlockOrthogonalEquivariance

namespace CFT.RepresentationIrreducibility

open Matrix CFT.Ellipsoid54 CFT.BlockOrthogonal

/-! ### 符号反転・置換行列・行列単位 -/

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- i 番目の座標だけ符号を反転させる対角直交行列。 -/
def signFlip (i : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun j => if j = i then -1 else 1)

/-- 置換 σ の置換行列。(permMat σ) a b = 1 は a = σ b のとき。 -/
def permMat (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  Matrix.of fun a b => if a = σ b then 1 else 0

/-- 行列単位 E i j。 -/
def E (i : α) (j : β) : Matrix α β ℝ :=
  Matrix.stdBasisMatrix i j 1

theorem E_apply (i : α) (j : β) (a : α) (b : β) :
    E i j a b = if a = i ∧ b = j then 1 else 0 := by
  by_cases h : a = i ∧ b = j <;> simp [E, Matrix.stdBasisMatrix, h, eq_comm]

theorem E_mul (i j k l : ι) :
    E i j * E k l = if j = k then E i l else 0 := by
  by_cases h : j = k
  · subst h
    simp [E]
  · simp [E, Matrix.StdBasisMatrix.mul_of_ne, h]

theorem signFlip_transpose (i : ι) : (signFlip i)ᵀ = signFlip i := by
  simp [signFlip, Matrix.diagonal_transpose]

theorem signFlip_orth (i : ι) :
    signFlip i ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [orth_iff_transpose_mul, signFlip_transpose]
  simp only [signFlip, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    by_cases ha : a = i <;> simp [ha]
  · rw [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

theorem one_orth : (1 : Matrix ι ι ℝ) ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [orth_iff_transpose_mul]
  simp

theorem neg_one_orth : (-1 : Matrix ι ι ℝ) ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [orth_iff_transpose_mul]
  simp

theorem permMat_orth (σ : Equiv.Perm ι) :
    permMat σ ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [orth_iff_transpose_mul]
  ext a b
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, Fintype.sum_eq_single (σ a) ?_]
    · simp [permMat]
    · intro c hc
      simp [permMat, Matrix.transpose_apply, hc]
  · rw [Matrix.one_apply_ne hab]
    apply Finset.sum_eq_zero
    intro c _
    have hσ : σ a ≠ σ b := fun h => hab (σ.injective h)
    by_cases hc : c = σ a <;> by_cases hc2 : c = σ b
    · exact absurd (σ.injective (hc.symm.trans hc2)) hab
    all_goals simp only [permMat, Matrix.transpose_apply, Matrix.of_apply, hc, hc2,
      hσ, Ne.symm hσ, if_true, if_false, mul_zero, zero_mul, one_mul, mul_one]

theorem permMat_mulVec_apply (σ : Equiv.Perm ι) (v : ι → ℝ) (a : ι) :
    (permMat σ *ᵥ v) a = v (σ.symm a) := by
  show (∑ j : ι, permMat σ a j * v j) = v (σ.symm a)
  rw [Fintype.sum_eq_single (σ.symm a) ?_]
  · simp [permMat]
  · intro c hc
    have h1 : a ≠ σ c := by
      intro h
      apply hc
      have h2 := congrArg σ.symm h
      simpa using h2.symm
    simp [permMat, h1]

theorem permMat_mul_apply (σ : Equiv.Perm ι) (X : Matrix ι β ℝ)
    (a : ι) (b : β) :
    (permMat σ * X) a b = X (σ.symm a) b := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ.symm a) ?_]
  · simp [permMat]
  · intro c hc
    have h1 : a ≠ σ c := by
      intro h
      apply hc
      have h2 := congrArg σ.symm h
      simpa using h2.symm
    simp [permMat, h1]

theorem mul_permMat_transpose_apply (X : Matrix α ι ℝ)
    (σ : Equiv.Perm ι) (a : α) (b : ι) :
    (X * (permMat σ)ᵀ) a b = X a (σ.symm b) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (σ.symm b) ?_]
  · simp [permMat, Matrix.transpose_apply]
  · intro c hc
    have h1 : b ≠ σ c := by
      intro h
      apply hc
      have h2 := congrArg σ.symm h
      simpa using h2.symm
    simp [permMat, Matrix.transpose_apply, h1]

/-- 置換共役は行列単位を移す。 -/
theorem permConj_E (σ : Equiv.Perm ι) (i j : ι) :
    permMat σ * E i j * (permMat σ)ᵀ = E (σ i) (σ j) := by
  ext a b
  rw [mul_permMat_transpose_apply, permMat_mul_apply, E_apply, E_apply]
  by_cases h : a = σ i ∧ b = σ j
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    constructor
    · have := congrArg σ h1
      simpa using this
    · have := congrArg σ h2
      simpa using this

/-- 符号反転共役の成分表示。 -/
theorem signConj_apply (k : ι) (A : Matrix ι ι ℝ) (a b : ι) :
    (signFlip k * A * (signFlip k)ᵀ) a b
      = (if a = k then -1 else 1) * (if b = k then -1 else 1) * A a b := by
  rw [signFlip_transpose]
  simp [signFlip, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

theorem signFlip_mulVec_apply (k : ι) (v : ι → ℝ) (a : ι) :
    (signFlip k *ᵥ v) a = (if a = k then -1 else 1) * v a := by
  simp [signFlip, Matrix.mulVec_diagonal]

/-! ### 標準表現の既約性 -/

/-- 直交群の標準表現は既約である。不変部分空間は 0 か全体。
符号反転との差が座標を分離し、置換がそれを任意の座標へ移す。 -/
theorem standard_irreducible (W : Submodule ℝ (ι → ℝ))
    (hW : ∀ A ∈ Matrix.orthogonalGroup ι ℝ, ∀ v ∈ W, A *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : ∀ v ∈ W, v = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [hbot v hv]
  · right
    push_neg at hbot
    obtain ⟨v, hv, hv0⟩ := hbot
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv0 (funext h)
    have hsingle_i : (Pi.single i (1 : ℝ) : ι → ℝ) ∈ W := by
      have hdiff : v - signFlip i *ᵥ v = (2 * v i) • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        funext a
        rw [Pi.sub_apply, signFlip_mulVec_apply]
        by_cases ha : a = i
        · subst ha
          simp [Pi.single_apply] <;> ring
        · simp [Pi.single_apply, ha, eq_comm]
      have hmem : (2 * v i) • (Pi.single i (1 : ℝ) : ι → ℝ) ∈ W := by
        rw [← hdiff]
        exact W.sub_mem hv (hW _ (signFlip_orth i) v hv)
      have hne : (2 * v i) ≠ 0 := mul_ne_zero two_ne_zero hi
      have := W.smul_mem (2 * v i)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    have hsingle : ∀ p : ι, (Pi.single p (1 : ℝ) : ι → ℝ) ∈ W := by
      intro p
      have h := hW _ (permMat_orth (Equiv.swap i p)) _ hsingle_i
      have heq : permMat (Equiv.swap i p) *ᵥ (Pi.single i (1 : ℝ) : ι → ℝ)
          = (Pi.single p (1 : ℝ) : ι → ℝ) := by
        funext a
        rw [permMat_mulVec_apply]
        by_cases ha : a = p
        · subst ha
          simp [Pi.single_apply, Equiv.symm_swap, Equiv.swap_apply_right]
        · have h1 : Equiv.swap i p a ≠ i := by
            intro hcon
            apply ha
            have h2 := congrArg (Equiv.swap i p) hcon
            simpa [Equiv.swap_apply_left] using h2
          simp [Pi.single_apply, ha, h1, Equiv.symm_swap, eq_comm]
      rwa [heq] at h
    rw [Submodule.eq_top_iff']
    intro w
    have hw : w = ∑ p : ι, w p • (Pi.single p (1 : ℝ) : ι → ℝ) := by
      funext a
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single a]
      · simp [Pi.single_apply]
      · intro p _ hp
        simp [Pi.single_apply, hp, eq_comm]
      · simp
    rw [hw]
    exact W.sum_mem fun p _ => W.smul_mem _ (hsingle p)

/-! ### 長方形ブロックの既約性 -/

/-- 長方形ブロック Matrix α β は A X Bᵀ（A ∈ O(α), B ∈ O(β)）の
作用で既約である。左の符号反転が行を、右の符号反転が列を分離し、
置換が行列単位を任意の位置へ移す。 -/
theorem rectangular_irreducible (W : Submodule ℝ (Matrix α β ℝ))
    (hW : ∀ A ∈ Matrix.orthogonalGroup α ℝ,
      ∀ B ∈ Matrix.orthogonalGroup β ℝ,
      ∀ X ∈ W, A * X * Bᵀ ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : ∀ X ∈ W, X = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro X hX
    rw [hbot X hX]
  · right
    push_neg at hbot
    obtain ⟨X, hX, hX0⟩ := hbot
    obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hX0 (Matrix.ext h)
    have hEij : E i j ∈ W := by
      set Y := X - signFlip i * X * (1 : Matrix β β ℝ)ᵀ with hY
      have hYmem : Y ∈ W :=
        W.sub_mem hX (hW _ (signFlip_orth i) _ one_orth X hX)
      set Z := Y - (1 : Matrix α α ℝ) * Y * (signFlip j)ᵀ with hZ
      have hZmem : Z ∈ W :=
        W.sub_mem hYmem (hW _ one_orth _ (signFlip_orth j) Y hYmem)
      have hZeq : Z = (4 * X i j) • E i j := by
        ext a b
        have hYab : Y a b = X a b - (if a = i then -1 else 1) * X a b := by
          simp [hY, signFlip, Matrix.diagonal_mul]
        have hZab : Z a b
            = Y a b - (if b = j then -1 else 1) * Y a b := by
          simp [hZ, signFlip_transpose, signFlip, Matrix.mul_diagonal,
            mul_comm]
        rw [hZab, hYab]
        by_cases ha : a = i <;> by_cases hb : b = j
        · subst ha; subst hb
          simp [E_apply] <;> ring
        · subst ha
          simp [E_apply, hb]
        · subst hb
          simp [E_apply, ha]
        · simp [E_apply, ha, hb]
      rw [hZeq] at hZmem
      have hne : (4 * X i j) ≠ 0 := mul_ne_zero (by norm_num) hij
      have := W.smul_mem (4 * X i j)⁻¹ hZmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    have hE : ∀ p : α, ∀ q : β, E p q ∈ W := by
      intro p q
      have h := hW _ (permMat_orth (Equiv.swap i p))
        _ (permMat_orth (Equiv.swap j q)) _ hEij
      have heq : permMat (Equiv.swap i p) * E i j
            * (permMat (Equiv.swap j q))ᵀ = E p q := by
        ext a b
        rw [mul_permMat_transpose_apply, permMat_mul_apply, E_apply, E_apply]
        by_cases hcon : a = p ∧ b = q
        · obtain ⟨rfl, rfl⟩ := hcon
          simp [Equiv.swap_apply_right]
        · rw [if_neg hcon, if_neg]
          rintro ⟨h1, h2⟩
          apply hcon
          constructor
          · have h3 := congrArg (Equiv.swap i p) h1
            simpa [Equiv.swap_apply_right] using h3
          · have h3 := congrArg (Equiv.swap j q) h2
            simpa [Equiv.swap_apply_right] using h3
      rwa [heq] at h
    rw [Submodule.eq_top_iff']
    intro M
    rw [Matrix.matrix_eq_sum_stdBasisMatrix M]
    apply W.sum_mem
    intro p _
    apply W.sum_mem
    intro q _
    have heq : Matrix.stdBasisMatrix p q (M p q) = M p q • E p q := by
      simp [E, Matrix.smul_stdBasisMatrix, smul_eq_mul]
    rw [heq]
    exact W.smul_mem _ (hE p q)

/-! ### 対の生成元と符号反転による分離 -/

/-- 対称な非対角対 E i j + E j i。 -/
def pairSym (i j : ι) : Matrix ι ι ℝ := E i j + E j i

/-- 反対称な非対角対 E i j − E j i。 -/
def pairSkew (i j : ι) : Matrix ι ι ℝ := E i j - E j i

/-- 対角差 E i i − E j j。 -/
def diagDiff (i j : ι) : Matrix ι ι ℝ := E i i - E j j

theorem pairSym_apply (i j a b : ι) :
    pairSym i j a b
      = (if a = i ∧ b = j then 1 else 0)
        + (if a = j ∧ b = i then 1 else 0) := by
  simp [pairSym, E_apply, Matrix.add_apply]

theorem pairSkew_apply (i j a b : ι) :
    pairSkew i j a b
      = (if a = i ∧ b = j then 1 else 0)
        - (if a = j ∧ b = i then 1 else 0) := by
  simp [pairSkew, E_apply, Matrix.sub_apply]

theorem diagDiff_apply (i j a b : ι) :
    diagDiff i j a b
      = (if a = i ∧ b = i then 1 else 0)
        - (if a = j ∧ b = j then 1 else 0) := by
  simp [diagDiff, E_apply, Matrix.sub_apply]

theorem permConj_pairSym (σ : Equiv.Perm ι) (i j : ι) :
    permMat σ * pairSym i j * (permMat σ)ᵀ = pairSym (σ i) (σ j) := by
  simp only [pairSym, Matrix.mul_add, Matrix.add_mul, permConj_E]

theorem permConj_pairSkew (σ : Equiv.Perm ι) (i j : ι) :
    permMat σ * pairSkew i j * (permMat σ)ᵀ = pairSkew (σ i) (σ j) := by
  simp only [pairSkew, Matrix.mul_sub, Matrix.sub_mul, permConj_E]

theorem permConj_diagDiff (σ : Equiv.Perm ι) (i j : ι) :
    permMat σ * diagDiff i j * (permMat σ)ᵀ = diagDiff (σ i) (σ j) := by
  simp only [diagDiff, Matrix.mul_sub, Matrix.sub_mul, permConj_E]

/-- 生成元 G i j（i ≠ j）が不変部分空間に入れば、置換共役により
すべての G p q（p ≠ q）が入る。互換を二回使う。 -/
theorem generators_of_perm_invariant
    (G : ι → ι → Matrix ι ι ℝ)
    (hG : ∀ σ : Equiv.Perm ι, ∀ i j : ι,
      permMat σ * G i j * (permMat σ)ᵀ = G (σ i) (σ j))
    (W : Submodule ℝ (Matrix ι ι ℝ))
    (hW : ∀ A ∈ Matrix.orthogonalGroup ι ℝ, ∀ X ∈ W, A * X * Aᵀ ∈ W)
    {i j : ι} (hij : i ≠ j) (hmem : G i j ∈ W) :
    ∀ p q : ι, p ≠ q → G p q ∈ W := by
  intro p q hpq
  set s := Equiv.swap i p j with hs
  have hsp : s ≠ p := by
    intro hcon
    apply hij
    have h2 := congrArg (Equiv.swap i p) hcon
    simpa [hs, Equiv.swap_apply_right, Equiv.swap_apply_self] using h2.symm
  have h1 : G p s ∈ W := by
    have h := hW _ (permMat_orth (Equiv.swap i p)) _ hmem
    rw [hG] at h
    simpa [hs, Equiv.swap_apply_left] using h
  have h2 : G (Equiv.swap s q p) (Equiv.swap s q s) ∈ W := by
    have h := hW _ (permMat_orth (Equiv.swap s q)) _ h1
    rwa [hG] at h
  rwa [Equiv.swap_apply_of_ne_of_ne (Ne.symm hsp) hpq,
    Equiv.swap_apply_left] at h2

/-- 符号反転共役で不変な部分空間では、非対角成分 (i, j) を
分離できる。i の符号反転との差はちょうど一方だけが i である
成分を残し、続く j の符号反転との差の半分はちょうど一方だけが
j である成分を残すので、残るのは (i, j) と (j, i) のみである。 -/
theorem exists_isolated_of_sign_invariant
    (W : Submodule ℝ (Matrix ι ι ℝ))
    (hW : ∀ A ∈ Matrix.orthogonalGroup ι ℝ, ∀ X ∈ W, A * X * Aᵀ ∈ W)
    {A : Matrix ι ι ℝ} (hA : A ∈ W) {i j : ι} (hij : i ≠ j) :
    ∃ Z ∈ W, ∀ a b : ι,
      Z a b = if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 2 * A a b else 0 := by
  set Y := A - signFlip i * A * (signFlip i)ᵀ with hYdef
  have hYmem : Y ∈ W :=
    W.sub_mem hA (hW _ (signFlip_orth i) A hA)
  have hY : ∀ a b : ι, Y a b
      = A a b - (if a = i then -1 else 1) * (if b = i then -1 else 1) * A a b := by
    intro a b
    simp only [hYdef, Matrix.sub_apply, signConj_apply]
  refine ⟨(1 / 2 : ℝ) • (Y - signFlip j * Y * (signFlip j)ᵀ),
    W.smul_mem _ (W.sub_mem hYmem (hW _ (signFlip_orth j) Y hYmem)), ?_⟩
  intro a b
  have hentry : ((1 / 2 : ℝ) • (Y - signFlip j * Y * (signFlip j)ᵀ)) a b
      = (1 / 2 : ℝ) * (Y a b
        - (if a = j then -1 else 1) * (if b = j then -1 else 1) * Y a b) := by
    simp only [Matrix.smul_apply, Matrix.sub_apply, signConj_apply, smul_eq_mul]
  rw [hentry, hY a b]
  clear hY hYmem
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp only [hai, haj, hbi, hbj, hij, Ne.symm hij, if_true, if_false,
      and_true, true_and, and_false, false_and, or_true, true_or, or_false,
      false_or] <;> ring

/-! ### 45 度の平面反射 -/

/-- p, q の張る平面での 45 度反射。他の座標は固定する。
ブロックは (1/√2) [[1, 1], [1, −1]]。 -/
noncomputable def planeReflect (p q : ι) : Matrix ι ι ℝ :=
  1 + ((Real.sqrt 2 / 2 - 1) • E p p + (-(Real.sqrt 2 / 2) - 1) • E q q
    + (Real.sqrt 2 / 2) • E p q + (Real.sqrt 2 / 2) • E q p)

theorem planeReflect_transpose (p q : ι) (hpq : p ≠ q) :
    (planeReflect p q)ᵀ = planeReflect p q := by
  ext a b
  simp only [planeReflect, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hE : ∀ x y : ι, (E x y)ᵀ a b = E y x a b := by
    intro x y
    simp [Matrix.transpose_apply, E_apply, and_comm]
  rw [hE, hE, hE, hE]
  by_cases hap : a = p <;> by_cases haq : a = q <;>
    by_cases hbp : b = p <;> by_cases hbq : b = q <;>
    simp [E_apply, hap, haq, hbp, hbq, hpq, Ne.symm hpq] <;> ring

theorem planeReflect_mul_self (p q : ι) (hpq : p ≠ q) :
    planeReflect p q * planeReflect p q = 1 := by
  have hc : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp only [planeReflect, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm, E_mul]
  simp only [E_mul, hpq, Ne.symm hpq, eq_self_iff_true, if_true, if_false,
    smul_zero, add_zero, zero_add, smul_smul, Matrix.mul_zero,
    Matrix.zero_mul]
  linear_combination (norm := module) ((2 : ℝ) * hc) • (E p p + E q q)

theorem planeReflect_orth (p q : ι) (hpq : p ≠ q) :
    planeReflect p q ∈ Matrix.orthogonalGroup ι ℝ := by
  rw [orth_iff_transpose_mul, planeReflect_transpose p q hpq]
  exact planeReflect_mul_self p q hpq

/-- 平面反射による共役は非対角対を対角差に移す。 -/
theorem planeReflect_conj_pairSym (p q : ι) (hpq : p ≠ q) :
    planeReflect p q * pairSym p q * (planeReflect p q)ᵀ = diagDiff p q := by
  have hc : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [planeReflect_transpose p q hpq]
  simp only [planeReflect, pairSym, diagDiff, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    E_mul]
  simp only [E_mul, hpq, Ne.symm hpq, eq_self_iff_true, if_true, if_false,
    smul_zero, add_zero, zero_add, smul_smul, Matrix.mul_zero,
    Matrix.zero_mul]
  linear_combination (norm := module) ((2 : ℝ) * hc) • (E p p - E q q)

/-- 平面反射による共役は対角差を非対角対に移す。 -/
theorem planeReflect_conj_diagDiff (p q : ι) (hpq : p ≠ q) :
    planeReflect p q * diagDiff p q * (planeReflect p q)ᵀ = pairSym p q := by
  have hc : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [planeReflect_transpose p q hpq]
  simp only [planeReflect, pairSym, diagDiff, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, E_mul]
  simp only [E_mul, hpq, Ne.symm hpq, eq_self_iff_true, if_true, if_false,
    smul_zero, add_zero, zero_add, smul_smul, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_sub]
  linear_combination (norm := module) ((2 : ℝ) * hc) • (E p q + E q p)

/-! ### 生成元が張ること -/

theorem sum_pair_eq {f : ι → ι → ℝ} {a b : ι} (hab : a ≠ b)
    (hzero : ∀ p q : ι, ¬((p = a ∧ q = b) ∨ (p = b ∧ q = a)) → f p q = 0) :
    ∑ p : ι, ∑ q : ι, f p q = f a b + f b a := by
  rw [← Fintype.sum_prod_type']
  have hsub : ∑ x : ι × ι, f x.1 x.2
      = ∑ x ∈ ({(a, b), (b, a)} : Finset (ι × ι)), f x.1 x.2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x _ hx
    apply hzero
    simpa [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] using hx
  rw [hsub]
  simp [Finset.sum_insert, Finset.sum_singleton, Prod.ext_iff, hab,
    Ne.symm hab]

/-- すべての非対角対と対角差を含む部分空間は、対称トレースレス
空間全体を含む。対角部分はトレース 0 を使って対角差で書く。 -/
theorem symmTraceless_le_of_generators (W : Submodule ℝ (Matrix ι ι ℝ))
    (r : ι)
    (hpair : ∀ p q : ι, p ≠ q → pairSym p q ∈ W)
    (hdiag : ∀ p q : ι, p ≠ q → diagDiff p q ∈ W) :
    symmTracelessSubmodule ι ≤ W := by
  intro A hA
  have hsym : ∀ a b : ι, A b a = A a b := by
    intro a b
    have h := congrFun (congrFun hA.1 b) a
    simpa [Matrix.transpose_apply] using h.symm
  have htrace : ∑ p : ι, A p p = 0 := by
    have h := hA.2
    simpa [Matrix.trace, Matrix.diag_apply] using h
  have hdecomp : A
      = (∑ p : ι, ∑ q : ι,
          (if p = q then 0 else A p q / 2) • pairSym p q)
        + ∑ p : ι, A p p • diagDiff p r := by
    ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      have hfirst : (∑ p : ι, ∑ q : ι,
            (if p = q then 0 else A p q / 2) * pairSym p q a a) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        apply Finset.sum_eq_zero
        intro q _
        by_cases hpq : p = q
        · simp [hpq]
        · have h0 : pairSym p q a a = 0 := by
            have hn1 : ¬(a = p ∧ a = q) :=
              fun h => hpq (h.1.symm.trans h.2)
            have hn2 : ¬(a = q ∧ a = p) :=
              fun h => hpq (h.2.symm.trans h.1)
            simp [pairSym_apply, hn1, hn2]
          simp [h0]
      have hsecond : (∑ p : ι, A p p * diagDiff p r a a) = A a a := by
        have hterm : ∀ p : ι, A p p * diagDiff p r a a
            = (if p = a then A p p else 0)
              - (if a = r then A p p else 0) := by
          intro p
          rw [diagDiff_apply]
          simp only [and_self, eq_comm (a := a) (b := p)]
          split_ifs <;> simp <;> ring
        rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib]
        have h1 : (∑ p : ι, if p = a then A p p else 0) = A a a := by
          simp [Finset.sum_ite_eq, Finset.mem_univ]
        have h2 : (∑ p : ι, if a = r then A p p else 0) = 0 := by
          by_cases hr : a = r
          · simp [hr, htrace]
          · simp [hr]
        rw [h1, h2, sub_zero]
      rw [hfirst, hsecond, zero_add]
    · have hfirst : (∑ p : ι, ∑ q : ι,
            (if p = q then 0 else A p q / 2) * pairSym p q a b) = A a b := by
        rw [sum_pair_eq hab]
        · have h1 : (if a = b then (0:ℝ) else A a b / 2) * pairSym a b a b
              = A a b / 2 := by
            simp [hab, pairSym_apply, Ne.symm hab]
          have h2 : (if b = a then (0:ℝ) else A b a / 2) * pairSym b a a b
              = A a b / 2 := by
            simp [hab, Ne.symm hab, pairSym_apply, hsym a b]
          rw [h1, h2]
          ring
        · intro p q hpq
          have h0 : pairSym p q a b = 0 := by
            have hn1 : ¬(a = p ∧ b = q) :=
              fun h => hpq (Or.inl ⟨h.1.symm, h.2.symm⟩)
            have hn2 : ¬(a = q ∧ b = p) :=
              fun h => hpq (Or.inr ⟨h.2.symm, h.1.symm⟩)
            simp [pairSym_apply, hn1, hn2]
          simp [h0]
      have hsecond : (∑ p : ι, A p p * diagDiff p r a b) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        have h0 : diagDiff p r a b = 0 := by
          have hn1 : ¬(a = p ∧ b = p) :=
            fun h => hab (h.1.trans h.2.symm)
          have hn2 : ¬(a = r ∧ b = r) :=
            fun h => hab (h.1.trans h.2.symm)
          simp [diagDiff_apply, hn1, hn2]
        simp [h0]
      rw [hfirst, hsecond, add_zero]
  rw [hdecomp]
  apply W.add_mem
  · apply W.sum_mem
    intro p _
    apply W.sum_mem
    intro q _
    by_cases hpq : p = q
    · simp [hpq]
    · simp only [if_neg hpq]
      exact W.smul_mem _ (hpair p q hpq)
  · apply W.sum_mem
    intro p _
    by_cases hpr : p = r
    · subst hpr
      simp [diagDiff]
    · exact W.smul_mem _ (hdiag p r hpr)

/-- すべての反対称対を含む部分空間は、反対称空間全体を含む。 -/
theorem skew_le_of_generators (W : Submodule ℝ (Matrix ι ι ℝ))
    (hpair : ∀ p q : ι, p ≠ q → pairSkew p q ∈ W) :
    skewSubmodule ι ≤ W := by
  intro A hA
  have hskew : ∀ a b : ι, A b a = -A a b := by
    intro a b
    have h := congrFun (congrFun hA b) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  have hdecomp : A
      = ∑ p : ι, ∑ q : ι,
          (if p = q then 0 else A p q / 2) • pairSkew p q := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      have hdiag0 : A a a = 0 := by
        have h := hskew a a
        linarith
      rw [hdiag0]
      symm
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro q _
      by_cases hpq : p = q
      · simp [hpq]
      · have h0 : pairSkew p q a a = 0 := by
          rw [pairSkew_apply]
          have hn1 : ¬(a = p ∧ a = q) :=
            fun h => hpq (h.1.symm.trans h.2)
          have hn2 : ¬(a = q ∧ a = p) :=
            fun h => hpq (h.2.symm.trans h.1)
          simp [hn1, hn2]
        simp [h0]
    · rw [sum_pair_eq hab]
      · have h1 : (if a = b then (0:ℝ) else A a b / 2) * pairSkew a b a b
            = A a b / 2 := by
          simp [hab, pairSkew_apply, Ne.symm hab]
        have h2 : (if b = a then (0:ℝ) else A b a / 2) * pairSkew b a a b
            = A a b / 2 := by
          simp [hab, Ne.symm hab, pairSkew_apply, hskew a b] <;> ring
        rw [h1, h2]
        ring
      · intro p q hpq
        have h0 : pairSkew p q a b = 0 := by
          have hn1 : ¬(a = p ∧ b = q) :=
            fun h => hpq (Or.inl ⟨h.1.symm, h.2.symm⟩)
          have hn2 : ¬(a = q ∧ b = p) :=
            fun h => hpq (Or.inr ⟨h.2.symm, h.1.symm⟩)
          simp [pairSkew_apply, hn1, hn2]
        simp [h0]
  rw [hdecomp]
  apply W.sum_mem
  intro p _
  apply W.sum_mem
  intro q _
  by_cases hpq : p = q
  · simp [hpq]
  · simp only [if_neg hpq]
    exact W.smul_mem _ (hpair p q hpq)

/-! ### 対称トレースレス表現・反対称表現の既約性 -/

/-- 対称トレースレス表現は直交共役で既約である（添字が 2 個以上）。
非対角成分があれば分離して非対角対を得て、平面反射で対角差を得る。
対角行列の場合は置換との差で対角差を得て、平面反射で非対角対を得る。 -/
theorem symmTraceless_irreducible (W : Submodule ℝ (Matrix ι ι ℝ))
    (hWle : W ≤ symmTracelessSubmodule ι)
    (hW : ∀ A ∈ Matrix.orthogonalGroup ι ℝ, ∀ X ∈ W, A * X * Aᵀ ∈ W)
    (hι : ∃ i j : ι, i ≠ j) :
    W = ⊥ ∨ W = symmTracelessSubmodule ι := by
  obtain ⟨r, s, hrs⟩ := hι
  by_cases hbot : ∀ X ∈ W, X = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro X hX
    rw [hbot X hX]
  · right
    push_neg at hbot
    obtain ⟨X, hX, hX0⟩ := hbot
    have hXmem := hWle hX
    have hsym : ∀ a b : ι, X b a = X a b := by
      intro a b
      have h := congrFun (congrFun hXmem.1 b) a
      simpa [Matrix.transpose_apply] using h.symm
    have hpair_all : ∀ p q : ι, p ≠ q → pairSym p q ∈ W := by
      by_cases hoff : ∃ i j : ι, i ≠ j ∧ X i j ≠ 0
      · obtain ⟨i, j, hij, hXij⟩ := hoff
        obtain ⟨Z, hZmem, hZ⟩ := exists_isolated_of_sign_invariant W hW hX hij
        have hZeq : Z = (2 * X i j) • pairSym i j := by
          ext a b
          rw [hZ a b]
          simp only [Matrix.smul_apply, smul_eq_mul, pairSym_apply]
          by_cases hcon : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
          · rw [if_pos hcon]
            rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [hij, Ne.symm hij] <;> ring
            · simp [hij, Ne.symm hij, hsym b a] <;> ring
          · rw [if_neg hcon]
            have h1 : ¬(a = i ∧ b = j) := fun h => hcon (Or.inl h)
            have h2 : ¬(a = j ∧ b = i) := fun h => hcon (Or.inr h)
            simp [h1, h2]
        rw [hZeq] at hZmem
        have hne : (2 * X i j) ≠ 0 := mul_ne_zero two_ne_zero hXij
        have hpair_ij : pairSym i j ∈ W := by
          have h := W.smul_mem (2 * X i j)⁻¹ hZmem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        exact generators_of_perm_invariant pairSym permConj_pairSym W hW
          hij hpair_ij
      · -- 対角行列の場合：対角差から平面反射で非対角対を得る
        push_neg at hoff
        have hdiag_ne : ∃ i j : ι, X i i ≠ X j j := by
          by_contra hcon
          push_neg at hcon
          obtain ⟨i, hi⟩ : ∃ i, X i i ≠ 0 := by
            by_contra h2
            push_neg at h2
            apply hX0
            ext a b
            by_cases hab : a = b
            · subst hab
              simpa using h2 a
            · simpa using hoff a b hab
          have htrace : ∑ p : ι, X p p = 0 := by
            have h := hXmem.2
            simpa [Matrix.trace, Matrix.diag_apply] using h
          have hsum : ∑ p : ι, X p p = (Fintype.card ι : ℝ) * X i i := by
            rw [Finset.sum_congr rfl (fun p _ => hcon p i)]
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [htrace] at hsum
          have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
            haveI : Nonempty ι := ⟨i⟩
            exact_mod_cast Fintype.card_ne_zero
          exact hi ((mul_eq_zero.mp hsum.symm).resolve_left hcard)
        obtain ⟨i, j, hijval⟩ := hdiag_ne
        have hij : i ≠ j := fun h => hijval (by rw [h])
        have hdiag_ij : diagDiff i j ∈ W := by
          set D := X - permMat (Equiv.swap i j) * X
            * (permMat (Equiv.swap i j))ᵀ with hDdef
          have hDmem : D ∈ W :=
            W.sub_mem hX (hW _ (permMat_orth (Equiv.swap i j)) X hX)
          have hDeq : D = (X i i - X j j) • diagDiff i j := by
            ext a b
            have hconj : (permMat (Equiv.swap i j) * X
                  * (permMat (Equiv.swap i j))ᵀ) a b
                = X (Equiv.swap i j a) (Equiv.swap i j b) := by
              rw [mul_permMat_transpose_apply, permMat_mul_apply,
                Equiv.symm_swap]
            simp only [hDdef, Matrix.sub_apply, hconj, Matrix.smul_apply,
              smul_eq_mul, diagDiff_apply]
            by_cases hab : a = b
            · subst hab
              by_cases hai : a = i
              · subst hai
                simp [hij, Ne.symm hij, Equiv.swap_apply_left]
              · by_cases haj : a = j
                · subst haj
                  simp [hij, Ne.symm hij, Equiv.swap_apply_right] <;> ring
                · have hswap : Equiv.swap i j a = a :=
                    Equiv.swap_apply_of_ne_of_ne hai haj
                  simp [hai, haj, hswap]
            · have hswap_ne : Equiv.swap i j a ≠ Equiv.swap i j b :=
                fun h => hab ((Equiv.swap i j).injective h)
              rw [hoff a b hab, hoff _ _ hswap_ne]
              have hn1 : ¬(a = i ∧ b = i) :=
                fun h => hab (h.1.trans h.2.symm)
              have hn2 : ¬(a = j ∧ b = j) :=
                fun h => hab (h.1.trans h.2.symm)
              simp [hn1, hn2]
          rw [hDeq] at hDmem
          have hne : (X i i - X j j) ≠ 0 := sub_ne_zero.mpr hijval
          have h := W.smul_mem (X i i - X j j)⁻¹ hDmem
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
        have hdiag_all : ∀ p q : ι, p ≠ q → diagDiff p q ∈ W :=
          generators_of_perm_invariant diagDiff permConj_diagDiff W hW
            hij hdiag_ij
        intro p q hpq
        have h := hW _ (planeReflect_orth p q hpq) _ (hdiag_all p q hpq)
        rwa [planeReflect_conj_diagDiff p q hpq] at h
    have hdiag_all : ∀ p q : ι, p ≠ q → diagDiff p q ∈ W := by
      intro p q hpq
      have h := hW _ (planeReflect_orth p q hpq) _ (hpair_all p q hpq)
      rwa [planeReflect_conj_pairSym p q hpq] at h
    exact le_antisymm hWle
      (symmTraceless_le_of_generators W r hpair_all hdiag_all)

/-- 反対称表現は直交共役で既約である（添字が 2 個以上）。 -/
theorem skew_irreducible (W : Submodule ℝ (Matrix ι ι ℝ))
    (hWle : W ≤ skewSubmodule ι)
    (hW : ∀ A ∈ Matrix.orthogonalGroup ι ℝ, ∀ X ∈ W, A * X * Aᵀ ∈ W) :
    W = ⊥ ∨ W = skewSubmodule ι := by
  by_cases hbot : ∀ X ∈ W, X = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro X hX
    rw [hbot X hX]
  · right
    push_neg at hbot
    obtain ⟨X, hX, hX0⟩ := hbot
    have hXmem := hWle hX
    have hskew : ∀ a b : ι, X b a = -X a b := by
      intro a b
      have h := congrFun (congrFun hXmem b) a
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    obtain ⟨i, j, hXij⟩ : ∃ i j, X i j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hX0 (Matrix.ext h)
    have hij : i ≠ j := by
      rintro rfl
      have h := hskew i i
      apply hXij
      linarith
    obtain ⟨Z, hZmem, hZ⟩ := exists_isolated_of_sign_invariant W hW hX hij
    have hZeq : Z = (2 * X i j) • pairSkew i j := by
      ext a b
      rw [hZ a b]
      simp only [Matrix.smul_apply, smul_eq_mul, pairSkew_apply]
      by_cases hcon : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
      · rw [if_pos hcon]
        rcases hcon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hij, Ne.symm hij] <;> ring
        · simp [hij, Ne.symm hij, hskew b a] <;> ring
      · rw [if_neg hcon]
        have h1 : ¬(a = i ∧ b = j) := fun h => hcon (Or.inl h)
        have h2 : ¬(a = j ∧ b = i) := fun h => hcon (Or.inr h)
        simp [h1, h2]
    rw [hZeq] at hZmem
    have hne : (2 * X i j) ≠ 0 := mul_ne_zero two_ne_zero hXij
    have hpair_ij : pairSkew i j ∈ W := by
      have h := W.smul_mem (2 * X i j)⁻¹ hZmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
    have hpair_all : ∀ p q : ι, p ≠ q → pairSkew p q ∈ W :=
      generators_of_perm_invariant pairSkew permConj_pairSkew W hW
        hij hpair_ij
    exact le_antisymm hWle (skew_le_of_generators W hpair_all)

/-! ### 部分空間そのものの上での既約性 -/

theorem eq_bot_or_top_of_map_subtype {M : Type*} [AddCommGroup M]
    [Module ℝ M] {p : Submodule ℝ M} {U : Submodule ℝ p}
    (h : U.map p.subtype = ⊥ ∨ U.map p.subtype = p) :
    U = ⊥ ∨ U = ⊤ := by
  rcases h with h | h
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 : x.1 ∈ U.map p.subtype := ⟨x, hx, rfl⟩
    rw [h] at hx1
    have : x = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp hx1)
    rw [this]
  · right
    rw [Submodule.eq_top_iff']
    intro x
    have hx1 : x.1 ∈ U.map p.subtype := by
      rw [h]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hx1
    have : y = x := Subtype.ext hyx
    rwa [this] at hy

/-- 直交共役は対称トレースレス空間上の線形作用素を与える。 -/
def conjLin {A : Matrix ι ι ℝ} (hA : Aᵀ * A = 1) :
    symmTracelessSubmodule ι →ₗ[ℝ] symmTracelessSubmodule ι where
  toFun x := ⟨A * x.1 * Aᵀ, symmTraceless_conj_mem hA x.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by
    apply Subtype.ext
    simp [smul_mul_assoc, mul_smul_comm]

theorem conjLin_apply_val {A : Matrix ι ι ℝ} (hA : Aᵀ * A = 1)
    (x : symmTracelessSubmodule ι) :
    (conjLin hA x).1 = A * x.1 * Aᵀ := rfl

/-- 対称トレースレス空間そのものの不変部分空間は 0 か全体。 -/
theorem symmTraceless_subtype_irreducible
    (U : Submodule ℝ (symmTracelessSubmodule ι))
    (hU : ∀ A (hA : A ∈ Matrix.orthogonalGroup ι ℝ), ∀ x ∈ U,
      conjLin (orth_transpose_mul hA) x ∈ U)
    (hι : ∃ i j : ι, i ≠ j) :
    U = ⊥ ∨ U = ⊤ := by
  apply eq_bot_or_top_of_map_subtype
  apply symmTraceless_irreducible
  · intro X hX
    obtain ⟨x, _, rfl⟩ := hX
    exact x.2
  · intro A hA X hX
    obtain ⟨x, hx, rfl⟩ := hX
    exact ⟨conjLin (orth_transpose_mul hA) x, hU A hA x hx, rfl⟩
  · exact hι

/-- 反対称空間そのものの不変部分空間は 0 か全体。
Fin 3 では対角 SU(2) 随伴 3 の実体である反対称行列の空間の
既約性（直交共役に対して）である。 -/
theorem skew_subtype_irreducible
    (U : Submodule ℝ (skewSubmodule ι))
    (hU : ∀ A ∈ Matrix.orthogonalGroup ι ℝ, ∀ x ∈ U,
      (⟨A * x.1 * Aᵀ, skew_conj_mem x.2⟩ : skewSubmodule ι) ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  apply eq_bot_or_top_of_map_subtype
  apply skew_irreducible
  · intro X hX
    obtain ⟨x, _, rfl⟩ := hX
    exact x.2
  · intro A hA X hX
    obtain ⟨x, hx, rfl⟩ := hX
    exact ⟨⟨A * x.1 * Aᵀ, skew_conj_mem x.2⟩, hU A hA x hx, rfl⟩

/-- 非零の対称トレースレス行列は、ある直交共役で動く。
（不変部分空間がブロックの和であることの証明で使う。） -/
theorem symmTraceless_exists_conj_ne {X : Matrix ι ι ℝ}
    (hX : X ∈ symmTracelessSubmodule ι) (hX0 : X ≠ 0) :
    ∃ G ∈ Matrix.orthogonalGroup ι ℝ, G * X * Gᵀ ≠ X := by
  by_cases hoff : ∃ i j : ι, i ≠ j ∧ X i j ≠ 0
  · obtain ⟨i, j, hij, hXij⟩ := hoff
    refine ⟨signFlip i, signFlip_orth i, fun hcon => ?_⟩
    have hentry := congrFun (congrFun hcon i) j
    rw [signConj_apply] at hentry
    simp [hij, Ne.symm hij] at hentry
    apply hXij
    linarith
  · push_neg at hoff
    obtain ⟨i, hi⟩ : ∃ i, X i i ≠ 0 := by
      by_contra h2
      push_neg at h2
      apply hX0
      ext a b
      by_cases hab : a = b
      · subst hab
        simpa using h2 a
      · simpa using hoff a b hab
    obtain ⟨j, hj⟩ : ∃ j, X j j ≠ X i i := by
      by_contra hcon
      push_neg at hcon
      have htrace : ∑ p : ι, X p p = 0 := by
        have h := hX.2
        simpa [Matrix.trace, Matrix.diag_apply] using h
      have hsum : ∑ p : ι, X p p = (Fintype.card ι : ℝ) * X i i := by
        rw [Finset.sum_congr rfl (fun p _ => hcon p)]
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [htrace] at hsum
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
        haveI : Nonempty ι := ⟨i⟩
        exact_mod_cast Fintype.card_ne_zero
      exact hi ((mul_eq_zero.mp hsum.symm).resolve_left hcard)
    have hij : i ≠ j := fun h => hj (by rw [h])
    refine ⟨permMat (Equiv.swap i j), permMat_orth _, fun hcon => ?_⟩
    have hentry := congrFun (congrFun hcon i) i
    rw [mul_permMat_transpose_apply, permMat_mul_apply, Equiv.symm_swap,
      Equiv.swap_apply_left] at hentry
    exact hj hentry

/-- ℝ の部分空間は 0 か全体（1 次元ブロックの既約性）。 -/
theorem submodule_real_eq_bot_or_top (U : Submodule ℝ ℝ) :
    U = ⊥ ∨ U = ⊤ := by
  by_cases hbot : ∀ x ∈ U, x = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [hbot x hx]
  · right
    push_neg at hbot
    obtain ⟨x, hx, hx0⟩ := hbot
    rw [Submodule.eq_top_iff']
    intro y
    have h1 : (1 : ℝ) ∈ U := by
      have h := U.smul_mem x⁻¹ hx
      rwa [smul_eq_mul, inv_mul_cancel₀ hx0] at h
    have h := U.smul_mem y h1
    rwa [smul_eq_mul, mul_one] at h

/-! ### Schur 型の結論：不変部分空間はブロックの和 -/

/-- 線形作用素の族に対する不変性。 -/
def InvariantUnder {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set (V →ₗ[ℝ] V)) (U : Submodule ℝ V) : Prop :=
  ∀ f ∈ S, ∀ x ∈ U, f x ∈ U

/-- 線形作用素の族に対する既約性。 -/
def IrreducibleUnder {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set (V →ₗ[ℝ] V)) : Prop :=
  ∀ U : Submodule ℝ V, InvariantUnder S U → U = ⊥ ∨ U = ⊤

/-- 等変写像に対する Schur 型の結論：既約表現の間の等変写像は
0 か全単射である。核と像が不変であることから従う。
多重項の混合の選択則の核であり、表現の分解そのものは
既約性の仮定として型に明示される。 -/
theorem equivariant_eq_zero_or_bijective
    {G V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (ρV : G → V →ₗ[ℝ] V) (ρW : G → W →ₗ[ℝ] W)
    (hV : IrreducibleUnder (Set.range ρV))
    (hW : IrreducibleUnder (Set.range ρW))
    (Φ : V →ₗ[ℝ] W)
    (hΦ : ∀ g : G, ∀ x : V, Φ (ρV g x) = ρW g (Φ x)) :
    Φ = 0 ∨ Function.Bijective Φ := by
  by_cases hΦ0 : Φ = 0
  · exact Or.inl hΦ0
  · right
    have hker_inv : InvariantUnder (Set.range ρV) (LinearMap.ker Φ) := by
      rintro f ⟨g, rfl⟩ x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hΦ g x, hx, map_zero]
    have hrange_inv : InvariantUnder (Set.range ρW) (LinearMap.range Φ) := by
      rintro f ⟨g, rfl⟩ y hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨ρV g x, hΦ g x⟩
    have hker : LinearMap.ker Φ = ⊥ := by
      rcases hV _ hker_inv with h | h
      · exact h
      · exfalso
        apply hΦ0
        ext x
        have hx : x ∈ LinearMap.ker Φ := by rw [h]; exact Submodule.mem_top
        rw [LinearMap.mem_ker] at hx
        rw [hx]
        simp
    have hrange : LinearMap.range Φ = ⊤ := by
      rcases hW _ hrange_inv with h | h
      · exfalso
        apply hΦ0
        ext x
        have hx : Φ x ∈ LinearMap.range Φ := ⟨x, rfl⟩
        rw [h] at hx
        rw [(Submodule.mem_bot ℝ).mp hx]
        simp
      · exact h
    constructor
    · exact LinearMap.ker_eq_bot.mp hker
    · exact LinearMap.range_eq_top.mp hrange

/-- 同型でない既約表現の間の等変写像は 0 である（選択則）。 -/
theorem equivariant_eq_zero_of_not_isomorphic
    {G V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (ρV : G → V →ₗ[ℝ] V) (ρW : G → W →ₗ[ℝ] W)
    (hV : IrreducibleUnder (Set.range ρV))
    (hW : IrreducibleUnder (Set.range ρW))
    (Φ : V →ₗ[ℝ] W)
    (hΦ : ∀ g : G, ∀ x : V, Φ (ρV g x) = ρW g (Φ x))
    (hnoniso : ¬ Nonempty (V ≃ₗ[ℝ] W)) :
    Φ = 0 := by
  rcases equivariant_eq_zero_or_bijective ρV ρW hV hW Φ hΦ with h | h
  · exact h
  · exact absurd ⟨LinearEquiv.ofBijective Φ h⟩ hnoniso

/-- 四つのブロック A × B × C × D への埋め込み。 -/
def embed₁ {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] :
    A →ₗ[ℝ] A × B × C × D :=
  LinearMap.inl ℝ A (B × C × D)

def embed₂ {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] :
    B →ₗ[ℝ] A × B × C × D :=
  (LinearMap.inr ℝ A (B × C × D)).comp (LinearMap.inl ℝ B (C × D))

def embed₃ {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] :
    C →ₗ[ℝ] A × B × C × D :=
  (LinearMap.inr ℝ A (B × C × D)).comp
    ((LinearMap.inr ℝ B (C × D)).comp (LinearMap.inl ℝ C D))

def embed₄ {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] :
    D →ₗ[ℝ] A × B × C × D :=
  (LinearMap.inr ℝ A (B × C × D)).comp
    ((LinearMap.inr ℝ B (C × D)).comp (LinearMap.inr ℝ C D))

theorem embed₁_apply {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] (a : A) :
    embed₁ (B := B) (C := C) (D := D) a = (a, 0, 0, 0) := rfl

theorem embed₂_apply {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] (b : B) :
    embed₂ (A := A) (C := C) (D := D) b = (0, b, 0, 0) := rfl

theorem embed₃_apply {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] (c : C) :
    embed₃ (A := A) (B := B) (D := D) c = (0, 0, c, 0) := rfl

theorem embed₄_apply {A B C D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup D] [Module ℝ D] (d : D) :
    embed₄ (A := A) (B := B) (C := C) d = (0, 0, 0, d) := rfl

/-- ブロック分解に対する Schur 型の結論。W が第二ブロックの
符号反転で不変であり、第一・第三ブロックへの作用（第二成分が
0 の元に対して）で不変であり、第一・第三ブロックが既約で
非零の固定点を持たなければ、W の元の各成分は単独で W に入り、
W はブロックの和である。

証明：符号反転との差で第二成分を分離する。残りの元に第一
ブロックの作用を施した差は第一成分だけを持ち、既約性から
第一ブロック全体が入る。第三成分も同様である。 -/
theorem invariant_eq_sup_of_blocks
    {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (Φ : Set (A →ₗ[ℝ] A)) (Ψ : Set (C →ₗ[ℝ] C))
    (hΦ : IrreducibleUnder Φ) (hΨ : IrreducibleUnder Ψ)
    (hΦfix : ∀ a : A, a ≠ 0 → ∃ φ ∈ Φ, φ a ≠ a)
    (hΨfix : ∀ c : C, c ≠ 0 → ∃ ψ ∈ Ψ, ψ c ≠ c)
    (W : Submodule ℝ (A × B × C × ℝ))
    (hflip : ∀ x ∈ W, (x.1, -x.2.1, x.2.2.1, x.2.2.2) ∈ W)
    (hAact : ∀ φ ∈ Φ, ∀ x ∈ W, x.2.1 = 0 →
      (φ x.1, 0, x.2.2.1, x.2.2.2) ∈ W)
    (hCact : ∀ ψ ∈ Ψ, ∀ x ∈ W, x.1 = 0 → x.2.1 = 0 →
      (0, 0, ψ x.2.2.1, x.2.2.2) ∈ W) :
    W = ((W.comap embed₁).map embed₁ ⊔ (W.comap embed₂).map embed₂
        ⊔ (W.comap embed₃).map embed₃ ⊔ (W.comap embed₄).map embed₄)
      ∧ (W.comap embed₁ = ⊥ ∨ W.comap embed₁ = ⊤)
      ∧ (W.comap embed₃ = ⊥ ∨ W.comap embed₃ = ⊤) := by
  have hslice₁_inv : InvariantUnder Φ (W.comap embed₁) := by
    intro φ hφ a ha
    have haW : (a, 0, 0, 0) ∈ W := ha
    have h := hAact φ hφ (a, 0, 0, 0) haW rfl
    exact h
  have hslice₃_inv : InvariantUnder Ψ (W.comap embed₃) := by
    intro ψ hψ c hc
    have hcW : (0, 0, c, 0) ∈ W := hc
    have h := hCact ψ hψ (0, 0, c, 0) hcW rfl rfl
    exact h
  have hcomp : ∀ x ∈ W,
      (x.1, 0, 0, 0) ∈ W ∧ (0, x.2.1, 0, 0) ∈ W
        ∧ (0, 0, x.2.2.1, 0) ∈ W ∧ (0, 0, 0, x.2.2.2) ∈ W := by
    intro x hx
    obtain ⟨a, b, c, t⟩ := x
    -- 第二成分の分離
    have hb : (0, b, 0, 0) ∈ W := by
      have hdiff : ((a, b, c, t) : A × B × C × ℝ)
            - (a, -b, c, t) = (0, 2 • b, 0, 0) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp [two_smul, sub_neg_eq_add]
      have hmem : (0, 2 • b, 0, 0) ∈ W := by
        rw [← hdiff]
        exact W.sub_mem hx (hflip (a, b, c, t) hx)
      have h := W.smul_mem (1 / 2 : ℝ) hmem
      have heq : (1 / 2 : ℝ) • ((0, 2 • b, 0, 0) : A × B × C × ℝ)
          = (0, b, 0, 0) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp [smul_smul] <;> module
      rwa [heq] at h
    -- 第一成分の分離
    have ha : (a, 0, 0, 0) ∈ W := by
      by_cases ha0 : a = 0
      · rw [ha0]
        exact W.zero_mem
      · obtain ⟨φ, hφ, hφa⟩ := hΦfix a ha0
        have hr : ((a, b, c, t) : A × B × C × ℝ) - (0, b, 0, 0)
            = (a, 0, c, t) := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
        have hrW : (a, 0, c, t) ∈ W := by
          rw [← hr]
          exact W.sub_mem hx hb
        have hφr : (φ a, 0, c, t) ∈ W :=
          hAact φ hφ (a, 0, c, t) hrW rfl
        have hdiff : ((φ a, 0, c, t) : A × B × C × ℝ) - (a, 0, c, t)
            = (φ a - a, 0, 0, 0) := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
        have hne : φ a - a ≠ 0 := sub_ne_zero.mpr hφa
        have hslice_ne : W.comap embed₁ ≠ ⊥ := by
          intro hbot
          have hmem : φ a - a ∈ W.comap embed₁ := by
            show embed₁ (φ a - a) ∈ W
            rw [embed₁_apply, ← hdiff]
            exact W.sub_mem hφr hrW
          rw [hbot] at hmem
          exact hne ((Submodule.mem_bot ℝ).mp hmem)
        have hslice_top : W.comap embed₁ = ⊤ := by
          rcases hΦ _ hslice₁_inv with h | h
          · exact absurd h hslice_ne
          · exact h
        have : a ∈ W.comap embed₁ := by
          rw [hslice_top]
          exact Submodule.mem_top
        exact this
    -- 第三成分の分離
    have hc : (0, 0, c, 0) ∈ W := by
      by_cases hc0 : c = 0
      · rw [hc0]
        exact W.zero_mem
      · obtain ⟨ψ, hψ, hψc⟩ := hΨfix c hc0
        have hs : ((a, b, c, t) : A × B × C × ℝ) - (a, 0, 0, 0)
              - (0, b, 0, 0) = (0, 0, c, t) := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
        have hsW : (0, 0, c, t) ∈ W := by
          rw [← hs]
          exact W.sub_mem (W.sub_mem hx ha) hb
        have hψs : (0, 0, ψ c, t) ∈ W :=
          hCact ψ hψ (0, 0, c, t) hsW rfl rfl
        have hdiff : ((0, 0, ψ c, t) : A × B × C × ℝ) - (0, 0, c, t)
            = (0, 0, ψ c - c, 0) := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
        have hne : ψ c - c ≠ 0 := sub_ne_zero.mpr hψc
        have hslice_ne : W.comap embed₃ ≠ ⊥ := by
          intro hbot
          have hmem : ψ c - c ∈ W.comap embed₃ := by
            show embed₃ (ψ c - c) ∈ W
            rw [embed₃_apply, ← hdiff]
            exact W.sub_mem hψs hsW
          rw [hbot] at hmem
          exact hne ((Submodule.mem_bot ℝ).mp hmem)
        have hslice_top : W.comap embed₃ = ⊤ := by
          rcases hΨ _ hslice₃_inv with h | h
          · exact absurd h hslice_ne
          · exact h
        have : c ∈ W.comap embed₃ := by
          rw [hslice_top]
          exact Submodule.mem_top
        exact this
    have ht : (0, 0, 0, t) ∈ W := by
      have heq : ((a, b, c, t) : A × B × C × ℝ) - (a, 0, 0, 0)
            - (0, b, 0, 0) - (0, 0, c, 0) = (0, 0, 0, t) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
      rw [← heq]
      exact W.sub_mem (W.sub_mem (W.sub_mem hx ha) hb) hc
    exact ⟨ha, hb, hc, ht⟩
  refine ⟨?_, hΦ _ hslice₁_inv, hΨ _ hslice₃_inv⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨ha, hb, hc, ht⟩ := hcomp x hx
    have hxeq : x = (x.1, 0, 0, 0) + (0, x.2.1, 0, 0)
        + (0, 0, x.2.2.1, 0) + (0, 0, 0, x.2.2.2) := by
      obtain ⟨a, b, c, t⟩ := x
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    rw [hxeq]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · apply Submodule.add_mem
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left ⟨x.1, ha, rfl⟩))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_right ⟨x.2.1, hb, rfl⟩))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right
          ⟨x.2.2.1, hc, rfl⟩)
    · exact Submodule.mem_sup_right ⟨x.2.2.2, ht, rfl⟩
  · apply sup_le
    · apply sup_le
      · apply sup_le
        · rintro y ⟨a, ha, rfl⟩
          exact ha
        · rintro y ⟨b, hb, rfl⟩
          exact hb
      · rintro y ⟨c, hc, rfl⟩
        exact hc
    · rintro y ⟨t, ht, rfl⟩
      exact ht

/-! ### 54 = 9 + 24 + 20 + 1 のブロック作用 -/

/-- 54 のブロック分解の不変部分空間はブロックの和であり、
各ブロックの切片は 0 か全体である。作用は O(4) × O(6) の
ブロック作用 (A, B) : (a, b, c, t) ↦ (A a Aᵀ, A b Bᵀ, B c Bᵀ, t)。
9 と 20 のブロックは対称トレースレス表現の既約性、24 の
ブロックは長方形ブロックの既約性、1 のブロックは 1 次元である
ことから切片が決まる。 -/
theorem ellipsoid54_invariant_eq_sup_of_blocks
    (W : Submodule ℝ (symmTracelessSubmodule (Fin 4)
      × Matrix (Fin 4) (Fin 6) ℝ
      × symmTracelessSubmodule (Fin 6) × ℝ))
    (hW : ∀ A (hA : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ),
      ∀ B (hB : B ∈ Matrix.orthogonalGroup (Fin 6) ℝ), ∀ x ∈ W,
      (conjLin (orth_transpose_mul hA) x.1, A * x.2.1 * Bᵀ,
        conjLin (orth_transpose_mul hB) x.2.2.1, x.2.2.2) ∈ W) :
    W = ((W.comap embed₁).map embed₁ ⊔ (W.comap embed₂).map embed₂
        ⊔ (W.comap embed₃).map embed₃ ⊔ (W.comap embed₄).map embed₄)
      ∧ (W.comap embed₁ = ⊥ ∨ W.comap embed₁ = ⊤)
      ∧ (W.comap embed₂ = ⊥ ∨ W.comap embed₂ = ⊤)
      ∧ (W.comap embed₃ = ⊥ ∨ W.comap embed₃ = ⊤)
      ∧ (W.comap embed₄ = ⊥ ∨ W.comap embed₄ = ⊤) := by
  have hconj_neg_one : ∀ x : symmTracelessSubmodule (Fin 4),
      conjLin (orth_transpose_mul neg_one_orth) x = x := by
    intro x
    apply Subtype.ext
    simp [conjLin_apply_val]
  have hconj_one₄ : ∀ x : symmTracelessSubmodule (Fin 4),
      conjLin (orth_transpose_mul one_orth) x = x := by
    intro x
    apply Subtype.ext
    simp [conjLin_apply_val]
  have hconj_one₆ : ∀ x : symmTracelessSubmodule (Fin 6),
      conjLin (orth_transpose_mul one_orth) x = x := by
    intro x
    apply Subtype.ext
    simp [conjLin_apply_val]
  have hmain := invariant_eq_sup_of_blocks
    (Set.range fun A : {A : Matrix (Fin 4) (Fin 4) ℝ //
        A ∈ Matrix.orthogonalGroup (Fin 4) ℝ} =>
      conjLin (orth_transpose_mul A.2))
    (Set.range fun B : {B : Matrix (Fin 6) (Fin 6) ℝ //
        B ∈ Matrix.orthogonalGroup (Fin 6) ℝ} =>
      conjLin (orth_transpose_mul B.2))
    (by
      intro U hU
      apply symmTraceless_subtype_irreducible U _ ⟨0, 1, by decide⟩
      intro A hA x hx
      exact hU _ ⟨⟨A, hA⟩, rfl⟩ x hx)
    (by
      intro U hU
      apply symmTraceless_subtype_irreducible U _ ⟨0, 1, by decide⟩
      intro B hB x hx
      exact hU _ ⟨⟨B, hB⟩, rfl⟩ x hx)
    (by
      intro a ha0
      have ha1 : a.1 ≠ 0 := fun h => ha0 (Subtype.ext h)
      obtain ⟨G, hG, hne⟩ := symmTraceless_exists_conj_ne a.2 ha1
      refine ⟨conjLin (orth_transpose_mul hG), ⟨⟨G, hG⟩, rfl⟩,
        fun hcon => hne ?_⟩
      have h := congrArg Subtype.val hcon
      simpa [conjLin_apply_val] using h)
    (by
      intro c hc0
      have hc1 : c.1 ≠ 0 := fun h => hc0 (Subtype.ext h)
      obtain ⟨G, hG, hne⟩ := symmTraceless_exists_conj_ne c.2 hc1
      refine ⟨conjLin (orth_transpose_mul hG), ⟨⟨G, hG⟩, rfl⟩,
        fun hcon => hne ?_⟩
      have h := congrArg Subtype.val hcon
      simpa [conjLin_apply_val] using h)
    W
    (by
      intro x hx
      have h := hW (-1) neg_one_orth 1 one_orth x hx
      have heq : (conjLin (orth_transpose_mul neg_one_orth) x.1,
            (-1 : Matrix (Fin 4) (Fin 4) ℝ) * x.2.1
              * (1 : Matrix (Fin 6) (Fin 6) ℝ)ᵀ,
            conjLin (orth_transpose_mul one_orth) x.2.2.1, x.2.2.2)
          = (x.1, -x.2.1, x.2.2.1, x.2.2.2) := by
        refine Prod.ext (hconj_neg_one x.1)
          (Prod.ext ?_ (Prod.ext (hconj_one₆ x.2.2.1) rfl))
        simp
      rwa [heq] at h)
    (by
      rintro φ ⟨⟨A, hA⟩, rfl⟩ x hx hb0
      have h := hW A hA 1 one_orth x hx
      have heq : (conjLin (orth_transpose_mul hA) x.1,
            A * x.2.1 * (1 : Matrix (Fin 6) (Fin 6) ℝ)ᵀ,
            conjLin (orth_transpose_mul one_orth) x.2.2.1, x.2.2.2)
          = (conjLin (orth_transpose_mul hA) x.1, 0, x.2.2.1, x.2.2.2) := by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (hconj_one₆ _) rfl))
        simp [hb0]
      rwa [heq] at h)
    (by
      rintro ψ ⟨⟨B, hB⟩, rfl⟩ x hx ha0 hb0
      have h := hW 1 one_orth B hB x hx
      have heq : (conjLin (orth_transpose_mul one_orth) x.1,
            (1 : Matrix (Fin 4) (Fin 4) ℝ) * x.2.1 * Bᵀ,
            conjLin (orth_transpose_mul hB) x.2.2.1, x.2.2.2)
          = (0, 0, conjLin (orth_transpose_mul hB) x.2.2.1, x.2.2.2) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
        · rw [hconj_one₄, ha0]
        · simp [hb0]
      rwa [heq] at h)
  obtain ⟨hsup, hslice₁, hslice₃⟩ := hmain
  have hslice₂ : W.comap embed₂ = ⊥ ∨ W.comap embed₂ = ⊤ := by
    apply rectangular_irreducible
    intro A hA B hB b hb
    have hbW : ((0, b, 0, 0) :
        symmTracelessSubmodule (Fin 4) × Matrix (Fin 4) (Fin 6) ℝ
          × symmTracelessSubmodule (Fin 6) × ℝ) ∈ W := hb
    have h := hW A hA B hB (0, b, 0, 0) hbW
    have heq : (conjLin (orth_transpose_mul hA) (0 :
            symmTracelessSubmodule (Fin 4)),
          A * b * Bᵀ,
          conjLin (orth_transpose_mul hB) (0 :
            symmTracelessSubmodule (Fin 6)), (0 : ℝ))
        = (0, A * b * Bᵀ, 0, 0) := by
      simp
    rw [heq] at h
    exact h
  exact ⟨hsup, hslice₁, hslice₂, hslice₃,
    submodule_real_eq_bot_or_top _⟩

/-! ### 対角 SU(2) 随伴への等変射影 -/

theorem trace_conj_of_orth {R A : Matrix ι ι ℝ}
    (hR : R ∈ Matrix.orthogonalGroup ι ℝ) :
    Matrix.trace (R * A * Rᵀ) = Matrix.trace A := by
  rw [Matrix.trace_mul_cycle, orth_transpose_mul hR, Matrix.one_mul]

theorem transpose_conj (R A : Matrix ι ι ℝ) :
    (R * A * Rᵀ)ᵀ = R * Aᵀ * Rᵀ := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- 3×3 行列の 1 + 3 + 5 分解の各射影は直交共役と可換である。
反対称部分への射影が対角 SU(2) 随伴 3 への等変射影である。 -/
theorem mat3Parts_conj_equivariant {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    mat3ScalarPart (R * A * Rᵀ) = R * mat3ScalarPart A * Rᵀ
      ∧ mat3SkewPart (R * A * Rᵀ) = R * mat3SkewPart A * Rᵀ
      ∧ mat3SymmPart (R * A * Rᵀ) = R * mat3SymmPart A * Rᵀ := by
  have htrace := trace_conj_of_orth hR (A := A)
  have htrans := transpose_conj R A
  refine ⟨?_, ?_, ?_⟩
  · simp only [mat3ScalarPart, htrace, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, orth_mul_transpose hR]
  · simp only [mat3SkewPart, htrans, Matrix.mul_sub, Matrix.sub_mul,
      smul_mul_assoc, mul_smul_comm]
  · simp only [mat3SymmPart, htrace, htrans, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_one, orth_mul_transpose hR]

/-- 随伴 3 への射影の明示形。反対称部分 (A − Aᵀ)/2 の
外積ベクトル ((A₂₁−A₁₂)/2, (A₀₂−A₂₀)/2, (A₁₀−A₀₁)/2)。 -/
noncomputable def adjointProjection (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2]

theorem adjointProjection_eq_skewEquiv (A : Matrix (Fin 3) (Fin 3) ℝ) :
    adjointProjection A
      = skewFin3Equiv ⟨mat3SkewPart A, mat3SkewPart_mem A⟩ := by
  funext i
  fin_cases i <;>
    simp [adjointProjection, skewFin3Equiv, mat3SkewPart,
      Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul] <;> ring

/-- 反対称行列と ℝ³ の同一視で輸送した直交群の作用。
随伴表現の作用の実体であり、det(R) • (R v) との同定は
下の条件付き定理で入力として明示する。 -/
noncomputable def adjointAction (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  skewFin3Equiv ⟨R * crossMatrix v * Rᵀ,
    skew_conj_mem (crossMatrix_mem_skew v)⟩

/-- 随伴射影の等変性。 -/
theorem adjointProjection_conj {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    adjointProjection (R * A * Rᵀ)
      = adjointAction R (adjointProjection A) := by
  have hcross : crossMatrix (adjointProjection A) = mat3SkewPart A := by
    rw [adjointProjection_eq_skewEquiv]
    exact congrArg Subtype.val
      (skewFin3Equiv.left_inv ⟨mat3SkewPart A, mat3SkewPart_mem A⟩)
  calc adjointProjection (R * A * Rᵀ)
      = skewFin3Equiv ⟨R * mat3SkewPart A * Rᵀ,
          skew_conj_mem (mat3SkewPart_mem A)⟩ := by
        rw [adjointProjection_eq_skewEquiv]
        exact congrArg (⇑skewFin3Equiv)
          (Subtype.ext (mat3Parts_conj_equivariant hR A).2.1)
    _ = adjointAction R (adjointProjection A) := by
        show skewFin3Equiv ⟨R * mat3SkewPart A * Rᵀ, _⟩
          = skewFin3Equiv ⟨R * crossMatrix (adjointProjection A) * Rᵀ, _⟩
        exact congrArg (⇑skewFin3Equiv) (Subtype.ext (by
          show R * mat3SkewPart A * Rᵀ
            = R * crossMatrix (adjointProjection A) * Rᵀ
          rw [hcross]))

/-- 輸送した作用が det(R) • (R v) であるという同定を入力とすれば、
随伴射影はその形でも等変である。det R = 1 の場合は R v である。
この同定自体はここでは証明しない。 -/
theorem adjointProjection_conj_of_det_identification
    (hident : ∀ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ v : Fin 3 → ℝ,
      adjointAction R v = R.det • (R *ᵥ v))
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    adjointProjection (R * A * Rᵀ)
      = R.det • (R *ᵥ adjointProjection A) := by
  rw [adjointProjection_conj hR A, hident R hR]

/-! ### 見出しの組立て -/

/-- 見出しの組立て。標準表現（Fin 4, Fin 6）、対称トレースレス
9 と 20、長方形ブロック 24、スカラー 1 の既約性、54 の不変
部分空間がブロックの和であること、楕円体変形の可換子の
O(4) × O(6) 型の同定（SO(10) 内では行列式の組が (1, 1) または
(−1, −1)）、随伴 3 への等変射影と反対称空間の既約性をまとめる。

含めないもの：SO(4) ≅ SU(2) × SU(2)、SO(6) ≅ SU(4) の同定、
SO(4) × SO(6) への制限での既約性、随伴作用と det(R) • (R v) の
同定、TT テンソルとゲージ場の摂動の表現分解。これらは
条件付き定理の仮定として型に明示した。 -/
theorem representation_irreducibility_assembly :
    (∀ W : Submodule ℝ (Fin 4 → ℝ),
        (∀ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ v ∈ W, A *ᵥ v ∈ W) →
        W = ⊥ ∨ W = ⊤)
      ∧ (∀ W : Submodule ℝ (Fin 6 → ℝ),
        (∀ A ∈ Matrix.orthogonalGroup (Fin 6) ℝ, ∀ v ∈ W, A *ᵥ v ∈ W) →
        W = ⊥ ∨ W = ⊤)
      ∧ (∀ U : Submodule ℝ (symmTracelessSubmodule (Fin 4)),
        (∀ A (hA : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ), ∀ x ∈ U,
          conjLin (orth_transpose_mul hA) x ∈ U) → U = ⊥ ∨ U = ⊤)
      ∧ (∀ U : Submodule ℝ (symmTracelessSubmodule (Fin 6)),
        (∀ A (hA : A ∈ Matrix.orthogonalGroup (Fin 6) ℝ), ∀ x ∈ U,
          conjLin (orth_transpose_mul hA) x ∈ U) → U = ⊥ ∨ U = ⊤)
      ∧ (∀ W : Submodule ℝ (Matrix (Fin 4) (Fin 6) ℝ),
        (∀ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ,
          ∀ B ∈ Matrix.orthogonalGroup (Fin 6) ℝ,
          ∀ X ∈ W, A * X * Bᵀ ∈ W) → W = ⊥ ∨ W = ⊤)
      ∧ (∀ W : Submodule ℝ (symmTracelessSubmodule (Fin 4)
            × Matrix (Fin 4) (Fin 6) ℝ
            × symmTracelessSubmodule (Fin 6) × ℝ),
          (∀ A (hA : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ),
            ∀ B (hB : B ∈ Matrix.orthogonalGroup (Fin 6) ℝ), ∀ x ∈ W,
            (conjLin (orth_transpose_mul hA) x.1, A * x.2.1 * Bᵀ,
              conjLin (orth_transpose_mul hB) x.2.2.1, x.2.2.2) ∈ W) →
          W = ((W.comap embed₁).map embed₁
              ⊔ (W.comap embed₂).map embed₂
              ⊔ (W.comap embed₃).map embed₃
              ⊔ (W.comap embed₄).map embed₄)
            ∧ (W.comap embed₁ = ⊥ ∨ W.comap embed₁ = ⊤)
            ∧ (W.comap embed₂ = ⊥ ∨ W.comap embed₂ = ⊤)
            ∧ (W.comap embed₃ = ⊥ ∨ W.comap embed₃ = ⊤)
            ∧ (W.comap embed₄ = ⊥ ∨ W.comap embed₄ = ⊤))
      ∧ (∀ ρ : ℝ, ρ ≠ 1 →
          {X : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ |
              X ∈ Matrix.orthogonalGroup (Fin 4 ⊕ Fin 6) ℝ ∧
                X * ellipsoidDeform ρ = ellipsoidDeform ρ * X}
            = {X : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ |
                ∃ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ,
                  ∃ B ∈ Matrix.orthogonalGroup (Fin 6) ℝ,
                    X = blockDiag A B}
          ∧ {X : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ |
              X ∈ Matrix.specialOrthogonalGroup (Fin 4 ⊕ Fin 6) ℝ ∧
                X * ellipsoidDeform ρ = ellipsoidDeform ρ * X}
            = {X : Matrix (Fin 4 ⊕ Fin 6) (Fin 4 ⊕ Fin 6) ℝ |
                ∃ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ,
                  ∃ B ∈ Matrix.orthogonalGroup (Fin 6) ℝ,
                    ((A.det = 1 ∧ B.det = 1)
                      ∨ (A.det = -1 ∧ B.det = -1)) ∧
                      X = blockDiag A B})
      ∧ (∀ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
          ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
          adjointProjection (R * A * Rᵀ)
            = adjointAction R (adjointProjection A))
      ∧ (∀ U : Submodule ℝ (skewSubmodule (Fin 3)),
          (∀ A ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ x ∈ U,
            (⟨A * x.1 * Aᵀ, skew_conj_mem x.2⟩ :
              skewSubmodule (Fin 3)) ∈ U) → U = ⊥ ∨ U = ⊤) := by
  refine ⟨fun W hW => standard_irreducible W hW,
    fun W hW => standard_irreducible W hW,
    fun U hU => symmTraceless_subtype_irreducible U hU ⟨0, 1, by decide⟩,
    fun U hU => symmTraceless_subtype_irreducible U hU ⟨0, 1, by decide⟩,
    fun W hW => rectangular_irreducible W hW,
    fun W hW => ellipsoid54_invariant_eq_sup_of_blocks W hW,
    fun ρ hρ => ⟨orth_centralizer_eq hρ, specialOrth_centralizer_eq hρ⟩,
    fun R hR A => adjointProjection_conj hR A,
    fun U hU => skew_subtype_irreducible U hU⟩

end CFT.RepresentationIrreducibility
