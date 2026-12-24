/-
  Clifford の関係式から作る so(n) のスピノル表現（一般の添字）

  g_i g_j + g_j g_i = 2δ_ij をみたす元 g_i（ℝ 上の結合代数の元）に対し、
    σ(X) = ¼ Σ_ij X_ij g_i g_j
  とおくと、反対称な X について
    * [σ(X), g_k] = Σ_i X_ik g_i（`comm_vec`）
    * [σ(X), σ(Y)] = σ(XY − YX)（`spin_lie`）
  が成り立ち、σ は so(n) から結合代数（交換子の括弧）への Lie 環の準同型である（`spinHom`）。
  代数が自明でなければ σ は単射である（`spinHom_injective`）。
  生成元 J_ij = E_ij − E_ji では σ(J_ij) = ¼[g_i, g_j]（`spin_J`）で、so(n) の交換関係
    [J_ij, J_kl] = δ_jk J_il − δ_jl J_ik − δ_ik J_jl + δ_il J_jk
  をみたす（`J_comm`、`spin_J_comm`）。
-/
import Mathlib.Tactic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Complex.Module

namespace CFT.SpinLie -- VII.8：SO(10) → Pati–Salam と一世代の電荷

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- so(n) の標準の生成元 J_ij = E_ij − E_ji。 -/
def J (i j : ι) : Matrix ι ι ℝ := stdBasisMatrix i j 1 - stdBasisMatrix j i 1

theorem J_mem (i j : ι) : J i j ∈ LieAlgebra.Orthogonal.so ι ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext a b
  simp only [J, stdBasisMatrix, Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.of_apply, neg_sub]
  congr 1 <;> exact if_congr and_comm rfl rfl

theorem E_mul (i j k l : ι) :
    (stdBasisMatrix i j (1 : ℝ)) * stdBasisMatrix k l 1
      = (if j = k then (1 : ℝ) else 0) • stdBasisMatrix i l 1 := by
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, one_smul, StdBasisMatrix.mul_same, mul_one]
  · rw [if_neg h, zero_smul, StdBasisMatrix.mul_of_ne _ _ _ _ h]

/-- so(n) の交換関係。 -/
theorem J_comm (i j k l : ι) :
    J i j * J k l - J k l * J i j
      = (if j = k then (1 : ℝ) else 0) • J i l - (if j = l then (1 : ℝ) else 0) • J i k
        - (if i = k then (1 : ℝ) else 0) • J j l + (if i = l then (1 : ℝ) else 0) • J j k := by
  simp only [J, sub_mul, mul_sub, E_mul]
  rw [show (if l = i then (1 : ℝ) else 0) = if i = l then (1 : ℝ) else 0 from if_congr eq_comm rfl rfl,
    show (if l = j then (1 : ℝ) else 0) = if j = l then (1 : ℝ) else 0 from if_congr eq_comm rfl rfl,
    show (if k = i then (1 : ℝ) else 0) = if i = k then (1 : ℝ) else 0 from if_congr eq_comm rfl rfl,
    show (if k = j then (1 : ℝ) else 0) = if j = k then (1 : ℝ) else 0 from if_congr eq_comm rfl rfl]
  module

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Clifford の関係式 g_i g_j + g_j g_i = 2δ_ij。 -/
def IsClifford (g : ι → A) : Prop :=
  ∀ i j, g i * g j + g j * g i = if i = j then 2 else 0

/-- σ(X) = ¼ Σ_ij X_ij g_i g_j。 -/
noncomputable def spinLin (g : ι → A) : Matrix ι ι ℝ →ₗ[ℝ] A where
  toFun X := (1 / 4 : ℝ) • ∑ i, ∑ j, X i j • (g i * g j)
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, MulAction.mul_smul, RingHom.id_apply, ← Finset.smul_sum]
    rw [smul_comm]

theorem spinLin_apply (g : ι → A) (X : Matrix ι ι ℝ) :
    spinLin g X = (1 / 4 : ℝ) • ∑ i, ∑ j, X i j • (g i * g j) := rfl

theorem bilin_comm {g : ι → A} (hg : IsClifford g) (i j k : ι) :
    g i * g j * g k - g k * (g i * g j)
      = (if j = k then (2 : ℝ) else 0) • g i - (if i = k then (2 : ℝ) else 0) • g j := by
  have e : g i * g j * g k - g k * (g i * g j)
      = g i * (g j * g k + g k * g j) - (g i * g k + g k * g i) * g j := by noncomm_ring
  rw [e, hg j k, hg i k]
  have h2 : ∀ x : A, (2 : ℝ) • x = 2 * x := fun x => by rw [two_smul, two_mul]
  have h3 : ∀ x : A, x * 2 = 2 * x := fun x => by rw [mul_two, two_mul]
  by_cases h : j = k <;> by_cases h' : i = k <;> simp only [h, h', if_true, if_false, h2, h3,
    mul_zero, zero_mul, zero_smul]

theorem skew_apply {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) (i j : ι) : X j i = -X i j := by
  have h := congrFun (congrFun hX i) j
  simpa using h

/-- [σ(X), g_k] = Σ_i X_ik g_i（X は反対称）。 -/
theorem comm_vec {g : ι → A} (hg : IsClifford g) {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) (k : ι) :
    spinLin g X * g k - g k * spinLin g X = ∑ i, X i k • g i := by
  have hs := skew_apply hX
  have e1 : ∑ i, ∑ j, X i j • ((if j = k then (2 : ℝ) else 0) • g i)
      = (2 : ℝ) • ∑ i, X i k • g i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, smul_comm]
    · intro b _ hb
      rw [if_neg hb, zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have e2 : ∑ i, ∑ j, X i j • ((if i = k then (2 : ℝ) else 0) • g j)
      = -((2 : ℝ) • ∑ i, X i k • g i) := by
    rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl, hs j k, smul_comm, neg_smul, smul_neg]
    · intro b _ hb
      rw [if_neg hb, zero_smul, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have e3 : spinLin g X * g k - g k * spinLin g X
      = (1 / 4 : ℝ) • ∑ i, ∑ j, X i j • (g i * g j * g k - g k * (g i * g j)) := by
    simp only [spinLin_apply, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
      smul_sub, Finset.sum_sub_distrib]
  rw [e3]
  simp only [bilin_comm hg, smul_sub, Finset.sum_sub_distrib]
  rw [e1, e2]
  module

theorem spin_step {g : ι → A} (hg : IsClifford g) {X : Matrix ι ι ℝ} (hX : Xᵀ = -X) (k l : ι) :
    spinLin g X * (g k * g l) - g k * g l * spinLin g X
      = ∑ i, X i k • (g i * g l) + ∑ i, X i l • (g k * g i) := by
  have e : spinLin g X * (g k * g l) - g k * g l * spinLin g X
      = (spinLin g X * g k - g k * spinLin g X) * g l
        + g k * (spinLin g X * g l - g l * spinLin g X) := by noncomm_ring
  rw [e, comm_vec hg hX, comm_vec hg hX]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- [σ(X), σ(Y)] = σ(XY − YX)（X は反対称）。 -/
theorem spin_lie {g : ι → A} (hg : IsClifford g) {X : Matrix ι ι ℝ} (hX : Xᵀ = -X)
    (Y : Matrix ι ι ℝ) :
    spinLin g X * spinLin g Y - spinLin g Y * spinLin g X = spinLin g (X * Y - Y * X) := by
  have hs := skew_apply hX
  have e1 : spinLin g X * spinLin g Y - spinLin g Y * spinLin g X
      = (1 / 4 : ℝ) • ∑ k, ∑ l, Y k l •
          (spinLin g X * (g k * g l) - g k * g l * spinLin g X) := by
    rw [spinLin_apply g Y]
    generalize spinLin g X = S
    simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
      smul_sub, Finset.sum_sub_distrib]
  have t1 : ∑ k, ∑ l, Y k l • ∑ i, X i k • (g i * g l)
      = ∑ i, ∑ l, (∑ k, X i k * Y k l) • (g i * g l) := by
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    calc ∑ k, ∑ l, ∑ i, (Y k l * X i k) • (g i * g l)
        = ∑ k, ∑ i, ∑ l, (Y k l * X i k) • (g i * g l) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, (Y k l * X i k) • (g i * g l) := Finset.sum_comm
      _ = ∑ i, ∑ l, ∑ k, (Y k l * X i k) • (g i * g l) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by simp only [mul_comm]
  have t2 : ∑ k, ∑ l, Y k l • ∑ i, X i l • (g k * g i)
      = -∑ k, ∑ i, (∑ l, Y k l * X l i) • (g k * g i) := by
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hs l i, mul_neg, neg_smul]
  rw [e1]
  simp only [spin_step hg hX, smul_add, Finset.sum_add_distrib]
  rw [t1, t2, spinLin_apply]
  simp only [Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib]
  rw [smul_neg, ← sub_eq_add_neg, smul_sub]

/-- スピノル表現 σ : so(n) → A（Lie 環の準同型）。 -/
noncomputable def spinHom {g : ι → A} (hg : IsClifford g) :
    LieAlgebra.Orthogonal.so ι ℝ →ₗ⁅ℝ⁆ A where
  toFun X := spinLin g X.1
  map_add' X Y := (spinLin g).map_add X.1 Y.1
  map_smul' c X := (spinLin g).map_smul c X.1
  map_lie' := by
    intro X Y
    exact (spin_lie hg ((LieAlgebra.Orthogonal.mem_so ι ℝ X.1).1 X.2) Y.1).symm

theorem spinHom_apply {g : ι → A} (hg : IsClifford g) (X : LieAlgebra.Orthogonal.so ι ℝ) :
    spinHom hg X = spinLin g X.1 := rfl

/-- スピノル表現は忠実（単射）。 -/
theorem spinHom_injective [Nontrivial A] {g : ι → A} (hg : IsClifford g) :
    Function.Injective (spinHom hg) := by
  suffices h : Function.Injective ((spinHom hg : LieAlgebra.Orthogonal.so ι ℝ →ₗ[ℝ] A)) from h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X h0
  have hX : (X.1)ᵀ = -X.1 := (LieAlgebra.Orthogonal.mem_so ι ℝ X.1).1 X.2
  have h0' : spinLin g X.1 = 0 := h0
  apply Subtype.ext
  ext j k
  have hk : ∑ i, X.1 i k • g i = 0 := by
    rw [← comm_vec hg hX k, h0', zero_mul, mul_zero, sub_zero]
  have hj : ∑ i, X.1 i k • (g i * g j + g j * g i) = 0 := by
    have e : ∑ i, X.1 i k • (g i * g j + g j * g i)
        = (∑ i, X.1 i k • g i) * g j + g j * ∑ i, X.1 i k • g i := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_add,
        Finset.sum_add_distrib]
    rw [e, hk, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_eq_single j] at hj
  · rw [hg j j, if_pos rfl, show (2 : A) = (2 : ℝ) • (1 : A) by
      rw [two_smul, one_add_one_eq_two], smul_smul] at hj
    rcases smul_eq_zero.1 hj with h | h
    · show X.1 j k = 0
      linarith
    · exact absurd h one_ne_zero
  · intro b _ hb
    rw [hg b j, if_neg hb, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem spin_E (g : ι → A) (i j : ι) :
    spinLin g (stdBasisMatrix i j 1) = (1 / 4 : ℝ) • (g i * g j) := by
  rw [spinLin_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [StdBasisMatrix.apply_same, one_smul]
    · intro b _ hb
      rw [StdBasisMatrix.apply_of_col_ne _ _ hb.symm, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [StdBasisMatrix.apply_of_row_ne hb.symm, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- σ(J_ij) = ¼ [g_i, g_j]。 -/
theorem spin_J (g : ι → A) (i j : ι) :
    spinLin g (J i j) = (1 / 4 : ℝ) • (g i * g j - g j * g i) := by
  rw [J, map_sub, spin_E, spin_E, smul_sub]

/-- Σ_ij = ¼[g_i, g_j] は so(n) の交換関係をみたす。 -/
theorem spin_J_comm {g : ι → A} (hg : IsClifford g) (i j k l : ι) :
    spinLin g (J i j) * spinLin g (J k l) - spinLin g (J k l) * spinLin g (J i j)
      = (if j = k then (1 : ℝ) else 0) • spinLin g (J i l)
        - (if j = l then (1 : ℝ) else 0) • spinLin g (J i k)
        - (if i = k then (1 : ℝ) else 0) • spinLin g (J j l)
        + (if i = l then (1 : ℝ) else 0) • spinLin g (J j k) := by
  rw [spin_lie hg ((LieAlgebra.Orthogonal.mem_so ι ℝ _).1 (J_mem i j)), J_comm]
  simp only [map_add, map_sub, _root_.map_smul]

end CFT.SpinLie
