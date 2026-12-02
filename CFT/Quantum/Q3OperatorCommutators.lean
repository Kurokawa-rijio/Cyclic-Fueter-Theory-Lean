/-
Q3:水素原子 ― Fock の立体射影、第4段(作用素版の交換関係)

命題帳 Q3 の残りだった「作用素版の交換関係」を、3 変数多項式上の
微分作用素として Lean で形式化する。第1段(Q3HydrogenSO4)の行列模型
M_i, N_i が [L_i, L_j] = i ε_ijk L_k をみたすのに対し、ここでは
微分作用素による実現を与える。

* 実形の回転生成子 J₁ = y∂_z − z∂_y、J₂ = z∂_x − x∂_z、J₃ = x∂_y − y∂_x
  について [J₁, J₂] = −J₃、[J₂, J₃] = −J₁、[J₃, J₁] = −J₂。
  符号は Q6 の四元数行列模型 [J₁, J₂] = +J₃ とは逆向きで、
  L_i = −iJ_i と置くことで [L_i, L_j] = +i ε_ijk L_k になる。
* 偏微分の交換律 ∂ᵢ∂ⱼ = ∂ⱼ∂ᵢ を単項式への帰納法で証明
  (Mathlib に同名の補題は無い)。
* 座標への作用 J_i X_j = ε_ijk X_k (実形) と、一次式上のカシミール
  (J₁² + J₂² + J₃²)(X_i) = −2 X_i (l = 1、l(l+1) = 2)。
* 二次式への作用:J₃(X₀² − X₁²) = −4X₀X₁、J₃(X₀X₁) = X₀² − X₁² ほか。
  X₀² − X₁² は第3段の調和多項式 harmQuad で、J₃ は調和多項式を
  調和多項式に写す例になっている。
* ℂ 橋:L_i = −iJ_i と置くと [L₁, L₂] = iL₃ ほか
  (第1段の comm_LL と同じ形)、一次式上のカシミールは +2 X₀。

sympy による照合(2026-11-24):単項式 x^a y^b z^c (a,b,c ≤ 3) の
全てで交換関係・カシミール・二次式の作用・ℂ 橋を確認済み。

残る部分(未形式化、正直に記録):(i) 多様体レベルの Laplace–Beltrami
  の定義と ambient 表示の同一視の Lean での証明。(ii) 古典 LRL
  保存との接続。(iii) J_i と sphLap の交換([J_i, Δ_{S³}] = 0、
  回転不変性)。本段は (iii) の準備として J_i の代数を載せた。
-/
import CFT.Quantum.Q3SphericalLaplacian
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic

namespace CFT.Q3

open MvPolynomial Finset

/-- 偏微分の交換律: ∂ᵢ∂ⱼ = ∂ⱼ∂ᵢ (単項式への帰着). -/
theorem pderiv_pderiv_comm {σ : Type*} {R : Type*} [CommSemiring R] {i j : σ}
    (F : MvPolynomial σ R) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | h1 s a =>
    simp only [pderiv_monomial]
    have hsub : (s - Finsupp.single j (1 : ℕ)) - Finsupp.single i (1 : ℕ)
        = (s - Finsupp.single i (1 : ℕ)) - Finsupp.single j (1 : ℕ) := by
      ext k
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, Nat.sub_sub, add_comm]
    rw [hsub]
    by_cases hij : i = j
    · subst hij
      rfl
    · have h1 : (s - Finsupp.single j (1 : ℕ)) i = s i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hij),
          Nat.sub_zero]
      have h2 : (s - Finsupp.single i (1 : ℕ)) j = s j := by
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hij, Nat.sub_zero]
      rw [h1, h2]
      ring
  | h2 p q hp hq =>
    simp [hp, hq]

/-- 回転生成子 J₁ = y∂_z − z∂_y. -/
noncomputable def J₁ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  X 1 * pderiv 2 F - X 2 * pderiv 1 F

/-- 回転生成子 J₂ = z∂_x − x∂_z. -/
noncomputable def J₂ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  X 2 * pderiv 0 F - X 0 * pderiv 2 F

/-- 回転生成子 J₃ = x∂_y − y∂_x. -/
noncomputable def J₃ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  X 0 * pderiv 1 F - X 1 * pderiv 0 F

theorem pderiv_X_fin3 {R : Type*} [CommRing R] (i j : Fin 3) :
    pderiv i (X j : MvPolynomial (Fin 3) R)
      = if i = j then (1 : MvPolynomial (Fin 3) R) else 0 := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    exact MvPolynomial.pderiv_X_self i
  · rw [if_neg h]
    exact MvPolynomial.pderiv_X_of_ne (Ne.symm h)

private theorem pderiv_0_X0 {R : Type*} [CommRing R] :
    pderiv 0 (X 0 : MvPolynomial (Fin 3) R) = 1 := MvPolynomial.pderiv_X_self 0
private theorem pderiv_0_X1 {R : Type*} [CommRing R] :
    pderiv 0 (X 1 : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_0_X2 {R : Type*} [CommRing R] :
    pderiv 0 (X 2 : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_1_X0 {R : Type*} [CommRing R] :
    pderiv 1 (X 0 : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_1_X1 {R : Type*} [CommRing R] :
    pderiv 1 (X 1 : MvPolynomial (Fin 3) R) = 1 := MvPolynomial.pderiv_X_self 1
private theorem pderiv_1_X2 {R : Type*} [CommRing R] :
    pderiv 1 (X 2 : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_2_X0 {R : Type*} [CommRing R] :
    pderiv 2 (X 0 : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_2_X1 {R : Type*} [CommRing R] :
    pderiv 2 (X 1 : MvPolynomial (Fin 3) R) = 0 := MvPolynomial.pderiv_X_of_ne (by decide)
private theorem pderiv_2_X2 {R : Type*} [CommRing R] :
    pderiv 2 (X 2 : MvPolynomial (Fin 3) R) = 1 := MvPolynomial.pderiv_X_self 2

theorem J₁_zero {R : Type*} [CommRing R] : J₁ (0 : MvPolynomial (Fin 3) R) = 0 := by
  simp [J₁]
theorem J₂_zero {R : Type*} [CommRing R] : J₂ (0 : MvPolynomial (Fin 3) R) = 0 := by
  simp [J₂]
theorem J₃_zero {R : Type*} [CommRing R] : J₃ (0 : MvPolynomial (Fin 3) R) = 0 := by
  simp [J₃]

theorem J₁_neg {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₁ (-F) = -J₁ F := by
  simp only [J₁, map_neg]
  ring
theorem J₂_neg {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₂ (-F) = -J₂ F := by
  simp only [J₂, map_neg]
  ring
theorem J₃_neg {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₃ (-F) = -J₃ F := by
  simp only [J₃, map_neg]
  ring

theorem J₁_C_mul {R : Type*} [CommRing R] (a : R) (F : MvPolynomial (Fin 3) R) :
    J₁ (C a * F) = C a * J₁ F := by
  simp only [J₁, MvPolynomial.pderiv_C_mul]
  ring
theorem J₂_C_mul {R : Type*} [CommRing R] (a : R) (F : MvPolynomial (Fin 3) R) :
    J₂ (C a * F) = C a * J₂ F := by
  simp only [J₂, MvPolynomial.pderiv_C_mul]
  ring
theorem J₃_C_mul {R : Type*} [CommRing R] (a : R) (F : MvPolynomial (Fin 3) R) :
    J₃ (C a * F) = C a * J₃ F := by
  simp only [J₃, MvPolynomial.pderiv_C_mul]
  ring

theorem J₁_X0 {R : Type*} [CommRing R] :
    J₁ (X 0 : MvPolynomial (Fin 3) R) = 0 := by
  simp [J₁, pderiv_X_fin3]
theorem J₁_X1 {R : Type*} [CommRing R] :
    J₁ (X 1 : MvPolynomial (Fin 3) R) = -X 2 := by
  simp [J₁, pderiv_X_fin3]
theorem J₁_X2 {R : Type*} [CommRing R] :
    J₁ (X 2 : MvPolynomial (Fin 3) R) = X 1 := by
  simp [J₁, pderiv_X_fin3]
theorem J₂_X0 {R : Type*} [CommRing R] :
    J₂ (X 0 : MvPolynomial (Fin 3) R) = X 2 := by
  simp [J₂, pderiv_X_fin3]
theorem J₂_X1 {R : Type*} [CommRing R] :
    J₂ (X 1 : MvPolynomial (Fin 3) R) = 0 := by
  simp [J₂, pderiv_X_fin3]
theorem J₂_X2 {R : Type*} [CommRing R] :
    J₂ (X 2 : MvPolynomial (Fin 3) R) = -X 0 := by
  simp [J₂, pderiv_X_fin3]
theorem J₃_X0 {R : Type*} [CommRing R] :
    J₃ (X 0 : MvPolynomial (Fin 3) R) = -X 1 := by
  simp [J₃, pderiv_X_fin3]
theorem J₃_X1 {R : Type*} [CommRing R] :
    J₃ (X 1 : MvPolynomial (Fin 3) R) = X 0 := by
  simp [J₃, pderiv_X_fin3]
theorem J₃_X2 {R : Type*} [CommRing R] :
    J₃ (X 2 : MvPolynomial (Fin 3) R) = 0 := by
  simp [J₃, pderiv_X_fin3]

theorem comm_J₁_J₂ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₁ (J₂ F) - J₂ (J₁ F) = -J₃ F := by
  simp only [J₁, J₂, J₃, map_sub, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  rw [pderiv_pderiv_comm (F := F) (i := 2) (j := 0),
    pderiv_pderiv_comm (F := F) (i := 1) (j := 0),
    pderiv_pderiv_comm (F := F) (i := 2) (j := 1)]
  ring

theorem comm_J₂_J₃ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₂ (J₃ F) - J₃ (J₂ F) = -J₁ F := by
  simp only [J₁, J₂, J₃, map_sub, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  rw [pderiv_pderiv_comm (F := F) (i := 2) (j := 0),
    pderiv_pderiv_comm (F := F) (i := 1) (j := 0),
    pderiv_pderiv_comm (F := F) (i := 2) (j := 1)]
  ring

theorem comm_J₃_J₁ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₃ (J₁ F) - J₁ (J₃ F) = -J₂ F := by
  simp only [J₁, J₂, J₃, map_sub, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  rw [pderiv_pderiv_comm (F := F) (i := 2) (j := 0),
    pderiv_pderiv_comm (F := F) (i := 1) (j := 0),
    pderiv_pderiv_comm (F := F) (i := 2) (j := 1)]
  ring

theorem comm_J₁_J₁ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₁ (J₁ F) - J₁ (J₁ F) = 0 :=
  sub_self _
theorem comm_J₂_J₂ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₂ (J₂ F) - J₂ (J₂ F) = 0 :=
  sub_self _
theorem comm_J₃_J₃ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₃ (J₃ F) - J₃ (J₃ F) = 0 :=
  sub_self _

theorem comm_J₂_J₁ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₂ (J₁ F) - J₁ (J₂ F) = J₃ F := by
  linear_combination -comm_J₁_J₂ F
theorem comm_J₃_J₂ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₃ (J₂ F) - J₂ (J₃ F) = J₁ F := by
  linear_combination -comm_J₂_J₃ F
theorem comm_J₁_J₃ {R : Type*} [CommRing R] (F : MvPolynomial (Fin 3) R) :
    J₁ (J₃ F) - J₃ (J₁ F) = J₂ F := by
  linear_combination -comm_J₃_J₁ F

theorem casimir_J_X0 {R : Type*} [CommRing R] :
    J₁ (J₁ (X 0 : MvPolynomial (Fin 3) R)) + J₂ (J₂ (X 0)) + J₃ (J₃ (X 0))
      = -2 * X 0 := by
  rw [J₁_X0, J₁_zero, J₂_X0, J₂_X2, J₃_X0, J₃_neg, J₃_X1]
  ring
theorem casimir_J_X1 {R : Type*} [CommRing R] :
    J₁ (J₁ (X 1 : MvPolynomial (Fin 3) R)) + J₂ (J₂ (X 1)) + J₃ (J₃ (X 1))
      = -2 * X 1 := by
  rw [J₁_X1, J₁_neg, J₁_X2, J₂_X1, J₂_zero, J₃_X1, J₃_X0]
  ring
theorem casimir_J_X2 {R : Type*} [CommRing R] :
    J₁ (J₁ (X 2 : MvPolynomial (Fin 3) R)) + J₂ (J₂ (X 2)) + J₃ (J₃ (X 2))
      = -2 * X 2 := by
  rw [J₁_X2, J₁_X1, J₂_X2, J₂_neg, J₂_X0, J₃_X2, J₃_zero]
  ring

theorem J₃_X0sq_sub_X1sq {R : Type*} [CommRing R] :
    J₃ (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 3) R) = -4 * X 0 * X 1 := by
  rw [pow_two, pow_two]
  simp only [J₃, map_sub, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring
theorem J₃_X0_mul_X1 {R : Type*} [CommRing R] :
    J₃ (X 0 * X 1 : MvPolynomial (Fin 3) R) = X 0 ^ 2 - X 1 ^ 2 := by
  simp only [J₃, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring
theorem J₁_X1sq_sub_X2sq {R : Type*} [CommRing R] :
    J₁ (X 1 ^ 2 - X 2 ^ 2 : MvPolynomial (Fin 3) R) = -4 * X 1 * X 2 := by
  rw [pow_two, pow_two]
  simp only [J₁, map_sub, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring
theorem J₂_X2sq_sub_X0sq {R : Type*} [CommRing R] :
    J₂ (X 2 ^ 2 - X 0 ^ 2 : MvPolynomial (Fin 3) R) = -4 * X 2 * X 0 := by
  rw [pow_two, pow_two]
  simp only [J₂, map_sub, MvPolynomial.pderiv_mul,
    pderiv_0_X0, pderiv_0_X1, pderiv_0_X2,
    pderiv_1_X0, pderiv_1_X1, pderiv_1_X2,
    pderiv_2_X0, pderiv_2_X1, pderiv_2_X2,
    one_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- 角運動量作用素 L₁ = −iJ₁ (ℂ 上). -/
noncomputable def L₁ (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  C (-Complex.I) * J₁ F

/-- 角運動量作用素 L₂ = −iJ₂ (ℂ 上). -/
noncomputable def L₂ (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  C (-Complex.I) * J₂ F

/-- 角運動量作用素 L₃ = −iJ₃ (ℂ 上). -/
noncomputable def L₃ (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  C (-Complex.I) * J₃ F

theorem comm_L₁_L₂ (F : MvPolynomial (Fin 3) ℂ) :
    L₁ (L₂ F) - L₂ (L₁ F) = Complex.I • L₃ F := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have e1 : L₁ (L₂ F) = -J₁ (J₂ F) := by
    simp only [L₁, L₂, J₁_C_mul, ← mul_assoc, hC, hI]
    simp
  have e2 : L₂ (L₁ F) = -J₂ (J₁ F) := by
    simp only [L₁, L₂, J₂_C_mul, ← mul_assoc, hC, hI]
    simp
  have e3 : Complex.I • L₃ F = J₃ F := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [L₃, ← mul_assoc, hC, hI2]
    simp
  rw [e1, e2, e3]
  linear_combination -comm_J₁_J₂ F

theorem comm_L₂_L₃ (F : MvPolynomial (Fin 3) ℂ) :
    L₂ (L₃ F) - L₃ (L₂ F) = Complex.I • L₁ F := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have e1 : L₂ (L₃ F) = -J₂ (J₃ F) := by
    simp only [L₂, L₃, J₂_C_mul, ← mul_assoc, hC, hI]
    simp
  have e2 : L₃ (L₂ F) = -J₃ (J₂ F) := by
    simp only [L₂, L₃, J₃_C_mul, ← mul_assoc, hC, hI]
    simp
  have e3 : Complex.I • L₁ F = J₁ F := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [L₁, ← mul_assoc, hC, hI2]
    simp
  rw [e1, e2, e3]
  linear_combination -comm_J₂_J₃ F

theorem comm_L₃_L₁ (F : MvPolynomial (Fin 3) ℂ) :
    L₃ (L₁ F) - L₁ (L₃ F) = Complex.I • L₂ F := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have e1 : L₃ (L₁ F) = -J₃ (J₁ F) := by
    simp only [L₃, L₁, J₃_C_mul, ← mul_assoc, hC, hI]
    simp
  have e2 : L₁ (L₃ F) = -J₁ (J₃ F) := by
    simp only [L₃, L₁, J₁_C_mul, ← mul_assoc, hC, hI]
    simp
  have e3 : Complex.I • L₂ F = J₂ F := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [L₂, ← mul_assoc, hC, hI2]
    simp
  rw [e1, e2, e3]
  linear_combination -comm_J₃_J₁ F

theorem casimir_L_X0 :
    L₁ (L₁ (X 0 : MvPolynomial (Fin 3) ℂ)) + L₂ (L₂ (X 0)) + L₃ (L₃ (X 0))
      = 2 * X 0 := by
  have hC : ∀ a b : ℂ, (C a : MvPolynomial (Fin 3) ℂ) * C b = C (a * b) :=
    fun a b => (MvPolynomial.C_mul).symm
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    rw [neg_mul_neg, Complex.I_mul_I]
  have e1 : L₁ (L₁ (X 0 : MvPolynomial (Fin 3) ℂ)) = 0 := by
    simp [L₁, J₁_X0, J₁_zero]
  have e2 : L₂ (L₂ (X 0 : MvPolynomial (Fin 3) ℂ)) = X 0 := by
    simp only [L₂, J₂_C_mul, J₂_X0, J₂_X2, ← mul_assoc, hC, hI]
    simp
  have e3 : L₃ (L₃ (X 0 : MvPolynomial (Fin 3) ℂ)) = X 0 := by
    simp only [L₃, J₃_C_mul, J₃_neg, J₃_X0, J₃_X1, ← mul_assoc, hC, hI]
    simp
  rw [e1, e2, e3]
  ring

end CFT.Q3
