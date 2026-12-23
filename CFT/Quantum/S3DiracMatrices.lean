/-
  鍵 K2（XV.20 の代数）：スピノル ⊗ アイソスピン（ℂ² ⊗ ℂ²、Fin 2 × Fin 2 → ℂ）の上の σ_a ⊗ 1 と 1 ⊗ σ_a の成分と恒等式。

  * (σ_a ⊗ 1)v、(1 ⊗ σ_a)v、(Σσ_a ⊗ σ_a)v の成分
  * S³ の左不変な枠のスピン接続：−¼ Σ_bk (−ε_abk) σ_bσ_k = (i/2)σ_a（`spin_term_act`）
  * −i Σ_a σ_a(x_a + (i/2)σ_a v + iλ τ_a v) = 2 Σ_a σ_a(−(i/2)x_a + λ T_a v) + (3/2)v、T_a = τ_a/2（`dm_eq`）。x_a は X_aψ の値
  * 4 成分の Dirac 行列 γ⁰ = [[0,1],[−1,0]]、γ^a = [[0,σ_a],[σ_a,0]] の Clifford の関係（符号 (−,+,+,+)）（`gam_clifford`）
-/
import CFT.Quantum.S3DiracReduction
import CFT.Quantum.LorentzFrameDirac

namespace CFT.S3Op -- スピノルの行列

open Matrix CFT.S3Dirac CFT.AlphaV CFT.FrameDirac

/-- スピノル ⊗ アイソスピンの空間（定義） -/
abbrev V4 : Type := Fin 2 × Fin 2 → ℂ

/-- σ_a ⊗ 1（スピン、定義） -/
noncomputable def sgm (a : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) (σ a) (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- 1 ⊗ σ_a（アイソスピン、T_a = tam a / 2、定義） -/
noncomputable def tam (a : Fin 3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ a)

/-- 計算（軽）：σ_1 ⊗ 1 の作用 -/
theorem sgm0 (v : V4) : sgm 0 *ᵥ v = fun i => ![v (1, i.2), v (0, i.2)] i.1 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [sgm, σ, σx, Matrix.mulVec, Matrix.dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- 計算（軽）：σ_2 ⊗ 1 の作用 -/
theorem sgm1 (v : V4) : sgm 1 *ᵥ v = fun i => ![-Complex.I * v (1, i.2), Complex.I * v (0, i.2)] i.1 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [sgm, σ, σy, Matrix.mulVec, Matrix.dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- 計算（軽）：σ_3 ⊗ 1 の作用 -/
theorem sgm2 (v : V4) : sgm 2 *ᵥ v = fun i => ![v (0, i.2), -v (1, i.2)] i.1 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [sgm, σ, σz, Matrix.mulVec, Matrix.dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- 計算（軽）：1 ⊗ σ_1 の作用 -/
theorem tam0 (v : V4) : tam 0 *ᵥ v = fun i => ![v (i.1, 1), v (i.1, 0)] i.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tam, σ, σx, Matrix.mulVec, Matrix.dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- 計算（軽）：1 ⊗ σ_2 の作用 -/
theorem tam1 (v : V4) : tam 1 *ᵥ v = fun i => ![-Complex.I * v (i.1, 1), Complex.I * v (i.1, 0)] i.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tam, σ, σy, Matrix.mulVec, Matrix.dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- 計算（軽）：1 ⊗ σ_3 の作用 -/
theorem tam2 (v : V4) : tam 2 *ᵥ v = fun i => ![v (i.1, 0), -v (i.1, 1)] i.2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [tam, σ, σz, Matrix.mulVec, Matrix.dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- 一点での Dirac 作用素の値（定義）：−i Σ_a σ_a(x_a + (i/2)σ_a v + iλτ_a v)。x_a は枠の微分 X_aψ の値、v は ψ の値 -/
noncomputable def dm (lam : ℂ) (x : Fin 3 → V4) (v : V4) : V4 :=
  (-Complex.I) • ∑ a, sgm a *ᵥ (x a + (Complex.I / 2) • (sgm a *ᵥ v) + (Complex.I * lam) • (tam a *ᵥ v))

/-- 補題（軽）：4 成分が等しければ等しい -/
theorem ext4 {v w : V4} (h00 : v (0, 0) = w (0, 0)) (h01 : v (0, 1) = w (0, 1)) (h10 : v (1, 0) = w (1, 0))
    (h11 : v (1, 1) = w (1, 1)) : v = w := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- 計算（中）：`dm` の成分 (0, 0) -/
theorem dm00 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam x v (0, 0) = -Complex.I * (x 2 (0, 0) + x 0 (1, 0) - Complex.I * x 1 (1, 0))
      + lam * v (0, 0) + 3 / 2 * v (0, 0) := by
  simp only [dm, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (-Complex.I^2*lam*v (1, 1) + Complex.I^2*v (0, 0)/2 - lam*v (0, 0) - 3*v (0, 0)/2) * Complex.I_sq

/-- 計算（中）：`dm` の成分 (0, 1) -/
theorem dm01 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam x v (0, 1) = -Complex.I * (x 2 (0, 1) + x 0 (1, 1) - Complex.I * x 1 (1, 1))
      + lam * (-v (0, 1) + 2 * v (1, 0)) + 3 / 2 * v (0, 1) := by
  simp only [dm, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (Complex.I^2*lam*v (1, 0) + Complex.I^2*v (0, 1)/2 + lam*v (0, 1) - 2*lam*v (1, 0) - 3*v (0, 1)/2) * Complex.I_sq

/-- 計算（中）：`dm` の成分 (1, 0) -/
theorem dm10 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam x v (1, 0) = -Complex.I * (x 0 (0, 0) + Complex.I * x 1 (0, 0) - x 2 (1, 0))
      + lam * (-v (1, 0) + 2 * v (0, 1)) + 3 / 2 * v (1, 0) := by
  simp only [dm, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (Complex.I^2*lam*v (0, 1) + Complex.I^2*v (1, 0)/2 - 2*lam*v (0, 1) + lam*v (1, 0) - 3*v (1, 0)/2) * Complex.I_sq

/-- 計算（中）：`dm` の成分 (1, 1) -/
theorem dm11 (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam x v (1, 1) = -Complex.I * (x 0 (0, 1) + Complex.I * x 1 (0, 1) - x 2 (1, 1))
      + lam * v (1, 1) + 3 / 2 * v (1, 1) := by
  simp only [dm, Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (-Complex.I^2*lam*v (0, 0) + Complex.I^2*v (1, 1)/2 - lam*v (1, 1) - 3*v (1, 1)/2) * Complex.I_sq

/-- 定理（中）：−i Σ_a σ_a(x_a + (i/2)σ_a v + iλτ_a v) = 2 Σ_a σ_a(−(i/2)x_a + λT_a v) + (3/2)v、T_a = τ_a/2。
    x_a = X_aψ、K_a = −(i/2)X_a なので D_λ = 2σ·(K + λT) + 3/2 -/
theorem dm_eq (lam : ℂ) (x : Fin 3 → V4) (v : V4) :
    dm lam x v = (2 : ℂ) • ∑ a, sgm a *ᵥ ((-(Complex.I / 2)) • x a + lam • ((1 / 2 : ℂ) • (tam a *ᵥ v)))
      + (3 / 2 : ℂ) • v := by
  refine ext4 ?_ ?_ ?_ ?_
  · rw [dm00]
    simp only [Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (-lam*v (1, 1)) * Complex.I_sq
  · rw [dm01]
    simp only [Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (lam*v (1, 0)) * Complex.I_sq
  · rw [dm10]
    simp only [Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (lam*v (0, 1)) * Complex.I_sq
  · rw [dm11]
    simp only [Fin.sum_univ_three, sgm0, sgm1, sgm2, tam0, tam1, tam2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (-lam*v (0, 0)) * Complex.I_sq

/-- 計算（中）：左不変な枠のスピン接続（ω_abk = −ε_abk）：Σ_bk (−ε_abk) σ_bσ_k v = −2i σ_a v。−¼ を掛けて S_a = (i/2)σ_a -/
theorem spin_term_act : ∀ (a : Fin 3) (v : V4),
    ∑ b, ∑ k, (-eps a b k) • (sgm b *ᵥ (sgm k *ᵥ v)) = (-2 * Complex.I) • (sgm a *ᵥ v)
  | 0, v => by
    have h : ∑ b, ∑ k, (-eps 0 b k) • (sgm b *ᵥ (sgm k *ᵥ v))
        = sgm 2 *ᵥ (sgm 1 *ᵥ v) - sgm 1 *ᵥ (sgm 2 *ᵥ v) := by
      simp only [Fin.sum_univ_three]
      show ((-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 2 *ᵥ v)))
          + ((-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 1 *ᵥ v)) + (-(1 : ℝ)) • (sgm 1 *ᵥ (sgm 2 *ᵥ v)))
          + ((-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 0 *ᵥ v)) + (-(-1 : ℝ)) • (sgm 2 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 2 *ᵥ v))) = _
      module
    rw [h]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
  | 1, v => by
    have h : ∑ b, ∑ k, (-eps 1 b k) • (sgm b *ᵥ (sgm k *ᵥ v))
        = sgm 0 *ᵥ (sgm 2 *ᵥ v) - sgm 2 *ᵥ (sgm 0 *ᵥ v) := by
      simp only [Fin.sum_univ_three]
      show ((-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 1 *ᵥ v)) + (-(-1 : ℝ)) • (sgm 0 *ᵥ (sgm 2 *ᵥ v)))
          + ((-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 2 *ᵥ v)))
          + ((-(1 : ℝ)) • (sgm 2 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 2 *ᵥ v))) = _
      module
    rw [h]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-2*v (1, 0)) * Complex.I_sq
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (-2*v (1, 1)) * Complex.I_sq
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (2*v (0, 0)) * Complex.I_sq
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (2*v (0, 1)) * Complex.I_sq
  | 2, v => by
    have h : ∑ b, ∑ k, (-eps 2 b k) • (sgm b *ᵥ (sgm k *ᵥ v))
        = sgm 1 *ᵥ (sgm 0 *ᵥ v) - sgm 0 *ᵥ (sgm 1 *ᵥ v) := by
      simp only [Fin.sum_univ_three]
      show ((-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 0 *ᵥ v)) + (-(1 : ℝ)) • (sgm 0 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 0 *ᵥ (sgm 2 *ᵥ v)))
          + ((-(-1 : ℝ)) • (sgm 1 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 1 *ᵥ (sgm 2 *ᵥ v)))
          + ((-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 0 *ᵥ v)) + (-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 1 *ᵥ v)) + (-(0 : ℝ)) • (sgm 2 *ᵥ (sgm 2 *ᵥ v))) = _
      module
    rw [h]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring1

/-- 計算（中）：σ_aσ_b + σ_bσ_a = 2δ_ab -/
theorem sgm_clifford : ∀ (a b : Fin 3) (v : V4),
    sgm a *ᵥ (sgm b *ᵥ v) + sgm b *ᵥ (sgm a *ᵥ v) = (2 * dl a b) • v
  | 0, 0, v => by
    have hd : dl (0 : Fin 3) 0 = 1 := if_pos rfl
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 0, 1, v => by
    have hd : dl (0 : Fin 3) 1 = 0 := if_neg (by decide)
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 0, 2, v => by
    have hd : dl (0 : Fin 3) 2 = 0 := if_neg (by decide)
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 1, 0, v => by
    have hd : dl (1 : Fin 3) 0 = 0 := if_neg (by decide)
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 1, 1, v => by
    have hd : dl (1 : Fin 3) 1 = 1 := if_pos rfl
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      linear_combination (-2*v (0, 0)) * Complex.I_sq
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      linear_combination (-2*v (0, 1)) * Complex.I_sq
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      linear_combination (-2*v (1, 0)) * Complex.I_sq
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      linear_combination (-2*v (1, 1)) * Complex.I_sq
  | 1, 2, v => by
    have hd : dl (1 : Fin 3) 2 = 0 := if_neg (by decide)
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 2, 0, v => by
    have hd : dl (2 : Fin 3) 0 = 0 := if_neg (by decide)
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 2, 1, v => by
    have hd : dl (2 : Fin 3) 1 = 0 := if_neg (by decide)
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
  | 2, 2, v => by
    have hd : dl (2 : Fin 3) 2 = 1 := if_pos rfl
    rw [hd]
    refine ext4 ?_ ?_ ?_ ?_
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1
    · simp only [sgm0, sgm1, sgm2, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Complex.real_smul]
      push_cast
      ring1

/-! ### 4 成分の Dirac 行列 -/

/-- σ_a ⊗ 1 の作用（実線形写像、定義） -/
noncomputable def sgmR (a : Fin 3) : V4 →ₗ[ℝ] V4 := (Matrix.mulVecLin (sgm a)).restrictScalars ℝ

/-- 補題（軽）：`sgmR` の値 -/
theorem sgmR_apply (a : Fin 3) (v : V4) : sgmR a v = sgm a *ᵥ v := rfl

/-- 4 成分のスピノル ⊗ アイソスピン ψ = (ψ₁, ψ₂) の Dirac 行列 γ⁰(ψ₁, ψ₂) = (ψ₂, −ψ₁)、γ^a(ψ₁, ψ₂) = (σ_aψ₂, σ_aψ₁)（定義） -/
noncomputable def gam : Fin 4 → (V4 × V4 →ₗ[ℝ] V4 × V4) :=
  Fin.cons (LinearMap.prod (LinearMap.snd ℝ V4 V4) (-(LinearMap.fst ℝ V4 V4)))
    fun a => LinearMap.prod (sgmR a ∘ₗ LinearMap.snd ℝ V4 V4) (sgmR a ∘ₗ LinearMap.fst ℝ V4 V4)

/-- 補題（軽）：γ⁰ の値 -/
theorem gam_zero (w : V4 × V4) : gam 0 w = (w.2, -w.1) := rfl

/-- 補題（軽）：γ^a の値 -/
theorem gam_succ (a : Fin 3) (w : V4 × V4) : gam a.succ w = (sgm a *ᵥ w.2, sgm a *ᵥ w.1) := rfl

/-- Lorentz 計量の枠の符号 (−, +, +, +)（定義） -/
def sgn : Fin 4 → ℝ := Fin.cons (-1) fun _ => 1

/-- 補題（軽）：符号の 2 乗は 1 -/
theorem sgn_sq (a : Fin 4) : sgn a * sgn a = 1 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · show (-1 : ℝ) * -1 = 1
    norm_num
  · show (1 : ℝ) * 1 = 1
    norm_num

/-- 補題（軽）：δ の後者 -/
theorem dl_succ (a b : Fin 3) : dl a.succ b.succ = dl a b := by
  unfold dl
  by_cases h : a = b
  · rw [if_pos h, if_pos (congrArg Fin.succ h)]
  · rw [if_neg h, if_neg fun k => h (Fin.succ_injective _ k)]

/-- 定理（中）：γ^aγ^b + γ^bγ^a = 2η^ab、η = diag(−1, 1, 1, 1) -/
theorem gam_clifford (a b : Fin 4) (w : V4 × V4) :
    gam a (gam b w) + gam b (gam a w) = (2 * (sgn a * dl a b)) • w := by
  obtain ⟨u, v⟩ := w
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · have hd : dl (0 : Fin 4) 0 = 1 := if_pos rfl
    have hs : sgn 0 = -1 := rfl
    rw [hd, hs]
    refine Prod.ext ?_ ?_
    · show -u + -u = (2 * (-1 * 1) : ℝ) • u
      module
    · show -v + -v = (2 * (-1 * 1) : ℝ) • v
      module
  · have hd : dl (0 : Fin 4) j.succ = 0 := if_neg (Fin.succ_ne_zero j).symm
    rw [hd, mul_zero, mul_zero, zero_smul]
    show ((sgm j *ᵥ u, -(sgm j *ᵥ v)) + (sgm j *ᵥ (-u), sgm j *ᵥ v) : V4 × V4) = 0
    rw [Matrix.mulVec_neg]
    exact Prod.ext (add_neg_cancel _) (neg_add_cancel _)
  · have hd : dl i.succ (0 : Fin 4) = 0 := if_neg (Fin.succ_ne_zero i)
    rw [hd, mul_zero, mul_zero, zero_smul]
    show ((sgm i *ᵥ (-u), sgm i *ᵥ v) + (sgm i *ᵥ u, -(sgm i *ᵥ v)) : V4 × V4) = 0
    rw [Matrix.mulVec_neg]
    exact Prod.ext (neg_add_cancel _) (add_neg_cancel _)
  · have hs : sgn i.succ = 1 := rfl
    rw [dl_succ, hs, one_mul]
    exact Prod.ext (sgm_clifford i j u) (sgm_clifford i j v)

end CFT.S3Op
