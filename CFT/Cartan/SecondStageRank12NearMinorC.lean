/-
  係数多項式による小行列 minorC と選んだ 12 本の行 selRow。
  小行列の成分は係数について連続であり、E との積の各成分は
  係数多項式による一次式である。
-/
import CFT.Cartan.SecondStageRank12NearBridge


open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- 係数多項式による小行列（非零成分以外は 0） -/
def minorC (x : Fin 7 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  ![
    ![0, 0, 0, c0_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, c0_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, 0],
    ![c1_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, 0, 0, 0, 0, 0, c1_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0],
    ![0, 0, 0, 0, c2_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, 0, 0, c2_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)],
    ![0, 0, c3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, c3_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0],
    ![0, c4_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, 0, 0, 0, 0, 0, c4_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)],
    ![0, 0, 0, 0, 0, c5_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, c5_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0],
    ![0, 0, c6_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, 0, c6_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, c7_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, c7_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0],
    ![c8_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c8_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c8_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c8_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, c9_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c9_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c9_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c9_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, c10_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c10_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c10_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c10_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)],
    ![0, 0, 0, 0, 0, 0, 0, 0, c11_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c11_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c11_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6), c11_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)]]

/-- 選んだ 12 本の行 -/
def selRow : Fin 12 → (l0 l1 l2 al be ga et : ℝ) → (Fin 12 → ℝ) → ℝ :=
  ![row0, row1, row2, row3, row4, row5, row6, row7,
    row8, row9, row10, row11]

/-- Fin 12 上の和の展開（castSucc による帰納で得る） -/
theorem sum_univ_twelve (f : Fin 12 → ℝ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- 12×12 行列とベクトルの積の成分は、行の成分とベクトルの成分の積の和である -/
theorem mulVec_fin12_apply (M : Matrix (Fin 12) (Fin 12) ℝ) (E : Fin 12 → ℝ) (i : Fin 12) :
    (M *ᵥ E) i = M i 0 * E 0 + M i 1 * E 1 + M i 2 * E 2 + M i 3 * E 3 + M i 4 * E 4
      + M i 5 * E 5 + M i 6 * E 6 + M i 7 * E 7 + M i 8 * E 8 + M i 9 * E 9
      + M i 10 * E 10 + M i 11 * E 11 := by
  simp only [Matrix.mulVec, dotProduct, sum_univ_twelve]

/-- 小行列の成分は係数について連続である -/
theorem minorC_continuous : Continuous minorC := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [minorC, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_succ, Matrix.cons_val_succ', Fin.isValue] <;>
    first
      | exact continuous_const
      | exact c0_3_continuous
      | exact c0_6_continuous
      | exact c1_0_continuous
      | exact c1_10_continuous
      | exact c2_4_continuous
      | exact c2_11_continuous
      | exact c3_2_continuous
      | exact c3_7_continuous
      | exact c4_1_continuous
      | exact c4_11_continuous
      | exact c5_5_continuous
      | exact c5_10_continuous
      | exact c6_2_continuous
      | exact c6_8_continuous
      | exact c7_6_continuous
      | exact c7_9_continuous
      | exact c8_0_continuous
      | exact c8_1_continuous
      | exact c8_2_continuous
      | exact c8_3_continuous
      | exact c9_4_continuous
      | exact c9_5_continuous
      | exact c9_6_continuous
      | exact c9_7_continuous
      | exact c10_8_continuous
      | exact c10_9_continuous
      | exact c10_10_continuous
      | exact c10_11_continuous
      | exact c11_8_continuous
      | exact c11_9_continuous
      | exact c11_10_continuous
      | exact c11_11_continuous

/-- 小行列と E の積の第 0 成分は、捩れの式 0の係数多項式による一次式である -/
theorem minorC_mulVec_0 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 0 = c0_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 3 + c0_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + c0_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 3 + 0 * E 4 + 0 * E 5 + c0_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + 0 * E 7 + 0 * E 8 + 0 * E 9 + 0 * E 10 + 0 * E 11 = c0_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 3 + c0_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6
  ring

/-- 小行列と E の積の第 1 成分は、捩れの式 1の係数多項式による一次式である -/
theorem minorC_mulVec_1 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 1 = c1_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 0 + c1_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 := by
  rw [mulVec_fin12_apply]
  show c1_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + 0 * E 8 + 0 * E 9 + c1_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + 0 * E 11 = c1_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 0 + c1_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10
  ring

/-- 小行列と E の積の第 2 成分は、捩れの式 2の係数多項式による一次式である -/
theorem minorC_mulVec_2 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 2 = c2_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 4 + c2_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + c2_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + 0 * E 8 + 0 * E 9 + 0 * E 10 + c2_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 = c2_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 4 + c2_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11
  ring

/-- 小行列と E の積の第 3 成分は、捩れの式 3の係数多項式による一次式である -/
theorem minorC_mulVec_3 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 3 = c3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c3_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 7 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + c3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + c3_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 7 + 0 * E 8 + 0 * E 9 + 0 * E 10 + 0 * E 11 = c3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c3_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 7
  ring

/-- 小行列と E の積の第 4 成分は、捩れの式 4の係数多項式による一次式である -/
theorem minorC_mulVec_4 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 4 = c4_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 1 + c4_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + c4_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 1 + 0 * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + 0 * E 8 + 0 * E 9 + 0 * E 10 + c4_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 = c4_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 1 + c4_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11
  ring

/-- 小行列と E の積の第 5 成分は、捩れの式 5の係数多項式による一次式である -/
theorem minorC_mulVec_5 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 5 = c5_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 5 + c5_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + 0 * E 4 + c5_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 5 + 0 * E 6 + 0 * E 7 + 0 * E 8 + 0 * E 9 + c5_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + 0 * E 11 = c5_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 5 + c5_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10
  ring

/-- 小行列と E の積の第 6 成分は、捩れの式 7の係数多項式による一次式である -/
theorem minorC_mulVec_6 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 6 = c6_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c6_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + c6_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + c6_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + 0 * E 9 + 0 * E 10 + 0 * E 11 = c6_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c6_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8
  ring

/-- 小行列と E の積の第 7 成分は、捩れの式 8の係数多項式による一次式である -/
theorem minorC_mulVec_7 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 7 = c7_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + c7_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + c7_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + 0 * E 7 + 0 * E 8 + c7_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + 0 * E 10 + 0 * E 11 = c7_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + c7_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9
  ring

/-- 小行列と E の積の第 8 成分は、e₀(e₀B) の行の係数多項式による一次式である -/
theorem minorC_mulVec_8 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 8 = c8_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 0 + c8_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 1 + c8_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c8_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 3 := by
  rw [mulVec_fin12_apply]
  show c8_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 0 + c8_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 1 + c8_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c8_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + 0 * E 8 + 0 * E 9 + 0 * E 10 + 0 * E 11 = c8_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 0 + c8_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 1 + c8_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 2 + c8_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 3
  ring

/-- 小行列と E の積の第 9 成分は、e₁(e₀B) の行の係数多項式による一次式である -/
theorem minorC_mulVec_9 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 9 = c9_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 4 + c9_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 5 + c9_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + c9_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 7 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + c9_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 4 + c9_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 5 + c9_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + c9_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 7 + 0 * E 8 + 0 * E 9 + 0 * E 10 + 0 * E 11 = c9_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 4 + c9_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 5 + c9_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 6 + c9_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 7
  ring

/-- 小行列と E の積の第 10 成分は、e₂(e₀B) の行の係数多項式による一次式である -/
theorem minorC_mulVec_10 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 10 = c10_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + c10_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + c10_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + c10_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + c10_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + c10_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + c10_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + c10_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 = c10_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + c10_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + c10_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + c10_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11
  ring

/-- 小行列と E の積の第 11 成分は、e₂(e₁B) の行の係数多項式による一次式である -/
theorem minorC_mulVec_11 (x : Fin 7 → ℝ) (E : Fin 12 → ℝ) :
    (minorC x *ᵥ E) 11 = c11_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + c11_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + c11_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + c11_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 := by
  rw [mulVec_fin12_apply]
  show 0 * E 0 + 0 * E 1 + 0 * E 2 + 0 * E 3 + 0 * E 4 + 0 * E 5 + 0 * E 6 + 0 * E 7 + c11_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + c11_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + c11_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + c11_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11 = c11_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 8 + c11_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 9 + c11_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 10 + c11_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) * E 11
  ring

end CFT.Cartan.SecondStageRank12Near
