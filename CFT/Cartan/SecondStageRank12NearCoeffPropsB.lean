/-
  係数多項式 c_ij（行 8〜11 の非零成分）の連続性と零点 x* での値。
-/
import CFT.Cartan.SecondStageRank12NearCoeffPropsA


open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- 行 8 の E 0 の係数多項式は係数について連続である -/
theorem c8_0_continuous :
    Continuous fun x : Fin 7 → ℝ => c8_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c8_0]
  fun_prop

/-- 行 8 の E 0 の係数多項式の x* での値 -/
theorem c8_0_star : c8_0 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -160 := by
  simp only [c8_0]
  norm_num

/-- 行 8 の E 1 の係数多項式は係数について連続である -/
theorem c8_1_continuous :
    Continuous fun x : Fin 7 → ℝ => c8_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c8_1]
  fun_prop

/-- 行 8 の E 1 の係数多項式の x* での値 -/
theorem c8_1_star : c8_1 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -288 := by
  simp only [c8_1]
  norm_num

/-- 行 8 の E 2 の係数多項式は係数について連続である -/
theorem c8_2_continuous :
    Continuous fun x : Fin 7 → ℝ => c8_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c8_2]
  fun_prop

/-- 行 8 の E 2 の係数多項式の x* での値 -/
theorem c8_2_star : c8_2 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 64 := by
  simp only [c8_2]
  norm_num

/-- 行 8 の E 3 の係数多項式は係数について連続である -/
theorem c8_3_continuous :
    Continuous fun x : Fin 7 → ℝ => c8_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c8_3]
  fun_prop

/-- 行 8 の E 3 の係数多項式の x* での値 -/
theorem c8_3_star : c8_3 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -128 := by
  simp only [c8_3]
  norm_num

/-- 行 9 の E 4 の係数多項式は係数について連続である -/
theorem c9_4_continuous :
    Continuous fun x : Fin 7 → ℝ => c9_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c9_4]
  fun_prop

/-- 行 9 の E 4 の係数多項式の x* での値 -/
theorem c9_4_star : c9_4 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -160 := by
  simp only [c9_4]
  norm_num

/-- 行 9 の E 5 の係数多項式は係数について連続である -/
theorem c9_5_continuous :
    Continuous fun x : Fin 7 → ℝ => c9_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c9_5]
  fun_prop

/-- 行 9 の E 5 の係数多項式の x* での値 -/
theorem c9_5_star : c9_5 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -288 := by
  simp only [c9_5]
  norm_num

/-- 行 9 の E 6 の係数多項式は係数について連続である -/
theorem c9_6_continuous :
    Continuous fun x : Fin 7 → ℝ => c9_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c9_6]
  fun_prop

/-- 行 9 の E 6 の係数多項式の x* での値 -/
theorem c9_6_star : c9_6 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 64 := by
  simp only [c9_6]
  norm_num

/-- 行 9 の E 7 の係数多項式は係数について連続である -/
theorem c9_7_continuous :
    Continuous fun x : Fin 7 → ℝ => c9_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c9_7]
  fun_prop

/-- 行 9 の E 7 の係数多項式の x* での値 -/
theorem c9_7_star : c9_7 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -128 := by
  simp only [c9_7]
  norm_num

/-- 行 10 の E 8 の係数多項式は係数について連続である -/
theorem c10_8_continuous :
    Continuous fun x : Fin 7 → ℝ => c10_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c10_8]
  fun_prop

/-- 行 10 の E 8 の係数多項式の x* での値 -/
theorem c10_8_star : c10_8 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -160 := by
  simp only [c10_8]
  norm_num

/-- 行 10 の E 9 の係数多項式は係数について連続である -/
theorem c10_9_continuous :
    Continuous fun x : Fin 7 → ℝ => c10_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c10_9]
  fun_prop

/-- 行 10 の E 9 の係数多項式の x* での値 -/
theorem c10_9_star : c10_9 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -288 := by
  simp only [c10_9]
  norm_num

/-- 行 10 の E 10 の係数多項式は係数について連続である -/
theorem c10_10_continuous :
    Continuous fun x : Fin 7 → ℝ => c10_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c10_10]
  fun_prop

/-- 行 10 の E 10 の係数多項式の x* での値 -/
theorem c10_10_star : c10_10 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 64 := by
  simp only [c10_10]
  norm_num

/-- 行 10 の E 11 の係数多項式は係数について連続である -/
theorem c10_11_continuous :
    Continuous fun x : Fin 7 → ℝ => c10_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c10_11]
  fun_prop

/-- 行 10 の E 11 の係数多項式の x* での値 -/
theorem c10_11_star : c10_11 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -128 := by
  simp only [c10_11]
  norm_num

/-- 行 11 の E 8 の係数多項式は係数について連続である -/
theorem c11_8_continuous :
    Continuous fun x : Fin 7 → ℝ => c11_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c11_8]
  fun_prop

/-- 行 11 の E 8 の係数多項式の x* での値 -/
theorem c11_8_star : c11_8 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 288 := by
  simp only [c11_8]
  norm_num

/-- 行 11 の E 9 の係数多項式は係数について連続である -/
theorem c11_9_continuous :
    Continuous fun x : Fin 7 → ℝ => c11_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c11_9]
  fun_prop

/-- 行 11 の E 9 の係数多項式の x* での値 -/
theorem c11_9_star : c11_9 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 160 := by
  simp only [c11_9]
  norm_num

/-- 行 11 の E 10 の係数多項式は係数について連続である -/
theorem c11_10_continuous :
    Continuous fun x : Fin 7 → ℝ => c11_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c11_10]
  fun_prop

/-- 行 11 の E 10 の係数多項式の x* での値 -/
theorem c11_10_star : c11_10 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -64 := by
  simp only [c11_10]
  norm_num

/-- 行 11 の E 11 の係数多項式は係数について連続である -/
theorem c11_11_continuous :
    Continuous fun x : Fin 7 → ℝ => c11_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c11_11]
  fun_prop

/-- 行 11 の E 11 の係数多項式の x* での値 -/
theorem c11_11_star : c11_11 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 128 := by
  simp only [c11_11]
  norm_num

end CFT.Cartan.SecondStageRank12Near
