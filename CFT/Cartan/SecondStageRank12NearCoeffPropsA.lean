/-
  係数多項式 c_ij（行 0〜7 の非零成分）の連続性と零点 x* での値。
-/
import CFT.Cartan.SecondStageRank12NearCoeffs


open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- 行 0 の E 3 の係数多項式は係数について連続である -/
theorem c0_3_continuous :
    Continuous fun x : Fin 7 → ℝ => c0_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c0_3]
  fun_prop

/-- 行 0 の E 3 の係数多項式の x* での値 -/
theorem c0_3_star : c0_3 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -1024 := by
  simp only [c0_3]
  norm_num

/-- 行 0 の E 6 の係数多項式は係数について連続である -/
theorem c0_6_continuous :
    Continuous fun x : Fin 7 → ℝ => c0_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c0_6]
  fun_prop

/-- 行 0 の E 6 の係数多項式の x* での値 -/
theorem c0_6_star : c0_6 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 512 := by
  simp only [c0_6]
  norm_num

/-- 行 1 の E 0 の係数多項式は係数について連続である -/
theorem c1_0_continuous :
    Continuous fun x : Fin 7 → ℝ => c1_0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c1_0]
  fun_prop

/-- 行 1 の E 0 の係数多項式の x* での値 -/
theorem c1_0_star : c1_0 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 2048 := by
  simp only [c1_0]
  norm_num

/-- 行 1 の E 10 の係数多項式は係数について連続である -/
theorem c1_10_continuous :
    Continuous fun x : Fin 7 → ℝ => c1_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c1_10]
  fun_prop

/-- 行 1 の E 10 の係数多項式の x* での値 -/
theorem c1_10_star : c1_10 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 512 := by
  simp only [c1_10]
  norm_num

/-- 行 2 の E 4 の係数多項式は係数について連続である -/
theorem c2_4_continuous :
    Continuous fun x : Fin 7 → ℝ => c2_4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c2_4]
  fun_prop

/-- 行 2 の E 4 の係数多項式の x* での値 -/
theorem c2_4_star : c2_4 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 512 := by
  simp only [c2_4]
  norm_num

/-- 行 2 の E 11 の係数多項式は係数について連続である -/
theorem c2_11_continuous :
    Continuous fun x : Fin 7 → ℝ => c2_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c2_11]
  fun_prop

/-- 行 2 の E 11 の係数多項式の x* での値 -/
theorem c2_11_star : c2_11 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 256 := by
  simp only [c2_11]
  norm_num

/-- 行 3 の E 2 の係数多項式は係数について連続である -/
theorem c3_2_continuous :
    Continuous fun x : Fin 7 → ℝ => c3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c3_2]
  fun_prop

/-- 行 3 の E 2 の係数多項式の x* での値 -/
theorem c3_2_star : c3_2 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -2048 := by
  simp only [c3_2]
  norm_num

/-- 行 3 の E 7 の係数多項式は係数について連続である -/
theorem c3_7_continuous :
    Continuous fun x : Fin 7 → ℝ => c3_7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c3_7]
  fun_prop

/-- 行 3 の E 7 の係数多項式の x* での値 -/
theorem c3_7_star : c3_7 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 4096 := by
  simp only [c3_7]
  norm_num

/-- 行 4 の E 1 の係数多項式は係数について連続である -/
theorem c4_1_continuous :
    Continuous fun x : Fin 7 → ℝ => c4_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c4_1]
  fun_prop

/-- 行 4 の E 1 の係数多項式の x* での値 -/
theorem c4_1_star : c4_1 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 2048 := by
  simp only [c4_1]
  norm_num

/-- 行 4 の E 11 の係数多項式は係数について連続である -/
theorem c4_11_continuous :
    Continuous fun x : Fin 7 → ℝ => c4_11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c4_11]
  fun_prop

/-- 行 4 の E 11 の係数多項式の x* での値 -/
theorem c4_11_star : c4_11 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -1024 := by
  simp only [c4_11]
  norm_num

/-- 行 5 の E 5 の係数多項式は係数について連続である -/
theorem c5_5_continuous :
    Continuous fun x : Fin 7 → ℝ => c5_5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c5_5]
  fun_prop

/-- 行 5 の E 5 の係数多項式の x* での値 -/
theorem c5_5_star : c5_5 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 8192 := by
  simp only [c5_5]
  norm_num

/-- 行 5 の E 10 の係数多項式は係数について連続である -/
theorem c5_10_continuous :
    Continuous fun x : Fin 7 → ℝ => c5_10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c5_10]
  fun_prop

/-- 行 5 の E 10 の係数多項式の x* での値 -/
theorem c5_10_star : c5_10 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -2048 := by
  simp only [c5_10]
  norm_num

/-- 行 6 の E 2 の係数多項式は係数について連続である -/
theorem c6_2_continuous :
    Continuous fun x : Fin 7 → ℝ => c6_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c6_2]
  fun_prop

/-- 行 6 の E 2 の係数多項式の x* での値 -/
theorem c6_2_star : c6_2 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = -2 := by
  simp only [c6_2]
  norm_num

/-- 行 6 の E 8 の係数多項式は係数について連続である -/
theorem c6_8_continuous :
    Continuous fun x : Fin 7 → ℝ => c6_8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c6_8]
  fun_prop

/-- 行 6 の E 8 の係数多項式の x* での値 -/
theorem c6_8_star : c6_8 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 4 := by
  simp only [c6_8]
  norm_num

/-- 行 7 の E 6 の係数多項式は係数について連続である -/
theorem c7_6_continuous :
    Continuous fun x : Fin 7 → ℝ => c7_6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c7_6]
  fun_prop

/-- 行 7 の E 6 の係数多項式の x* での値 -/
theorem c7_6_star : c7_6 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 2 := by
  simp only [c7_6]
  norm_num

/-- 行 7 の E 9 の係数多項式は係数について連続である -/
theorem c7_9_continuous :
    Continuous fun x : Fin 7 → ℝ => c7_9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) := by
  simp only [c7_9]
  fun_prop

/-- 行 7 の E 9 の係数多項式の x* での値 -/
theorem c7_9_star : c7_9 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) = 4 := by
  simp only [c7_9]
  norm_num

end CFT.Cartan.SecondStageRank12Near
