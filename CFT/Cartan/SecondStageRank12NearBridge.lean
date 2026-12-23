/-
  選んだ 12 本の行の E の部分と、係数多項式による一次結合表示との一致。
  あわせて零点 x* での明示的な一次式を与える。
-/
import CFT.Cartan.SecondStageRank12NearCoeffPropsB


open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- 捩れの式 0の E の部分は係数多項式と E の一次結合である -/
theorem row0_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row0 l0 l1 l2 al be ga et E
      = c0_3 l0 l1 l2 al be ga et * E 3 + c0_6 l0 l1 l2 al be ga et * E 6 := by
  simp only [row0, n0, c0_3, c0_6]
  ring

/-- 捩れの式 0の E の部分は x* で明示的な一次式になる -/
theorem row0_star (E : Fin 12 → ℝ) :
    row0 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (-1024) * E 3 + (512) * E 6 := by
  rw [row0_bridge, c0_3_star, c0_6_star]

/-- 捩れの式 1の E の部分は係数多項式と E の一次結合である -/
theorem row1_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row1 l0 l1 l2 al be ga et E
      = c1_0 l0 l1 l2 al be ga et * E 0 + c1_10 l0 l1 l2 al be ga et * E 10 := by
  simp only [row1, n1, c1_0, c1_10]
  ring

/-- 捩れの式 1の E の部分は x* で明示的な一次式になる -/
theorem row1_star (E : Fin 12 → ℝ) :
    row1 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (2048) * E 0 + (512) * E 10 := by
  rw [row1_bridge, c1_0_star, c1_10_star]

/-- 捩れの式 2の E の部分は係数多項式と E の一次結合である -/
theorem row2_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row2 l0 l1 l2 al be ga et E
      = c2_4 l0 l1 l2 al be ga et * E 4 + c2_11 l0 l1 l2 al be ga et * E 11 := by
  simp only [row2, n2, c2_4, c2_11]
  ring

/-- 捩れの式 2の E の部分は x* で明示的な一次式になる -/
theorem row2_star (E : Fin 12 → ℝ) :
    row2 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (512) * E 4 + (256) * E 11 := by
  rw [row2_bridge, c2_4_star, c2_11_star]

/-- 捩れの式 3の E の部分は係数多項式と E の一次結合である -/
theorem row3_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row3 l0 l1 l2 al be ga et E
      = c3_2 l0 l1 l2 al be ga et * E 2 + c3_7 l0 l1 l2 al be ga et * E 7 := by
  simp only [row3, n3, c3_2, c3_7]
  ring

/-- 捩れの式 3の E の部分は x* で明示的な一次式になる -/
theorem row3_star (E : Fin 12 → ℝ) :
    row3 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (-2048) * E 2 + (4096) * E 7 := by
  rw [row3_bridge, c3_2_star, c3_7_star]

/-- 捩れの式 4の E の部分は係数多項式と E の一次結合である -/
theorem row4_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row4 l0 l1 l2 al be ga et E
      = c4_1 l0 l1 l2 al be ga et * E 1 + c4_11 l0 l1 l2 al be ga et * E 11 := by
  simp only [row4, n4, c4_1, c4_11]
  ring

/-- 捩れの式 4の E の部分は x* で明示的な一次式になる -/
theorem row4_star (E : Fin 12 → ℝ) :
    row4 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (2048) * E 1 + (-1024) * E 11 := by
  rw [row4_bridge, c4_1_star, c4_11_star]

/-- 捩れの式 5の E の部分は係数多項式と E の一次結合である -/
theorem row5_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row5 l0 l1 l2 al be ga et E
      = c5_5 l0 l1 l2 al be ga et * E 5 + c5_10 l0 l1 l2 al be ga et * E 10 := by
  simp only [row5, n5, c5_5, c5_10]
  ring

/-- 捩れの式 5の E の部分は x* で明示的な一次式になる -/
theorem row5_star (E : Fin 12 → ℝ) :
    row5 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (8192) * E 5 + (-2048) * E 10 := by
  rw [row5_bridge, c5_5_star, c5_10_star]

/-- 捩れの式 7の E の部分は係数多項式と E の一次結合である -/
theorem row6_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row6 l0 l1 l2 al be ga et E
      = c6_2 l0 l1 l2 al be ga et * E 2 + c6_8 l0 l1 l2 al be ga et * E 8 := by
  simp only [row6, n7, c6_2, c6_8]
  ring

/-- 捩れの式 7の E の部分は x* で明示的な一次式になる -/
theorem row6_star (E : Fin 12 → ℝ) :
    row6 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (-2) * E 2 + (4) * E 8 := by
  rw [row6_bridge, c6_2_star, c6_8_star]

/-- 捩れの式 8の E の部分は係数多項式と E の一次結合である -/
theorem row7_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row7 l0 l1 l2 al be ga et E
      = c7_6 l0 l1 l2 al be ga et * E 6 + c7_9 l0 l1 l2 al be ga et * E 9 := by
  simp only [row7, n8, c7_6, c7_9]
  ring

/-- 捩れの式 8の E の部分は x* で明示的な一次式になる -/
theorem row7_star (E : Fin 12 → ℝ) :
    row7 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (2) * E 6 + (4) * E 9 := by
  rw [row7_bridge, c7_6_star, c7_9_star]

/-- e₀(e₀B) の行の E の部分は係数多項式と E の一次結合である -/
theorem row8_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row8 l0 l1 l2 al be ga et E
      = c8_0 l0 l1 l2 al be ga et * E 0 + c8_1 l0 l1 l2 al be ga et * E 1 + c8_2 l0 l1 l2 al be ga et * E 2 + c8_3 l0 l1 l2 al be ga et * E 3 := by
  simp only [row8, L0j, c8_0, c8_1, c8_2, c8_3]
  ring

/-- e₀(e₀B) の行の E の部分は x* で明示的な一次式になる -/
theorem row8_star (E : Fin 12 → ℝ) :
    row8 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (-160) * E 0 + (-288) * E 1 + (64) * E 2 + (-128) * E 3 := by
  rw [row8_bridge, c8_0_star, c8_1_star, c8_2_star, c8_3_star]

/-- e₁(e₀B) の行の E の部分は係数多項式と E の一次結合である -/
theorem row9_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row9 l0 l1 l2 al be ga et E
      = c9_4 l0 l1 l2 al be ga et * E 4 + c9_5 l0 l1 l2 al be ga et * E 5 + c9_6 l0 l1 l2 al be ga et * E 6 + c9_7 l0 l1 l2 al be ga et * E 7 := by
  simp only [row9, L0j, c9_4, c9_5, c9_6, c9_7]
  ring

/-- e₁(e₀B) の行の E の部分は x* で明示的な一次式になる -/
theorem row9_star (E : Fin 12 → ℝ) :
    row9 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (-160) * E 4 + (-288) * E 5 + (64) * E 6 + (-128) * E 7 := by
  rw [row9_bridge, c9_4_star, c9_5_star, c9_6_star, c9_7_star]

/-- e₂(e₀B) の行の E の部分は係数多項式と E の一次結合である -/
theorem row10_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row10 l0 l1 l2 al be ga et E
      = c10_8 l0 l1 l2 al be ga et * E 8 + c10_9 l0 l1 l2 al be ga et * E 9 + c10_10 l0 l1 l2 al be ga et * E 10 + c10_11 l0 l1 l2 al be ga et * E 11 := by
  simp only [row10, L0j, c10_8, c10_9, c10_10, c10_11]
  ring

/-- e₂(e₀B) の行の E の部分は x* で明示的な一次式になる -/
theorem row10_star (E : Fin 12 → ℝ) :
    row10 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (-160) * E 8 + (-288) * E 9 + (64) * E 10 + (-128) * E 11 := by
  rw [row10_bridge, c10_8_star, c10_9_star, c10_10_star, c10_11_star]

/-- e₂(e₁B) の行の E の部分は係数多項式と E の一次結合である -/
theorem row11_bridge (l0 l1 l2 al be ga et : ℝ) (E : Fin 12 → ℝ) :
    row11 l0 l1 l2 al be ga et E
      = c11_8 l0 l1 l2 al be ga et * E 8 + c11_9 l0 l1 l2 al be ga et * E 9 + c11_10 l0 l1 l2 al be ga et * E 10 + c11_11 l0 l1 l2 al be ga et * E 11 := by
  simp only [row11, L1j, c11_8, c11_9, c11_10, c11_11]
  ring

/-- e₂(e₁B) の行の E の部分は x* で明示的な一次式になる -/
theorem row11_star (E : Fin 12 → ℝ) :
    row11 0 (-4) (-2) (-1 / 32) (-1 / 32) (-1 / 16) (3 / 32) E = (288) * E 8 + (160) * E 9 + (-64) * E 10 + (128) * E 11 := by
  rw [row11_bridge, c11_8_star, c11_9_star, c11_10_star, c11_11_star]

end CFT.Cartan.SecondStageRank12Near
