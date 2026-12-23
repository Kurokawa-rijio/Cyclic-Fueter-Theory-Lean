/-
  x* の近傍で選んだ 12 本の行がすべて零なら E = 0 であること。
-/
import CFT.Cartan.SecondStageRank12NearInjective

open Filter Topology
open scoped Matrix

namespace CFT.Cartan.SecondStageRank12Near

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- x* の近傍で選んだ 12 本の行がすべて零なら E = 0 である -/
theorem eq_zero_near_selRow :
    ∀ᶠ x in 𝓝 xStar, ∀ E : Fin 12 → ℝ,
      (∀ i, selRow i (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0) → E = 0 := by
  filter_upwards [eq_zero_near] with x hx E hE
  apply hx
  have h0 : row0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 0
  have m0 : (minorC x *ᵥ E) 0 = 0 :=
    (minorC_mulVec_0 x E).trans
      ((row0_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h0)
  have h1 : row1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 1
  have m1 : (minorC x *ᵥ E) 1 = 0 :=
    (minorC_mulVec_1 x E).trans
      ((row1_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h1)
  have h2 : row2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 2
  have m2 : (minorC x *ᵥ E) 2 = 0 :=
    (minorC_mulVec_2 x E).trans
      ((row2_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h2)
  have h3 : row3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 3
  have m3 : (minorC x *ᵥ E) 3 = 0 :=
    (minorC_mulVec_3 x E).trans
      ((row3_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h3)
  have h4 : row4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 4
  have m4 : (minorC x *ᵥ E) 4 = 0 :=
    (minorC_mulVec_4 x E).trans
      ((row4_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h4)
  have h5 : row5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 5
  have m5 : (minorC x *ᵥ E) 5 = 0 :=
    (minorC_mulVec_5 x E).trans
      ((row5_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h5)
  have h6 : row6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 6
  have m6 : (minorC x *ᵥ E) 6 = 0 :=
    (minorC_mulVec_6 x E).trans
      ((row6_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h6)
  have h7 : row7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 7
  have m7 : (minorC x *ᵥ E) 7 = 0 :=
    (minorC_mulVec_7 x E).trans
      ((row7_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h7)
  have h8 : row8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 8
  have m8 : (minorC x *ᵥ E) 8 = 0 :=
    (minorC_mulVec_8 x E).trans
      ((row8_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h8)
  have h9 : row9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 9
  have m9 : (minorC x *ᵥ E) 9 = 0 :=
    (minorC_mulVec_9 x E).trans
      ((row9_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h9)
  have h10 : row10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 10
  have m10 : (minorC x *ᵥ E) 10 = 0 :=
    (minorC_mulVec_10 x E).trans
      ((row10_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h10)
  have h11 : row11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E = 0 := hE 11
  have m11 : (minorC x *ᵥ E) 11 = 0 :=
    (minorC_mulVec_11 x E).trans
      ((row11_bridge (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) E).symm.trans h11)
  funext i
  fin_cases i
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · exact m8
  · exact m9
  · exact m10
  · exact m11

end CFT.Cartan.SecondStageRank12Near
