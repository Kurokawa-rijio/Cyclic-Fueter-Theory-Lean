/-
  鍵 K3（XV.10-T の線形化）：帽子の上のゲージ場の応力テンソルの 1 次の項（代数の部分）。

  枠 (∂_η, X_a) での Yang–Mills の応力 T_μν = F^i_μκ F^i_ν{}^κ − ¼ g_μν F^i_κλ F^{iκλ}（`tm`、結合定数は 1）を、
  計量 U(m + e P) とゲージ場 al·δ^i_a + e Q_ia（al = −(1 + f)）について e の 1 次まで計算する（`tm_all`）：
      T_00 = (3/2)U⁻¹(f′² + K²)、T_0a = 0、
      T_ab = ½U⁻²(f′² + K²) g_ab + e U⁻¹[2f′Q′ − 2K(C + f)Q + (f′² − K²)P]_ab、 K = f² − 1、C = D + 3。
  g_ab は摂動を含む計量。最後の括弧が非等方な応力。種類：定理（代数）。
-/
import CFT.Quantum.FrameYangMillsLinear

set_option maxHeartbeats 1000000

namespace CFT.FrameEin

variable {R : Type*} [CommRing R]

/-- F^i_b{}^κ = g^{κλ}F^i_bλ（定義） -/
def fl (J : Jet R) (B : GJet R) (i b κ : Fin 4) : R := ∑ l, J.gi κ l * fs B i b l

/-- F^i_μν F^{iμν}（定義） -/
def fsq (J : Jet R) (B : GJet R) : R := ∑ i, ∑ μ, ∑ ν, fs B i μ ν * fu J B i μ ν

/-- Yang–Mills の応力 T_ab = F^i_aκ F^i_b{}^κ − ¼ g_ab F²（定義、¼ = hf²） -/
def tm (hf : R) (J : Jet R) (B : GJet R) (a b : Fin 4) : R := ∑ i, ∑ κ, fl J B i b κ * fs B i a κ - hf * hf * J.g a b * fsq J B

/-- 非等方な応力（定義、U⁻¹ を除いた部分）：2f′Q′ − 2K((D + 3)Q + fQ) + (f′² − K²)P、f = −(1 + al)、f′ = −al1 -/
def anis (al al1 : R) (P Q : Fin 6 → R) (G : Fin 4 → Fin 6 → R) (m : Fin 6) : R :=
  -2 * al1 * G 0 m - 2 * ((1 + al) * (1 + al) - 1) * (rotL G m + (2 - al) * Q m)
    + (al1 * al1 - ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * P m

section calcs

variable {U Ui U1 U2 e hf al al1 al2 : R} {P Q : Fin 6 → R} {D G : Fin 4 → Fin 6 → R} {DD GG : Fin 4 → Fin 4 → Fin 6 → R}

local notation "JJ" => pj U Ui U1 U2 e P D DD
local notation "AJ" => pa al al1 al2 e Q G GG

/-- ゲージの添字 0 の成分は 0 -/
@[frame_ein]
theorem fs_zero (μ ν : Fin 4) : fs AJ 0 μ ν = 0 := by
  have h1 : ∀ μ, ((de 0 μ : ℤ) : R) = 0 := fun μ => by rw [show de 0 μ = 0 from by revert μ; decide, Int.cast_zero]
  have h2 : ∀ (p : Fin 6 → R) μ, sy p 0 μ = 0 := fun p μ => by rcases fin4 μ with rfl | rfl | rfl | rfl <;> rfl
  have h3 : ∀ j k, ((ep 0 j k : ℤ) : R) = 0 := fun j k => by rw [show ep 0 j k = 0 from by revert j k; decide, Int.cast_zero]
  unfold fs
  simp only [pa_dA, pa_A, h1, h2, h3, mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]

/-- 表の値を代入して、条件の一次結合として確かめる（計算用） -/
local macro "fr_calc" d:ident "using" t:term : tactic =>
  `(tactic| simp only [$d:ident, Fin.sum_univ_four, frame_ein, anis] <;> linear_combination ($t))

section tables

/-! F^i_b{}^κ の値 -/

@[frame_ein]
theorem fl_v10 [c : CtU U Ui e] :
    fl JJ AJ 1 0 0 = 0 ∧
    fl JJ AJ 1 0 1 = G 0 0 * Ui * e + Ui * al1 - P 0 * Ui * al1 * e ∧
    fl JJ AJ 1 0 2 = G 0 1 * Ui * e - P 1 * Ui * al1 * e ∧
    fl JJ AJ 1 0 3 = G 0 2 * Ui * e - P 2 * Ui * al1 * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (-G 0 0 * P 0 * Ui - G 0 1 * P 1 * Ui - G 0 2 * P 2 * Ui) * c.he
  · fr_calc fl using (-G 0 0 * P 1 * Ui - G 0 1 * P 3 * Ui - G 0 2 * P 4 * Ui) * c.he
  · fr_calc fl using (-G 0 0 * P 2 * Ui - G 0 1 * P 4 * Ui - G 0 2 * P 5 * Ui) * c.he

@[frame_ein]
theorem fl_v11 [c : CtU U Ui e] :
    fl JJ AJ 1 1 0 = G 0 0 * Ui * e + Ui * al1 ∧
    fl JJ AJ 1 1 1 = 0 ∧
    fl JJ AJ 1 1 2 = 2 * Q 2 * Ui * e + G 1 1 * Ui * e - G 2 0 * Ui * e - Q 2 * Ui * al * e ∧
    fl JJ AJ 1 1 3 = G 1 2 * Ui * e + Q 1 * Ui * al * e - 2 * Q 1 * Ui * e - G 3 0 * Ui * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 2 * Q 1 * Ui + G 2 0 * P 1 * Ui + G 3 0 * P 2 * Ui + P 1 * Q 2 * Ui * al - 2 * P 1 * Q 2 * Ui - G 1 1 * P 1 * Ui - G 1 2 * P 2 * Ui - P 2 * Q 1 * Ui * al) * c.he
  · fr_calc fl using (2 * P 4 * Q 1 * Ui + G 2 0 * P 3 * Ui + G 3 0 * P 4 * Ui + P 3 * Q 2 * Ui * al - 2 * P 3 * Q 2 * Ui - G 1 1 * P 3 * Ui - G 1 2 * P 4 * Ui - P 4 * Q 1 * Ui * al) * c.he
  · fr_calc fl using (2 * P 5 * Q 1 * Ui + G 2 0 * P 4 * Ui + G 3 0 * P 5 * Ui + P 4 * Q 2 * Ui * al - 2 * P 4 * Q 2 * Ui - G 1 1 * P 4 * Ui - G 1 2 * P 5 * Ui - P 5 * Q 1 * Ui * al) * c.he

@[frame_ein]
theorem fl_v12 [c : CtU U Ui e] :
    fl JJ AJ 1 2 0 = G 0 1 * Ui * e ∧
    fl JJ AJ 1 2 1 = G 2 0 * Ui * e + Q 2 * Ui * al * e - 2 * P 2 * Ui * al * e - 2 * Q 2 * Ui * e - G 1 1 * Ui * e - P 2 * Ui * al * al * e ∧
    fl JJ AJ 1 2 2 = -2 * P 4 * Ui * al * e - P 4 * Ui * al * al * e ∧
    fl JJ AJ 1 2 3 = 2 * Q 0 * Ui * e + 2 * Ui * al + G 2 2 * Ui * e + Q 3 * Ui * al * e + Q 5 * Ui * al * e + Ui * al * al - 2 * P 5 * Ui * al * e - G 3 1 * Ui * e - P 5 * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 0 * Q 2 * Ui + G 1 1 * P 0 * Ui + G 3 1 * P 2 * Ui - 2 * P 2 * Q 0 * Ui - G 2 0 * P 0 * Ui - G 2 2 * P 2 * Ui - P 0 * Q 2 * Ui * al - P 2 * Q 3 * Ui * al - P 2 * Q 5 * Ui * al) * c.he
  · fr_calc fl using (2 * P 1 * Q 2 * Ui + G 1 1 * P 1 * Ui + G 3 1 * P 4 * Ui - 2 * P 4 * Q 0 * Ui - G 2 0 * P 1 * Ui - G 2 2 * P 4 * Ui - P 1 * Q 2 * Ui * al - P 4 * Q 3 * Ui * al - P 4 * Q 5 * Ui * al) * c.he
  · fr_calc fl using (2 * P 2 * Q 2 * Ui + G 1 1 * P 2 * Ui + G 3 1 * P 5 * Ui - 2 * P 5 * Q 0 * Ui - G 2 0 * P 2 * Ui - G 2 2 * P 5 * Ui - P 2 * Q 2 * Ui * al - P 5 * Q 3 * Ui * al - P 5 * Q 5 * Ui * al) * c.he

@[frame_ein]
theorem fl_v13 [c : CtU U Ui e] :
    fl JJ AJ 1 3 0 = G 0 2 * Ui * e ∧
    fl JJ AJ 1 3 1 = 2 * P 1 * Ui * al * e + 2 * Q 1 * Ui * e + G 3 0 * Ui * e + P 1 * Ui * al * al * e - G 1 2 * Ui * e - Q 1 * Ui * al * e ∧
    fl JJ AJ 1 3 2 = 2 * P 3 * Ui * al * e + G 3 1 * Ui * e + P 3 * Ui * al * al * e - 2 * Q 0 * Ui * e - 2 * Ui * al - G 2 2 * Ui * e - Q 3 * Ui * al * e - Q 5 * Ui * al * e - Ui * al * al ∧
    fl JJ AJ 1 3 3 = 2 * P 4 * Ui * al * e + P 4 * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 1 * Q 0 * Ui + G 1 2 * P 0 * Ui + G 2 2 * P 1 * Ui + P 0 * Q 1 * Ui * al + P 1 * Q 3 * Ui * al + P 1 * Q 5 * Ui * al - 2 * P 0 * Q 1 * Ui - G 3 0 * P 0 * Ui - G 3 1 * P 1 * Ui) * c.he
  · fr_calc fl using (2 * P 3 * Q 0 * Ui + G 1 2 * P 1 * Ui + G 2 2 * P 3 * Ui + P 1 * Q 1 * Ui * al + P 3 * Q 3 * Ui * al + P 3 * Q 5 * Ui * al - 2 * P 1 * Q 1 * Ui - G 3 0 * P 1 * Ui - G 3 1 * P 3 * Ui) * c.he
  · fr_calc fl using (2 * P 4 * Q 0 * Ui + G 1 2 * P 2 * Ui + G 2 2 * P 4 * Ui + P 2 * Q 1 * Ui * al + P 4 * Q 3 * Ui * al + P 4 * Q 5 * Ui * al - 2 * P 2 * Q 1 * Ui - G 3 0 * P 2 * Ui - G 3 1 * P 4 * Ui) * c.he

@[frame_ein]
theorem fl_v20 [c : CtU U Ui e] :
    fl JJ AJ 2 0 0 = 0 ∧
    fl JJ AJ 2 0 1 = G 0 1 * Ui * e - P 1 * Ui * al1 * e ∧
    fl JJ AJ 2 0 2 = G 0 3 * Ui * e + Ui * al1 - P 3 * Ui * al1 * e ∧
    fl JJ AJ 2 0 3 = G 0 4 * Ui * e - P 4 * Ui * al1 * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (-G 0 1 * P 0 * Ui - G 0 3 * P 1 * Ui - G 0 4 * P 2 * Ui) * c.he
  · fr_calc fl using (-G 0 1 * P 1 * Ui - G 0 3 * P 3 * Ui - G 0 4 * P 4 * Ui) * c.he
  · fr_calc fl using (-G 0 1 * P 2 * Ui - G 0 3 * P 4 * Ui - G 0 4 * P 5 * Ui) * c.he

@[frame_ein]
theorem fl_v21 [c : CtU U Ui e] :
    fl JJ AJ 2 1 0 = G 0 1 * Ui * e ∧
    fl JJ AJ 2 1 1 = 2 * P 2 * Ui * al * e + P 2 * Ui * al * al * e ∧
    fl JJ AJ 2 1 2 = 2 * P 4 * Ui * al * e + 2 * Q 4 * Ui * e + G 1 3 * Ui * e + P 4 * Ui * al * al * e - G 2 1 * Ui * e - Q 4 * Ui * al * e ∧
    fl JJ AJ 2 1 3 = 2 * P 5 * Ui * al * e + G 1 4 * Ui * e + P 5 * Ui * al * al * e - 2 * Q 3 * Ui * e - 2 * Ui * al - G 3 1 * Ui * e - Q 0 * Ui * al * e - Q 5 * Ui * al * e - Ui * al * al := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 2 * Q 3 * Ui + G 2 1 * P 1 * Ui + G 3 1 * P 2 * Ui + P 1 * Q 4 * Ui * al + P 2 * Q 0 * Ui * al + P 2 * Q 5 * Ui * al - 2 * P 1 * Q 4 * Ui - G 1 3 * P 1 * Ui - G 1 4 * P 2 * Ui) * c.he
  · fr_calc fl using (2 * P 4 * Q 3 * Ui + G 2 1 * P 3 * Ui + G 3 1 * P 4 * Ui + P 3 * Q 4 * Ui * al + P 4 * Q 0 * Ui * al + P 4 * Q 5 * Ui * al - 2 * P 3 * Q 4 * Ui - G 1 3 * P 3 * Ui - G 1 4 * P 4 * Ui) * c.he
  · fr_calc fl using (2 * P 5 * Q 3 * Ui + G 2 1 * P 4 * Ui + G 3 1 * P 5 * Ui + P 4 * Q 4 * Ui * al + P 5 * Q 0 * Ui * al + P 5 * Q 5 * Ui * al - 2 * P 4 * Q 4 * Ui - G 1 3 * P 4 * Ui - G 1 4 * P 5 * Ui) * c.he

@[frame_ein]
theorem fl_v22 [c : CtU U Ui e] :
    fl JJ AJ 2 2 0 = G 0 3 * Ui * e + Ui * al1 ∧
    fl JJ AJ 2 2 1 = G 2 1 * Ui * e + Q 4 * Ui * al * e - 2 * Q 4 * Ui * e - G 1 3 * Ui * e ∧
    fl JJ AJ 2 2 2 = 0 ∧
    fl JJ AJ 2 2 3 = 2 * Q 1 * Ui * e + G 2 4 * Ui * e - G 3 3 * Ui * e - Q 1 * Ui * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 0 * Q 4 * Ui + G 1 3 * P 0 * Ui + G 3 3 * P 2 * Ui + P 2 * Q 1 * Ui * al - 2 * P 2 * Q 1 * Ui - G 2 1 * P 0 * Ui - G 2 4 * P 2 * Ui - P 0 * Q 4 * Ui * al) * c.he
  · fr_calc fl using (2 * P 1 * Q 4 * Ui + G 1 3 * P 1 * Ui + G 3 3 * P 4 * Ui + P 4 * Q 1 * Ui * al - 2 * P 4 * Q 1 * Ui - G 2 1 * P 1 * Ui - G 2 4 * P 4 * Ui - P 1 * Q 4 * Ui * al) * c.he
  · fr_calc fl using (2 * P 2 * Q 4 * Ui + G 1 3 * P 2 * Ui + G 3 3 * P 5 * Ui + P 5 * Q 1 * Ui * al - 2 * P 5 * Q 1 * Ui - G 2 1 * P 2 * Ui - G 2 4 * P 5 * Ui - P 2 * Q 4 * Ui * al) * c.he

@[frame_ein]
theorem fl_v23 [c : CtU U Ui e] :
    fl JJ AJ 2 3 0 = G 0 4 * Ui * e ∧
    fl JJ AJ 2 3 1 = 2 * Q 3 * Ui * e + 2 * Ui * al + G 3 1 * Ui * e + Q 0 * Ui * al * e + Q 5 * Ui * al * e + Ui * al * al - 2 * P 0 * Ui * al * e - G 1 4 * Ui * e - P 0 * Ui * al * al * e ∧
    fl JJ AJ 2 3 2 = G 3 3 * Ui * e + Q 1 * Ui * al * e - 2 * P 1 * Ui * al * e - 2 * Q 1 * Ui * e - G 2 4 * Ui * e - P 1 * Ui * al * al * e ∧
    fl JJ AJ 2 3 3 = -2 * P 2 * Ui * al * e - P 2 * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 1 * Q 1 * Ui + G 1 4 * P 0 * Ui + G 2 4 * P 1 * Ui - 2 * P 0 * Q 3 * Ui - G 3 1 * P 0 * Ui - G 3 3 * P 1 * Ui - P 0 * Q 0 * Ui * al - P 0 * Q 5 * Ui * al - P 1 * Q 1 * Ui * al) * c.he
  · fr_calc fl using (2 * P 3 * Q 1 * Ui + G 1 4 * P 1 * Ui + G 2 4 * P 3 * Ui - 2 * P 1 * Q 3 * Ui - G 3 1 * P 1 * Ui - G 3 3 * P 3 * Ui - P 1 * Q 0 * Ui * al - P 1 * Q 5 * Ui * al - P 3 * Q 1 * Ui * al) * c.he
  · fr_calc fl using (2 * P 4 * Q 1 * Ui + G 1 4 * P 2 * Ui + G 2 4 * P 4 * Ui - 2 * P 2 * Q 3 * Ui - G 3 1 * P 2 * Ui - G 3 3 * P 4 * Ui - P 2 * Q 0 * Ui * al - P 2 * Q 5 * Ui * al - P 4 * Q 1 * Ui * al) * c.he

@[frame_ein]
theorem fl_v30 [c : CtU U Ui e] :
    fl JJ AJ 3 0 0 = 0 ∧
    fl JJ AJ 3 0 1 = G 0 2 * Ui * e - P 2 * Ui * al1 * e ∧
    fl JJ AJ 3 0 2 = G 0 4 * Ui * e - P 4 * Ui * al1 * e ∧
    fl JJ AJ 3 0 3 = G 0 5 * Ui * e + Ui * al1 - P 5 * Ui * al1 * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (-G 0 2 * P 0 * Ui - G 0 4 * P 1 * Ui - G 0 5 * P 2 * Ui) * c.he
  · fr_calc fl using (-G 0 2 * P 1 * Ui - G 0 4 * P 3 * Ui - G 0 5 * P 4 * Ui) * c.he
  · fr_calc fl using (-G 0 2 * P 2 * Ui - G 0 4 * P 4 * Ui - G 0 5 * P 5 * Ui) * c.he

@[frame_ein]
theorem fl_v31 [c : CtU U Ui e] :
    fl JJ AJ 3 1 0 = G 0 2 * Ui * e ∧
    fl JJ AJ 3 1 1 = -2 * P 1 * Ui * al * e - P 1 * Ui * al * al * e ∧
    fl JJ AJ 3 1 2 = 2 * Q 5 * Ui * e + 2 * Ui * al + G 1 4 * Ui * e + Q 0 * Ui * al * e + Q 3 * Ui * al * e + Ui * al * al - 2 * P 3 * Ui * al * e - G 2 2 * Ui * e - P 3 * Ui * al * al * e ∧
    fl JJ AJ 3 1 3 = G 1 5 * Ui * e + Q 4 * Ui * al * e - 2 * P 4 * Ui * al * e - 2 * Q 4 * Ui * e - G 3 2 * Ui * e - P 4 * Ui * al * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 2 * Q 4 * Ui + G 2 2 * P 1 * Ui + G 3 2 * P 2 * Ui - 2 * P 1 * Q 5 * Ui - G 1 4 * P 1 * Ui - G 1 5 * P 2 * Ui - P 1 * Q 0 * Ui * al - P 1 * Q 3 * Ui * al - P 2 * Q 4 * Ui * al) * c.he
  · fr_calc fl using (2 * P 4 * Q 4 * Ui + G 2 2 * P 3 * Ui + G 3 2 * P 4 * Ui - 2 * P 3 * Q 5 * Ui - G 1 4 * P 3 * Ui - G 1 5 * P 4 * Ui - P 3 * Q 0 * Ui * al - P 3 * Q 3 * Ui * al - P 4 * Q 4 * Ui * al) * c.he
  · fr_calc fl using (2 * P 5 * Q 4 * Ui + G 2 2 * P 4 * Ui + G 3 2 * P 5 * Ui - 2 * P 4 * Q 5 * Ui - G 1 4 * P 4 * Ui - G 1 5 * P 5 * Ui - P 4 * Q 0 * Ui * al - P 4 * Q 3 * Ui * al - P 5 * Q 4 * Ui * al) * c.he

@[frame_ein]
theorem fl_v32 [c : CtU U Ui e] :
    fl JJ AJ 3 2 0 = G 0 4 * Ui * e ∧
    fl JJ AJ 3 2 1 = 2 * P 0 * Ui * al * e + G 2 2 * Ui * e + P 0 * Ui * al * al * e - 2 * Q 5 * Ui * e - 2 * Ui * al - G 1 4 * Ui * e - Q 0 * Ui * al * e - Q 3 * Ui * al * e - Ui * al * al ∧
    fl JJ AJ 3 2 2 = 2 * P 1 * Ui * al * e + P 1 * Ui * al * al * e ∧
    fl JJ AJ 3 2 3 = 2 * P 2 * Ui * al * e + 2 * Q 2 * Ui * e + G 2 5 * Ui * e + P 2 * Ui * al * al * e - G 3 4 * Ui * e - Q 2 * Ui * al * e := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 0 * Q 5 * Ui + G 1 4 * P 0 * Ui + G 3 4 * P 2 * Ui + P 0 * Q 0 * Ui * al + P 0 * Q 3 * Ui * al + P 2 * Q 2 * Ui * al - 2 * P 2 * Q 2 * Ui - G 2 2 * P 0 * Ui - G 2 5 * P 2 * Ui) * c.he
  · fr_calc fl using (2 * P 1 * Q 5 * Ui + G 1 4 * P 1 * Ui + G 3 4 * P 4 * Ui + P 1 * Q 0 * Ui * al + P 1 * Q 3 * Ui * al + P 4 * Q 2 * Ui * al - 2 * P 4 * Q 2 * Ui - G 2 2 * P 1 * Ui - G 2 5 * P 4 * Ui) * c.he
  · fr_calc fl using (2 * P 2 * Q 5 * Ui + G 1 4 * P 2 * Ui + G 3 4 * P 5 * Ui + P 2 * Q 0 * Ui * al + P 2 * Q 3 * Ui * al + P 5 * Q 2 * Ui * al - 2 * P 5 * Q 2 * Ui - G 2 2 * P 2 * Ui - G 2 5 * P 5 * Ui) * c.he

@[frame_ein]
theorem fl_v33 [c : CtU U Ui e] :
    fl JJ AJ 3 3 0 = G 0 5 * Ui * e + Ui * al1 ∧
    fl JJ AJ 3 3 1 = 2 * Q 4 * Ui * e + G 3 2 * Ui * e - G 1 5 * Ui * e - Q 4 * Ui * al * e ∧
    fl JJ AJ 3 3 2 = G 3 4 * Ui * e + Q 2 * Ui * al * e - 2 * Q 2 * Ui * e - G 2 5 * Ui * e ∧
    fl JJ AJ 3 3 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fr_calc fl using (0 : R) * c.he
  · fr_calc fl using (2 * P 1 * Q 2 * Ui + G 1 5 * P 0 * Ui + G 2 5 * P 1 * Ui + P 0 * Q 4 * Ui * al - 2 * P 0 * Q 4 * Ui - G 3 2 * P 0 * Ui - G 3 4 * P 1 * Ui - P 1 * Q 2 * Ui * al) * c.he
  · fr_calc fl using (2 * P 3 * Q 2 * Ui + G 1 5 * P 1 * Ui + G 2 5 * P 3 * Ui + P 1 * Q 4 * Ui * al - 2 * P 1 * Q 4 * Ui - G 3 2 * P 1 * Ui - G 3 4 * P 3 * Ui - P 3 * Q 2 * Ui * al) * c.he
  · fr_calc fl using (2 * P 4 * Q 2 * Ui + G 1 5 * P 2 * Ui + G 2 5 * P 4 * Ui + P 2 * Q 4 * Ui * al - 2 * P 2 * Q 4 * Ui - G 3 2 * P 2 * Ui - G 3 4 * P 4 * Ui - P 4 * Q 2 * Ui * al) * c.he

end tables

/-- 種類：定理。F^i_μν F^iμν は 1 次まで背景の値 6U⁻²((f² − 1)² − f′²) のまま -/
theorem fsq_lin [c : CtU U Ui e] (r : TTRel P D DD) (s : TTRel Q G GG) :
    fsq JJ AJ = 6 * (Ui * Ui) * (((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1) - al1 * al1) := by
  haveI n : Nil e := ⟨c.he⟩
  fr_calc fsq using (2 * Ui * Ui * al1 * al1 * e - 16 * Ui * Ui * al * al * al * e - 16 * Ui * Ui * al * al * e - 4 * Ui * Ui * al * al * al * al * e) * r.tr + (16 * Ui * Ui * al * e + 24 * Ui * Ui * al * al * e + 8 * Ui * Ui * al * al * al * e) * s.tr + (-4 * Ui * Ui * al1 * e) * s.dt 0 + (16 * P 1 * Q 1 * Ui * Ui * al + 16 * P 2 * Q 2 * Ui * Ui * al + 16 * P 4 * Q 4 * Ui * Ui * al + 16 * Q 0 * Q 3 * Ui * Ui * al + 16 * Q 0 * Q 5 * Ui * Ui * al + 16 * Q 1 * Q 1 * Ui * Ui + 16 * Q 2 * Q 2 * Ui * Ui + 16 * Q 3 * Q 5 * Ui * Ui * al + 16 * Q 4 * Q 4 * Ui * Ui + 2 * G 0 0 * P 0 * Ui * Ui * al1 + 2 * G 0 3 * P 3 * Ui * Ui * al1 + 2 * G 0 5 * P 5 * Ui * Ui * al1 + 2 * G 1 1 * G 1 1 * Ui * Ui + 2 * G 1 1 * P 2 * Ui * Ui * al * al + 2 * G 1 2 * G 1 2 * Ui * Ui + 2 * G 1 3 * G 1 3 * Ui * Ui + 2 * G 1 3 * P 4 * Ui * Ui * al * al + 2 * G 1 4 * P 5 * Ui * Ui * al * al + 2 * G 1 5 * G 1 5 * Ui * Ui + 2 * G 2 0 * G 2 0 * Ui * Ui + 2 * G 2 1 * G 2 1 * Ui * Ui + 2 * G 2 2 * P 0 * Ui * Ui * al * al + 2 * G 2 4 * G 2 4 * Ui * Ui + 2 * G 2 4 * P 1 * Ui * Ui * al * al + 2 * G 2 5 * G 2 5 * Ui * Ui + 2 * G 2 5 * P 2 * Ui * Ui * al * al + 2 * G 3 0 * G 3 0 * Ui * Ui + 2 * G 3 0 * P 1 * Ui * Ui * al * al + 2 * G 3 1 * P 3 * Ui * Ui * al * al + 2 * G 3 2 * G 3 2 * Ui * Ui + 2 * G 3 2 * P 4 * Ui * Ui * al * al + 2 * G 3 3 * G 3 3 * Ui * Ui + 2 * G 3 4 * G 3 4 * Ui * Ui + 4 * G 0 1 * P 1 * Ui * Ui * al1 + 4 * G 0 2 * P 2 * Ui * Ui * al1 + 4 * G 0 4 * P 4 * Ui * Ui * al1 + 4 * G 1 1 * P 2 * Ui * Ui * al + 4 * G 1 2 * Q 1 * Ui * Ui * al + 4 * G 1 3 * P 4 * Ui * Ui * al + 4 * G 1 4 * G 1 4 * Ui * Ui + 4 * G 1 4 * P 5 * Ui * Ui * al + 4 * G 1 4 * Q 3 * Ui * Ui * al + 4 * G 1 5 * Q 4 * Ui * Ui * al + 4 * G 2 0 * Q 2 * Ui * Ui * al + 4 * G 2 1 * Q 4 * Ui * Ui * al + 4 * G 2 2 * G 2 2 * Ui * Ui + 4 * G 2 2 * P 0 * Ui * Ui * al + 4 * G 2 2 * Q 5 * Ui * Ui * al + 4 * G 2 4 * P 1 * Ui * Ui * al + 4 * G 2 5 * P 2 * Ui * Ui * al + 4 * G 3 0 * P 1 * Ui * Ui * al + 4 * G 3 1 * G 3 1 * Ui * Ui + 4 * G 3 1 * P 3 * Ui * Ui * al + 4 * G 3 1 * Q 0 * Ui * Ui * al + 4 * G 3 2 * P 4 * Ui * Ui * al + 4 * G 3 3 * Q 1 * Ui * Ui * al + 4 * G 3 4 * Q 2 * Ui * Ui * al + 4 * Q 0 * Q 0 * Ui * Ui * al * al + 4 * Q 0 * Q 3 * Ui * Ui * al * al + 4 * Q 0 * Q 5 * Ui * Ui * al * al + 4 * Q 1 * Q 1 * Ui * Ui * al * al + 4 * Q 2 * Q 2 * Ui * Ui * al * al + 4 * Q 3 * Q 3 * Ui * Ui * al * al + 4 * Q 3 * Q 5 * Ui * Ui * al * al + 4 * Q 4 * Q 4 * Ui * Ui * al * al + 4 * Q 5 * Q 5 * Ui * Ui * al * al + 8 * G 1 1 * Q 2 * Ui * Ui + 8 * G 1 3 * Q 4 * Ui * Ui + 8 * G 1 4 * Q 5 * Ui * Ui + 8 * G 2 2 * Q 0 * Ui * Ui + 8 * G 2 4 * Q 1 * Ui * Ui + 8 * G 2 5 * Q 2 * Ui * Ui + 8 * G 3 0 * Q 1 * Ui * Ui + 8 * G 3 1 * Q 3 * Ui * Ui + 8 * G 3 2 * Q 4 * Ui * Ui + 8 * Q 0 * Q 0 * Ui * Ui + 8 * Q 3 * Q 3 * Ui * Ui + 8 * Q 5 * Q 5 * Ui * Ui - 16 * Q 1 * Q 1 * Ui * Ui * al - 16 * Q 2 * Q 2 * Ui * Ui * al - 16 * Q 4 * Q 4 * Ui * Ui * al - 2 * G 0 0 * G 0 0 * Ui * Ui - 2 * G 0 3 * G 0 3 * Ui * Ui - 2 * G 0 5 * G 0 5 * Ui * Ui - 2 * G 1 2 * P 1 * Ui * Ui * al * al - 2 * G 1 4 * P 3 * Ui * Ui * al * al - 2 * G 1 5 * P 4 * Ui * Ui * al * al - 2 * G 2 0 * P 2 * Ui * Ui * al * al - 2 * G 2 1 * P 4 * Ui * Ui * al * al - 2 * G 2 2 * P 5 * Ui * Ui * al * al - 2 * G 3 1 * P 0 * Ui * Ui * al * al - 2 * G 3 3 * P 1 * Ui * Ui * al * al - 2 * G 3 4 * P 2 * Ui * Ui * al * al - 2 * P 0 * Q 3 * Ui * Ui * al * al * al - 2 * P 0 * Q 5 * Ui * Ui * al * al * al - 2 * P 3 * Q 0 * Ui * Ui * al * al * al - 2 * P 3 * Q 5 * Ui * Ui * al * al * al - 2 * P 5 * Q 0 * Ui * Ui * al * al * al - 2 * P 5 * Q 3 * Ui * Ui * al * al * al - 4 * G 0 1 * G 0 1 * Ui * Ui - 4 * G 0 2 * G 0 2 * Ui * Ui - 4 * G 0 4 * G 0 4 * Ui * Ui - 4 * G 1 1 * G 2 0 * Ui * Ui - 4 * G 1 1 * Q 2 * Ui * Ui * al - 4 * G 1 2 * G 3 0 * Ui * Ui - 4 * G 1 2 * P 1 * Ui * Ui * al - 4 * G 1 3 * G 2 1 * Ui * Ui - 4 * G 1 3 * Q 4 * Ui * Ui * al - 4 * G 1 4 * G 2 2 * Ui * Ui - 4 * G 1 4 * G 3 1 * Ui * Ui - 4 * G 1 4 * P 3 * Ui * Ui * al - 4 * G 1 4 * Q 5 * Ui * Ui * al - 4 * G 1 5 * G 3 2 * Ui * Ui - 4 * G 1 5 * P 4 * Ui * Ui * al - 4 * G 2 0 * P 2 * Ui * Ui * al - 4 * G 2 1 * P 4 * Ui * Ui * al - 4 * G 2 2 * G 3 1 * Ui * Ui - 4 * G 2 2 * P 5 * Ui * Ui * al - 4 * G 2 2 * Q 0 * Ui * Ui * al - 4 * G 2 4 * G 3 3 * Ui * Ui - 4 * G 2 4 * Q 1 * Ui * Ui * al - 4 * G 2 5 * G 3 4 * Ui * Ui - 4 * G 2 5 * Q 2 * Ui * Ui * al - 4 * G 3 0 * Q 1 * Ui * Ui * al - 4 * G 3 1 * P 0 * Ui * Ui * al - 4 * G 3 1 * Q 3 * Ui * Ui * al - 4 * G 3 2 * Q 4 * Ui * Ui * al - 4 * G 3 3 * P 1 * Ui * Ui * al - 4 * G 3 4 * P 2 * Ui * Ui * al - 4 * P 0 * Q 0 * Ui * Ui * al * al * al - 4 * P 1 * Q 1 * Ui * Ui * al * al * al - 4 * P 2 * Q 2 * Ui * Ui * al * al * al - 4 * P 3 * Q 3 * Ui * Ui * al * al * al - 4 * P 4 * Q 4 * Ui * Ui * al * al * al - 4 * P 5 * Q 5 * Ui * Ui * al * al * al - 8 * G 1 2 * Q 1 * Ui * Ui - 8 * G 1 4 * Q 3 * Ui * Ui - 8 * G 1 5 * Q 4 * Ui * Ui - 8 * G 2 0 * Q 2 * Ui * Ui - 8 * G 2 1 * Q 4 * Ui * Ui - 8 * G 2 2 * Q 5 * Ui * Ui - 8 * G 3 1 * Q 0 * Ui * Ui - 8 * G 3 3 * Q 1 * Ui * Ui - 8 * G 3 4 * Q 2 * Ui * Ui - 8 * P 0 * Q 0 * Ui * Ui * al * al - 8 * P 0 * Q 3 * Ui * Ui * al - 8 * P 0 * Q 3 * Ui * Ui * al * al - 8 * P 0 * Q 5 * Ui * Ui * al - 8 * P 0 * Q 5 * Ui * Ui * al * al - 8 * P 3 * Q 0 * Ui * Ui * al - 8 * P 3 * Q 0 * Ui * Ui * al * al - 8 * P 3 * Q 3 * Ui * Ui * al * al - 8 * P 3 * Q 5 * Ui * Ui * al - 8 * P 3 * Q 5 * Ui * Ui * al * al - 8 * P 5 * Q 0 * Ui * Ui * al - 8 * P 5 * Q 0 * Ui * Ui * al * al - 8 * P 5 * Q 3 * Ui * Ui * al - 8 * P 5 * Q 3 * Ui * Ui * al * al - 8 * P 5 * Q 5 * Ui * Ui * al * al) * c.he

theorem tm00 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 0 0 = 3 * hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al1 * al1 * e) * r.tr + (2 * Ui * al1 * e) * s.dt 0 + (3 * Ui * al * al * al * al * hf + 6 * Ui * al * al + 6 * Ui * al * al * al - 3 * Ui * al1 * al1 * hf) * c.hU + (2 * G 0 1 * G 0 1 * Ui + 2 * G 0 2 * G 0 2 * Ui + 2 * G 0 4 * G 0 4 * Ui + G 0 0 * G 0 0 * Ui + G 0 3 * G 0 3 * Ui + G 0 5 * G 0 5 * Ui - 2 * G 0 1 * P 1 * Ui * al1 - 2 * G 0 2 * P 2 * Ui * al1 - 2 * G 0 4 * P 4 * Ui * al1 - G 0 0 * P 0 * Ui * al1 - G 0 3 * P 3 * Ui * al1 - G 0 5 * P 5 * Ui * al1) * c.he + (12 * U * Ui * Ui * al * al * al * hf + 12 * U * Ui * Ui * al * al * hf + 3 * U * Ui * Ui * al * al * al * al * hf + 6 * U * Ui * Ui * al * al + 6 * U * Ui * Ui * al * al * al - 3 * U * Ui * Ui * al1 * al1 * hf - 3 * Ui * al1 * al1 - 6 * Ui * al * al - 6 * Ui * al * al * al) * c.hh

theorem tm01 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 0 1 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al1 * e) * s.dv1 + (Ui * al1 * e) * s.dt 1 + (2 * G 0 1 * P 2 * Ui * al + 2 * G 0 1 * Q 2 * Ui + 2 * G 0 3 * P 4 * Ui * al + 2 * G 0 3 * Q 4 * Ui + 2 * G 0 4 * G 1 4 * Ui + 2 * G 0 4 * P 5 * Ui * al + 2 * G 0 4 * Q 5 * Ui + G 0 1 * G 1 1 * Ui + G 0 1 * P 2 * Ui * al * al + G 0 2 * G 1 2 * Ui + G 0 2 * Q 1 * Ui * al + G 0 3 * G 1 3 * Ui + G 0 3 * P 4 * Ui * al * al + G 0 4 * P 5 * Ui * al * al + G 0 4 * Q 3 * Ui * al + G 0 5 * G 1 5 * Ui + G 0 5 * Q 4 * Ui * al - 2 * G 0 2 * P 1 * Ui * al - 2 * G 0 2 * Q 1 * Ui - 2 * G 0 4 * P 3 * Ui * al - 2 * G 0 4 * Q 3 * Ui - 2 * G 0 5 * P 4 * Ui * al - 2 * G 0 5 * Q 4 * Ui - G 0 1 * G 2 0 * Ui - G 0 1 * Q 2 * Ui * al - G 0 2 * G 3 0 * Ui - G 0 2 * P 1 * Ui * al * al - G 0 3 * G 2 1 * Ui - G 0 3 * Q 4 * Ui * al - G 0 4 * G 2 2 * Ui - G 0 4 * G 3 1 * Ui - G 0 4 * P 3 * Ui * al * al - G 0 4 * Q 5 * Ui * al - G 0 5 * G 3 2 * Ui - G 0 5 * P 4 * Ui * al * al) * c.he

theorem tm02 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 0 2 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al1 * e) * s.dv2 + (Ui * al1 * e) * s.dt 2 + (2 * G 0 2 * G 2 2 * Ui + 2 * G 0 2 * P 0 * Ui * al + 2 * G 0 2 * Q 0 * Ui + 2 * G 0 4 * P 1 * Ui * al + 2 * G 0 4 * Q 1 * Ui + 2 * G 0 5 * P 2 * Ui * al + 2 * G 0 5 * Q 2 * Ui + G 0 0 * G 2 0 * Ui + G 0 0 * Q 2 * Ui * al + G 0 1 * G 2 1 * Ui + G 0 1 * Q 4 * Ui * al + G 0 2 * P 0 * Ui * al * al + G 0 2 * Q 5 * Ui * al + G 0 4 * G 2 4 * Ui + G 0 4 * P 1 * Ui * al * al + G 0 5 * G 2 5 * Ui + G 0 5 * P 2 * Ui * al * al - 2 * G 0 0 * P 2 * Ui * al - 2 * G 0 0 * Q 2 * Ui - 2 * G 0 1 * P 4 * Ui * al - 2 * G 0 1 * Q 4 * Ui - 2 * G 0 2 * P 5 * Ui * al - 2 * G 0 2 * Q 5 * Ui - G 0 0 * G 1 1 * Ui - G 0 0 * P 2 * Ui * al * al - G 0 1 * G 1 3 * Ui - G 0 1 * P 4 * Ui * al * al - G 0 2 * G 1 4 * Ui - G 0 2 * G 3 1 * Ui - G 0 2 * P 5 * Ui * al * al - G 0 2 * Q 0 * Ui * al - G 0 4 * G 3 3 * Ui - G 0 4 * Q 1 * Ui * al - G 0 5 * G 3 4 * Ui - G 0 5 * Q 2 * Ui * al) * c.he

theorem tm03 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 0 3 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (Ui * al1 * e * hf) * s.c12 0 + (Ui * al1 * e * hf) * s.c12 3 + (Ui * al1 * e * hf) * s.c12 5 + (-Ui * al1 * e) * s.dv3 + (-Ui * al1 * e * hf) * s.ddt 1 2 + (Ui * al1 * e * hf) * s.ddt 2 1 + (2 * G 0 0 * P 1 * Ui * al + 2 * G 0 0 * Q 1 * Ui + 2 * G 0 1 * G 3 1 * Ui + 2 * G 0 1 * P 3 * Ui * al + 2 * G 0 1 * Q 3 * Ui + 2 * G 0 2 * P 4 * Ui * al + 2 * G 0 2 * Q 4 * Ui + G 0 0 * G 3 0 * Ui + G 0 0 * P 1 * Ui * al * al + G 0 1 * P 3 * Ui * al * al + G 0 1 * Q 0 * Ui * al + G 0 2 * G 3 2 * Ui + G 0 2 * P 4 * Ui * al * al + G 0 3 * G 3 3 * Ui + G 0 3 * Q 1 * Ui * al + G 0 4 * G 3 4 * Ui + G 0 4 * Q 2 * Ui * al - 2 * G 0 1 * P 0 * Ui * al - 2 * G 0 1 * Q 0 * Ui - 2 * G 0 3 * P 1 * Ui * al - 2 * G 0 3 * Q 1 * Ui - 2 * G 0 4 * P 2 * Ui * al - 2 * G 0 4 * Q 2 * Ui - G 0 0 * G 1 2 * Ui - G 0 0 * Q 1 * Ui * al - G 0 1 * G 1 4 * Ui - G 0 1 * G 2 2 * Ui - G 0 1 * P 0 * Ui * al * al - G 0 1 * Q 3 * Ui * al - G 0 2 * G 1 5 * Ui - G 0 2 * Q 4 * Ui * al - G 0 3 * G 2 4 * Ui - G 0 3 * P 1 * Ui * al * al - G 0 4 * G 2 5 * Ui - G 0 4 * P 2 * Ui * al * al) * c.he + (-G 3 0 * Ui * al1 * e - G 3 3 * Ui * al1 * e - G 3 5 * Ui * al1 * e) * c.hh

theorem tm10 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 1 0 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al1 * e) * s.dv1 + (Ui * al1 * e) * s.dt 1 + (2 * G 0 1 * Q 2 * Ui + 2 * G 0 3 * Q 4 * Ui + 2 * G 0 4 * G 1 4 * Ui + 2 * G 0 4 * Q 5 * Ui + 2 * P 2 * Q 1 * Ui * al1 + 2 * P 4 * Q 3 * Ui * al1 + 2 * P 5 * Q 4 * Ui * al1 + G 0 1 * G 1 1 * Ui + G 0 2 * G 1 2 * Ui + G 0 2 * Q 1 * Ui * al + G 0 3 * G 1 3 * Ui + G 0 4 * Q 3 * Ui * al + G 0 5 * G 1 5 * Ui + G 0 5 * Q 4 * Ui * al + G 2 0 * P 1 * Ui * al1 + G 2 1 * P 3 * Ui * al1 + G 2 2 * P 4 * Ui * al1 + G 3 0 * P 2 * Ui * al1 + G 3 1 * P 4 * Ui * al1 + G 3 2 * P 5 * Ui * al1 + P 1 * Q 2 * Ui * al * al1 + P 3 * Q 4 * Ui * al * al1 + P 4 * Q 5 * Ui * al * al1 - 2 * G 0 2 * Q 1 * Ui - 2 * G 0 4 * Q 3 * Ui - 2 * G 0 5 * Q 4 * Ui - 2 * G 1 4 * P 4 * Ui * al1 - 2 * P 1 * Q 2 * Ui * al1 - 2 * P 3 * Q 4 * Ui * al1 - 2 * P 4 * Q 5 * Ui * al1 - G 0 1 * G 2 0 * Ui - G 0 1 * Q 2 * Ui * al - G 0 2 * G 3 0 * Ui - G 0 3 * G 2 1 * Ui - G 0 3 * Q 4 * Ui * al - G 0 4 * G 2 2 * Ui - G 0 4 * G 3 1 * Ui - G 0 4 * Q 5 * Ui * al - G 0 5 * G 3 2 * Ui - G 1 1 * P 1 * Ui * al1 - G 1 2 * P 2 * Ui * al1 - G 1 3 * P 3 * Ui * al1 - G 1 5 * P 5 * Ui * al1 - P 2 * Q 1 * Ui * al * al1 - P 4 * Q 3 * Ui * al * al1 - P 5 * Q 4 * Ui * al * al1) * c.he

theorem tm11 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 1 1 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 1 1
      + e * (Ui * anis al al1 P Q G 0) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-4 * Ui * al * al * al * e - 4 * Ui * al * al * e - Ui * al * al * al * al * e) * r.tr + (2 * Ui * al * al * al * e + 8 * Ui * al * al * e + 8 * Ui * al * e) * s.tr + (P 0 * Ui * al1 * al1 * e + Ui * al1 * al1 - 2 * P 0 * Ui * al * al * al * al * e - 2 * Ui * al * al * al * al - 8 * P 0 * Ui * al * al * al * e - 8 * P 0 * Ui * al * al * e - 8 * Ui * al * al - 8 * Ui * al * al * al) * c.hU + (2 * G 1 2 * Q 1 * Ui * al + 2 * G 1 3 * P 4 * Ui * al + 2 * G 1 4 * G 1 4 * Ui + 2 * G 1 4 * P 5 * Ui * al + 2 * G 1 4 * Q 3 * Ui * al + 2 * G 1 5 * Q 4 * Ui * al + 2 * G 2 0 * Q 2 * Ui * al + 2 * G 2 1 * Q 4 * Ui * al + 2 * G 2 2 * P 3 * Ui * al + 2 * G 3 1 * Q 0 * Ui * al + 2 * G 3 1 * Q 5 * Ui * al + 2 * G 3 2 * P 4 * Ui * al + 2 * Q 0 * Q 0 * Ui * al * al + 2 * Q 0 * Q 3 * Ui * al * al + 2 * Q 0 * Q 5 * Ui * al * al + 2 * Q 4 * Q 4 * Ui * al * al + 4 * G 1 1 * Q 2 * Ui + 4 * G 1 3 * Q 4 * Ui + 4 * G 1 4 * Q 5 * Ui + 4 * G 3 0 * Q 1 * Ui + 4 * G 3 1 * Q 3 * Ui + 4 * G 3 2 * Q 4 * Ui + 4 * Q 0 * Q 3 * Ui * al + 4 * Q 0 * Q 5 * Ui * al + 4 * Q 1 * Q 1 * Ui + 4 * Q 2 * Q 2 * Ui + 4 * Q 3 * Q 3 * Ui + 4 * Q 5 * Q 5 * Ui + 8 * P 4 * Q 4 * Ui * al + 8 * Q 3 * Q 5 * Ui * al + 8 * Q 4 * Q 4 * Ui + G 1 1 * G 1 1 * Ui + G 1 2 * G 1 2 * Ui + G 1 3 * G 1 3 * Ui + G 1 3 * P 4 * Ui * al * al + G 1 4 * P 5 * Ui * al * al + G 1 5 * G 1 5 * Ui + G 2 0 * G 2 0 * Ui + G 2 1 * G 2 1 * Ui + G 2 2 * G 2 2 * Ui + G 2 2 * P 3 * Ui * al * al + G 3 0 * G 3 0 * Ui + G 3 1 * G 3 1 * Ui + G 3 2 * G 3 2 * Ui + G 3 2 * P 4 * Ui * al * al + Q 1 * Q 1 * Ui * al * al + Q 2 * Q 2 * Ui * al * al + Q 3 * Q 3 * Ui * al * al + Q 5 * Q 5 * Ui * al * al - 2 * G 1 1 * G 2 0 * Ui - 2 * G 1 1 * Q 2 * Ui * al - 2 * G 1 2 * G 3 0 * Ui - 2 * G 1 3 * G 2 1 * Ui - 2 * G 1 3 * Q 4 * Ui * al - 2 * G 1 4 * G 2 2 * Ui - 2 * G 1 4 * G 3 1 * Ui - 2 * G 1 4 * P 3 * Ui * al - 2 * G 1 4 * Q 5 * Ui * al - 2 * G 1 5 * G 3 2 * Ui - 2 * G 1 5 * P 4 * Ui * al - 2 * G 2 1 * P 4 * Ui * al - 2 * G 2 2 * Q 0 * Ui * al - 2 * G 2 2 * Q 3 * Ui * al - 2 * G 3 0 * Q 1 * Ui * al - 2 * G 3 1 * P 5 * Ui * al - 2 * G 3 2 * Q 4 * Ui * al - 2 * P 3 * Q 0 * Ui * al * al - 2 * P 3 * Q 3 * Ui * al * al - 2 * P 3 * Q 5 * Ui * al * al - 2 * P 4 * Q 4 * Ui * al * al * al - 2 * P 5 * Q 0 * Ui * al * al - 2 * P 5 * Q 3 * Ui * al * al - 2 * P 5 * Q 5 * Ui * al * al - 4 * G 1 2 * Q 1 * Ui - 4 * G 1 4 * Q 3 * Ui - 4 * G 1 5 * Q 4 * Ui - 4 * G 2 0 * Q 2 * Ui - 4 * G 2 1 * Q 4 * Ui - 4 * G 2 2 * Q 5 * Ui - 4 * P 3 * Q 5 * Ui * al - 4 * P 5 * Q 3 * Ui * al - 4 * Q 1 * Q 1 * Ui * al - 4 * Q 2 * Q 2 * Ui * al - 8 * Q 4 * Q 4 * Ui * al - G 0 0 * G 0 0 * Ui - G 0 1 * G 0 1 * Ui - G 0 2 * G 0 2 * Ui - G 1 4 * P 3 * Ui * al * al - G 1 5 * P 4 * Ui * al * al - G 2 1 * P 4 * Ui * al * al - G 3 1 * P 5 * Ui * al * al - P 3 * Q 0 * Ui * al * al * al - P 3 * Q 3 * Ui * al * al * al - P 5 * Q 0 * Ui * al * al * al - P 5 * Q 5 * Ui * al * al * al) * c.he + (3 * P 0 * U * Ui * Ui * al1 * al1 * e * hf + 3 * U * Ui * Ui * al1 * al1 * hf + P 0 * U * Ui * Ui * al1 * al1 * e + U * Ui * Ui * al1 * al1 - 12 * P 0 * U * Ui * Ui * al * al * al * e * hf - 12 * P 0 * U * Ui * Ui * al * al * e * hf - 12 * U * Ui * Ui * al * al * al * hf - 12 * U * Ui * Ui * al * al * hf - 2 * P 0 * U * Ui * Ui * al * al * al * al * e - 2 * U * Ui * Ui * al * al * al * al - 3 * P 0 * U * Ui * Ui * al * al * al * al * e * hf - 3 * U * Ui * Ui * al * al * al * al * hf - 8 * P 0 * U * Ui * Ui * al * al * al * e - 8 * P 0 * U * Ui * Ui * al * al * e - 8 * U * Ui * Ui * al * al - 8 * U * Ui * Ui * al * al * al) * c.hh

theorem tm12 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 1 2 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 1 2
      + e * (Ui * anis al al1 P Q G 1) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al * al * e * hf - Ui * al * e) * s.c12 0 + (-Ui * al * al * e * hf - Ui * al * e) * s.c12 3 + (-Ui * al * al * e * hf - Ui * al * e) * s.c12 5 + (2 * Ui * al * e + Ui * al * al * e) * s.dv3 + (Ui * al * al * e * hf + Ui * al * e) * s.ddt 1 2 + (-Ui * al * al * e * hf - Ui * al * e) * s.ddt 2 1 + (P 1 * Ui * al1 * al1 * e - 2 * P 1 * Ui * al * al * al * al * e - 8 * P 1 * Ui * al * al * al * e - 8 * P 1 * Ui * al * al * e) * c.hU + (2 * G 1 2 * Q 0 * Ui + 2 * G 1 4 * P 1 * Ui * al + 2 * G 1 4 * Q 1 * Ui + 2 * G 1 5 * P 2 * Ui * al + 2 * G 1 5 * Q 2 * Ui + 2 * G 2 0 * P 4 * Ui * al + 2 * G 3 0 * P 5 * Ui * al + 2 * G 3 3 * Q 3 * Ui + 2 * G 3 4 * Q 4 * Ui + 2 * P 1 * Q 0 * Ui * al * al + 2 * P 1 * Q 3 * Ui * al * al + 2 * P 1 * Q 5 * Ui * al * al + 2 * Q 1 * Q 5 * Ui * al * al + 4 * P 1 * Q 5 * Ui * al + 4 * P 5 * Q 1 * Ui * al + 4 * Q 2 * Q 4 * Ui * al + G 1 2 * G 2 2 * Ui + G 1 2 * Q 3 * Ui * al + G 1 2 * Q 5 * Ui * al + G 1 4 * G 2 4 * Ui + G 1 4 * P 1 * Ui * al * al + G 1 5 * G 2 5 * Ui + G 1 5 * P 2 * Ui * al * al + G 2 0 * P 4 * Ui * al * al + G 2 2 * Q 1 * Ui * al + G 2 5 * Q 4 * Ui * al + G 3 0 * G 3 1 * Ui + G 3 0 * P 5 * Ui * al * al + G 3 1 * G 3 3 * Ui + G 3 2 * G 3 4 * Ui + G 3 2 * Q 2 * Ui * al + G 3 3 * Q 0 * Ui * al + G 3 3 * Q 5 * Ui * al + P 1 * Q 0 * Ui * al * al * al + P 1 * Q 3 * Ui * al * al * al + P 2 * Q 4 * Ui * al * al * al + P 4 * Q 2 * Ui * al * al * al + Q 0 * Q 1 * Ui * al * al + Q 1 * Q 3 * Ui * al * al - 2 * G 1 1 * P 4 * Ui * al - 2 * G 1 2 * P 5 * Ui * al - 2 * G 2 2 * P 1 * Ui * al - 2 * G 2 2 * Q 1 * Ui - 2 * G 2 4 * Q 3 * Ui - 2 * G 2 5 * Q 4 * Ui - 2 * G 3 0 * Q 0 * Ui - 2 * G 3 2 * P 2 * Ui * al - 2 * G 3 2 * Q 2 * Ui - 4 * P 2 * Q 4 * Ui * al - 4 * P 4 * Q 2 * Ui * al - 4 * Q 0 * Q 1 * Ui - 4 * Q 1 * Q 3 * Ui - 4 * Q 1 * Q 5 * Ui * al - 4 * Q 2 * Q 4 * Ui - G 0 0 * G 0 1 * Ui - G 0 1 * G 0 3 * Ui - G 0 2 * G 0 4 * Ui - G 1 1 * P 4 * Ui * al * al - G 1 2 * G 3 1 * Ui - G 1 2 * P 5 * Ui * al * al - G 1 4 * G 3 3 * Ui - G 1 4 * Q 1 * Ui * al - G 1 5 * G 3 4 * Ui - G 1 5 * Q 2 * Ui * al - G 2 2 * G 3 0 * Ui - G 2 2 * P 1 * Ui * al * al - G 2 4 * G 3 1 * Ui - G 2 4 * Q 0 * Ui * al - G 2 4 * Q 5 * Ui * al - G 2 5 * G 3 2 * Ui - G 3 0 * Q 3 * Ui * al - G 3 0 * Q 5 * Ui * al - G 3 2 * P 2 * Ui * al * al - G 3 4 * Q 4 * Ui * al - P 5 * Q 1 * Ui * al * al * al - Q 2 * Q 4 * Ui * al * al) * c.he + (3 * P 1 * U * Ui * Ui * al1 * al1 * e * hf + G 3 0 * Ui * al * al * e + G 3 3 * Ui * al * al * e + G 3 5 * Ui * al * al * e + P 1 * U * Ui * Ui * al1 * al1 * e - 12 * P 1 * U * Ui * Ui * al * al * al * e * hf - 12 * P 1 * U * Ui * Ui * al * al * e * hf - 2 * P 1 * U * Ui * Ui * al * al * al * al * e - 3 * P 1 * U * Ui * Ui * al * al * al * al * e * hf - 8 * P 1 * U * Ui * Ui * al * al * al * e - 8 * P 1 * U * Ui * Ui * al * al * e) * c.hh

theorem tm13 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 1 3 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 1 3
      + e * (Ui * anis al al1 P Q G 2) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-2 * Ui * al * e - Ui * al * al * e) * s.dv2 + (2 * Ui * al * e + Ui * al * al * e) * s.dt 2 + (P 2 * Ui * al1 * al1 * e - 2 * P 2 * Ui * al * al * al * al * e - 8 * P 2 * Ui * al * al * al * e - 8 * P 2 * Ui * al * al * e) * c.hU + (2 * G 1 1 * P 3 * Ui * al + 2 * G 1 2 * P 4 * Ui * al + 2 * G 2 0 * Q 0 * Ui + 2 * G 2 1 * P 1 * Ui * al + 2 * G 2 1 * Q 1 * Ui + 2 * G 3 1 * P 2 * Ui * al + 2 * G 3 1 * Q 2 * Ui + 2 * G 3 3 * Q 4 * Ui + 2 * G 3 4 * Q 5 * Ui + 2 * P 2 * Q 0 * Ui * al * al + 2 * P 2 * Q 3 * Ui * al * al + 2 * P 2 * Q 5 * Ui * al * al + 2 * Q 2 * Q 3 * Ui * al * al + 4 * P 2 * Q 3 * Ui * al + 4 * P 3 * Q 2 * Ui * al + 4 * Q 1 * Q 4 * Ui * al + G 1 1 * G 3 1 * Ui + G 1 1 * P 3 * Ui * al * al + G 1 2 * P 4 * Ui * al * al + G 1 3 * G 3 3 * Ui + G 1 3 * Q 1 * Ui * al + G 1 4 * G 3 4 * Ui + G 1 4 * Q 2 * Ui * al + G 2 0 * G 2 2 * Ui + G 2 0 * Q 3 * Ui * al + G 2 0 * Q 5 * Ui * al + G 2 1 * G 2 4 * Ui + G 2 1 * P 1 * Ui * al * al + G 2 2 * G 2 5 * Ui + G 2 4 * Q 4 * Ui * al + G 3 1 * P 2 * Ui * al * al + G 3 4 * Q 0 * Ui * al + G 3 4 * Q 3 * Ui * al + P 1 * Q 4 * Ui * al * al * al + P 2 * Q 0 * Ui * al * al * al + P 2 * Q 5 * Ui * al * al * al + P 4 * Q 1 * Ui * al * al * al + Q 0 * Q 2 * Ui * al * al + Q 2 * Q 5 * Ui * al * al - 2 * G 1 1 * Q 0 * Ui - 2 * G 1 3 * P 1 * Ui * al - 2 * G 1 3 * Q 1 * Ui - 2 * G 1 4 * P 2 * Ui * al - 2 * G 1 4 * Q 2 * Ui - 2 * G 2 0 * P 3 * Ui * al - 2 * G 2 4 * Q 4 * Ui - 2 * G 2 5 * Q 5 * Ui - 2 * G 3 0 * P 4 * Ui * al - 4 * P 1 * Q 4 * Ui * al - 4 * P 4 * Q 1 * Ui * al - 4 * Q 0 * Q 2 * Ui - 4 * Q 1 * Q 4 * Ui - 4 * Q 2 * Q 3 * Ui * al - 4 * Q 2 * Q 5 * Ui - G 0 0 * G 0 2 * Ui - G 0 1 * G 0 4 * Ui - G 0 2 * G 0 5 * Ui - G 1 1 * G 2 2 * Ui - G 1 1 * Q 3 * Ui * al - G 1 1 * Q 5 * Ui * al - G 1 3 * G 2 4 * Ui - G 1 3 * P 1 * Ui * al * al - G 1 4 * G 2 5 * Ui - G 1 4 * P 2 * Ui * al * al - G 2 0 * G 3 1 * Ui - G 2 0 * P 3 * Ui * al * al - G 2 1 * G 3 3 * Ui - G 2 1 * Q 1 * Ui * al - G 2 2 * G 3 4 * Ui - G 2 5 * Q 0 * Ui * al - G 2 5 * Q 3 * Ui * al - G 3 0 * P 4 * Ui * al * al - G 3 1 * Q 2 * Ui * al - G 3 3 * Q 4 * Ui * al - P 3 * Q 2 * Ui * al * al * al - Q 1 * Q 4 * Ui * al * al) * c.he + (3 * P 2 * U * Ui * Ui * al1 * al1 * e * hf + P 2 * U * Ui * Ui * al1 * al1 * e - 12 * P 2 * U * Ui * Ui * al * al * al * e * hf - 12 * P 2 * U * Ui * Ui * al * al * e * hf - 2 * P 2 * U * Ui * Ui * al * al * al * al * e - 3 * P 2 * U * Ui * Ui * al * al * al * al * e * hf - 8 * P 2 * U * Ui * Ui * al * al * al * e - 8 * P 2 * U * Ui * Ui * al * al * e) * c.hh

theorem tm20 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 2 0 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al1 * e) * s.dv2 + (Ui * al1 * e) * s.dt 2 + (2 * G 0 2 * G 2 2 * Ui + 2 * G 0 2 * Q 0 * Ui + 2 * G 0 4 * Q 1 * Ui + 2 * G 0 5 * Q 2 * Ui + 2 * P 0 * Q 2 * Ui * al1 + 2 * P 1 * Q 4 * Ui * al1 + 2 * P 2 * Q 5 * Ui * al1 + G 0 0 * G 2 0 * Ui + G 0 0 * Q 2 * Ui * al + G 0 1 * G 2 1 * Ui + G 0 1 * Q 4 * Ui * al + G 0 2 * Q 5 * Ui * al + G 0 4 * G 2 4 * Ui + G 0 5 * G 2 5 * Ui + G 1 1 * P 0 * Ui * al1 + G 1 3 * P 1 * Ui * al1 + G 1 4 * P 2 * Ui * al1 + G 3 1 * P 2 * Ui * al1 + G 3 3 * P 4 * Ui * al1 + G 3 4 * P 5 * Ui * al1 + P 2 * Q 0 * Ui * al * al1 + P 4 * Q 1 * Ui * al * al1 + P 5 * Q 2 * Ui * al * al1 - 2 * G 0 0 * Q 2 * Ui - 2 * G 0 1 * Q 4 * Ui - 2 * G 0 2 * Q 5 * Ui - 2 * G 2 2 * P 2 * Ui * al1 - 2 * P 2 * Q 0 * Ui * al1 - 2 * P 4 * Q 1 * Ui * al1 - 2 * P 5 * Q 2 * Ui * al1 - G 0 0 * G 1 1 * Ui - G 0 1 * G 1 3 * Ui - G 0 2 * G 1 4 * Ui - G 0 2 * G 3 1 * Ui - G 0 2 * Q 0 * Ui * al - G 0 4 * G 3 3 * Ui - G 0 4 * Q 1 * Ui * al - G 0 5 * G 3 4 * Ui - G 0 5 * Q 2 * Ui * al - G 2 0 * P 0 * Ui * al1 - G 2 1 * P 1 * Ui * al1 - G 2 4 * P 4 * Ui * al1 - G 2 5 * P 5 * Ui * al1 - P 0 * Q 2 * Ui * al * al1 - P 1 * Q 4 * Ui * al * al1 - P 2 * Q 5 * Ui * al * al1) * c.he

theorem tm21 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 2 1 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 2 1
      + e * (Ui * anis al al1 P Q G 1) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-Ui * al * al * e * hf - Ui * al * e) * s.c12 0 + (-Ui * al * al * e * hf - Ui * al * e) * s.c12 3 + (-Ui * al * al * e * hf - Ui * al * e) * s.c12 5 + (2 * Ui * al * e + Ui * al * al * e) * s.dv3 + (Ui * al * al * e * hf + Ui * al * e) * s.ddt 1 2 + (-Ui * al * al * e * hf - Ui * al * e) * s.ddt 2 1 + (P 1 * Ui * al1 * al1 * e - 2 * P 1 * Ui * al * al * al * al * e - 8 * P 1 * Ui * al * al * al * e - 8 * P 1 * Ui * al * al * e) * c.hU + (2 * G 1 2 * Q 0 * Ui + 2 * G 1 4 * P 1 * Ui * al + 2 * G 1 4 * Q 1 * Ui + 2 * G 1 5 * Q 2 * Ui + 2 * G 2 1 * P 2 * Ui * al + 2 * G 2 4 * P 5 * Ui * al + 2 * G 3 3 * Q 3 * Ui + 2 * G 3 4 * P 4 * Ui * al + 2 * G 3 4 * Q 4 * Ui + 2 * P 1 * Q 0 * Ui * al * al + 2 * P 1 * Q 3 * Ui * al * al + 2 * P 1 * Q 5 * Ui * al * al + 2 * Q 1 * Q 5 * Ui * al * al + 4 * P 1 * Q 5 * Ui * al + 4 * P 5 * Q 1 * Ui * al + 4 * Q 2 * Q 4 * Ui * al + G 1 2 * G 2 2 * Ui + G 1 2 * Q 3 * Ui * al + G 1 2 * Q 5 * Ui * al + G 1 4 * G 2 4 * Ui + G 1 4 * P 1 * Ui * al * al + G 1 5 * G 2 5 * Ui + G 2 1 * P 2 * Ui * al * al + G 2 2 * Q 1 * Ui * al + G 2 4 * P 5 * Ui * al * al + G 2 5 * Q 4 * Ui * al + G 3 0 * G 3 1 * Ui + G 3 1 * G 3 3 * Ui + G 3 2 * G 3 4 * Ui + G 3 2 * Q 2 * Ui * al + G 3 3 * Q 0 * Ui * al + G 3 3 * Q 5 * Ui * al + G 3 4 * P 4 * Ui * al * al + P 1 * Q 0 * Ui * al * al * al + P 1 * Q 3 * Ui * al * al * al + P 2 * Q 4 * Ui * al * al * al + P 4 * Q 2 * Ui * al * al * al + Q 0 * Q 1 * Ui * al * al + Q 1 * Q 3 * Ui * al * al - 2 * G 1 3 * P 2 * Ui * al - 2 * G 2 2 * P 1 * Ui * al - 2 * G 2 2 * Q 1 * Ui - 2 * G 2 4 * Q 3 * Ui - 2 * G 2 5 * P 4 * Ui * al - 2 * G 2 5 * Q 4 * Ui - 2 * G 3 0 * Q 0 * Ui - 2 * G 3 2 * Q 2 * Ui - 2 * G 3 3 * P 5 * Ui * al - 4 * P 2 * Q 4 * Ui * al - 4 * P 4 * Q 2 * Ui * al - 4 * Q 0 * Q 1 * Ui - 4 * Q 1 * Q 3 * Ui - 4 * Q 1 * Q 5 * Ui * al - 4 * Q 2 * Q 4 * Ui - G 0 0 * G 0 1 * Ui - G 0 1 * G 0 3 * Ui - G 0 2 * G 0 4 * Ui - G 1 2 * G 3 1 * Ui - G 1 3 * P 2 * Ui * al * al - G 1 4 * G 3 3 * Ui - G 1 4 * Q 1 * Ui * al - G 1 5 * G 3 4 * Ui - G 1 5 * Q 2 * Ui * al - G 2 2 * G 3 0 * Ui - G 2 2 * P 1 * Ui * al * al - G 2 4 * G 3 1 * Ui - G 2 4 * Q 0 * Ui * al - G 2 4 * Q 5 * Ui * al - G 2 5 * G 3 2 * Ui - G 2 5 * P 4 * Ui * al * al - G 3 0 * Q 3 * Ui * al - G 3 0 * Q 5 * Ui * al - G 3 3 * P 5 * Ui * al * al - G 3 4 * Q 4 * Ui * al - P 5 * Q 1 * Ui * al * al * al - Q 2 * Q 4 * Ui * al * al) * c.he + (3 * P 1 * U * Ui * Ui * al1 * al1 * e * hf + G 3 0 * Ui * al * al * e + G 3 3 * Ui * al * al * e + G 3 5 * Ui * al * al * e + P 1 * U * Ui * Ui * al1 * al1 * e - 12 * P 1 * U * Ui * Ui * al * al * al * e * hf - 12 * P 1 * U * Ui * Ui * al * al * e * hf - 2 * P 1 * U * Ui * Ui * al * al * al * al * e - 3 * P 1 * U * Ui * Ui * al * al * al * al * e * hf - 8 * P 1 * U * Ui * Ui * al * al * al * e - 8 * P 1 * U * Ui * Ui * al * al * e) * c.hh

theorem tm22 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 2 2 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 2 2
      + e * (Ui * anis al al1 P Q G 3) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-4 * Ui * al * al * al * e - 4 * Ui * al * al * e - Ui * al * al * al * al * e) * r.tr + (2 * Ui * al * al * al * e + 8 * Ui * al * al * e + 8 * Ui * al * e) * s.tr + (P 3 * Ui * al1 * al1 * e + Ui * al1 * al1 - 2 * P 3 * Ui * al * al * al * al * e - 2 * Ui * al * al * al * al - 8 * P 3 * Ui * al * al * al * e - 8 * P 3 * Ui * al * al * e - 8 * Ui * al * al - 8 * Ui * al * al * al) * c.hU + (2 * G 1 1 * P 2 * Ui * al + 2 * G 1 4 * Q 0 * Ui * al + 2 * G 1 4 * Q 3 * Ui * al + 2 * G 2 0 * Q 2 * Ui * al + 2 * G 2 1 * Q 4 * Ui * al + 2 * G 2 2 * G 2 2 * Ui + 2 * G 2 2 * P 0 * Ui * al + 2 * G 2 2 * Q 5 * Ui * al + 2 * G 2 5 * P 2 * Ui * al + 2 * G 3 1 * P 5 * Ui * al + 2 * G 3 3 * Q 1 * Ui * al + 2 * G 3 4 * Q 2 * Ui * al + 2 * Q 0 * Q 3 * Ui * al * al + 2 * Q 2 * Q 2 * Ui * al * al + 2 * Q 3 * Q 3 * Ui * al * al + 2 * Q 3 * Q 5 * Ui * al * al + 4 * G 1 1 * Q 2 * Ui + 4 * G 1 3 * Q 4 * Ui + 4 * G 1 4 * Q 5 * Ui + 4 * G 2 2 * Q 0 * Ui + 4 * G 2 4 * Q 1 * Ui + 4 * G 2 5 * Q 2 * Ui + 4 * Q 0 * Q 0 * Ui + 4 * Q 0 * Q 3 * Ui * al + 4 * Q 1 * Q 1 * Ui + 4 * Q 3 * Q 5 * Ui * al + 4 * Q 4 * Q 4 * Ui + 4 * Q 5 * Q 5 * Ui + 8 * P 2 * Q 2 * Ui * al + 8 * Q 0 * Q 5 * Ui * al + 8 * Q 2 * Q 2 * Ui + G 1 1 * G 1 1 * Ui + G 1 1 * P 2 * Ui * al * al + G 1 3 * G 1 3 * Ui + G 1 4 * G 1 4 * Ui + G 2 0 * G 2 0 * Ui + G 2 1 * G 2 1 * Ui + G 2 2 * P 0 * Ui * al * al + G 2 4 * G 2 4 * Ui + G 2 5 * G 2 5 * Ui + G 2 5 * P 2 * Ui * al * al + G 3 1 * G 3 1 * Ui + G 3 1 * P 5 * Ui * al * al + G 3 3 * G 3 3 * Ui + G 3 4 * G 3 4 * Ui + Q 0 * Q 0 * Ui * al * al + Q 1 * Q 1 * Ui * al * al + Q 4 * Q 4 * Ui * al * al + Q 5 * Q 5 * Ui * al * al - 2 * G 1 1 * G 2 0 * Ui - 2 * G 1 1 * Q 2 * Ui * al - 2 * G 1 3 * G 2 1 * Ui - 2 * G 1 3 * Q 4 * Ui * al - 2 * G 1 4 * G 2 2 * Ui - 2 * G 1 4 * P 0 * Ui * al - 2 * G 2 0 * P 2 * Ui * al - 2 * G 2 2 * G 3 1 * Ui - 2 * G 2 2 * P 5 * Ui * al - 2 * G 2 2 * Q 0 * Ui * al - 2 * G 2 4 * G 3 3 * Ui - 2 * G 2 4 * Q 1 * Ui * al - 2 * G 2 5 * G 3 4 * Ui - 2 * G 2 5 * Q 2 * Ui * al - 2 * G 3 1 * Q 3 * Ui * al - 2 * G 3 1 * Q 5 * Ui * al - 2 * G 3 4 * P 2 * Ui * al - 2 * P 0 * Q 0 * Ui * al * al - 2 * P 0 * Q 3 * Ui * al * al - 2 * P 0 * Q 5 * Ui * al * al - 2 * P 2 * Q 2 * Ui * al * al * al - 2 * P 5 * Q 0 * Ui * al * al - 2 * P 5 * Q 3 * Ui * al * al - 2 * P 5 * Q 5 * Ui * al * al - 4 * G 2 0 * Q 2 * Ui - 4 * G 2 1 * Q 4 * Ui - 4 * G 2 2 * Q 5 * Ui - 4 * G 3 1 * Q 0 * Ui - 4 * G 3 3 * Q 1 * Ui - 4 * G 3 4 * Q 2 * Ui - 4 * P 0 * Q 5 * Ui * al - 4 * P 5 * Q 0 * Ui * al - 4 * Q 1 * Q 1 * Ui * al - 4 * Q 4 * Q 4 * Ui * al - 8 * Q 2 * Q 2 * Ui * al - G 0 1 * G 0 1 * Ui - G 0 3 * G 0 3 * Ui - G 0 4 * G 0 4 * Ui - G 1 4 * P 0 * Ui * al * al - G 2 0 * P 2 * Ui * al * al - G 2 2 * P 5 * Ui * al * al - G 3 4 * P 2 * Ui * al * al - P 0 * Q 0 * Ui * al * al * al - P 0 * Q 3 * Ui * al * al * al - P 5 * Q 3 * Ui * al * al * al - P 5 * Q 5 * Ui * al * al * al) * c.he + (3 * P 3 * U * Ui * Ui * al1 * al1 * e * hf + 3 * U * Ui * Ui * al1 * al1 * hf + P 3 * U * Ui * Ui * al1 * al1 * e + U * Ui * Ui * al1 * al1 - 12 * P 3 * U * Ui * Ui * al * al * al * e * hf - 12 * P 3 * U * Ui * Ui * al * al * e * hf - 12 * U * Ui * Ui * al * al * al * hf - 12 * U * Ui * Ui * al * al * hf - 2 * P 3 * U * Ui * Ui * al * al * al * al * e - 2 * U * Ui * Ui * al * al * al * al - 3 * P 3 * U * Ui * Ui * al * al * al * al * e * hf - 3 * U * Ui * Ui * al * al * al * al * hf - 8 * P 3 * U * Ui * Ui * al * al * al * e - 8 * P 3 * U * Ui * Ui * al * al * e - 8 * U * Ui * Ui * al * al - 8 * U * Ui * Ui * al * al * al) * c.hh

theorem tm23 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 2 3 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 2 3
      + e * (Ui * anis al al1 P Q G 4) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (2 * Ui * al * e + Ui * al * al * e) * s.dv1 + (-2 * Ui * al * e - Ui * al * al * e) * s.dt 1 + (P 4 * Ui * al1 * al1 * e - 2 * P 4 * Ui * al * al * al * al * e - 8 * P 4 * Ui * al * al * al * e - 8 * P 4 * Ui * al * al * e) * c.hU + (2 * G 1 2 * Q 2 * Ui + 2 * G 1 3 * P 0 * Ui * al + 2 * G 1 5 * Q 5 * Ui + 2 * G 2 0 * P 1 * Ui * al + 2 * G 2 0 * Q 1 * Ui + 2 * G 2 1 * Q 3 * Ui + 2 * G 2 2 * P 4 * Ui * al + 2 * G 2 2 * Q 4 * Ui + 2 * G 3 3 * P 2 * Ui * al + 2 * P 4 * Q 0 * Ui * al * al + 2 * P 4 * Q 3 * Ui * al * al + 2 * P 4 * Q 5 * Ui * al * al + 2 * Q 0 * Q 4 * Ui * al * al + 4 * P 0 * Q 4 * Ui * al + 4 * P 4 * Q 0 * Ui * al + 4 * Q 1 * Q 2 * Ui * al + G 1 1 * G 1 2 * Ui + G 1 1 * Q 1 * Ui * al + G 1 3 * G 1 4 * Ui + G 1 3 * P 0 * Ui * al * al + G 1 4 * G 1 5 * Ui + G 1 5 * Q 0 * Ui * al + G 1 5 * Q 3 * Ui * al + G 2 0 * G 3 0 * Ui + G 2 0 * P 1 * Ui * al * al + G 2 1 * G 3 1 * Ui + G 2 1 * Q 0 * Ui * al + G 2 1 * Q 5 * Ui * al + G 2 2 * G 3 2 * Ui + G 2 2 * P 4 * Ui * al * al + G 3 0 * Q 2 * Ui * al + G 3 1 * Q 4 * Ui * al + G 3 3 * P 2 * Ui * al * al + P 1 * Q 2 * Ui * al * al * al + P 2 * Q 1 * Ui * al * al * al + P 4 * Q 3 * Ui * al * al * al + P 4 * Q 5 * Ui * al * al * al + Q 3 * Q 4 * Ui * al * al + Q 4 * Q 5 * Ui * al * al - 2 * G 1 1 * P 1 * Ui * al - 2 * G 1 1 * Q 1 * Ui - 2 * G 1 3 * Q 3 * Ui - 2 * G 2 1 * P 0 * Ui * al - 2 * G 2 4 * P 2 * Ui * al - 2 * G 3 0 * Q 2 * Ui - 2 * G 3 1 * P 4 * Ui * al - 2 * G 3 1 * Q 4 * Ui - 2 * G 3 2 * Q 5 * Ui - 4 * P 1 * Q 2 * Ui * al - 4 * P 2 * Q 1 * Ui * al - 4 * Q 0 * Q 4 * Ui * al - 4 * Q 1 * Q 2 * Ui - 4 * Q 3 * Q 4 * Ui - 4 * Q 4 * Q 5 * Ui - G 0 1 * G 0 2 * Ui - G 0 3 * G 0 4 * Ui - G 0 4 * G 0 5 * Ui - G 1 1 * G 3 0 * Ui - G 1 1 * P 1 * Ui * al * al - G 1 2 * G 2 0 * Ui - G 1 2 * Q 2 * Ui * al - G 1 3 * G 3 1 * Ui - G 1 3 * Q 0 * Ui * al - G 1 3 * Q 5 * Ui * al - G 1 4 * G 2 1 * Ui - G 1 4 * G 3 2 * Ui - G 1 5 * G 2 2 * Ui - G 2 0 * Q 1 * Ui * al - G 2 1 * P 0 * Ui * al * al - G 2 2 * Q 4 * Ui * al - G 2 4 * P 2 * Ui * al * al - G 3 1 * P 4 * Ui * al * al - G 3 2 * Q 0 * Ui * al - G 3 2 * Q 3 * Ui * al - P 0 * Q 4 * Ui * al * al * al - Q 1 * Q 2 * Ui * al * al) * c.he + (3 * P 4 * U * Ui * Ui * al1 * al1 * e * hf + P 4 * U * Ui * Ui * al1 * al1 * e - 12 * P 4 * U * Ui * Ui * al * al * al * e * hf - 12 * P 4 * U * Ui * Ui * al * al * e * hf - 2 * P 4 * U * Ui * Ui * al * al * al * al * e - 3 * P 4 * U * Ui * Ui * al * al * al * al * e * hf - 8 * P 4 * U * Ui * Ui * al * al * al * e - 8 * P 4 * U * Ui * Ui * al * al * e) * c.hh

theorem tm30 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 3 0 = 0 := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (Ui * al1 * e * hf) * s.c12 0 + (Ui * al1 * e * hf) * s.c12 3 + (Ui * al1 * e * hf) * s.c12 5 + (-Ui * al1 * e) * s.dv3 + (-Ui * al1 * e * hf) * s.ddt 1 2 + (Ui * al1 * e * hf) * s.ddt 2 1 + (2 * G 0 0 * Q 1 * Ui + 2 * G 0 1 * G 3 1 * Ui + 2 * G 0 1 * Q 3 * Ui + 2 * G 0 2 * Q 4 * Ui + 2 * P 1 * Q 0 * Ui * al1 + 2 * P 3 * Q 1 * Ui * al1 + 2 * P 4 * Q 2 * Ui * al1 + G 0 0 * G 3 0 * Ui + G 0 1 * Q 0 * Ui * al + G 0 2 * G 3 2 * Ui + G 0 3 * G 3 3 * Ui + G 0 3 * Q 1 * Ui * al + G 0 4 * G 3 4 * Ui + G 0 4 * Q 2 * Ui * al + G 1 2 * P 0 * Ui * al1 + G 1 4 * P 1 * Ui * al1 + G 1 5 * P 2 * Ui * al1 + G 2 2 * P 1 * Ui * al1 + G 2 4 * P 3 * Ui * al1 + G 2 5 * P 4 * Ui * al1 + P 0 * Q 1 * Ui * al * al1 + P 1 * Q 3 * Ui * al * al1 + P 2 * Q 4 * Ui * al * al1 - 2 * G 0 1 * Q 0 * Ui - 2 * G 0 3 * Q 1 * Ui - 2 * G 0 4 * Q 2 * Ui - 2 * G 3 1 * P 1 * Ui * al1 - 2 * P 0 * Q 1 * Ui * al1 - 2 * P 1 * Q 3 * Ui * al1 - 2 * P 2 * Q 4 * Ui * al1 - G 0 0 * G 1 2 * Ui - G 0 0 * Q 1 * Ui * al - G 0 1 * G 1 4 * Ui - G 0 1 * G 2 2 * Ui - G 0 1 * Q 3 * Ui * al - G 0 2 * G 1 5 * Ui - G 0 2 * Q 4 * Ui * al - G 0 3 * G 2 4 * Ui - G 0 4 * G 2 5 * Ui - G 3 0 * P 0 * Ui * al1 - G 3 2 * P 2 * Ui * al1 - G 3 3 * P 3 * Ui * al1 - G 3 4 * P 4 * Ui * al1 - P 1 * Q 0 * Ui * al * al1 - P 3 * Q 1 * Ui * al * al1 - P 4 * Q 2 * Ui * al * al1) * c.he + (-G 3 0 * Ui * al1 * e - G 3 3 * Ui * al1 * e - G 3 5 * Ui * al1 * e) * c.hh

theorem tm31 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 3 1 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 3 1
      + e * (Ui * anis al al1 P Q G 2) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-2 * Ui * al * e - Ui * al * al * e) * s.dv2 + (2 * Ui * al * e + Ui * al * al * e) * s.dt 2 + (P 2 * Ui * al1 * al1 * e - 2 * P 2 * Ui * al * al * al * al * e - 8 * P 2 * Ui * al * al * al * e - 8 * P 2 * Ui * al * al * e) * c.hU + (2 * G 1 5 * P 1 * Ui * al + 2 * G 2 0 * Q 0 * Ui + 2 * G 2 1 * Q 1 * Ui + 2 * G 2 5 * P 3 * Ui * al + 2 * G 3 1 * P 2 * Ui * al + 2 * G 3 1 * Q 2 * Ui + 2 * G 3 3 * P 4 * Ui * al + 2 * G 3 3 * Q 4 * Ui + 2 * G 3 4 * Q 5 * Ui + 2 * P 2 * Q 0 * Ui * al * al + 2 * P 2 * Q 3 * Ui * al * al + 2 * P 2 * Q 5 * Ui * al * al + 2 * Q 2 * Q 3 * Ui * al * al + 4 * P 2 * Q 3 * Ui * al + 4 * P 3 * Q 2 * Ui * al + 4 * Q 1 * Q 4 * Ui * al + G 1 1 * G 3 1 * Ui + G 1 3 * G 3 3 * Ui + G 1 3 * Q 1 * Ui * al + G 1 4 * G 3 4 * Ui + G 1 4 * Q 2 * Ui * al + G 1 5 * P 1 * Ui * al * al + G 2 0 * G 2 2 * Ui + G 2 0 * Q 3 * Ui * al + G 2 0 * Q 5 * Ui * al + G 2 1 * G 2 4 * Ui + G 2 2 * G 2 5 * Ui + G 2 4 * Q 4 * Ui * al + G 2 5 * P 3 * Ui * al * al + G 3 1 * P 2 * Ui * al * al + G 3 3 * P 4 * Ui * al * al + G 3 4 * Q 0 * Ui * al + G 3 4 * Q 3 * Ui * al + P 1 * Q 4 * Ui * al * al * al + P 2 * Q 0 * Ui * al * al * al + P 2 * Q 5 * Ui * al * al * al + P 4 * Q 1 * Ui * al * al * al + Q 0 * Q 2 * Ui * al * al + Q 2 * Q 5 * Ui * al * al - 2 * G 1 1 * Q 0 * Ui - 2 * G 1 3 * Q 1 * Ui - 2 * G 1 4 * P 2 * Ui * al - 2 * G 1 4 * Q 2 * Ui - 2 * G 2 4 * P 4 * Ui * al - 2 * G 2 4 * Q 4 * Ui - 2 * G 2 5 * Q 5 * Ui - 2 * G 3 2 * P 1 * Ui * al - 2 * G 3 4 * P 3 * Ui * al - 4 * P 1 * Q 4 * Ui * al - 4 * P 4 * Q 1 * Ui * al - 4 * Q 0 * Q 2 * Ui - 4 * Q 1 * Q 4 * Ui - 4 * Q 2 * Q 3 * Ui * al - 4 * Q 2 * Q 5 * Ui - G 0 0 * G 0 2 * Ui - G 0 1 * G 0 4 * Ui - G 0 2 * G 0 5 * Ui - G 1 1 * G 2 2 * Ui - G 1 1 * Q 3 * Ui * al - G 1 1 * Q 5 * Ui * al - G 1 3 * G 2 4 * Ui - G 1 4 * G 2 5 * Ui - G 1 4 * P 2 * Ui * al * al - G 2 0 * G 3 1 * Ui - G 2 1 * G 3 3 * Ui - G 2 1 * Q 1 * Ui * al - G 2 2 * G 3 4 * Ui - G 2 4 * P 4 * Ui * al * al - G 2 5 * Q 0 * Ui * al - G 2 5 * Q 3 * Ui * al - G 3 1 * Q 2 * Ui * al - G 3 2 * P 1 * Ui * al * al - G 3 3 * Q 4 * Ui * al - G 3 4 * P 3 * Ui * al * al - P 3 * Q 2 * Ui * al * al * al - Q 1 * Q 4 * Ui * al * al) * c.he + (3 * P 2 * U * Ui * Ui * al1 * al1 * e * hf + P 2 * U * Ui * Ui * al1 * al1 * e - 12 * P 2 * U * Ui * Ui * al * al * al * e * hf - 12 * P 2 * U * Ui * Ui * al * al * e * hf - 2 * P 2 * U * Ui * Ui * al * al * al * al * e - 3 * P 2 * U * Ui * Ui * al * al * al * al * e * hf - 8 * P 2 * U * Ui * Ui * al * al * al * e - 8 * P 2 * U * Ui * Ui * al * al * e) * c.hh

theorem tm32 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 3 2 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 3 2
      + e * (Ui * anis al al1 P Q G 4) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (2 * Ui * al * e + Ui * al * al * e) * s.dv1 + (-2 * Ui * al * e - Ui * al * al * e) * s.dt 1 + (P 4 * Ui * al1 * al1 * e - 2 * P 4 * Ui * al * al * al * al * e - 8 * P 4 * Ui * al * al * al * e - 8 * P 4 * Ui * al * al * e) * c.hU + (2 * G 1 2 * P 2 * Ui * al + 2 * G 1 2 * Q 2 * Ui + 2 * G 1 5 * Q 5 * Ui + 2 * G 2 0 * Q 1 * Ui + 2 * G 2 1 * Q 3 * Ui + 2 * G 2 2 * P 4 * Ui * al + 2 * G 2 2 * Q 4 * Ui + 2 * G 3 2 * P 0 * Ui * al + 2 * G 3 4 * P 1 * Ui * al + 2 * P 4 * Q 0 * Ui * al * al + 2 * P 4 * Q 3 * Ui * al * al + 2 * P 4 * Q 5 * Ui * al * al + 2 * Q 0 * Q 4 * Ui * al * al + 4 * P 0 * Q 4 * Ui * al + 4 * P 4 * Q 0 * Ui * al + 4 * Q 1 * Q 2 * Ui * al + G 1 1 * G 1 2 * Ui + G 1 1 * Q 1 * Ui * al + G 1 2 * P 2 * Ui * al * al + G 1 3 * G 1 4 * Ui + G 1 4 * G 1 5 * Ui + G 1 5 * Q 0 * Ui * al + G 1 5 * Q 3 * Ui * al + G 2 0 * G 3 0 * Ui + G 2 1 * G 3 1 * Ui + G 2 1 * Q 0 * Ui * al + G 2 1 * Q 5 * Ui * al + G 2 2 * G 3 2 * Ui + G 2 2 * P 4 * Ui * al * al + G 3 0 * Q 2 * Ui * al + G 3 1 * Q 4 * Ui * al + G 3 2 * P 0 * Ui * al * al + G 3 4 * P 1 * Ui * al * al + P 1 * Q 2 * Ui * al * al * al + P 2 * Q 1 * Ui * al * al * al + P 4 * Q 3 * Ui * al * al * al + P 4 * Q 5 * Ui * al * al * al + Q 3 * Q 4 * Ui * al * al + Q 4 * Q 5 * Ui * al * al - 2 * G 1 1 * Q 1 * Ui - 2 * G 1 3 * Q 3 * Ui - 2 * G 1 5 * P 0 * Ui * al - 2 * G 2 5 * P 1 * Ui * al - 2 * G 3 0 * P 2 * Ui * al - 2 * G 3 0 * Q 2 * Ui - 2 * G 3 1 * P 4 * Ui * al - 2 * G 3 1 * Q 4 * Ui - 2 * G 3 2 * Q 5 * Ui - 4 * P 1 * Q 2 * Ui * al - 4 * P 2 * Q 1 * Ui * al - 4 * Q 0 * Q 4 * Ui * al - 4 * Q 1 * Q 2 * Ui - 4 * Q 3 * Q 4 * Ui - 4 * Q 4 * Q 5 * Ui - G 0 1 * G 0 2 * Ui - G 0 3 * G 0 4 * Ui - G 0 4 * G 0 5 * Ui - G 1 1 * G 3 0 * Ui - G 1 2 * G 2 0 * Ui - G 1 2 * Q 2 * Ui * al - G 1 3 * G 3 1 * Ui - G 1 3 * Q 0 * Ui * al - G 1 3 * Q 5 * Ui * al - G 1 4 * G 2 1 * Ui - G 1 4 * G 3 2 * Ui - G 1 5 * G 2 2 * Ui - G 1 5 * P 0 * Ui * al * al - G 2 0 * Q 1 * Ui * al - G 2 2 * Q 4 * Ui * al - G 2 5 * P 1 * Ui * al * al - G 3 0 * P 2 * Ui * al * al - G 3 1 * P 4 * Ui * al * al - G 3 2 * Q 0 * Ui * al - G 3 2 * Q 3 * Ui * al - P 0 * Q 4 * Ui * al * al * al - Q 1 * Q 2 * Ui * al * al) * c.he + (3 * P 4 * U * Ui * Ui * al1 * al1 * e * hf + P 4 * U * Ui * Ui * al1 * al1 * e - 12 * P 4 * U * Ui * Ui * al * al * al * e * hf - 12 * P 4 * U * Ui * Ui * al * al * e * hf - 2 * P 4 * U * Ui * Ui * al * al * al * al * e - 3 * P 4 * U * Ui * Ui * al * al * al * al * e * hf - 8 * P 4 * U * Ui * Ui * al * al * al * e - 8 * P 4 * U * Ui * Ui * al * al * e) * c.hh

theorem tm33 [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) :
    tm hf JJ AJ 3 3 = hf * (Ui * Ui) * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (JJ).g 3 3
      + e * (Ui * anis al al1 P Q G 5) := by
  haveI n : Nil e := ⟨c.he⟩
  haveI n2 : CtU U Ui e := ⟨c.hU, c.he⟩
  unfold tm
  rw [fsq_lin r s]
  fr_calc tm using (-4 * Ui * al * al * al * e - 4 * Ui * al * al * e - Ui * al * al * al * al * e) * r.tr + (2 * Ui * al * al * al * e + 8 * Ui * al * al * e + 8 * Ui * al * e) * s.tr + (P 5 * Ui * al1 * al1 * e + Ui * al1 * al1 - 2 * P 5 * Ui * al * al * al * al * e - 2 * Ui * al * al * al * al - 8 * P 5 * Ui * al * al * al * e - 8 * P 5 * Ui * al * al * e - 8 * Ui * al * al - 8 * Ui * al * al * al) * c.hU + (2 * G 1 2 * Q 1 * Ui * al + 2 * G 1 4 * P 0 * Ui * al + 2 * G 1 5 * Q 4 * Ui * al + 2 * G 2 2 * Q 3 * Ui * al + 2 * G 2 2 * Q 5 * Ui * al + 2 * G 2 4 * P 1 * Ui * al + 2 * G 3 0 * P 1 * Ui * al + 2 * G 3 1 * G 3 1 * Ui + 2 * G 3 1 * P 3 * Ui * al + 2 * G 3 1 * Q 0 * Ui * al + 2 * G 3 3 * Q 1 * Ui * al + 2 * G 3 4 * Q 2 * Ui * al + 2 * Q 0 * Q 5 * Ui * al * al + 2 * Q 1 * Q 1 * Ui * al * al + 2 * Q 3 * Q 5 * Ui * al * al + 2 * Q 5 * Q 5 * Ui * al * al + 4 * G 2 2 * Q 0 * Ui + 4 * G 2 4 * Q 1 * Ui + 4 * G 2 5 * Q 2 * Ui + 4 * G 3 0 * Q 1 * Ui + 4 * G 3 1 * Q 3 * Ui + 4 * G 3 2 * Q 4 * Ui + 4 * Q 0 * Q 0 * Ui + 4 * Q 0 * Q 5 * Ui * al + 4 * Q 2 * Q 2 * Ui + 4 * Q 3 * Q 3 * Ui + 4 * Q 3 * Q 5 * Ui * al + 4 * Q 4 * Q 4 * Ui + 8 * P 1 * Q 1 * Ui * al + 8 * Q 0 * Q 3 * Ui * al + 8 * Q 1 * Q 1 * Ui + G 1 2 * G 1 2 * Ui + G 1 4 * G 1 4 * Ui + G 1 4 * P 0 * Ui * al * al + G 1 5 * G 1 5 * Ui + G 2 2 * G 2 2 * Ui + G 2 4 * G 2 4 * Ui + G 2 4 * P 1 * Ui * al * al + G 2 5 * G 2 5 * Ui + G 3 0 * G 3 0 * Ui + G 3 0 * P 1 * Ui * al * al + G 3 1 * P 3 * Ui * al * al + G 3 2 * G 3 2 * Ui + G 3 3 * G 3 3 * Ui + G 3 4 * G 3 4 * Ui + Q 0 * Q 0 * Ui * al * al + Q 2 * Q 2 * Ui * al * al + Q 3 * Q 3 * Ui * al * al + Q 4 * Q 4 * Ui * al * al - 2 * G 1 2 * G 3 0 * Ui - 2 * G 1 2 * P 1 * Ui * al - 2 * G 1 4 * G 3 1 * Ui - 2 * G 1 4 * Q 0 * Ui * al - 2 * G 1 4 * Q 5 * Ui * al - 2 * G 1 5 * G 3 2 * Ui - 2 * G 2 2 * G 3 1 * Ui - 2 * G 2 2 * P 3 * Ui * al - 2 * G 2 4 * G 3 3 * Ui - 2 * G 2 4 * Q 1 * Ui * al - 2 * G 2 5 * G 3 4 * Ui - 2 * G 2 5 * Q 2 * Ui * al - 2 * G 3 0 * Q 1 * Ui * al - 2 * G 3 1 * P 0 * Ui * al - 2 * G 3 1 * Q 3 * Ui * al - 2 * G 3 2 * Q 4 * Ui * al - 2 * G 3 3 * P 1 * Ui * al - 2 * P 0 * Q 0 * Ui * al * al - 2 * P 0 * Q 3 * Ui * al * al - 2 * P 0 * Q 5 * Ui * al * al - 2 * P 1 * Q 1 * Ui * al * al * al - 2 * P 3 * Q 0 * Ui * al * al - 2 * P 3 * Q 3 * Ui * al * al - 2 * P 3 * Q 5 * Ui * al * al - 4 * G 1 2 * Q 1 * Ui - 4 * G 1 4 * Q 3 * Ui - 4 * G 1 5 * Q 4 * Ui - 4 * G 3 1 * Q 0 * Ui - 4 * G 3 3 * Q 1 * Ui - 4 * G 3 4 * Q 2 * Ui - 4 * P 0 * Q 3 * Ui * al - 4 * P 3 * Q 0 * Ui * al - 4 * Q 2 * Q 2 * Ui * al - 4 * Q 4 * Q 4 * Ui * al - 8 * Q 1 * Q 1 * Ui * al - G 0 2 * G 0 2 * Ui - G 0 4 * G 0 4 * Ui - G 0 5 * G 0 5 * Ui - G 1 2 * P 1 * Ui * al * al - G 2 2 * P 3 * Ui * al * al - G 3 1 * P 0 * Ui * al * al - G 3 3 * P 1 * Ui * al * al - P 0 * Q 0 * Ui * al * al * al - P 0 * Q 5 * Ui * al * al * al - P 3 * Q 3 * Ui * al * al * al - P 3 * Q 5 * Ui * al * al * al) * c.he + (3 * P 5 * U * Ui * Ui * al1 * al1 * e * hf + 3 * U * Ui * Ui * al1 * al1 * hf + P 5 * U * Ui * Ui * al1 * al1 * e + U * Ui * Ui * al1 * al1 - 12 * P 5 * U * Ui * Ui * al * al * al * e * hf - 12 * P 5 * U * Ui * Ui * al * al * e * hf - 12 * U * Ui * Ui * al * al * al * hf - 12 * U * Ui * Ui * al * al * hf - 2 * P 5 * U * Ui * Ui * al * al * al * al * e - 2 * U * Ui * Ui * al * al * al * al - 3 * P 5 * U * Ui * Ui * al * al * al * al * e * hf - 3 * U * Ui * Ui * al * al * al * al * hf - 8 * P 5 * U * Ui * Ui * al * al * al * e - 8 * P 5 * U * Ui * Ui * al * al * e - 8 * U * Ui * Ui * al * al - 8 * U * Ui * Ui * al * al * al) * c.hh

/-- 種類：定理（重）。Yang–Mills の応力の全成分（1 次まで） -/
theorem tm_all [c : Ctx U Ui e hf] (r : TTRel P D DD) (s : TTRel Q G GG) (a b : Fin 4) :
    tm hf JJ AJ a b = (mm a b : R) * ((![-(3 * hf * Ui), hf * Ui, hf * Ui, hf * Ui] : Fin 4 → R) a
        * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)))
      + e * (Ui * sy (fun m => hf * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * P m
          + anis al al1 P Q G m) a b) := by
  have hU := c.hU
  rcases fin4 a with rfl | rfl | rfl | rfl <;> rcases fin4 b with rfl | rfl | rfl | rfl <;>
    simp only [tm00 r s, tm01 r s, tm02 r s, tm03 r s, tm10 r s, tm11 r s, tm12 r s, tm13 r s, tm20 r s, tm21 r s, tm22 r s,
      tm23 r s, tm30 r s, tm31 r s, tm32 r s, tm33 r s, frame_ein, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three] <;>
    first
    | ring1
    | linear_combination (hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (1 + e * P 0)) * hU
    | linear_combination (hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (1 + e * P 3)) * hU
    | linear_combination (hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (1 + e * P 5)) * hU
    | linear_combination (hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (e * P 1)) * hU
    | linear_combination (hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (e * P 2)) * hU
    | linear_combination (hf * Ui * (al1 * al1 + ((1 + al) * (1 + al) - 1) * ((1 + al) * (1 + al) - 1)) * (e * P 4)) * hU

end calcs

end CFT.FrameEin

