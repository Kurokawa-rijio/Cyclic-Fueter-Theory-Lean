import CFT.Spherical.R2PhiOneSided

/-
  PHI-0.94-d2b1b1b5b1/b5b2 の細分:
  主項と ruv 項のプロファイル葉への分解。

  格子診断（float、証明ではない。phi094_mainprofile_検証スクリプト）:
    主項被積分関数 (1-W²)²·(-3Ω_v)/r⁴ は列 v=0.87 で [1.575, 1.696]、
    v=0.885 で [1.532, 1.679] とほぼ定数で、点別下界 3/2 が成り立つ形。
    r - (1-W²) ≥ 0（首で等号）、r_uv ≤ 0、括弧 r_v/r² - Ω_v/(Ωr) ≥ 0.77、
    同値条件 r|Ω_v| - Ω|r_v| ≥ +0.19。
  したがって b5b1 は「主項被積分関数の点別下界 ≥ 3/2」の認定
  （新葉 b5b1a）に、b5b2 は r ≥ 1-W²（b5b2a）と
  r|Ω_v| ≥ Ω|r_v|（b5b2b）の符号葉＋積の量の bound（b5b2c）に分かれる。
  本モジュールは符号・同値・組立ての代数のみを主張し、
  ジェットの区間評価そのものは主張しない。
-/

namespace CFT.R2PhiMainProfile

/-- r_uv ≤ 0 の十分条件: r ≥ 1 - W²（かつ r_u, r_v ≤ 0）。
    rhsR = (Ω/2)((1-W²)²/r² - 1)/r - r_u r_v/r の符号。 -/
theorem ruv_nonpos_of_r_ge {Om W ru rv r ruv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hru : ru ≤ 0) (hrv : rv ≤ 0)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hrW : 1 - W ^ 2 ≤ r)
    (hruv : ruv = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r) :
    ruv ≤ 0 := by
  rw [hruv]
  have h1 : (1 - W ^ 2) ^ 2 / r ^ 2 - 1 ≤ 0 := by
    rw [div_sub' _ _ _ (by positivity : (r ^ 2) ≠ 0)]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have h2 : (0:ℝ) ≤ 1 - W ^ 2 := by nlinarith
    nlinarith [sq_nonneg (r - (1 - W ^ 2)), mul_nonneg h2 hr.le]
  have h3 : (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1) hr.le
  have h4 : (0:ℝ) ≤ ru * rv / r :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos hru hrv) hr.le
  linarith

/-- 括弧の因数分解: r_v/r² - Ω_v/(Ωr) = (Ω r_v - r Ω_v)/(Ω r²)。 -/
theorem bracket_factor {Om Ov r rv : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    rv / r ^ 2 - Ov / (Om * r) = (Om * rv - r * Ov) / (Om * r ^ 2) := by
  field_simp
  ring

/-- 括弧 ≥ 0 の同値条件（十分形）: Ω|r_v| ≤ r|Ω_v|。 -/
theorem bracket_nonneg_of {Om Ov r rv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hOv : Ov ≤ 0) (hrv : rv ≤ 0)
    (h : Om * (-rv) ≤ r * (-Ov)) :
    0 ≤ rv / r ^ 2 - Ov / (Om * r) := by
  rw [bracket_factor hOm.ne' hr.ne']
  apply div_nonneg _ (by positivity)
  linarith

/-- 括弧の上界: r_v 項は非正なので括弧 ≤ -Ω_v/(Ωr)。 -/
theorem bracket_le {Om Ov r rv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hrv : rv ≤ 0) :
    rv / r ^ 2 - Ov / (Om * r) ≤ -Ov / (Om * r) := by
  have h1 : rv / r ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hrv (by positivity)
  rw [neg_div]
  linarith

/-- ruv 項は非正（r_uv ≤ 0、括弧 ≥ 0 のとき）。 -/
theorem ruv_term_nonpos {ruv br : ℝ} (h1 : ruv ≤ 0) (h2 : 0 ≤ br) :
    6 * ruv * br ≤ 0 := by
  have := mul_nonpos_of_nonpos_of_nonneg h1 h2
  linarith

/-- ruv 項の下界: -M ≤ r_uv ≤ 0、0 ≤ 括弧 ≤ B なら -6MB ≤ 6 r_uv·括弧。 -/
theorem ruv_term_ge {ruv br M B : ℝ}
    (hM : -M ≤ ruv) (h1 : ruv ≤ 0) (h2 : 0 ≤ br) (hB : br ≤ B)
    (hM0 : 0 ≤ M) :
    -6 * M * B ≤ 6 * ruv * br := by
  have h3 : ruv * br ≥ (-M) * B := by
    have ha : ruv * br ≥ (-M) * br :=
      mul_le_mul_of_nonneg_right hM h2
    have hb : (-M) * br ≥ (-M) * B :=
      mul_le_mul_of_nonpos_left hB (by linarith)
    linarith
  linarith

/-- 主項被積分関数の点別下界の受け皿:
    k·r⁴ ≤ (1-W²)²·(-3Ω_v) なら k ≤ 主項被積分関数。 -/
theorem main_integrand_ge_of {Ov W r k : ℝ} (hr : 0 < r)
    (h : k * r ^ 4 ≤ (1 - W ^ 2) ^ 2 * (-3 * Ov)) :
    k ≤ (1 - W ^ 2) ^ 2 * ((-3 * Ov) / r ^ 4) := by
  rw [← mul_div_assoc ((1 - W ^ 2) ^ 2) (-3 * Ov) (r ^ 4)]
  exact (le_div_iff₀ (by positivity)).mpr h

/-- 積分レベルの組立て: 主項 ≥ (3/2)v、rv 項 ≥ -a、ruv 項 ≥ -b、
    小項 ≥ 0 なら ∫S_Ω/Ω ≥ (3/2)v - a - b（b5b の受け皿）。 -/
theorem som_integral_ge_profile {I_main I_rv I_ruv I_small v a b : ℝ}
    (hmain : (3 / 2) * v ≤ I_main) (hrv : -a ≤ I_rv)
    (hruv : -b ≤ I_ruv) (hsmall : 0 ≤ I_small) :
    (3 / 2) * v - a - b ≤ I_rv + I_main + I_small + I_ruv := by
  linarith

end CFT.R2PhiMainProfile
