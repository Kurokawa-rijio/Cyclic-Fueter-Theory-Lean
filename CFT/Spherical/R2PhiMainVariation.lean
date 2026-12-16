import CFT.Spherical.R2PhiMainProfile
import CFT.Spherical.R2PhiNeckInitial

/-
  PHI-0.94-d2b1b1b5b1a の細分:
  主項 M(u,v) = (1-W²)²·(-3Ω_v)/r⁴ の点別下界 ≥ 3/2 を
  「首の値 ≥ 13/8」＋「落差 M(0,v) - M(u,v) ≤ 1/8」に帰着させる。

  首: M(0,v) = 3√2·sech²(v/√2)·tanh(v/√2)（W=0, r=1,
  Ω_v = -√2 tanh·neckOm）。50 桁区間演算（mpmath iv、
  phi094_mainvariation_検証スクリプト）で M(0,0.87) ≈ 1.6266710770 > 13/8、
  微分 3(1-tanh²)(1-3tanh²) は v ∈ [0.87, 0.885] で正
  （右端で 1-3tanh² ≈ 0.07544 > 0）なので首の値は区間全体で ≥ 13/8。
  格子診断（float、証明ではない）: 落差は v=0.87 で 0.0515、
  v=0.885 で 0.0972 と 1/8 未満。ただし ∫(M_u)₋ ≈ -0.146 なので
  負部分だけの積分では 1/8 に届かず、正部分との相殺込みの
  プロファイル評価が要る（新葉 b5b1a2、OPEN・重い）。

  M_u の厳密式（場の方程式のもと、sympy 差 0 で照合）:
    M_u = M·(Ω_u/Ω) + 3(1-W²)²Ω²(2(1-W²)²-r²)/r⁸
          - 6(1-W²)²Ω r_u r_v/r⁶ + 12(1-W²)²Ω_v r_u/r⁵
          + 12(1-W²)Ω_v W W_u/r⁴。
  ブートストラップ符号（Ω_v ≤ 0, r_u, r_v ≤ 0, W, W_u ≥ 0）のもとで
  第3項 ≤ 0、第4項 ≥ 0、第5項 ≤ 0。
  本モジュールは恒等式・符号・組立ての代数のみを主張し、
  落差の区間評価そのものは主張しない。
-/

namespace CFT.R2PhiMainVariation

/-- 首での主項: W=0, r=1 のとき M = 3√2·tanh(v/√2)·neckOm v。 -/
theorem main_neck_eq (v : ℝ) :
    (1 - (0:ℝ) ^ 2) ^ 2 * (-3 * deriv CFT.Wedge.neckOm v) / (1:ℝ) ^ 4
      = 3 * Real.sqrt 2 * Real.tanh (v / Real.sqrt 2)
          * CFT.Wedge.neckOm v := by
  have h := congrFun CFT.R2PhiNeckInitial.deriv_neckOm_eq v
  rw [h]
  ring

/-- 組立て: 首の値 ≥ 13/8、落差 ≤ 1/8 なら M ≥ 3/2（b5b1a の受け皿）。 -/
theorem main_ge_of_neck_drop {Mneck M : ℝ}
    (hneck : 13 / 8 ≤ Mneck) (hdrop : Mneck - M ≤ 1 / 8) :
    3 / 2 ≤ M := by
  linarith

/-- 落差の積分形の受け皿: M = Mneck + I、I ≥ -1/8 なら M ≥ 3/2。 -/
theorem main_ge_of_neck_integral {Mneck M I : ℝ}
    (hneck : 13 / 8 ≤ Mneck) (hM : M = Mneck + I) (hI : -1 / 8 ≤ I) :
    3 / 2 ≤ M := by
  linarith

/-- M_u の厳密式: 場の方程式（r_uv, Ω_uv）のもとで
    d/du[(1-W²)²(-3Ω_v)/r⁴] のジェット表示は 5 項に分解する。 -/
theorem main_u_formula {Om Ov Ou r ru rv W Wu ruv Omuv : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0)
    (hruv : ruv = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (hOmuv : Omuv = Ou * Ov / Om - 2 * Om * ruv / r
      - Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4) :
    2 * (1 - W ^ 2) * (-2 * W * Wu) * (-3 * Ov) / r ^ 4
        + (1 - W ^ 2) ^ 2 * (-3 * Omuv) / r ^ 4
        + (1 - W ^ 2) ^ 2 * (-3 * Ov) * (-4 * ru) / r ^ 5
      = ((1 - W ^ 2) ^ 2 * (-3 * Ov) / r ^ 4) * (Ou / Om)
        + 3 * (1 - W ^ 2) ^ 2 * Om ^ 2 * (2 * (1 - W ^ 2) ^ 2 - r ^ 2) / r ^ 8
        - 6 * (1 - W ^ 2) ^ 2 * Om * ru * rv / r ^ 6
        + 12 * (1 - W ^ 2) ^ 2 * Ov * ru / r ^ 5
        + 12 * (1 - W ^ 2) * Ov * W * Wu / r ^ 4 := by
  rw [hOmuv, hruv]
  field_simp
  ring

/-- 第3項の符号: -6(1-W²)²Ω r_u r_v/r⁶ ≤ 0（r_u, r_v ≤ 0）。 -/
theorem main_u_term2_nonpos {Om r ru rv W : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hru : ru ≤ 0) (hrv : rv ≤ 0) :
    -6 * (1 - W ^ 2) ^ 2 * Om * ru * rv / r ^ 6 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have h1 : (0:ℝ) ≤ ru * rv := mul_nonneg_of_nonpos_of_nonpos hru hrv
  nlinarith [mul_nonneg (sq_nonneg (1 - W ^ 2)) hOm.le, h1,
    mul_nonneg (mul_nonneg (sq_nonneg (1 - W ^ 2)) hOm.le) h1]

/-- 第4項の符号: 12(1-W²)²Ω_v r_u/r⁵ ≥ 0（Ω_v, r_u ≤ 0）。 -/
theorem main_u_term3_nonneg {Ov r ru W : ℝ}
    (hr : 0 < r) (hOv : Ov ≤ 0) (hru : ru ≤ 0) :
    0 ≤ 12 * (1 - W ^ 2) ^ 2 * Ov * ru / r ^ 5 := by
  apply div_nonneg _ (by positivity)
  have h1 : (0:ℝ) ≤ Ov * ru := mul_nonneg_of_nonpos_of_nonpos hOv hru
  nlinarith [mul_nonneg (sq_nonneg (1 - W ^ 2)) h1]

/-- 第5項の符号: 12(1-W²)Ω_v W W_u/r⁴ ≤ 0
    （Ω_v ≤ 0, 0 ≤ W ≤ 1, W_u ≥ 0）。 -/
theorem main_u_term4_nonpos {Ov r W Wu : ℝ}
    (hr : 0 < r) (hOv : Ov ≤ 0) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hWu : 0 ≤ Wu) :
    12 * (1 - W ^ 2) * Ov * W * Wu / r ^ 4 ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hs : (0:ℝ) ≤ 1 - W ^ 2 := by nlinarith
  have h1 : (0:ℝ) ≤ (1 - W ^ 2) * W * Wu :=
    mul_nonneg (mul_nonneg hs hW0) hWu
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hOv h1]

/-- 第2項の符号条件: r² ≤ 2(1-W²)² なら
    3(1-W²)²Ω²(2(1-W²)²-r²)/r⁸ ≥ 0。 -/
theorem main_u_term1_nonneg_of {Om r W : ℝ}
    (hr : 0 < r) (h : r ^ 2 ≤ 2 * (1 - W ^ 2) ^ 2) :
    0 ≤ 3 * (1 - W ^ 2) ^ 2 * Om ^ 2 * (2 * (1 - W ^ 2) ^ 2 - r ^ 2)
      / r ^ 8 := by
  apply div_nonneg _ (by positivity)
  have h1 : (0:ℝ) ≤ 2 * (1 - W ^ 2) ^ 2 - r ^ 2 := by linarith
  positivity

end CFT.R2PhiMainVariation
