import CFT.Spherical.R2PhiMainVariation

/-
  PHI-0.94-d2b1b1b5b1a2 の細分:
  落差 M(0,v) - M(u,v) ≤ 1/8 のプロファイル評価を、項の組分けと
  u = 0.7 での区間分割に分ける。

  組分け: M_u の第4・5項（符号は逆向き）は
    T3 + T4 = 12(1-W²)Ω_v·A/r⁵,  A := (1-W²)r_u + r·W·W_u
  と因数分解する。Ω_v ≤ 0, 1-W² ≥ 0 のもとで T3+T4 ≥ 0 ⟺ A ≤ 0。
  格子診断（float、証明ではない）: A ≤ 0 は [0,0.885]² 全域で成立し
  最大値 0 は首辺 u=0。A の認定は新葉 b5b1a2a（OPEN）。
  A_v の厳密式（r_uv, W_uv のもと、sympy 差0）も与える。

  区間分割（格子診断、v ∈ [0.87,0.885]）: u=0.7 で分けると
  min_[0,0.7] M = 1.626671（首の値、13/8 認定済み）、
  落差_[0.7,v] ≤ 0.112555 < 1/8（余裕 0.012445）。
  u=0.65 では落差 0.127124 > 1/8 で不足、u=0.75 では前半の最小が
  13/8 を割る（1.624521）。前半・後半の認定は新葉 b5b1a2b/c（OPEN・重い）。
  本モジュールは恒等式・符号・組立ての代数のみを主張する。
-/

namespace CFT.R2PhiMainDropSplit

/-- 組分けの因数分解: T3 + T4 = 12(1-W²)Ω_v·A/r⁵。 -/
theorem main_u_term34_factor {Ov r ru W Wu : ℝ} (hr : r ≠ 0) :
    12 * (1 - W ^ 2) ^ 2 * Ov * ru / r ^ 5
        + 12 * (1 - W ^ 2) * Ov * W * Wu / r ^ 4
      = 12 * (1 - W ^ 2) * Ov * ((1 - W ^ 2) * ru + r * W * Wu) / r ^ 5 := by
  field_simp
  ring

/-- A ≤ 0 なら T3 + T4 ≥ 0（Ω_v ≤ 0, 0 ≤ W ≤ 1）。 -/
theorem main_u_term34_nonneg_of {Ov r ru W Wu : ℝ}
    (hr : 0 < r) (hOv : Ov ≤ 0) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hA : (1 - W ^ 2) * ru + r * W * Wu ≤ 0) :
    0 ≤ 12 * (1 - W ^ 2) ^ 2 * Ov * ru / r ^ 5
        + 12 * (1 - W ^ 2) * Ov * W * Wu / r ^ 4 := by
  rw [main_u_term34_factor hr.ne']
  apply div_nonneg _ (by positivity)
  have hs : (0:ℝ) ≤ 1 - W ^ 2 := by nlinarith
  nlinarith [mul_nonneg hs (mul_nonneg_of_nonpos_of_nonpos hOv hA)]

/-- A_v の厳密式: A = (1-W²)r_u + r·W·W_u の v 微分ジェット表示
    （場の方程式 r_uv, W_uv のもと）。 -/
theorem auxA_v_formula {Om r ru rv W Wu Wv ruv Wuv : ℝ} (hr : r ≠ 0)
    (hruv : ruv = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (hWuv : Wuv = (1 / 2) * Om * W * (1 - W ^ 2) / r ^ 2) :
    -2 * W * Wv * ru + (1 - W ^ 2) * ruv + rv * W * Wu
        + r * Wv * Wu + r * W * Wuv
      = (Om * (1 - W ^ 2) ^ 2 * ((1 - W ^ 2) - r ^ 2)
          - 2 * r ^ 2 * (1 - W ^ 2) * ru * rv
          + 2 * r ^ 3 * rv * W * Wu
          - 4 * W * Wv * r ^ 3 * ru
          + 2 * Wu * Wv * r ^ 4) / (2 * r ^ 3) := by
  rw [hruv, hWuv]
  field_simp
  ring

/-- 区間分割の組立て（前半）: u ≤ c で M ≥ 13/8 なら M ≥ 3/2。 -/
theorem main_ge_of_early {M : ℝ} (h : 13 / 8 ≤ M) : 3 / 2 ≤ M := by
  linarith

/-- 区間分割の組立て（後半）: M(c,v) ≥ 13/8、落差_[c,v] ≤ 1/8 なら
    M ≥ 3/2。 -/
theorem main_ge_of_late_drop {Mc M : ℝ}
    (hMc : 13 / 8 ≤ Mc) (hdrop : Mc - M ≤ 1 / 8) :
    3 / 2 ≤ M := by
  linarith

/-- 首辺では A = 0（W = 0, r_u = 0）。 -/
theorem auxA_neck : (1 - (0:ℝ) ^ 2) * 0 + 1 * 0 * (1 / Real.sqrt 2) = 0 := by
  ring

end CFT.R2PhiMainDropSplit
