import CFT.Spherical.R2PhiVSplit

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94 ・）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、(log Ω)_vv ≤ 0 の到達上限
  a* ≈ 0.9422 への道筋は、境界レジーム [0.87, 0.885] での D'' の制御
  （d2b1b1）と、対角単調性 diag' > 0 の分離（d3a1）に帰着する。
  どちらも Φ の v 微分 ∂_vΦ の制御が鍵である。`CFT.R2PhiVSplit` で
  ∂_vΦ = (c1·Ω_vv + c2·W_vv + rest)/(Ω²r⁶) の記号公式と項分解を
  Lean 化した（d2b1b1a・d3a1a は PROVED）。本モジュールはその
  rest 項の帽子（v = 0）での値を Lean 化する：
  rest/分母 = -2(cosθ-1)²(8cosθ+9)/cos⁶θ ≤ 0（θ ∈ (0, π/2)）。
  これは d2b1b1b・d3a1b（∂_vΦ・I' の認定）の準備の葉で、
  帽子での rest の符号を閉形式で押さえるものである。

  記号計算（検証記録 §3・§3b・§3c、sympy 照合。
  本回の 検証スクリプト で再計算し、分解の check = 0 を確認）:
  - cap（v = 0）での代入：r = cos²θ、Ω = cos²θ、W = sinθ、
    ru = -√2 sinθ cosθ、rv = 0、Ov = -√2 sinθ cosθ、
    Wv = (1-cosθ)/√2、ruv = 0。
  - rest/分母 = -2(cosθ-1)²(8cosθ+9)cos⁴θ/cos¹⁰θ（(3b) の因数分解）。
    すなわち rest の cap 値 = -2(cosθ-1)²(8cosθ+9)cos¹⁰θ。
  - rest_cap - RHS は (sin²θ+cos²θ-1) で割り切れ、商は
    q(s,c) = 2c⁶(c-1)(8c⁴-8c³s²+3c³-3c²-3cs²+3c+3s²-3)（11項）。
    本モジュールではさらに、積の仮定（Wv²・Ov·Wv・Ov·Wv²·ru）への
    分解の係数 A・B・C も sympy で求め（検証スクリプト）、
    主定理は `linear_combination` 一発で証明する。
    （A・B・C・q の分解 check = 0、q は (3c) の商と完全一致。）
  - √2 は積の形で消える（Wv² = (1-c)²/2、Ov·Wv = -sc(1-c)、
    Ov·Wv²·ru = s²c²(1-c)²）。三つの積の恒等式も本モジュールで証明する。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録 §4-§6）:
  - d2b1b1 に要る上界：D'' ≤ -14 は ∂_vΦ ≤ -0.8419（u = 0.87 で束縛）。
    格子 ∂_vΦ ≈ -1.16 で最悪余裕 +0.32。
  - d3a1：I'(0.915) = +0.0105 と薄い。列積分の項別は
    ∫A_Ωvv = -0.2518、∫A_Wvv = -0.0761、∫A_rest = -0.1185
    （u = 0.915、s ∈ [0.05, u]）。認定には積分の相対精度 ~2% が要る。
  - 帽子での rest の符号は本モジュールで閉形式により非正と認定されたが、
    対角での ∂_vΦ・I' の認定（d2b1b1b・d3a1b）は自由ジェット
    Ω_vv・W_vv の区間評価が要るため引き続き OPEN。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2b1b1b1 — rest の cap 値と非正性（本モジュール）。状態：PROVED。
  - PHI-0.94-d2b1b1b — ∂_vΦ ≤ -0.85 の認定（[0.87, 0.885] 対角）。
    状態：OPEN。自由ジェット Ω_vv・W_vv の区間評価が要る。
  - PHI-0.94-d2b1b1c — 格子からの区間認定（補間誤差込み）。
    状態：OPEN・重い（FND-155 級。規模は記録のみ）。
  - PHI-0.94-d3a1b — I' ≥ 0 の認定。状態：OPEN（余裕 +0.0105 と薄い）。
  - PHI-0.94-d3a1c — 格子からの区間認定。状態：OPEN・重い。
  - PHI-0.94-d2b1b1 の本体（D'' ≤ -14 の認定）は d2b1b1b・d2b1b1c に、
    d3a1 の本体は d3a1b・d3a1c に残る。
-/

namespace CFT.R2PhiCapRest

/-- 帽子での Wv の二乗：((1-cosθ)/√2)² = (1-cosθ)²/2。-/
theorem cap_wv_sq {θ : ℝ} :
    ((1 - Real.cos θ) / Real.sqrt 2) ^ 2 = (1 - Real.cos θ) ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- 帽子での Ov·Wv の積：(-√2 sinθ cosθ)·((1-cosθ)/√2) = -sinθ cosθ (1-cosθ)。-/
theorem cap_ov_wv {θ : ℝ} :
    (-Real.sqrt 2 * Real.sin θ * Real.cos θ) * ((1 - Real.cos θ) / Real.sqrt 2)
      = -Real.sin θ * Real.cos θ * (1 - Real.cos θ) := by
  have h2 : Real.sqrt 2 ≠ 0 := by
    have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    exact ne_of_gt h
  have h1 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := mul_one_div_cancel h2
  calc (-Real.sqrt 2 * Real.sin θ * Real.cos θ) * ((1 - Real.cos θ) / Real.sqrt 2)
      = (-Real.sin θ * Real.cos θ * (1 - Real.cos θ))
          * (Real.sqrt 2 * (1 / Real.sqrt 2)) := by
        simp only [div_eq_mul_inv, one_div]
        ring
    _ = -Real.sin θ * Real.cos θ * (1 - Real.cos θ) := by rw [h1, mul_one]

/-- 帽子での Ov·Wv²·ru の積：√2 が二つ掛かって 2 になり、/2 と相殺する。-/
theorem cap_ov_wv_sq_ru {θ : ℝ} :
    (-Real.sqrt 2 * Real.sin θ * Real.cos θ) * ((1 - Real.cos θ) / Real.sqrt 2) ^ 2
        * (-Real.sqrt 2 * Real.sin θ * Real.cos θ)
      = Real.sin θ ^ 2 * Real.cos θ ^ 2 * (1 - Real.cos θ) ^ 2 := by
  rw [cap_wv_sq]
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination
    (Real.sin θ ^ 2 * Real.cos θ ^ 2 * (1 - Real.cos θ) ^ 2 / 2) * h22

/-- rest（自由ジェットのない 20 項）の帽子での値：
    cap 代入（r = Ω = cos²θ、W = sinθ、rv = ruv = 0、Wv²・Ov·Wv・
    Ov·Wv²·ru は積の形で仮定）の下で、
    rest = -2(cosθ-1)²(8cosθ+9)cos¹⁰θ。
    係数 A・B・C・q は sympy で求めた分解（検証スクリプト、
    check = 0；q は `検証スクリプト` §3c の商と一致）。-/
theorem phi_v_rest_cap_value {θ Om W r ru rv Ov Wv ruv : ℝ}
    (hOm : Om = Real.cos θ ^ 2) (hr : r = Real.cos θ ^ 2)
    (hW : W = Real.sin θ) (hrv : rv = 0) (hruv : ruv = 0)
    (hWv2 : Wv ^ 2 = (1 - Real.cos θ) ^ 2 / 2)
    (hOvWv : Ov * Wv = -Real.sin θ * Real.cos θ * (1 - Real.cos θ))
    (hOvWv2ru : Ov * Wv ^ 2 * ru
      = Real.sin θ ^ 2 * Real.cos θ ^ 2 * (1 - Real.cos θ) ^ 2) :
    -12 * Om ^ 3 * W ^ 4 * Wv ^ 2 - 36 * Om ^ 3 * W ^ 4 * rv ^ 2
      + 68 * Om ^ 3 * W ^ 3 * Wv * r * rv - 24 * Om ^ 3 * W ^ 2 * Wv ^ 2 * r ^ 2
      + 24 * Om ^ 3 * W ^ 2 * Wv ^ 2 + 72 * Om ^ 3 * W ^ 2 * rv ^ 2
      - 68 * Om ^ 3 * W * Wv * r * rv + 8 * Om ^ 3 * Wv ^ 2 * r ^ 2
      - 12 * Om ^ 3 * Wv ^ 2 - 36 * Om ^ 3 * rv ^ 2
      + 18 * Om ^ 2 * Ov * W ^ 4 * r * rv - 16 * Om ^ 2 * Ov * W ^ 3 * Wv * r ^ 2
      - 36 * Om ^ 2 * Ov * W ^ 2 * r * rv + 16 * Om ^ 2 * Ov * W * Wv * r ^ 2
      + 18 * Om ^ 2 * Ov * r * rv - 16 * Om ^ 2 * Wv ^ 2 * r ^ 3 * ruv
      + 24 * Om ^ 2 * Wv ^ 2 * r ^ 2 * ru * rv - 24 * Om ^ 2 * r ^ 3 * ruv * rv ^ 2
      - 4 * Om * Ov * Wv ^ 2 * r ^ 3 * ru + 18 * Om * Ov * r ^ 4 * ruv * rv
      = -2 * (Real.cos θ - 1) ^ 2 * (8 * Real.cos θ + 9) * Real.cos θ ^ 10 := by
  subst hOm; subst hr; subst hW; subst hrv; subst hruv
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination
    (-24 * Real.cos θ ^ 10 * Real.sin θ ^ 2 + 8 * Real.cos θ ^ 10
      - 12 * Real.cos θ ^ 6 * Real.sin θ ^ 4 + 24 * Real.cos θ ^ 6 * Real.sin θ ^ 2
      - 12 * Real.cos θ ^ 6) * hWv2
    + (-16 * Real.cos θ ^ 8 * Real.sin θ ^ 3 + 16 * Real.cos θ ^ 8 * Real.sin θ) * hOvWv
    + (-4 * Real.cos θ ^ 8) * hOvWv2ru
    + (16 * Real.cos θ ^ 11 - 16 * Real.cos θ ^ 10 * Real.sin θ ^ 2
      - 10 * Real.cos θ ^ 10 + 16 * Real.cos θ ^ 9 * Real.sin θ ^ 2
      - 12 * Real.cos θ ^ 9 - 6 * Real.cos θ ^ 8 * Real.sin θ ^ 2
      + 12 * Real.cos θ ^ 8 + 12 * Real.cos θ ^ 7 * Real.sin θ ^ 2
      - 12 * Real.cos θ ^ 7 - 6 * Real.cos θ ^ 6 * Real.sin θ ^ 2
      + 6 * Real.cos θ ^ 6) * hsc

/-- rest/分母の帽子での値：分母 Ω²r⁶ = cos¹⁶θ で割って
    rest/(Ω²r⁶) = -2(cosθ-1)²(8cosθ+9)/cos⁶θ。-/
theorem phi_v_rest_cap_div_value {θ Om W r ru rv Ov Wv ruv : ℝ}
    (hc : Real.cos θ ≠ 0)
    (hOm : Om = Real.cos θ ^ 2) (hr : r = Real.cos θ ^ 2)
    (hW : W = Real.sin θ) (hrv : rv = 0) (hruv : ruv = 0)
    (hWv2 : Wv ^ 2 = (1 - Real.cos θ) ^ 2 / 2)
    (hOvWv : Ov * Wv = -Real.sin θ * Real.cos θ * (1 - Real.cos θ))
    (hOvWv2ru : Ov * Wv ^ 2 * ru
      = Real.sin θ ^ 2 * Real.cos θ ^ 2 * (1 - Real.cos θ) ^ 2) :
    (-12 * Om ^ 3 * W ^ 4 * Wv ^ 2 - 36 * Om ^ 3 * W ^ 4 * rv ^ 2
      + 68 * Om ^ 3 * W ^ 3 * Wv * r * rv - 24 * Om ^ 3 * W ^ 2 * Wv ^ 2 * r ^ 2
      + 24 * Om ^ 3 * W ^ 2 * Wv ^ 2 + 72 * Om ^ 3 * W ^ 2 * rv ^ 2
      - 68 * Om ^ 3 * W * Wv * r * rv + 8 * Om ^ 3 * Wv ^ 2 * r ^ 2
      - 12 * Om ^ 3 * Wv ^ 2 - 36 * Om ^ 3 * rv ^ 2
      + 18 * Om ^ 2 * Ov * W ^ 4 * r * rv - 16 * Om ^ 2 * Ov * W ^ 3 * Wv * r ^ 2
      - 36 * Om ^ 2 * Ov * W ^ 2 * r * rv + 16 * Om ^ 2 * Ov * W * Wv * r ^ 2
      + 18 * Om ^ 2 * Ov * r * rv - 16 * Om ^ 2 * Wv ^ 2 * r ^ 3 * ruv
      + 24 * Om ^ 2 * Wv ^ 2 * r ^ 2 * ru * rv - 24 * Om ^ 2 * r ^ 3 * ruv * rv ^ 2
      - 4 * Om * Ov * Wv ^ 2 * r ^ 3 * ru + 18 * Om * Ov * r ^ 4 * ruv * rv)
        / (Om ^ 2 * r ^ 6)
      = -2 * (Real.cos θ - 1) ^ 2 * (8 * Real.cos θ + 9) / Real.cos θ ^ 6 := by
  rw [phi_v_rest_cap_value hOm hr hW hrv hruv hWv2 hOvWv hOvWv2ru]
  subst hOm; subst hr
  have hcd : (Real.cos θ ^ 2) ^ 2 * (Real.cos θ ^ 2) ^ 6 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 hc)) (pow_ne_zero 6 (pow_ne_zero 2 hc))
  have hc6 : Real.cos θ ^ 6 ≠ 0 := pow_ne_zero 6 hc
  field_simp
  ring

/-- rest/分母の帽子での非正性：cosθ ∈ (0, 1] の下で
    -2(cosθ-1)²(8cosθ+9)/cos⁶θ ≤ 0。-/
theorem phi_v_rest_cap_div_nonpos {θ Om W r ru rv Ov Wv ruv : ℝ}
    (hc0 : 0 < Real.cos θ) (hc1 : Real.cos θ ≤ 1)
    (hOm : Om = Real.cos θ ^ 2) (hr : r = Real.cos θ ^ 2)
    (hW : W = Real.sin θ) (hrv : rv = 0) (hruv : ruv = 0)
    (hWv2 : Wv ^ 2 = (1 - Real.cos θ) ^ 2 / 2)
    (hOvWv : Ov * Wv = -Real.sin θ * Real.cos θ * (1 - Real.cos θ))
    (hOvWv2ru : Ov * Wv ^ 2 * ru
      = Real.sin θ ^ 2 * Real.cos θ ^ 2 * (1 - Real.cos θ) ^ 2) :
    (-12 * Om ^ 3 * W ^ 4 * Wv ^ 2 - 36 * Om ^ 3 * W ^ 4 * rv ^ 2
      + 68 * Om ^ 3 * W ^ 3 * Wv * r * rv - 24 * Om ^ 3 * W ^ 2 * Wv ^ 2 * r ^ 2
      + 24 * Om ^ 3 * W ^ 2 * Wv ^ 2 + 72 * Om ^ 3 * W ^ 2 * rv ^ 2
      - 68 * Om ^ 3 * W * Wv * r * rv + 8 * Om ^ 3 * Wv ^ 2 * r ^ 2
      - 12 * Om ^ 3 * Wv ^ 2 - 36 * Om ^ 3 * rv ^ 2
      + 18 * Om ^ 2 * Ov * W ^ 4 * r * rv - 16 * Om ^ 2 * Ov * W ^ 3 * Wv * r ^ 2
      - 36 * Om ^ 2 * Ov * W ^ 2 * r * rv + 16 * Om ^ 2 * Ov * W * Wv * r ^ 2
      + 18 * Om ^ 2 * Ov * r * rv - 16 * Om ^ 2 * Wv ^ 2 * r ^ 3 * ruv
      + 24 * Om ^ 2 * Wv ^ 2 * r ^ 2 * ru * rv - 24 * Om ^ 2 * r ^ 3 * ruv * rv ^ 2
      - 4 * Om * Ov * Wv ^ 2 * r ^ 3 * ru + 18 * Om * Ov * r ^ 4 * ruv * rv)
        / (Om ^ 2 * r ^ 6)
      ≤ 0 := by
  rw [phi_v_rest_cap_div_value (ne_of_gt hc0) hOm hr hW hrv hruv hWv2 hOvWv hOvWv2ru]
  apply div_nonpos_of_nonpos_of_nonneg
  · apply mul_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    · linarith
  · positivity

end CFT.R2PhiCapRest
