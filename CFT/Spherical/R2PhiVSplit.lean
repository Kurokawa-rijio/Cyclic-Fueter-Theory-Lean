import CFT.Spherical.R2PhiDiagSecondSplit

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、(log Ω)_vv ≤ 0 の到達上限
  a* ≈ 0.9422 への道筋は、境界レジーム [0.87, 0.885] での D'' の制御
  （d2b1b1）と、対角単調性 diag' > 0 の分離（d3a1）に帰着する。
  どちらも Φ の v 微分 ∂_vΦ の制御が鍵である。本モジュールは
  ∂_vΦ の記号公式の係数構造を Lean 化する：
  ∂_vΦ = (c1·Ω_vv + c2·W_vv + rest) / (Ω²r⁶) において
  (A) c1 = Ωr⁶·q_u（q_u = -2r_uv/r - Ω(1-W²)²/r⁴）、
  (B) c2 ≥ 0（ブートストラップ仮定下）、
  (C)(D) v = 0 での係数の閉形式（c1/分母 = -1/cos⁴θ、
  c2/分母 = 8 sinθ/cos⁵θ）、
  (E) rest の (1-W²)² 構造への再整理。
  ここで Ω_vv・W_vv は場の方程式では決まらない自由ジェットである。

  記号計算（検証記録、sympy 照合）:
  - Φ = T1+…+T6（六項分解）からの D_vΦ と、未分解 Φ からの D_vΦ は
    厳密に一致（差の分子は 0 項。有理点での代入でも確認）。
  - ∂_vΦ = num/(Ω²r⁶)、num は 27 項。num = c1·Ω_vv + c2·W_vv + rest
    への分解は厳密（差は 0）。c1 は 4 項、c2 は 3 項、rest は 20 項。
  - c1 = -Ωr²(Ω(1-W²)² + 2r³r_uv)、内側 = -r⁴q_u。
  - c2 = -8Ω²r²(ΩW(W²-1) + r·r_u·W_v)、内側 ≤ 0（ブートストラップ下）。
  - cap（v = 0）: c1/分母 = -1/cos⁴θ、c2/分母 = 8 sinθ/cos⁵θ、
    rest/分母 = -2(cosθ-1)²(8cosθ+9)/cos⁶θ ≤ 0（(3b) の因数分解）。
    rest の cap 値の Lean 化は √2 の積の帳簿が要るため残りの葉とする。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録 §4-§6）:
  - 公式と FD の ∂_vΦ の一致：内部で最大残差 3.99e-03、平均 1.52e-04。
    r_uv の交叉照合（∂_v R_u 対 ∂_u R_v）は最大 1.31e-05。
  - 対角 (u,u) での分解（u = 0.87）: ∂_vΦ = -1.1624
    = A_Ωvv (-0.2915) + A_Wvv (-0.3537) + A_rest (-0.5169)。
    三つとも負。u = 0.2 では A_Ωvv = +0.7381 が支配的で ∂_vΦ > 0。
  - d2b1b1 に要る上界：D'' ≤ -14 は ∂_vΦ ≤ -0.8419（u = 0.87 で束縛。
    [0.87, 0.885] での B(u) の最大は -0.3931 at u = 0.885）。
    格子 ∂_vΦ ≈ -1.16 で最悪余裕 +0.32。
  - d3a1：I'(0.915) = +0.0105 と薄い。列積分 ∫₀^u ∂_vΦ ds の項別は
    ∫A_Ωvv = -0.2518、∫A_Wvv = -0.0761、∫A_rest = -0.1185
    （u = 0.915、s ∈ [0.05, u]）。認定には積分の相対精度 ~2% が要る。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2b1b1a — ∂_vΦ の記号公式と項分解。状態：PROVED。
  - PHI-0.94-d2b1b1b — ∂_vΦ ≤ -0.85 の認定（[0.87, 0.885] 対角）。
    状態：OPEN。自由ジェット Ω_vv・W_vv の区間評価が要る。
  - PHI-0.94-d2b1b1c — 格子からの区間認定（補間誤差込み）。
    状態：OPEN・重い（FND-155 級。規模は記録のみ）。
  - PHI-0.94-d3a1a — 列積分の項別分解。状態：PROVED（本モジュールの
    公式の応用。∫A_Ωvv が支配的）。
  - PHI-0.94-d3a1b — I' ≥ 0 の認定。状態：OPEN（余裕 +0.0105 と薄い）。
  - PHI-0.94-d3a1c — 格子からの区間認定。状態：OPEN・重い。
  - PHI-0.94-d2b1b1 の本体（D'' ≤ -14 の認定）は d2b1b1b・d2b1b1c に、
    d3a1 の本体は d3a1b・d3a1c に残る。
-/

namespace CFT.R2PhiVSplit

/-- (A) Ω_vv の係数 c1 は Ωr⁶·q_u と等しい。
    q_u = -2r_uv/r - Ω(1-W²)²/r⁴。-/
theorem phi_v_omvv_coeff_eq_qu {Om W r ruv : ℝ} (hr : r ≠ 0) (hOm : Om ≠ 0) :
    -(Om * r ^ 2 * (Om * (1 - W ^ 2) ^ 2 + 2 * r ^ 3 * ruv))
      = Om * r ^ 6 * (-2 * ruv / r - Om * (1 - W ^ 2) ^ 2 / r ^ 4) := by
  field_simp
  ring

/-- (B) W_vv の係数 c2 はブートストラップ仮定下で非負。
    内側 ΩW(W²-1) + r·r_u·W_v ≤ 0（W ∈ [0,1]、r_u ≤ 0、W_v ≥ 0）。-/
theorem phi_v_wvv_coeff_nonneg {Om W r ru Wv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hru : ru ≤ 0) (hWv : 0 ≤ Wv) :
    0 ≤ -8 * Om ^ 2 * r ^ 2 * (Om * W * (W ^ 2 - 1) + r * ru * Wv) := by
  have hW2 : W ^ 2 ≤ 1 := by
    rw [pow_two]
    simpa using mul_le_mul hW1 hW1 hW0 zero_le_one
  have h1 : Om * W * (W ^ 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hOm.le hW0) (by linarith)
  have h2 : r * ru * Wv ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hr.le hru) hWv
  have hinner : Om * W * (W ^ 2 - 1) + r * ru * Wv ≤ 0 := by linarith
  have h8 : (0 : ℝ) ≤ 8 * Om ^ 2 * r ^ 2 := by positivity
  have heq : -8 * Om ^ 2 * r ^ 2 * (Om * W * (W ^ 2 - 1) + r * ru * Wv)
      = (8 * Om ^ 2 * r ^ 2) * (-(Om * W * (W ^ 2 - 1) + r * ru * Wv)) := by ring
  rw [heq]
  exact mul_nonneg h8 (by linarith)

/-- (C) cap（v = 0）での Ω_vv 係数の値：c1/(Ω²r⁶) = -1/cos⁴θ。-/
theorem phi_v_omvv_coeff_cap {θ Om W r ruv : ℝ}
    (hc : Real.cos θ ≠ 0)
    (hOm : Om = Real.cos θ ^ 2) (hr : r = Real.cos θ ^ 2)
    (hW : W = Real.sin θ) (hruv : ruv = 0) :
    -(Om * r ^ 2 * (Om * (1 - W ^ 2) ^ 2 + 2 * r ^ 3 * ruv)) / (Om ^ 2 * r ^ 6)
      = -1 / Real.cos θ ^ 4 := by
  subst hOm; subst hr; subst hW; subst hruv
  have h1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  rw [h1]
  field_simp
  ring

/-- (D) cap（v = 0）での W_vv 係数の値：c2/(Ω²r⁶) = 8 sinθ/cos⁵θ。
    r_u·W_v の cap 値は積の形で仮定する（√2 の帳簿を避けるため）。-/
theorem phi_v_wvv_coeff_cap {θ Om W r ru Wv : ℝ}
    (hc : Real.cos θ ≠ 0)
    (hOm : Om = Real.cos θ ^ 2) (hr : r = Real.cos θ ^ 2)
    (hW : W = Real.sin θ)
    (hruWv : ru * Wv = -Real.sin θ * Real.cos θ * (1 - Real.cos θ)) :
    (-8 * Om ^ 2 * r ^ 2 * (Om * W ^ 3 - Om * W + r * ru * Wv)) / (Om ^ 2 * r ^ 6)
      = 8 * Real.sin θ / Real.cos θ ^ 5 := by
  subst hOm; subst hr; subst hW
  have hruWv' : Real.cos θ ^ 2 * ru * Wv
      = Real.cos θ ^ 2 * (-Real.sin θ * Real.cos θ * (1 - Real.cos θ)) := by
    rw [mul_assoc, hruWv]
  rw [hruWv']
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  have hs3 : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
    rw [show Real.sin θ ^ 3 = Real.sin θ ^ 2 * Real.sin θ by ring, hs2]
    ring
  rw [hs3]
  field_simp
  ring

/-- (E) rest（自由ジェットのない部分）の (1-W²)² 構造への再整理。
    左辺は num/(Ω²r⁶) の分子から c1·Ω_vv + c2·W_vv を引いた
    20 項の多項式（sympy §2 の rest）。右辺は X = -2ΩW_v² - 6Ωr_v²
    + 3Ω_v·r·r_v、Y = -17Ωr_v + 4Ω_v·r を用いたコンパクト形。
    恒等式は sympy (2d) で照合済み。-/
theorem phi_v_rest_regrouped {Om W r ru rv Ov Wv ruv : ℝ} :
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
      = 2 * Om * (3 * Om * (-2 * Om * Wv ^ 2 - 6 * Om * rv ^ 2 + 3 * Ov * r * rv)
          * (1 - W ^ 2) ^ 2
        - 12 * Om ^ 2 * r ^ 2 * Wv ^ 2 * W ^ 2
        + 2 * Om * Wv * r * (-17 * Om * rv + 4 * Ov * r) * W * (1 - W ^ 2)
        + (4 * Om * Wv ^ 2 * r ^ 2 * (Om - 2 * r * ruv)
          + 2 * Wv ^ 2 * r ^ 2 * ru * (6 * Om * rv - Ov * r)
          + 3 * r ^ 3 * ruv * rv * (3 * Ov * r - 4 * Om * rv))) := by
  ring

end CFT.R2PhiVSplit
