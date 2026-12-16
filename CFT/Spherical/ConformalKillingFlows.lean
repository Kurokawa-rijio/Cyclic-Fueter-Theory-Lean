import CFT.Foundations.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-
  小分け帳 B1-5.2・B1-6.2・B1-7.1（2・第3の積分条件と三条件の組立て）
  の Lean 化：変形スライス上の flux 積分の代数・三角関数の核。

  物理（どの物理の、どの場合か）:
  球対称 EYM のトールマン背景（η = (u+v)/√2、χ = π/2 − (u−v)/√2）の
  まわりで、共形キリング場 ξ₁・ξ₂ の流れで変形したスライス上の二次形式
  （W 部門）の flux 積分 E₁(s)・E₂(s) に対する第2・第3の積分条件
  Q₁ = 0・Q₂ = 0 の書き下し（B1-5.2・B1-6.2）と、三条件の統一形
  （B1-7.1）に使う恒等式の核である。条件の被積分関数（共通密度 D）は
  Q₀ と同じで、違いは積分領域だけ（η-区間 → ξ₁・ξ₂ の流れの掃引領域）。
  本モジュールはその領域の幾何（面積ヤコビアンと s = 0 でのヤコビアン）
  と flux 対の差の恒等式を形式化する。

  記号計算（検証記録 §1・§2、
  `b1_7_1_検証スクリプト` §1・§2、sympy 照合）:
  - (u,v) 面積と (η,χ) 面積のヤコビアンは 1（du dv = dη dχ）。
  - QuadF^v − QuadF^u = −δW_η δW_χ（jet 恒等式）。
  - ξ₁ の掃引領域の面積ヤコビアン J(0) = sin η₀ cos χ₀。
  - ξ₂ の掃引領域の面積ヤコビアン J(0) = cos η₀ cos χ₀。
  - s = 0 での変形スライスの被積分関数は (QuadF^u + QuadF^v)/√2
    で、E_i(0) = E(η₀)/√2（q = sin²χ (QuadF^u + QuadF^v) より）。

  数値診断（B1-5.2/6.2 §5、float 診断——証明ではない）:
  - 一様 Galerkin モード δW = cos η では E₁(s)・E₂(s) はドリフトする
    （η₀ = π/4、s = 0 → 0.6 で E₁ は +2.84%、E₂ は −2.84%）。
    すなわち第2・第3の条件は一様モードで自動的ではない（Q₀ と対照的）。
  - ξ₁ は η₀ = 0 で条件が空虚（流れがスライスに接する）。
    ξ₂ は η₀ = 0 でも非自明（−28.8% ドリフト）。

  細分（小分け帳）:
  - B1-5.2 — 第2の条件の書き下し。状態：PROVED（本モジュールの核）。
  - B1-6.2 — 第3の条件の書き下し。状態：PROVED（本モジュールの核）。
  - B1-7.1 — 三条件のチェックリスト化。状態：PROVED（本モジュールの核）。
  - B1-7.2 — 同値か十分条件かの決定。状態：PROVED（文献の帰結。
    三条件は可積分性の必要条件であって十分条件でも同値でもない）。
  - B1-5・B1-6・B1-7 — 親葉。状態：PROVED（W 部門の書き下し・判定系）。
  - B2-3.2（一様モードの三条件への代入）は OPEN のまま。
    r・Ω 部門との合流は B1-7 の留保として残る。
-/

namespace CFT.ConformalKillingFlows

/-- (u,v) 面積と (η,χ) 面積のヤコビアン：det ∂(u,v)/∂(η,χ) = 1。
    すなわち du dv = dη dχ（B1-7.1 §1）。 -/
theorem area_jacobian_eq_one :
    (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
      - (-1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp

/-- flux 対の差の恒等式（B1-5.2 §1 の jet 計算）：
    δW_u²/2 − δW_v²/2 = −δW_η δW_χ。
    ここで δW_u = (δW_η − δW_χ)/√2、δW_v = (δW_η + δW_χ)/√2。
    B は QuadF^u・QuadF^v に共通で消えるため QuadF^v − QuadF^u
    も同じ値になる。 -/
theorem flux_diff_eq_neg_prod (a b : ℝ) :
    ((a - b) / Real.sqrt 2) ^ 2 / 2 - ((a + b) / Real.sqrt 2) ^ 2 / 2
      = -(a * b) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, h2]
  ring

/-- ξ₁ の掃引領域の面積ヤコビアンの s = 0 での値（B1-5.2 §2）：
    J(0) = (cos √2v₀ − cos √2u₀)/2 = sin η₀ cos χ₀。
    ただし u₀ = (η₀ + π/2 − χ₀)/√2、v₀ = (η₀ − π/2 + χ₀)/√2。
    η₀ = 0 で J = 0（流れがスライスに接し、第2の条件は空虚）。 -/
theorem jac_one_s_zero (η₀ χ₀ : ℝ) :
    (Real.cos (Real.sqrt 2 * ((η₀ - Real.pi / 2 + χ₀) / Real.sqrt 2))
      - Real.cos (Real.sqrt 2 * ((η₀ + Real.pi / 2 - χ₀) / Real.sqrt 2))) / 2
      = Real.sin η₀ * Real.cos χ₀ := by
  have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have e1 : Real.sqrt 2 * ((η₀ - Real.pi / 2 + χ₀) / Real.sqrt 2)
      = η₀ - Real.pi / 2 + χ₀ := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos]
  have e2 : Real.sqrt 2 * ((η₀ + Real.pi / 2 - χ₀) / Real.sqrt 2)
      = η₀ + Real.pi / 2 - χ₀ := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos]
  have hsin : Real.sin (χ₀ - Real.pi / 2) = -Real.cos χ₀ := by
    rw [show χ₀ - Real.pi / 2 = -(Real.pi / 2 - χ₀) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  rw [e1, e2, Real.cos_sub_cos]
  have hA : (η₀ - Real.pi / 2 + χ₀ + (η₀ + Real.pi / 2 - χ₀)) / 2 = η₀ := by ring
  have hB : (η₀ - Real.pi / 2 + χ₀ - (η₀ + Real.pi / 2 - χ₀)) / 2
      = χ₀ - Real.pi / 2 := by ring
  rw [hA, hB, hsin]
  ring

/-- ξ₂ の掃引領域の面積ヤコビアンの s = 0 での値（B1-6.2 §2）：
    J(0) = (sin √2u₀ − sin √2v₀)/2 = cos η₀ cos χ₀。
    くさび内（η₀ < π/2）では η₀ = 0 でも非退化で、ξ₁ と対照的に
    η₀ = 0 でも第3の条件は非自明。 -/
theorem jac_two_s_zero (η₀ χ₀ : ℝ) :
    (Real.sin (Real.sqrt 2 * ((η₀ + Real.pi / 2 - χ₀) / Real.sqrt 2))
      - Real.sin (Real.sqrt 2 * ((η₀ - Real.pi / 2 + χ₀) / Real.sqrt 2))) / 2
      = Real.cos η₀ * Real.cos χ₀ := by
  have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have e1 : Real.sqrt 2 * ((η₀ + Real.pi / 2 - χ₀) / Real.sqrt 2)
      = η₀ + Real.pi / 2 - χ₀ := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos]
  have e2 : Real.sqrt 2 * ((η₀ - Real.pi / 2 + χ₀) / Real.sqrt 2)
      = η₀ - Real.pi / 2 + χ₀ := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos]
  rw [e1, e2, Real.sin_sub_sin]
  have hA : (η₀ + Real.pi / 2 - χ₀ + (η₀ - Real.pi / 2 + χ₀)) / 2 = η₀ := by ring
  have hB : (η₀ + Real.pi / 2 - χ₀ - (η₀ - Real.pi / 2 + χ₀)) / 2
      = Real.pi / 2 - χ₀ := by ring
  rw [hA, hB, Real.sin_pi_div_two_sub]
  ring

/-- s = 0 での変形スライスの flux 被積分関数（B1-7.1 §2）：
    s = 0 では (du/dχ₀, dv/dχ₀) = (−1/√2, +1/√2)（B1-5.1/6.1 §5）より
    QuadF^u·dv/dχ₀ − QuadF^v·du/dχ₀ = (QuadF^u + QuadF^v)/√2。
    q = sin²χ (QuadF^u + QuadF^v)（B1-3.3）より E_i(0) = E(η₀)/√2。
    これが −2（Q₀）と −√2（Q_i）の係数の違いの理由である。 -/
theorem slice_flux_s_zero (Fu Fv : ℝ) :
    Fu * (1 / Real.sqrt 2) - Fv * (-1 / Real.sqrt 2)
      = (Fu + Fv) / Real.sqrt 2 := by
  ring

end CFT.ConformalKillingFlows
