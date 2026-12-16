import CFT.Spherical.WedgeDifferenceSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-
  小分け帳 A1-2・A1-3・A1-4（線形化の本体）の Lean 化。
  楔の EYM 系（`WedgeEYMSystem` の rhsR・rhsOm・rhsW）をトールマン背景解の
  まわりで一次まで展開した線形化方程式の係数を、背景値の関数として定義し、
  トールマン背景（η = (u+v)/√2、χ = π/2 + (v−u)/√2、r₀ = cos η sin χ、
  Ω₀ = cos²η、W₀ = cos χ）での値を (η, χ) の閉形式で与える。
  係数の一次部分としての正しさは sympy による ε 展開で照合済み
  （検証記録：
  rhs の直接展開と `WedgeDifferenceSystem` の wedge*_diff_linear の
  一次部分の両方で、14 係数すべてが下記の (η, χ) 形と一致）。
  背景の微分値 ru₀ = −sin(√2u)/√2、rv₀ = −sin(√2v)/√2、ruv₀ = 0、
  Ou₀ = Ov₀ = −√2 sin η cos η、Wu₀ = sin χ/√2、Wv₀ = −sin χ/√2 も同スクリプトで確認済み。
  線形化方程式（δr, δΩ, δW を摂動とする）：
    Duv δW = cW_W δW + cW_Om δΩ + cW_r δr
    Duv δr = cR_Om δΩ + cR_W δW + cR_r δr + cR_ru δr_u + cR_rv δr_v
    Duv δΩ = cOm_Ou δΩ_u + cOm_Ov δΩ_v + cOm_Om δΩ + cOm_ruv Duv δr
             + cOm_r δr + cOm_W δW
  係数はすべて角 (0,0) で有限（cW_W = 1/2、cR_r = −1、cOm_Om = −2、
  cOm_ruv = −2、cOm_r = 4、他は 0）。特異点は sin χ = 0（r = 0）と
  cos η = 0（Ω = 0）のみ。A1-9 への入力。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

/-- トールマン背景の η 座標。 -/
noncomputable def tolmanEta (u v : ℝ) : ℝ := (u + v) / Real.sqrt 2

/-- トールマン背景の χ 座標。 -/
noncomputable def tolmanChi (u v : ℝ) : ℝ := Real.pi / 2 + (v - u) / Real.sqrt 2

/-- トールマン背景の r₀ = cos η sin χ。 -/
noncomputable def tolmanR (u v : ℝ) : ℝ :=
  Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)

/-- トールマン背景の Ω₀ = cos²η。 -/
noncomputable def tolmanOm (u v : ℝ) : ℝ := Real.cos (tolmanEta u v) ^ 2

/-- トールマン背景の W₀ = cos χ。 -/
noncomputable def tolmanW (u v : ℝ) : ℝ := Real.cos (tolmanChi u v)

/-- トールマン背景の r_u の値：ru₀ = −sin(√2u)/√2。 -/
noncomputable def tolmanRu (u : ℝ) : ℝ := -Real.sin (Real.sqrt 2 * u) / Real.sqrt 2

/-- トールマン背景の r_v の値：rv₀ = −sin(√2v)/√2。 -/
noncomputable def tolmanRv (v : ℝ) : ℝ := -Real.sin (Real.sqrt 2 * v) / Real.sqrt 2

/-- トールマン背景の Ω_u・Ω_v の値：Ou₀ = Ov₀ = −√2 sin η cos η。 -/
noncomputable def tolmanO (u v : ℝ) : ℝ :=
  -Real.sqrt 2 * Real.sin (tolmanEta u v) * Real.cos (tolmanEta u v)

/-- W 行：δW の係数 (1/2)Ω₀(1−3W₀²)/r₀²。 -/
noncomputable def linW_cW (Om₀ W₀ r₀ : ℝ) : ℝ :=
  2⁻¹ * Om₀ * (1 - 3 * W₀ ^ 2) * (r₀⁻¹) ^ 2

/-- W 行：δΩ の係数 (1/2)W₀(1−W₀²)/r₀²。 -/
noncomputable def linW_cOm (W₀ r₀ : ℝ) : ℝ :=
  2⁻¹ * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 2

/-- W 行：δr の係数 −Ω₀W₀(1−W₀²)/r₀³。 -/
noncomputable def linW_cr (Om₀ W₀ r₀ : ℝ) : ℝ :=
  -Om₀ * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 3

/-- r 行：δΩ の係数 (1/2)((1−W₀²)²/r₀² − 1)/r₀。 -/
noncomputable def linR_cOm (W₀ r₀ : ℝ) : ℝ :=
  2⁻¹ * ((1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 2 - 1) * r₀⁻¹

/-- r 行：δW の係数 −2Ω₀W₀(1−W₀²)/r₀³。 -/
noncomputable def linR_cW (Om₀ W₀ r₀ : ℝ) : ℝ :=
  -2 * Om₀ * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 3

/-- r 行：δr の係数。ru₀rv₀/r₀² の項を含む（トールマン背景で相殺して −1/cos²η）。 -/
noncomputable def linR_cr (Om₀ W₀ r₀ ru₀ rv₀ : ℝ) : ℝ :=
  -Om₀ * (1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 4
    - 2⁻¹ * Om₀ * ((1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 2 - 1) * (r₀⁻¹) ^ 2
    + ru₀ * rv₀ * (r₀⁻¹) ^ 2

/-- r 行：δr_u の係数 −rv₀/r₀。 -/
noncomputable def linR_cru (rv₀ r₀ : ℝ) : ℝ := -rv₀ * r₀⁻¹

/-- r 行：δr_v の係数 −ru₀/r₀。 -/
noncomputable def linR_crv (ru₀ r₀ : ℝ) : ℝ := -ru₀ * r₀⁻¹

/-- Ω 行：δΩ_u の係数 Ov₀/Ω₀。 -/
noncomputable def linOm_cOu (Ov₀ Om₀ : ℝ) : ℝ := Ov₀ * Om₀⁻¹

/-- Ω 行：δΩ_v の係数 Ou₀/Ω₀。 -/
noncomputable def linOm_cOv (Ou₀ Om₀ : ℝ) : ℝ := Ou₀ * Om₀⁻¹

/-- Ω 行：δΩ の係数 −Ou₀Ov₀/Ω₀² − 2ruv₀/r₀ − 2Ω₀(1−W₀²)²/r₀⁴。 -/
noncomputable def linOm_cOm (Ou₀ Ov₀ Om₀ ruv₀ r₀ W₀ : ℝ) : ℝ :=
  -Ou₀ * Ov₀ * (Om₀⁻¹) ^ 2 - 2 * ruv₀ * r₀⁻¹
    - 2 * Om₀ * (1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 4

/-- Ω 行：Duv δr の係数 −2Ω₀/r₀。 -/
noncomputable def linOm_cruv (Om₀ r₀ : ℝ) : ℝ := -2 * Om₀ * r₀⁻¹

/-- Ω 行：δr の係数 2Ω₀ruv₀/r₀² + 4Ω₀²(1−W₀²)²/r₀⁵。 -/
noncomputable def linOm_cr (Om₀ ruv₀ r₀ W₀ : ℝ) : ℝ :=
  2 * Om₀ * ruv₀ * (r₀⁻¹) ^ 2 + 4 * Om₀ ^ 2 * (1 - W₀ ^ 2) ^ 2 * (r₀⁻¹) ^ 5

/-- Ω 行：δW の係数 4Ω₀²W₀(1−W₀²)/r₀⁴。 -/
noncomputable def linOm_cW (Om₀ W₀ r₀ : ℝ) : ℝ :=
  4 * Om₀ ^ 2 * W₀ * (1 - W₀ ^ 2) * (r₀⁻¹) ^ 4

section Tolman

/-- sin²χ = 1 − cos²χ（トールマン背景の χ での書き換え）。 -/
theorem tolman_sin_sq (u v : ℝ) :
    (1 : ℝ) - Real.cos (tolmanChi u v) ^ 2 = Real.sin (tolmanChi u v) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (tolmanChi u v)
  linarith

/-- ru₀·rv₀ = (sin²χ − cos²η)/2。r 行の δr 係数の相殺の鍵。 -/
theorem tolman_ru_rv (u v : ℝ) :
    tolmanRu u * tolmanRv v
      = (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2) / 2 := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2' : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2
  -- sin χ = cos((v−u)/√2)（χ = π/2 + (v−u)/√2 より）
  have hsin : Real.sin (tolmanChi u v) = Real.cos ((v - u) / Real.sqrt 2) := by
    rw [tolmanChi, add_comm, Real.sin_add_pi_div_two]
  -- cos²A − cos²B の因数分解（A = (v−u)/√2、B = (u+v)/√2）
  have hfac : Real.cos ((v - u) / Real.sqrt 2) ^ 2 - Real.cos ((u + v) / Real.sqrt 2) ^ 2
      = 4 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2)
          * (Real.sin (v / Real.sqrt 2) * Real.cos (v / Real.sqrt 2)) := by
    have h1 := Real.cos_sub_cos ((v - u) / Real.sqrt 2) ((u + v) / Real.sqrt 2)
    have h2 := Real.cos_add_cos ((v - u) / Real.sqrt 2) ((u + v) / Real.sqrt 2)
    have h3 : Real.cos ((v - u) / Real.sqrt 2) ^ 2 - Real.cos ((u + v) / Real.sqrt 2) ^ 2
        = (Real.cos ((v - u) / Real.sqrt 2) - Real.cos ((u + v) / Real.sqrt 2))
          * (Real.cos ((v - u) / Real.sqrt 2) + Real.cos ((u + v) / Real.sqrt 2)) := by ring
    rw [h3, h1, h2]
    have e1 : ((v - u) / Real.sqrt 2 + (u + v) / Real.sqrt 2) / 2 = v / Real.sqrt 2 := by
      field_simp; ring
    have e2 : ((v - u) / Real.sqrt 2 - (u + v) / Real.sqrt 2) / 2 = -(u / Real.sqrt 2) := by
      field_simp; ring
    rw [e1, e2, Real.sin_neg, Real.cos_neg]
    ring
  -- sin(√2 u) = 2 sin(u/√2) cos(u/√2)（√2·u = 2·(u/√2) より）
  have hsin2 : ∀ x : ℝ, Real.sin (Real.sqrt 2 * x)
      = 2 * Real.sin (x / Real.sqrt 2) * Real.cos (x / Real.sqrt 2) := by
    intro x
    have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
      Real.mul_self_sqrt (by norm_num)
    have hx : Real.sqrt 2 * x = 2 * (x / Real.sqrt 2) := by
      rw [← mul_div_assoc, eq_div_iff hsqrt2']
      linear_combination h2 * x
    rw [hx, Real.sin_two_mul]
  rw [tolmanRu, tolmanRv, hsin2 u, hsin2 v, hsin, tolmanEta]
  rw [hfac]
  field_simp
  ring

/-- W 行の δW 係数のトールマン値。 -/
theorem linW_cW_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = (1 - 3 * Real.cos (tolmanChi u v) ^ 2) / (2 * Real.sin (tolmanChi u v) ^ 2) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linW_cW, tolmanOm, tolmanW, tolmanR]
  field_simp
  ring

/-- W 行の δΩ 係数のトールマン値。 -/
theorem linW_cOm_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cOm (tolmanW u v) (tolmanR u v)
      = Real.cos (tolmanChi u v) / (2 * Real.cos (tolmanEta u v) ^ 2) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linW_cOm, tolmanOm, tolmanW, tolmanR]
  rw [tolman_sin_sq]
  field_simp
  ring

/-- W 行の δr 係数のトールマン値。 -/
theorem linW_cr_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = -Real.cos (tolmanChi u v) / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linW_cr, tolmanOm, tolmanW, tolmanR]
  rw [tolman_sin_sq]
  field_simp
  ring

/-- r 行の δΩ 係数のトールマン値。 -/
theorem linR_cOm_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cOm (tolmanW u v) (tolmanR u v)
      = (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2)
          / (2 * Real.cos (tolmanEta u v) ^ 3 * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linR_cOm, tolmanOm, tolmanW, tolmanR]
  rw [tolman_sin_sq]
  field_simp
  ring

/-- r 行の δW 係数のトールマン値。 -/
theorem linR_cW_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = -2 * Real.cos (tolmanChi u v)
          / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linR_cW, tolmanOm, tolmanW, tolmanR]
  rw [tolman_sin_sq]
  field_simp
  ring

/-- r 行の δr 係数のトールマン値：相殺して −1/cos²η。 -/
theorem linR_cr_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u) (tolmanRv v)
      = -1 / Real.cos (tolmanEta u v) ^ 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linR_cr, tolmanOm, tolmanW, tolmanR]
  rw [tolman_ru_rv, tolman_sin_sq]
  field_simp
  ring

/-- r 行の δr_u 係数のトールマン値。 -/
theorem linR_cru_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cru (tolmanRv v) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linR_cru, tolmanRv, tolmanR, div_eq_mul_inv, mul_inv, neg_neg]
  ring

/-- r 行の δr_v 係数のトールマン値。 -/
theorem linR_crv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_crv (tolmanRu u) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linR_crv, tolmanRu, tolmanR, div_eq_mul_inv, mul_inv, neg_neg]
  ring

/-- Ω 行の δΩ_u 係数のトールマン値。 -/
theorem linOm_cOu_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linOm_cOu (tolmanO u v) (tolmanOm u v)
      = -Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) := by
  simp only [linOm_cOu, tolmanO, tolmanOm]
  field_simp
  ring

/-- Ω 行の δΩ_v 係数のトールマン値。 -/
theorem linOm_cOv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linOm_cOv (tolmanO u v) (tolmanOm u v)
      = -Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) := by
  simp only [linOm_cOv, tolmanO, tolmanOm]
  field_simp
  ring

/-- Ω 行の δΩ 係数のトールマン値。 -/
theorem linOm_cOm_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cOm (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)
      = -2 * (Real.sin (tolmanEta u v) ^ 2 + 1) / Real.cos (tolmanEta u v) ^ 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  simp only [linOm_cOm, tolmanO, tolmanOm, tolmanR, tolmanW]
  rw [tolman_sin_sq]
  field_simp
  linear_combination
    (-(Real.sin (tolmanEta u v) ^ 2 * Real.cos (tolmanEta u v) ^ 8
      * Real.sin (tolmanChi u v) ^ 4)) * h2

/-- Ω 行の Duv δr 係数のトールマン値。 -/
theorem linOm_cruv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cruv (tolmanOm u v) (tolmanR u v)
      = -2 * Real.cos (tolmanEta u v) / Real.sin (tolmanChi u v) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linOm_cruv, tolmanOm, tolmanR]
  field_simp
  ring

/-- Ω 行の δr 係数のトールマン値。 -/
theorem linOm_cr_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cr (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)
      = 4 / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linOm_cr, tolmanOm, tolmanR, tolmanW]
  rw [tolman_sin_sq]
  field_simp
  ring

/-- Ω 行の δW 係数のトールマン値。 -/
theorem linOm_cW_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = 4 * Real.cos (tolmanChi u v) / Real.sin (tolmanChi u v) ^ 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linOm_cW, tolmanOm, tolmanW, tolmanR]
  rw [tolman_sin_sq]
  field_simp
  ring

end Tolman

end CFT.WedgeLinear
