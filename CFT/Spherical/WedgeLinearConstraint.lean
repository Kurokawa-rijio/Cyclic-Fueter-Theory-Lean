import CFT.Spherical.WedgeLinearization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-
  小分け帳 A1-5・A1-6・A1-7・A1-8（拘束の伝播・ゲージ自由度・ゲージ固定・
  3×3 行列表示）の Lean 化（係数層）。

  A1-5：線形化した拘束 δC_u・δC_v の係数関数と、伝播の輸送係数
  τ_u = −rv₀/r₀、τ_v = −ru₀/r₀ を定義し、トールマン背景での値を
  (η, χ) の閉形式で与える。伝播の恒等式そのもの
  ∂_v δC_u = τ_u·δC_u、∂_u δC_v = τ_v·δC_v は sympy による記号計算で
  照合済み（検証記録：
  残差を jet ごとに集めて 10 係数すべてが 0）。導分代数での Lean 証明は
  A1-10 の残り（`WedgeConstraintPropagation` の線形化）。

  A1-6：純ゲージ摂動は δr = ξ·ru₀ + ζ·rv₀、δW = ξ·Wu₀ + ζ·Wv₀、
  δΩ = ξ·Ou₀ + ζ·Ov₀ + (ξ′+ζ′)·Ω₀。Ω は計量 ds² = −2Ω du dv の係数
  （Ω = e^{2σ}）なので重み (1,1) の密度であることが本質的で、スカラー則
  だけでは W 行の残差が (ξ′+ζ′)·cos χ/2 だけ残る（半分の重みでは残差が
  半分になることを数値で確認済み）。背景の W の u・v 微分値 Wu₀・Wv₀ と、
  帽子・首での値を定義・評価する。

  A1-7：ゲージ固定条件 δr(u, 0) = 0。帽子データに対する ξ の公式
  ξ(u) = √2·δr(u,0)/sin(√2u) は係数層では ru₀ の形（tolmanRu）で表される。
  角での正則性（δr(0,0) = 0 が要ること、ξ(0) = δr_u(0,0)）は sympy で確認済み。

  A1-8：Ω 行の Duv δr 項を r 行の右辺で置き換えた後の係数
  cOm'_Om・cOm'_W・cOm'_r・cOm'_ru・cOm'_rv を定義し、トールマン背景での
  値と角 (0,0) での値を与える。3×3 系は
    Duv δr = cR_r δr + cR_Om δΩ + cR_W δW + cR_ru δr_u + cR_rv δr_v
    Duv δΩ = cOm'_r δr + cOm'_Om δΩ + cOm'_W δW + cOm'_ru δr_u
             + cOm_Ou δΩ_u + cOm'_rv δr_v + cOm_Ov δΩ_v
    Duv δW = cW_r δr + cW_Om δΩ + cW_W δW
  （cOm_Ou・cOm_Ov は `WedgeLinearization` のもの）。
  置き換え後の Ω 行の係数の正しさは sympy で照合済み（同スクリプト）。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

/-- トールマン背景の W_u の値：Wu₀ = sin χ/√2。 -/
noncomputable def tolmanWu (u v : ℝ) : ℝ :=
  Real.sin (tolmanChi u v) / Real.sqrt 2

/-- トールマン背景の W_v の値：Wv₀ = −sin χ/√2。 -/
noncomputable def tolmanWv (u v : ℝ) : ℝ :=
  -Real.sin (tolmanChi u v) / Real.sqrt 2

/-- δC_u の δΩ_u 係数：−ru₀/Ω₀。 -/
noncomputable def linCu_cOmu (ru₀ Om₀ : ℝ) : ℝ := -ru₀ * Om₀⁻¹

/-- δC_u の δr_u 係数：−Ou₀/Ω₀。 -/
noncomputable def linCu_cru (Ou₀ Om₀ : ℝ) : ℝ := -Ou₀ * Om₀⁻¹

/-- δC_u の δW_u 係数：4Wu₀/r₀。 -/
noncomputable def linCu_cWu (Wu₀ r₀ : ℝ) : ℝ := 4 * Wu₀ * r₀⁻¹

/-- δC_u の δΩ 係数：Ou₀·ru₀/Ω₀²。 -/
noncomputable def linCu_cOm (Ou₀ ru₀ Om₀ : ℝ) : ℝ := Ou₀ * ru₀ * (Om₀⁻¹) ^ 2

/-- δC_u の δr 係数：−2Wu₀²/r₀²。 -/
noncomputable def linCu_cr (Wu₀ r₀ : ℝ) : ℝ := -2 * Wu₀ ^ 2 * (r₀⁻¹) ^ 2

/-- δC_v の δΩ_v 係数：−rv₀/Ω₀。 -/
noncomputable def linCv_cOmv (rv₀ Om₀ : ℝ) : ℝ := -rv₀ * Om₀⁻¹

/-- δC_v の δr_v 係数：−Ov₀/Ω₀。 -/
noncomputable def linCv_crv (Ov₀ Om₀ : ℝ) : ℝ := -Ov₀ * Om₀⁻¹

/-- δC_v の δW_v 係数：4Wv₀/r₀。 -/
noncomputable def linCv_cWv (Wv₀ r₀ : ℝ) : ℝ := 4 * Wv₀ * r₀⁻¹

/-- δC_v の δΩ 係数：Ov₀·rv₀/Ω₀²。 -/
noncomputable def linCv_cOm (Ov₀ rv₀ Om₀ : ℝ) : ℝ := Ov₀ * rv₀ * (Om₀⁻¹) ^ 2

/-- δC_v の δr 係数：−2Wv₀²/r₀²。 -/
noncomputable def linCv_cr (Wv₀ r₀ : ℝ) : ℝ := -2 * Wv₀ ^ 2 * (r₀⁻¹) ^ 2

/-- 輸送係数 τ_u = −rv₀/r₀（= r 行の δr_u 係数 linR_cru）。 -/
noncomputable def linTau_u (rv₀ r₀ : ℝ) : ℝ := -rv₀ * r₀⁻¹

/-- 輸送係数 τ_v = −ru₀/r₀（= r 行の δr_v 係数 linR_crv）。 -/
noncomputable def linTau_v (ru₀ r₀ : ℝ) : ℝ := -ru₀ * r₀⁻¹

/-- 置き換え後の Ω 行の δΩ 係数：cOm_Om + cOm_ruv·cR_Om。 -/
noncomputable def linOmP_cOm (cOm_Om cOm_ruv cR_Om : ℝ) : ℝ :=
  cOm_Om + cOm_ruv * cR_Om

/-- 置き換え後の Ω 行の δW 係数：cOm_W + cOm_ruv·cR_W。 -/
noncomputable def linOmP_cW (cOm_W cOm_ruv cR_W : ℝ) : ℝ :=
  cOm_W + cOm_ruv * cR_W

/-- 置き換え後の Ω 行の δr 係数：cOm_r + cOm_ruv·cR_r。 -/
noncomputable def linOmP_cr (cOm_r cOm_ruv cR_r : ℝ) : ℝ :=
  cOm_r + cOm_ruv * cR_r

/-- 置き換え後の Ω 行の δr_u 係数：cOm_ruv·cR_ru。 -/
noncomputable def linOmP_cru (cOm_ruv cR_ru : ℝ) : ℝ := cOm_ruv * cR_ru

/-- 置き換え後の Ω 行の δr_v 係数：cOm_ruv·cR_rv。 -/
noncomputable def linOmP_crv (cOm_ruv cR_rv : ℝ) : ℝ := cOm_ruv * cR_rv

section Tolman

/-- Wu₀ の帽子での値：sin(π/2 − u/√2) = cos(u/√2)。 -/
theorem tolmanWu_cap (u : ℝ) :
    tolmanWu u 0 = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  have hchi : tolmanChi u 0 = Real.pi / 2 - u / Real.sqrt 2 := by
    simp only [tolmanChi]; ring
  rw [tolmanWu, hchi, Real.sin_pi_div_two_sub]

/-- Wv₀ の帽子での値。 -/
theorem tolmanWv_cap (u : ℝ) :
    tolmanWv u 0 = -Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  have hchi : tolmanChi u 0 = Real.pi / 2 - u / Real.sqrt 2 := by
    simp only [tolmanChi]; ring
  rw [tolmanWv, hchi, Real.sin_pi_div_two_sub]

/-- Wu₀ の首での値：sin(π/2 + v/√2) = cos(v/√2)。 -/
theorem tolmanWu_neck (v : ℝ) :
    tolmanWu 0 v = Real.cos (v / Real.sqrt 2) / Real.sqrt 2 := by
  have hchi : tolmanChi 0 v = v / Real.sqrt 2 + Real.pi / 2 := by
    simp only [tolmanChi]; ring
  rw [tolmanWu, hchi, Real.sin_add_pi_div_two]

/-- Wv₀ の首での値。 -/
theorem tolmanWv_neck (v : ℝ) :
    tolmanWv 0 v = -Real.cos (v / Real.sqrt 2) / Real.sqrt 2 := by
  have hchi : tolmanChi 0 v = v / Real.sqrt 2 + Real.pi / 2 := by
    simp only [tolmanChi]; ring
  rw [tolmanWv, hchi, Real.sin_add_pi_div_two]

/-- Ou₀ = Ov₀ の首での値。 -/
theorem tolmanO_neck (v : ℝ) :
    tolmanO 0 v
      = -Real.sqrt 2 * Real.sin (v / Real.sqrt 2) * Real.cos (v / Real.sqrt 2) := by
  have heta : tolmanEta 0 v = v / Real.sqrt 2 := by
    simp only [tolmanEta]; ring
  rw [tolmanO, heta]

/-- Ou₀ = Ov₀ の帽子での値。 -/
theorem tolmanO_cap (u : ℝ) :
    tolmanO u 0
      = -Real.sqrt 2 * Real.sin (u / Real.sqrt 2) * Real.cos (u / Real.sqrt 2) := by
  have heta : tolmanEta u 0 = u / Real.sqrt 2 := by
    simp only [tolmanEta]; ring
  rw [tolmanO, heta]

/-- rv₀(0) = 0（帽子で r_v = 0。ゲージ固定の分母の議論で使う）。 -/
theorem tolmanRv_zero : tolmanRv 0 = 0 := by simp [tolmanRv]

/-- ru₀(0) = 0（首で r_u = 0）。 -/
theorem tolmanRu_zero : tolmanRu 0 = 0 := by simp [tolmanRu]

/-- δC_u の δΩ_u 係数のトールマン値。 -/
theorem linCu_cOmu_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cOmu (tolmanRu u) (tolmanOm u v)
      = Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) ^ 2) := by
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCu_cOmu, tolmanRu, tolmanOm]
  field_simp

/-- δC_u の δr_u 係数のトールマン値。 -/
theorem linCu_cru_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cru (tolmanO u v) (tolmanOm u v)
      = Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) := by
  simp only [linCu_cru, tolmanO, tolmanOm]
  field_simp
  ring

/-- δC_u の δW_u 係数のトールマン値。 -/
theorem linCu_cWu_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCu_cWu (tolmanWu u v) (tolmanR u v)
      = 4 / (Real.sqrt 2 * Real.cos (tolmanEta u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCu_cWu, tolmanWu, tolmanR]
  field_simp
  ring

/-- δC_u の δΩ 係数のトールマン値。 -/
theorem linCu_cOm_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cOm (tolmanO u v) (tolmanRu u) (tolmanOm u v)
      = Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * u)
          / Real.cos (tolmanEta u v) ^ 3 := by
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCu_cOm, tolmanO, tolmanRu, tolmanOm]
  field_simp
  ring

/-- δC_u の δr 係数のトールマン値。 -/
theorem linCu_cr_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCu_cr (tolmanWu u v) (tolmanR u v)
      = -1 / Real.cos (tolmanEta u v) ^ 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCu_cr, tolmanWu, tolmanR]
  field_simp
  ring

/-- δC_v の δΩ_v 係数のトールマン値。 -/
theorem linCv_cOmv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_cOmv (tolmanRv v) (tolmanOm u v)
      = Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) ^ 2) := by
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCv_cOmv, tolmanRv, tolmanOm]
  field_simp

/-- δC_v の δr_v 係数のトールマン値。 -/
theorem linCv_crv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_crv (tolmanO u v) (tolmanOm u v)
      = Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) := by
  simp only [linCv_crv, tolmanO, tolmanOm]
  field_simp
  ring

/-- δC_v の δW_v 係数のトールマン値。 -/
theorem linCv_cWv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCv_cWv (tolmanWv u v) (tolmanR u v)
      = -4 / (Real.sqrt 2 * Real.cos (tolmanEta u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCv_cWv, tolmanWv, tolmanR]
  field_simp
  ring

/-- δC_v の δΩ 係数のトールマン値。 -/
theorem linCv_cOm_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_cOm (tolmanO u v) (tolmanRv v) (tolmanOm u v)
      = Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * v)
          / Real.cos (tolmanEta u v) ^ 3 := by
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCv_cOm, tolmanO, tolmanRv, tolmanOm]
  field_simp
  ring

/-- δC_v の δr 係数のトールマン値。 -/
theorem linCv_cr_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCv_cr (tolmanWv u v) (tolmanR u v)
      = -1 / Real.cos (tolmanEta u v) ^ 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linCv_cr, tolmanWv, tolmanR]
  field_simp
  ring

/-- 輸送係数 τ_u のトールマン値（r 行の δr_u 係数に等しい）。 -/
theorem linTau_u_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linTau_u (tolmanRv v) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  show linR_cru (tolmanRv v) (tolmanR u v) = _
  exact linR_cru_tolman u v hη hχ

/-- 輸送係数 τ_v のトールマン値（r 行の δr_v 係数に等しい）。 -/
theorem linTau_v_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linTau_v (tolmanRu u) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  show linR_crv (tolmanRu u) (tolmanR u v) = _
  exact linR_crv_tolman u v hη hχ

/-- 置き換え後の Ω 行の δΩ 係数のトールマン値。 -/
theorem linOmP_cOm_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cOm
        (linOm_cOm (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v)
          (tolmanW u v))
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cOm (tolmanW u v) (tolmanR u v))
      = -2 * (Real.sin (tolmanEta u v) ^ 2 + 1) / Real.cos (tolmanEta u v) ^ 2
        - (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2)
          / (Real.cos (tolmanEta u v) ^ 2 * Real.sin (tolmanChi u v) ^ 2) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linOmP_cOm]
  rw [linOm_cOm_tolman u v hη hχ, linOm_cruv_tolman u v hη hχ,
    linR_cOm_tolman u v hη hχ]
  field_simp
  ring

/-- 置き換え後の Ω 行の δW 係数のトールマン値。 -/
theorem linOmP_cW_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cW
        (linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))
      = 8 * Real.cos (tolmanChi u v) / Real.sin (tolmanChi u v) ^ 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linOmP_cW]
  rw [linOm_cW_tolman u v hη hχ, linOm_cruv_tolman u v hη hχ,
    linR_cW_tolman u v hη hχ]
  field_simp
  ring

/-- 置き換え後の Ω 行の δr 係数のトールマン値。 -/
theorem linOmP_cr_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cr
        (linOm_cr (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v))
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u)
          (tolmanRv v))
      = 6 / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [linOmP_cr]
  rw [linOm_cr_tolman u v hη hχ, linOm_cruv_tolman u v hη hχ,
    linR_cr_tolman u v hη hχ]
  field_simp
  ring

/-- 置き換え後の Ω 行の δr_u 係数のトールマン値。 -/
theorem linOmP_cru_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cru
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cru (tolmanRv v) (tolmanR u v))
      = -2 * Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.sin (tolmanChi u v) ^ 2) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linOmP_cru]
  rw [linOm_cruv_tolman u v hη hχ, linR_cru_tolman u v hη hχ]
  field_simp
  ring

/-- 置き換え後の Ω 行の δr_v 係数のトールマン値。 -/
theorem linOmP_crv_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_crv
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_crv (tolmanRu u) (tolmanR u v))
      = -2 * Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.sin (tolmanChi u v) ^ 2) := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have hsqrt2' : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [linOmP_crv]
  rw [linOm_cruv_tolman u v hη hχ, linR_crv_tolman u v hη hχ]
  field_simp
  ring

/-- 置き換え後の Ω 行の δΩ 係数の角 (0,0) での値：−2。 -/
theorem linOmP_cOm_corner :
    linOmP_cOm
        (linOm_cOm (tolmanO 0 0) (tolmanO 0 0) (tolmanOm 0 0) 0 (tolmanR 0 0)
          (tolmanW 0 0))
        (linOm_cruv (tolmanOm 0 0) (tolmanR 0 0))
        (linR_cOm (tolmanW 0 0) (tolmanR 0 0)) = -2 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOmP_cOm, linOm_cOm_tolman 0 0 hη hχ, linOm_cruv_tolman 0 0 hη hχ,
    linR_cOm_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- 置き換え後の Ω 行の δW 係数の角 (0,0) での値：0。 -/
theorem linOmP_cW_corner :
    linOmP_cW
        (linOm_cW (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0))
        (linOm_cruv (tolmanOm 0 0) (tolmanR 0 0))
        (linR_cW (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0)) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOmP_cW, linOm_cW_tolman 0 0 hη hχ, linOm_cruv_tolman 0 0 hη hχ,
    linR_cW_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- 置き換え後の Ω 行の δr 係数の角 (0,0) での値：6。 -/
theorem linOmP_cr_corner :
    linOmP_cr
        (linOm_cr (tolmanOm 0 0) 0 (tolmanR 0 0) (tolmanW 0 0))
        (linOm_cruv (tolmanOm 0 0) (tolmanR 0 0))
        (linR_cr (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0) (tolmanRu 0)
          (tolmanRv 0)) = 6 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOmP_cr, linOm_cr_tolman 0 0 hη hχ, linOm_cruv_tolman 0 0 hη hχ,
    linR_cr_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]
  norm_num

/-- 置き換え後の Ω 行の δr_u 係数の角 (0,0) での値：0。 -/
theorem linOmP_cru_corner :
    linOmP_cru
        (linOm_cruv (tolmanOm 0 0) (tolmanR 0 0))
        (linR_cru (tolmanRv 0) (tolmanR 0 0)) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOmP_cru, linOm_cruv_tolman 0 0 hη hχ, linR_cru_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- 置き換え後の Ω 行の δr_v 係数の角 (0,0) での値：0。 -/
theorem linOmP_crv_corner :
    linOmP_crv
        (linOm_cruv (tolmanOm 0 0) (tolmanR 0 0))
        (linR_crv (tolmanRu 0) (tolmanR 0 0)) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOmP_crv, linOm_cruv_tolman 0 0 hη hχ, linR_crv_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

end Tolman

end CFT.WedgeLinear
