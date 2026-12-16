import CFT.Spherical.WedgeLinearSystem
import CFT.Spherical.WedgeLinearOrdersComplete

/-
  小分け帳 A1-10.3d（トールマン・インスタンス化の橋）と
  A1-10.15c（χ→π の対称性の Lean 確認）の Lean 化。

  A1-10.3d: S 値係数 31 個（`WedgeLinearSystem` の `lin*_S`）に
  S = ℝ、背景 = トールマン値 (tolmanR, tolmanOm, tolmanW)、
  微分値 = (tolmanRu, tolmanRv, tolmanO, tolmanWu, tolmanWv)、
  ruv₀ = 0 を代入すると、既存の `*_tolman` 評価定理の (η, χ)
  閉形式に等しい。S 値定義は ℝ 版と同一の式（`*_S_real` が rfl）
  なので、各橋定理は対応する `*_tolman` 定理そのものである
  （定義的等しさによる）。あわせて背景が発展方程式を満たすことの
  インスタンス化として、右辺の値
  wedgeRuv = 0（ruv₀ = 0 と整合）、
  wedgeOuv = 2sin²η − 1、wedgeWuv = cosχ/2 と、
  背景拘束の jet 形 C_u₀ = C_v₀ = 0 を示す。
  linR_cr の相殺 −1/cos²η は橋定理 `linR_cr_S_tolman` に含まれる
  （`tolman_ru_rv` を使う既存証明による）。

  A1-10.15c: χ→π は (u, v) の入れ替えで実現される：
  tolmanChi v u = π − tolmanChi u v、tolmanEta v u = tolmanEta u v。
  よって sinχ・sin²χ の脱特異化因子は不変、cosχ は符号反転し、
  tolmanR・tolmanOm は不変、tolmanW は符号反転する。
  A1-10.15a・10.15b の脱特異化恒等式は全称量化されているので
  (v, u) でもそのまま使え、右辺は cosχ の偶奇で符号が決まる
  （偶の例 linW_cW、奇の例 linOmP_cW・linR_cW を明示）。
  χ→π で次数が変わる係数はない。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

section TolmanBridge

theorem linW_cW_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cW_S (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = (1 - 3 * Real.cos (tolmanChi u v) ^ 2) / (2 * Real.sin (tolmanChi u v) ^ 2) :=
  linW_cW_tolman u v hη hχ

theorem linW_cOm_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cOm_S (tolmanW u v) (tolmanR u v)
      = Real.cos (tolmanChi u v) / (2 * Real.cos (tolmanEta u v) ^ 2) :=
  linW_cOm_tolman u v hη hχ

theorem linW_cr_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cr_S (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = -Real.cos (tolmanChi u v) / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linW_cr_tolman u v hη hχ

theorem linR_cOm_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cOm_S (tolmanW u v) (tolmanR u v)
      = (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2)
          / (2 * Real.cos (tolmanEta u v) ^ 3 * Real.sin (tolmanChi u v)) :=
  linR_cOm_tolman u v hη hχ

theorem linR_cW_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cW_S (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = -2 * Real.cos (tolmanChi u v)
          / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linR_cW_tolman u v hη hχ

theorem linR_cr_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cr_S (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u) (tolmanRv v)
      = -1 / Real.cos (tolmanEta u v) ^ 2 :=
  linR_cr_tolman u v hη hχ

theorem linR_cru_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cru_S (tolmanRv v) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linR_cru_tolman u v hη hχ

theorem linR_crv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_crv_S (tolmanRu u) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linR_crv_tolman u v hη hχ

theorem linOm_cOu_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linOm_cOu_S (tolmanO u v) (tolmanOm u v)
      = -Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) :=
  linOm_cOu_tolman u v hη

theorem linOm_cOv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linOm_cOv_S (tolmanO u v) (tolmanOm u v)
      = -Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) :=
  linOm_cOv_tolman u v hη

theorem linOm_cOm_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cOm_S (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)
      = -2 * (Real.sin (tolmanEta u v) ^ 2 + 1) / Real.cos (tolmanEta u v) ^ 2 :=
  linOm_cOm_tolman u v hη hχ

theorem linOm_cruv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cruv_S (tolmanOm u v) (tolmanR u v)
      = -2 * Real.cos (tolmanEta u v) / Real.sin (tolmanChi u v) :=
  linOm_cruv_tolman u v hη hχ

theorem linOm_cr_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cr_S (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)
      = 4 / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linOm_cr_tolman u v hη hχ

theorem linOm_cW_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cW_S (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = 4 * Real.cos (tolmanChi u v) / Real.sin (tolmanChi u v) ^ 2 :=
  linOm_cW_tolman u v hη hχ

theorem linCu_cOmu_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cOmu_S (tolmanRu u) (tolmanOm u v)
      = Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) ^ 2) :=
  linCu_cOmu_tolman u v hη

theorem linCu_cru_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cru_S (tolmanO u v) (tolmanOm u v)
      = Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) :=
  linCu_cru_tolman u v hη

theorem linCu_cWu_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCu_cWu_S (tolmanWu u v) (tolmanR u v)
      = 4 / (Real.sqrt 2 * Real.cos (tolmanEta u v)) :=
  linCu_cWu_tolman u v hη hχ

theorem linCu_cOm_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cOm_S (tolmanO u v) (tolmanRu u) (tolmanOm u v)
      = Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * u)
          / Real.cos (tolmanEta u v) ^ 3 :=
  linCu_cOm_tolman u v hη

theorem linCu_cr_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCu_cr_S (tolmanWu u v) (tolmanR u v)
      = -1 / Real.cos (tolmanEta u v) ^ 2 :=
  linCu_cr_tolman u v hη hχ

theorem linCv_cOmv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_cOmv_S (tolmanRv v) (tolmanOm u v)
      = Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) ^ 2) :=
  linCv_cOmv_tolman u v hη

theorem linCv_crv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_crv_S (tolmanO u v) (tolmanOm u v)
      = Real.sqrt 2 * Real.sin (tolmanEta u v) / Real.cos (tolmanEta u v) :=
  linCv_crv_tolman u v hη

theorem linCv_cWv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCv_cWv_S (tolmanWv u v) (tolmanR u v)
      = -4 / (Real.sqrt 2 * Real.cos (tolmanEta u v)) :=
  linCv_cWv_tolman u v hη hχ

theorem linCv_cOm_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_cOm_S (tolmanO u v) (tolmanRv v) (tolmanOm u v)
      = Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * v)
          / Real.cos (tolmanEta u v) ^ 3 :=
  linCv_cOm_tolman u v hη

theorem linCv_cr_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCv_cr_S (tolmanWv u v) (tolmanR u v)
      = -1 / Real.cos (tolmanEta u v) ^ 2 :=
  linCv_cr_tolman u v hη hχ

theorem linTau_u_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linTau_u_S (tolmanRv v) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linTau_u_tolman u v hη hχ

theorem linTau_v_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linTau_v_S (tolmanRu u) (tolmanR u v)
      = Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linTau_v_tolman u v hη hχ

theorem linOmP_cOm_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cOm_S
        (linOm_cOm_S (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v)
          (tolmanW u v))
        (linOm_cruv_S (tolmanOm u v) (tolmanR u v))
        (linR_cOm_S (tolmanW u v) (tolmanR u v))
      = -2 * (Real.sin (tolmanEta u v) ^ 2 + 1) / Real.cos (tolmanEta u v) ^ 2
        - (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2)
          / (Real.cos (tolmanEta u v) ^ 2 * Real.sin (tolmanChi u v) ^ 2) :=
  linOmP_cOm_tolman u v hη hχ

theorem linOmP_cW_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cW_S
        (linOm_cW_S (tolmanOm u v) (tolmanW u v) (tolmanR u v))
        (linOm_cruv_S (tolmanOm u v) (tolmanR u v))
        (linR_cW_S (tolmanOm u v) (tolmanW u v) (tolmanR u v))
      = 8 * Real.cos (tolmanChi u v) / Real.sin (tolmanChi u v) ^ 2 :=
  linOmP_cW_tolman u v hη hχ

theorem linOmP_cr_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cr_S
        (linOm_cr_S (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v))
        (linOm_cruv_S (tolmanOm u v) (tolmanR u v))
        (linR_cr_S (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u)
          (tolmanRv v))
      = 6 / (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v)) :=
  linOmP_cr_tolman u v hη hχ

theorem linOmP_cru_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cru_S
        (linOm_cruv_S (tolmanOm u v) (tolmanR u v))
        (linR_cru_S (tolmanRv v) (tolmanR u v))
      = -2 * Real.sin (Real.sqrt 2 * v)
          / (Real.sqrt 2 * Real.sin (tolmanChi u v) ^ 2) :=
  linOmP_cru_tolman u v hη hχ

theorem linOmP_crv_S_tolman (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_crv_S
        (linOm_cruv_S (tolmanOm u v) (tolmanR u v))
        (linR_crv_S (tolmanRu u) (tolmanR u v))
      = -2 * Real.sin (Real.sqrt 2 * u)
          / (Real.sqrt 2 * Real.sin (tolmanChi u v) ^ 2) :=
  linOmP_crv_tolman u v hη hχ

end TolmanBridge

section TolmanBackground

open CFT.WedgePropagation

/-- 背景の r 行：wedgeRuv（トールマン値）= 0。ruv₀ = 0 と整合し、
    背景仮定 eR₀ の右辺の値を確定する。 -/
theorem wedgeRuv_tolman (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    wedgeRuv (tolmanOm u v) (tolmanW u v) (tolmanRu u) (tolmanRv v)
        (tolmanR u v) = 0 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [wedgeRuv, tolmanOm, tolmanW, tolmanR]
  rw [tolman_ru_rv, tolman_sin_sq]
  field_simp
  ring

/-- 背景の Ω 行：wedgeOuv（トールマン値、ruv₀ = 0）= 2sin²η − 1。 -/
theorem wedgeOuv_tolman (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    wedgeOuv (tolmanOm u v) (tolmanW u v) (tolmanO u v) (tolmanO u v) 0
        (tolmanR u v)
      = 2 * Real.sin (tolmanEta u v) ^ 2 - 1 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  simp only [wedgeOuv, tolmanOm, tolmanW, tolmanR, tolmanO]
  rw [tolman_sin_sq]
  field_simp
  linear_combination
    (Real.sin (tolmanEta u v) ^ 2 * Real.cos (tolmanEta u v) ^ 6
      * Real.sin (tolmanChi u v) ^ 4) * h2

/-- 背景の W 行：wedgeWuv（トールマン値）= cosχ/2。 -/
theorem wedgeWuv_tolman (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    wedgeWuv (tolmanOm u v) (tolmanW u v) (tolmanR u v)
      = Real.cos (tolmanChi u v) / 2 := by
  have hprod : Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v) ≠ 0 :=
    mul_ne_zero hη hχ
  simp only [wedgeWuv, tolmanOm, tolmanW, tolmanR]
  rw [tolman_sin_sq]
  field_simp
  ring

/-- 背景拘束 C_u₀ の jet 形 = 0：
    ruu₀ − (Ou₀/Ω₀)ru₀ + 2Wu₀²/r₀ = 0
    （ruu₀ = −cos(√2u)）。輸送恒等式の背景拘束仮定の
    トールマン・インスタンス化。 -/
theorem tolmanCu_jet (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    -Real.cos (Real.sqrt 2 * u)
        - tolmanO u v / tolmanOm u v * tolmanRu u
        + 2 * tolmanWu u v ^ 2 / tolmanR u v = 0 := by
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hkey : Real.cos (tolmanEta u v)
        * Real.cos (Real.sqrt 2 * u)
      + Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * u)
      = Real.sin (tolmanChi u v) := by
    have harg : tolmanEta u v - Real.sqrt 2 * u
        = tolmanChi u v - Real.pi / 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
        Real.mul_self_sqrt (by norm_num)
      have hchi : tolmanChi u v - Real.pi / 2 = (v - u) / Real.sqrt 2 := by
        rw [tolmanChi]; ring
      rw [hchi, tolmanEta, eq_div_iff hsqrt2]
      field_simp
      linear_combination -u * h2
    have h := Real.cos_sub (tolmanEta u v) (Real.sqrt 2 * u)
    rw [harg, Real.cos_sub_pi_div_two] at h
    exact h.symm
  simp only [tolmanO, tolmanOm, tolmanRu, tolmanWu, tolmanR]
  field_simp
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  linear_combination
    (-Real.cos (tolmanEta u v) ^ 2 * Real.sin (tolmanChi u v)
      * Real.sqrt 2) * hkey

/-- 背景拘束 C_v₀ の jet 形 = 0（鏡像、rvv₀ = −cos(√2v)）。 -/
theorem tolmanCv_jet (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    -Real.cos (Real.sqrt 2 * v)
        - tolmanO u v / tolmanOm u v * tolmanRv v
        + 2 * tolmanWv u v ^ 2 / tolmanR u v = 0 := by
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hkey : Real.cos (tolmanEta u v)
        * Real.cos (Real.sqrt 2 * v)
      + Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * v)
      = Real.sin (tolmanChi u v) := by
    have harg : tolmanEta u v - Real.sqrt 2 * v
        = -(tolmanChi u v - Real.pi / 2) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
        Real.mul_self_sqrt (by norm_num)
      have hchi : -(tolmanChi u v - Real.pi / 2) = (u - v) / Real.sqrt 2 := by
        rw [tolmanChi]; ring
      rw [hchi, tolmanEta, eq_div_iff hsqrt2]
      field_simp
      linear_combination -v * h2
    have h := Real.cos_sub (tolmanEta u v) (Real.sqrt 2 * v)
    rw [harg, Real.cos_neg, Real.cos_sub_pi_div_two] at h
    exact h.symm
  simp only [tolmanO, tolmanOm, tolmanRv, tolmanWv, tolmanR]
  field_simp
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  linear_combination
    (-Real.cos (tolmanEta u v) ^ 2 * Real.sin (tolmanChi u v)
      * Real.sqrt 2) * hkey

end TolmanBackground

section ChiPiSymmetry

/-- χ→π は (u, v) 入れ替え：tolmanChi v u = π − tolmanChi u v。 -/
theorem tolmanChi_swap (u v : ℝ) :
    tolmanChi v u = Real.pi - tolmanChi u v := by
  rw [tolmanChi, tolmanChi]; ring

/-- η は入れ替えで不変。 -/
theorem tolmanEta_swap (u v : ℝ) :
    tolmanEta v u = tolmanEta u v := by
  rw [tolmanEta, tolmanEta]; ring_nf

/-- sinχ は χ→π で不変（脱特異化因子 sinχ・sin²χ の不変性）。 -/
theorem tolman_sin_chi_swap (u v : ℝ) :
    Real.sin (tolmanChi v u) = Real.sin (tolmanChi u v) := by
  rw [tolmanChi_swap, Real.sin_pi_sub]

/-- cosχ は χ→π で符号反転。 -/
theorem tolman_cos_chi_swap (u v : ℝ) :
    Real.cos (tolmanChi v u) = -Real.cos (tolmanChi u v) := by
  rw [tolmanChi_swap, Real.cos_pi_sub]

/-- r₀ は入れ替えで不変。 -/
theorem tolmanR_swap (u v : ℝ) : tolmanR v u = tolmanR u v := by
  rw [tolmanR, tolmanR, tolmanEta_swap, tolman_sin_chi_swap]

/-- Ω₀ は入れ替えで不変。 -/
theorem tolmanOm_swap (u v : ℝ) : tolmanOm v u = tolmanOm u v := by
  rw [tolmanOm, tolmanOm, tolmanEta_swap]

/-- W₀ は入れ替えで符号反転。 -/
theorem tolmanW_swap (u v : ℝ) : tolmanW v u = -tolmanW u v := by
  rw [tolmanW, tolmanW, tolman_cos_chi_swap]

/-- 偶の例：linW_cW の脱特異化恒等式は χ→π でも右辺不変
    （(1−3cos²χ)/2）。 -/
theorem linW_cW_mul_sin_sq_swap (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cW (tolmanOm v u) (tolmanW v u) (tolmanR v u)
        * Real.sin (tolmanChi v u) ^ 2
      = linW_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
        * Real.sin (tolmanChi u v) ^ 2 := by
  have hη' : Real.cos (tolmanEta v u) ≠ 0 := by
    rw [tolmanEta_swap]; exact hη
  have hχ' : Real.sin (tolmanChi v u) ≠ 0 := by
    rw [tolman_sin_chi_swap]; exact hχ
  rw [linW_cW_mul_sin_sq v u hη' hχ', linW_cW_mul_sin_sq u v hη hχ,
    tolman_cos_chi_swap]
  ring

/-- 奇の例：linOmP_cW の脱特異化恒等式は χ→π で右辺の符号が反転
    （8cosχ）。 -/
theorem linOmP_cW_mul_sin_sq_swap (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cW
          (linOm_cW (tolmanOm v u) (tolmanW v u) (tolmanR v u))
          (linOm_cruv (tolmanOm v u) (tolmanR v u))
          (linR_cW (tolmanOm v u) (tolmanW v u) (tolmanR v u))
        * Real.sin (tolmanChi v u) ^ 2
      = - (linOmP_cW
          (linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))
          (linOm_cruv (tolmanOm u v) (tolmanR u v))
          (linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))
        * Real.sin (tolmanChi u v) ^ 2) := by
  have hη' : Real.cos (tolmanEta v u) ≠ 0 := by
    rw [tolmanEta_swap]; exact hη
  have hχ' : Real.sin (tolmanChi v u) ≠ 0 := by
    rw [tolman_sin_chi_swap]; exact hχ
  rw [linOmP_cW_mul_sin_sq v u hη' hχ', linOmP_cW_mul_sin_sq u v hη hχ,
    tolman_cos_chi_swap]
  ring

end ChiPiSymmetry

end CFT.WedgeLinear
