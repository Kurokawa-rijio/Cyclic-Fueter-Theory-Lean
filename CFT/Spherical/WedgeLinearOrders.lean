import CFT.Spherical.WedgeLinearConstraint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
  小分け帳 A1-9（係数の有界性・正則性）の Lean 化（係数層）。

  A1-8 の 3×3 線形化系の係数 14 個、置き換え後の Ω 行の係数 5 個、
  拘束の係数 10 個、輸送係数 2 個について、以下を与える。

  (a) 角 (u, v) = (0, 0)（η = 0, χ = π/2）での値：31 個すべて有限。
      特に置き換え後の Ω 行は (−2, 0, 6, 0, 0) で A1-8 と一致する。
      τ_u・τ_v は角で 0、拘束係数は角で (0, 0, 2√2, 0, −1)・
      (0, 0, −2√2, 0, −1)。
  (b) 特異次数の脱特異化恒等式：係数に特異因子の適当な冪を掛けると
      正則な閉形式になる。例えば
        cW · sin²χ = (1 − 3cos²χ)/2（χ = 0, π で sin⁻² の次数）、
        cOmR · cos³η sinχ = (sin²χ − cos²η)/2（η = π/2 で cos⁻³ の次数、
          全係数中の最悪次数）、
        cOm'_Om · cos²η sin²χ = −2(sin²η+1)sin²χ − (sin²χ−cos²η)。
      次数表（sympy の記号級数で確認、
      検証記録）：
        χ → 0（r = 0 の軸）：sin⁻² は cW・cWOm・cOm'_Om・cOm'_W・
          cOm'_ru・cOm'_rv、sin⁻¹ は crW・cOmR・cWR・cruR・crvR・
          cruvOm・crOm・τ_u・τ_v、残りは正則（拘束係数 10 個は全て正則）。
        η → π/2（Ω = 0 の赤道）：cos⁻³ は cOmR・linCu_cOm・linCv_cOm、
          cos⁻² は cOmW・crR・cOmOm・cOm'_Om・linCu_cOmu・linCu_cr・
          linCv_cOmv・linCv_cr、cos⁻¹ はその他多数。
          cruvOm は η → π/2 で 0 に一次で消える（cos¹ の次数）。
      したがって矩形 [0,U]×[0,V]（U+V < π/√2、|V−U| < π/√2）では
      全係数は連続で有界。特異性は r = 0・Ω = 0 の境界でのみ起きる。
      角での正則性の条件（ゲージの ξ(u) が滑らかであるには
      δr(0,0) = 0、角を 1 次まで固定するにはさらに
      δr_u(0,0) = δr_uu(0,0) = 0）は A1-7 の入力として記録済み。

  A2-2・A2-3 は本回は計算確認のみ（Lean 化は将来の葉）：
  モード分解の微分部分は ∂_u∂_v(R_k f_k)
    = (1/2)(R_k″ + k²R_k) f_k + R_k·（k−2, k−4, … への下方結合）
  で、対角の固有値は k²/2（素朴な −k(k+2) の置き換えは偽。
  cot χ f_k′ = −k f_k − 2Σ_{j<k, j≡k(2)} (j+1) f_j）。
  係数×f_k は一般にモード張域に入らない（χ → 0 で χ⁻¹ 発散するのに対し
  有限結合は有界）。一様モードは η のみの仮定では解にならず（O = W = 0
  が必要）、C0 型の仮定 δr = a(η)r₀・δΩ = b(η)Ω₀・δW = 0 では
  W 行より b = 2a、r 行・Ω 行より a ∝ tan η が唯一の共通解。
  η → 0 では a″ ≈ 2a（C0-L5 の δ̈ = 2δ の小 η 形）。
  詳細は 検証記録。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

section Corner

/-- W 行の δW 係数の角での値。 -/
theorem linW_cW_corner :
    linW_cW (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0) = 1 / 2 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linW_cW_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- W 行の δΩ 係数の角での値。 -/
theorem linW_cOm_corner :
    linW_cOm (tolmanW 0 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linW_cOm_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- W 行の δr 係数の角での値。 -/
theorem linW_cr_corner :
    linW_cr (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linW_cr_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- r 行の δΩ 係数の角での値。 -/
theorem linR_cOm_corner :
    linR_cOm (tolmanW 0 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linR_cOm_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- r 行の δW 係数の角での値。 -/
theorem linR_cW_corner :
    linR_cW (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linR_cW_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- r 行の δr 係数の角での値。 -/
theorem linR_cr_corner :
    linR_cr (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0) (tolmanRu 0) (tolmanRv 0)
      = -1 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linR_cr_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- r 行の δr_u 係数の角での値。 -/
theorem linR_cru_corner :
    linR_cru (tolmanRv 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linR_cru_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- r 行の δr_v 係数の角での値。 -/
theorem linR_crv_corner :
    linR_crv (tolmanRu 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linR_crv_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- Ω 行の δΩ_u 係数の角での値。 -/
theorem linOm_cOu_corner :
    linOm_cOu (tolmanO 0 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linOm_cOu_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- Ω 行の δΩ_v 係数の角での値。 -/
theorem linOm_cOv_corner :
    linOm_cOv (tolmanO 0 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linOm_cOv_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- Ω 行の δΩ 係数の角での値。 -/
theorem linOm_cOm_corner :
    linOm_cOm (tolmanO 0 0) (tolmanO 0 0) (tolmanOm 0 0) 0 (tolmanR 0 0)
        (tolmanW 0 0) = -2 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOm_cOm_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- Ω 行の Duv δr 係数の角での値。 -/
theorem linOm_cruv_corner :
    linOm_cruv (tolmanOm 0 0) (tolmanR 0 0) = -2 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOm_cruv_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- Ω 行の δr 係数の角での値。 -/
theorem linOm_cr_corner :
    linOm_cr (tolmanOm 0 0) 0 (tolmanR 0 0) (tolmanW 0 0) = 4 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOm_cr_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- Ω 行の δW 係数の角での値。 -/
theorem linOm_cW_corner :
    linOm_cW (tolmanOm 0 0) (tolmanW 0 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linOm_cW_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- 輸送係数 τ_u の角での値。 -/
theorem linTau_u_corner :
    linTau_u (tolmanRv 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linTau_u_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- 輸送係数 τ_v の角での値。 -/
theorem linTau_v_corner :
    linTau_v (tolmanRu 0) (tolmanR 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linTau_v_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- δC_u の δΩ_u 係数の角での値。 -/
theorem linCu_cOmu_corner :
    linCu_cOmu (tolmanRu 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linCu_cOmu_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- δC_u の δr_u 係数の角での値。 -/
theorem linCu_cru_corner :
    linCu_cru (tolmanO 0 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linCu_cru_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- δC_u の δW_u 係数の角での値。 -/
theorem linCu_cWu_corner :
    linCu_cWu (tolmanWu 0 0) (tolmanR 0 0) = 2 * Real.sqrt 2 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [linCu_cWu_tolman 0 0 hη hχ]
  simp only [tolmanEta, add_zero, zero_div, Real.cos_zero, mul_one]
  rw [div_eq_iff hne]
  linear_combination (-2) * h2

/-- δC_u の δΩ 係数の角での値。 -/
theorem linCu_cOm_corner :
    linCu_cOm (tolmanO 0 0) (tolmanRu 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linCu_cOm_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- δC_u の δr 係数の角での値。 -/
theorem linCu_cr_corner :
    linCu_cr (tolmanWu 0 0) (tolmanR 0 0) = -1 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linCu_cr_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

/-- δC_v の δΩ_v 係数の角での値。 -/
theorem linCv_cOmv_corner :
    linCv_cOmv (tolmanRv 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linCv_cOmv_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- δC_v の δr_v 係数の角での値。 -/
theorem linCv_crv_corner :
    linCv_crv (tolmanO 0 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linCv_crv_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- δC_v の δW_v 係数の角での値。 -/
theorem linCv_cWv_corner :
    linCv_cWv (tolmanWv 0 0) (tolmanR 0 0) = -2 * Real.sqrt 2 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [linCv_cWv_tolman 0 0 hη hχ]
  simp only [tolmanEta, add_zero, zero_div, Real.cos_zero, mul_one]
  rw [div_eq_iff hne]
  linear_combination 2 * h2

/-- δC_v の δΩ 係数の角での値。 -/
theorem linCv_cOm_corner :
    linCv_cOm (tolmanO 0 0) (tolmanRv 0) (tolmanOm 0 0) = 0 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  rw [linCv_cOm_tolman 0 0 hη]
  simp [tolmanEta, tolmanChi]

/-- δC_v の δr 係数の角での値。 -/
theorem linCv_cr_corner :
    linCv_cr (tolmanWv 0 0) (tolmanR 0 0) = -1 := by
  have hη : Real.cos (tolmanEta 0 0) ≠ 0 := by simp [tolmanEta]
  have hχ : Real.sin (tolmanChi 0 0) ≠ 0 := by simp [tolmanChi]
  rw [linCv_cr_tolman 0 0 hη hχ]
  simp [tolmanEta, tolmanChi]

end Corner

section Desingularized

/-- cW の脱特異化：sin²χ を掛けると正則（χ = 0, π で sin⁻² の次数）。 -/
theorem linW_cW_mul_sin_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
        * Real.sin (tolmanChi u v) ^ 2
      = (1 - 3 * Real.cos (tolmanChi u v) ^ 2) / 2 := by
  rw [linW_cW_tolman u v hη hχ]
  field_simp
  ring

/-- cWOm の脱特異化：sin²χ を掛けると正則。 -/
theorem linOm_cW_mul_sin_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
        * Real.sin (tolmanChi u v) ^ 2
      = 4 * Real.cos (tolmanChi u v) := by
  rw [linOm_cW_tolman u v hη hχ]
  field_simp

/-- cOmR の脱特異化：cos³η sinχ を掛けると正則
    （η = π/2 で cos⁻³ の次数。全係数中の最悪次数）。 -/
theorem linR_cOm_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cOm (tolmanW u v) (tolmanR u v)
        * (Real.cos (tolmanEta u v) ^ 3 * Real.sin (tolmanChi u v))
      = (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2) / 2 := by
  rw [linR_cOm_tolman u v hη hχ]
  field_simp
  ring

/-- cruvOm の脱特異化：sinχ を掛けると正則で、η → π/2 で 0 に消える
    （Ω 行の Duv δr 係数は赤道で一次で消滅）。 -/
theorem linOm_cruv_mul_sin (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cruv (tolmanOm u v) (tolmanR u v) * Real.sin (tolmanChi u v)
      = -2 * Real.cos (tolmanEta u v) := by
  rw [linOm_cruv_tolman u v hη hχ]
  field_simp

/-- linCu_cOm の脱特異化：cos³η を掛けると正則（η = π/2 で cos⁻³）。 -/
theorem linCu_cOm_mul_cos_cube (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cOm (tolmanO u v) (tolmanRu u) (tolmanOm u v)
        * Real.cos (tolmanEta u v) ^ 3
      = Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * u) := by
  rw [linCu_cOm_tolman u v hη]
  field_simp

/-- 置き換え後の cOm'_Om の脱特異化：cos²η sin²χ を掛けると正則。 -/
theorem linOmP_cOm_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cOm (linOm_cOm (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0
          (tolmanR u v) (tolmanW u v))
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cOm (tolmanW u v) (tolmanR u v))
        * (Real.cos (tolmanEta u v) ^ 2 * Real.sin (tolmanChi u v) ^ 2)
      = -2 * (Real.sin (tolmanEta u v) ^ 2 + 1)
          * Real.sin (tolmanChi u v) ^ 2
        - (Real.sin (tolmanChi u v) ^ 2 - Real.cos (tolmanEta u v) ^ 2) := by
  rw [linOmP_cOm_tolman u v hη hχ]
  field_simp
  ring

/-- 置き換え後の cOm'_ru の脱特異化：sin²χ を掛けると正則。 -/
theorem linOmP_cru_mul_sin_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cru (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cru (tolmanRv v) (tolmanR u v))
        * Real.sin (tolmanChi u v) ^ 2
      = -Real.sqrt 2 * Real.sin (Real.sqrt 2 * v) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  rw [linOmP_cru_tolman u v hη hχ]
  field_simp
  linear_combination
    (-(Real.sin (Real.sqrt 2 * v) * Real.sin (tolmanChi u v) ^ 2)) * h2

/-- τ_u の脱特異化：cos η sinχ を掛けると正則。 -/
theorem linTau_u_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linTau_u (tolmanRv v) (tolmanR u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = Real.sin (Real.sqrt 2 * v) / Real.sqrt 2 := by
  rw [linTau_u_tolman u v hη hχ]
  field_simp
  ring

end Desingularized

end CFT.WedgeLinear
