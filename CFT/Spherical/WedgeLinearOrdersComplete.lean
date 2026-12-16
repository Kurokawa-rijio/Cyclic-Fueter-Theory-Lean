import CFT.Spherical.WedgeLinearOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-
  小分け帳 A1-10.15（χ 側の脱特異化の補完）と A1-10.16（η 側の脱特異化の
  補完）の Lean 化。`WedgeLinearOrders` の脱特異化 8 定理にない係数分を
  すべて補い、A1-9 の次数表の全係数について「特異因子の適当な冪を掛けると
  正則な閉形式になる」恒等式が揃う。

  χ 側（A1-10.15、未整備 8 件）：
    sin⁻² 群：linOmP_cW・linOmP_crv。
    sin⁻¹ 群：linR_cW・linW_cr・linR_cru・linR_crv・linOm_cr・linTau_v
      （いずれも cos η sinχ を掛ける形で、η 側 cos⁻¹ の補完も兼ねる）。
  η 側（A1-10.16、未整備 15 件）：
    cos⁻³ 群：linCv_cOm（最悪次数の残り 1 件）。
    cos⁻² 群：linW_cOm・linR_cr・linOm_cOm・linCu_cOmu・linCu_cr・
      linCv_cOmv・linCv_cr。
    cos⁻¹ 群：linOm_cOu・linOm_cOv・linOmP_cr（cos η sinχ 形）・
      linCu_cru・linCu_cWu・linCv_crv・linCv_cWv。
  既存 8 定理（linW_cW・linOm_cW・linR_cOm・linOm_cruv・linCu_cOm・
  linOmP_cOm・linOmP_cru・linTau_u）と合わせて、次数表の特異係数
  31 個すべての脱特異化恒等式が Lean に揃った。矩形での有界性定理
  そのもの（A1-10.17）は本モジュールの範囲外。

  検証：sympy の厳密記号計算で 23 件すべて差 0
  （検証記録、フロート不使用）。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

section ChiSide

/-- cOm'_W の脱特異化：sin²χ を掛けると正則（A1-10.15）。 -/
theorem linOmP_cW_mul_sin_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cW (linOm_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v))
        * Real.sin (tolmanChi u v) ^ 2
      = 8 * Real.cos (tolmanChi u v) := by
  rw [linOmP_cW_tolman u v hη hχ]
  field_simp

/-- cOm'_rv の脱特異化：sin²χ を掛けると正則（A1-10.15）。 -/
theorem linOmP_crv_mul_sin_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_crv (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_crv (tolmanRu u) (tolmanR u v))
        * Real.sin (tolmanChi u v) ^ 2
      = -2 * Real.sin (Real.sqrt 2 * u) / Real.sqrt 2 := by
  rw [linOmP_crv_tolman u v hη hχ]
  field_simp; ring

/-- crW の脱特異化：cos η sinχ を掛けると正則（A1-10.15・10.16）。 -/
theorem linR_cW_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cW (tolmanOm u v) (tolmanW u v) (tolmanR u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = -2 * Real.cos (tolmanChi u v) := by
  rw [linR_cW_tolman u v hη hχ]
  field_simp

/-- cWR の脱特異化：cos η sinχ を掛けると正則（A1-10.15・10.16）。 -/
theorem linW_cr_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = -Real.cos (tolmanChi u v) := by
  rw [linW_cr_tolman u v hη hχ]
  field_simp

/-- cruR の脱特異化：cos η sinχ を掛けると正則（A1-10.15・10.16）。 -/
theorem linR_cru_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cru (tolmanRv v) (tolmanR u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = Real.sin (Real.sqrt 2 * v) / Real.sqrt 2 := by
  rw [linR_cru_tolman u v hη hχ]
  field_simp; ring

/-- crvR の脱特異化：cos η sinχ を掛けると正則（A1-10.15・10.16）。 -/
theorem linR_crv_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_crv (tolmanRu u) (tolmanR u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = Real.sin (Real.sqrt 2 * u) / Real.sqrt 2 := by
  rw [linR_crv_tolman u v hη hχ]
  field_simp; ring

/-- crOm の脱特異化：cos η sinχ を掛けると定数 4（A1-10.15・10.16）。 -/
theorem linOm_cr_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cr (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = 4 := by
  rw [linOm_cr_tolman u v hη hχ]
  field_simp

/-- τ_v の脱特異化：cos η sinχ を掛けると正則（A1-10.15・10.16）。
    τ_u の既存 `linTau_u_mul` の鏡像。 -/
theorem linTau_v_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linTau_v (tolmanRu u) (tolmanR u v)
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = Real.sin (Real.sqrt 2 * u) / Real.sqrt 2 := by
  rw [linTau_v_tolman u v hη hχ]
  field_simp; ring

end ChiSide

section EtaSide

/-- linCv_cOm の脱特異化：cos³η を掛けると正則（A1-10.16、cos⁻³ 群の
    残り 1 件。linCu_cOm の鏡像）。 -/
theorem linCv_cOm_mul_cos_cube (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_cOm (tolmanO u v) (tolmanRv v) (tolmanOm u v)
        * Real.cos (tolmanEta u v) ^ 3
      = Real.sin (tolmanEta u v) * Real.sin (Real.sqrt 2 * v) := by
  rw [linCv_cOm_tolman u v hη]
  field_simp

/-- cOmW の脱特異化：cos²η を掛けると正則（A1-10.16）。 -/
theorem linW_cOm_mul_cos_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linW_cOm (tolmanW u v) (tolmanR u v) * Real.cos (tolmanEta u v) ^ 2
      = Real.cos (tolmanChi u v) / 2 := by
  rw [linW_cOm_tolman u v hη hχ]
  field_simp; ring

/-- crR の脱特異化：cos²η を掛けると定数 −1（A1-10.16）。 -/
theorem linR_cr_mul_cos_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linR_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u)
        (tolmanRv v) * Real.cos (tolmanEta u v) ^ 2
      = -1 := by
  rw [linR_cr_tolman u v hη hχ]
  field_simp

/-- cOmOm の脱特異化：cos²η を掛けると正則（A1-10.16）。 -/
theorem linOm_cOm_mul_cos_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOm_cOm (tolmanO u v) (tolmanO u v) (tolmanOm u v) 0 (tolmanR u v)
        (tolmanW u v) * Real.cos (tolmanEta u v) ^ 2
      = -2 * (Real.sin (tolmanEta u v) ^ 2 + 1) := by
  rw [linOm_cOm_tolman u v hη hχ]
  field_simp

/-- linCu_cOmu の脱特異化：cos²η を掛けると正則（A1-10.16）。 -/
theorem linCu_cOmu_mul_cos_sq (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cOmu (tolmanRu u) (tolmanOm u v) * Real.cos (tolmanEta u v) ^ 2
      = Real.sin (Real.sqrt 2 * u) / Real.sqrt 2 := by
  rw [linCu_cOmu_tolman u v hη]
  field_simp; ring

/-- linCu_cr の脱特異化：cos²η を掛けると定数 −1（A1-10.16）。 -/
theorem linCu_cr_mul_cos_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCu_cr (tolmanWu u v) (tolmanR u v) * Real.cos (tolmanEta u v) ^ 2
      = -1 := by
  rw [linCu_cr_tolman u v hη hχ]
  field_simp

/-- linCv_cOmv の脱特異化：cos²η を掛けると正則（A1-10.16）。 -/
theorem linCv_cOmv_mul_cos_sq (u v : ℝ)
    (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_cOmv (tolmanRv v) (tolmanOm u v) * Real.cos (tolmanEta u v) ^ 2
      = Real.sin (Real.sqrt 2 * v) / Real.sqrt 2 := by
  rw [linCv_cOmv_tolman u v hη]
  field_simp; ring

/-- linCv_cr の脱特異化：cos²η を掛けると定数 −1（A1-10.16）。 -/
theorem linCv_cr_mul_cos_sq (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCv_cr (tolmanWv u v) (tolmanR u v) * Real.cos (tolmanEta u v) ^ 2
      = -1 := by
  rw [linCv_cr_tolman u v hη hχ]
  field_simp

/-- cOuOm の脱特異化：cos η を掛けると正則（A1-10.16）。 -/
theorem linOm_cOu_mul_cos (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linOm_cOu (tolmanO u v) (tolmanOm u v) * Real.cos (tolmanEta u v)
      = -Real.sqrt 2 * Real.sin (tolmanEta u v) := by
  rw [linOm_cOu_tolman u v hη]
  field_simp

/-- cOvOm の脱特異化：cos η を掛けると正則（A1-10.16）。 -/
theorem linOm_cOv_mul_cos (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linOm_cOv (tolmanO u v) (tolmanOm u v) * Real.cos (tolmanEta u v)
      = -Real.sqrt 2 * Real.sin (tolmanEta u v) := by
  rw [linOm_cOv_tolman u v hη]
  field_simp

/-- cOm'_r の脱特異化：cos η sinχ を掛けると定数 6（A1-10.16）。 -/
theorem linOmP_cr_mul (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linOmP_cr (linOm_cr (tolmanOm u v) 0 (tolmanR u v) (tolmanW u v))
        (linOm_cruv (tolmanOm u v) (tolmanR u v))
        (linR_cr (tolmanOm u v) (tolmanW u v) (tolmanR u v) (tolmanRu u)
          (tolmanRv v))
        * (Real.cos (tolmanEta u v) * Real.sin (tolmanChi u v))
      = 6 := by
  rw [linOmP_cr_tolman u v hη hχ]
  field_simp

/-- linCu_cru の脱特異化：cos η を掛けると正則（A1-10.16）。 -/
theorem linCu_cru_mul_cos (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCu_cru (tolmanO u v) (tolmanOm u v) * Real.cos (tolmanEta u v)
      = Real.sqrt 2 * Real.sin (tolmanEta u v) := by
  rw [linCu_cru_tolman u v hη]
  field_simp

/-- linCu_cWu の脱特異化：cos η を掛けると定数 4/√2（A1-10.16）。 -/
theorem linCu_cWu_mul_cos (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCu_cWu (tolmanWu u v) (tolmanR u v) * Real.cos (tolmanEta u v)
      = 4 / Real.sqrt 2 := by
  rw [linCu_cWu_tolman u v hη hχ]
  field_simp; ring

/-- linCv_crv の脱特異化：cos η を掛けると正則（A1-10.16）。 -/
theorem linCv_crv_mul_cos (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0) :
    linCv_crv (tolmanO u v) (tolmanOm u v) * Real.cos (tolmanEta u v)
      = Real.sqrt 2 * Real.sin (tolmanEta u v) := by
  rw [linCv_crv_tolman u v hη]
  field_simp

/-- linCv_cWv の脱特異化：cos η を掛けると定数 −4/√2（A1-10.16）。 -/
theorem linCv_cWv_mul_cos (u v : ℝ) (hη : Real.cos (tolmanEta u v) ≠ 0)
    (hχ : Real.sin (tolmanChi u v) ≠ 0) :
    linCv_cWv (tolmanWv u v) (tolmanR u v) * Real.cos (tolmanEta u v)
      = -4 / Real.sqrt 2 := by
  rw [linCv_cWv_tolman u v hη hχ]
  field_simp; ring

end EtaSide

end CFT.WedgeLinear
