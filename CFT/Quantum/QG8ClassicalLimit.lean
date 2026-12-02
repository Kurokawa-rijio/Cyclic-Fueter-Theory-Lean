/-
  QG8 古典極限・第1段 (2026-11-22): c = 1 - i tan η の古典恒等式

  命題帳 QG8: 波束の ⟨a²(θ)⟩ が a = ℓ√ε cos η をなぞる (条件4)。
  第1段は波束以前の古典の橋: θ = arg c と η の関係、
  および a²(θ) = ℓ²cos²θ·Ĥ_YM の cos²θ が古典軌道の cos²η に等しいこと。
  波束の期待値 ⟨Ĥ_YM⟩ = ε の検証は残り (QG8-4)。定理 14 件。
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace CFT.QG8

/-- 自己双対接続の複素パラメータ c = 1 - i tan η -/
noncomputable def qg8c (η : ℝ) : ℂ := 1 - Complex.I * (Real.tan η : ℂ)

theorem qg8c_re (η : ℝ) : (qg8c η).re = 1 := by
  simp only [qg8c, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
  ring

theorem qg8c_im (η : ℝ) : (qg8c η).im = -Real.tan η := by
  simp only [qg8c, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_im]
  ring

theorem qg8c_ne_zero (η : ℝ) : qg8c η ≠ 0 := by
  intro h
  have h2 := congrArg Complex.re h
  rw [qg8c_re] at h2
  simp at h2

/-- |c|² = 1 + tan²η = sec²η -/
theorem qg8c_normSq (η : ℝ) (hη : Real.cos η ≠ 0) :
    Complex.normSq (qg8c η) = 1 / Real.cos η ^ 2 := by
  have hsc : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
  have h2 : (Real.cos η) ^ 2 ≠ 0 := pow_ne_zero 2 hη
  have h3 : (Real.sin η / Real.cos η) * (Real.sin η / Real.cos η) * Real.cos η ^ 2
      = Real.sin η ^ 2 := by
    rw [div_mul_div_comm, ← pow_two, ← pow_two, div_mul_cancel₀ _ h2]
  rw [Complex.normSq_apply, qg8c_re, qg8c_im, Real.tan_eq_sin_div_cos,
    neg_mul_neg, one_mul, eq_div_iff h2, add_mul, one_mul, h3, add_comm]
  exact hsc

/-- cos η > 0 のとき |c| = 1 / cos η -/
theorem qg8c_abs (η : ℝ) (hη : 0 < Real.cos η) :
    Complex.abs (qg8c η) = 1 / Real.cos η := by
  rw [Complex.abs_apply, qg8c_normSq η hη.ne',
    Real.sqrt_div (show (0 : ℝ) ≤ 1 by norm_num), Real.sqrt_one, Real.sqrt_sq hη.le]

/-- 古典半径 a = ℓ / |c| = ℓ cos η -/
theorem qg8_radius (l η : ℝ) (hη : 0 < Real.cos η) :
    l / Complex.abs (qg8c η) = l * Real.cos η := by
  rw [qg8c_abs η hη, div_eq_mul_inv, one_div, inv_inv]

/-- cos θ = cos η (θ = arg c) -/
theorem qg8c_cos_arg (η : ℝ) (hη : 0 < Real.cos η) :
    Real.cos (Complex.arg (qg8c η)) = Real.cos η := by
  rw [Complex.cos_arg (qg8c_ne_zero η), qg8c_re, qg8c_abs η hη, one_div_div, div_one]

/-- sin θ = -sin η (θ = arg c) -/
theorem qg8c_sin_arg (η : ℝ) (hη : 0 < Real.cos η) :
    Real.sin (Complex.arg (qg8c η)) = -Real.sin η := by
  rw [Complex.sin_arg, qg8c_im, qg8c_abs η hη, Real.tan_eq_sin_div_cos]
  field_simp

/-- cos²θ = cos²η -/
theorem qg8c_cos_sq_arg (η : ℝ) (hη : 0 < Real.cos η) :
    Real.cos (Complex.arg (qg8c η)) ^ 2 = Real.cos η ^ 2 := by
  rw [qg8c_cos_arg η hη]

/-- θ = arg c = -η (η ∈ (-π/2, π/2)) -/
theorem qg8c_arg (η : ℝ) (hη : η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Complex.arg (qg8c η) = -η := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo hη
  have htan : Real.tan (Complex.arg (qg8c η)) = Real.tan (-η) := by
    rw [Complex.tan_arg, qg8c_im, qg8c_re, Real.tan_neg]
    simp
  have hcosarg : 0 < Real.cos (Complex.arg (qg8c η)) := by
    rw [qg8c_cos_arg η hcos]; exact hcos
  have harg_mem : Complex.arg (qg8c η) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · by_contra hlt
      push_neg at hlt
      have hle : Real.cos (Complex.arg (qg8c η)) ≤ 0 := by
        have h2 : Real.cos (-(Complex.arg (qg8c η))) ≤ 0 := by
          apply Real.cos_nonpos_of_pi_div_two_le_of_le
          · linarith
          · have h3 := Complex.neg_pi_lt_arg (qg8c η)
            linarith [Real.pi_pos]
        rwa [Real.cos_neg] at h2
      linarith
    · by_contra hle
      push_neg at hle
      have h0 : Real.cos (Complex.arg (qg8c η)) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hle
          (by linarith [Complex.arg_le_pi (qg8c η), Real.pi_pos])
      linarith
  have hneg : -η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hη.2], by linarith [hη.1]⟩
  exact Real.injOn_tan harg_mem hneg htan

/-- (ℓ cos η)² = ℓ²cos²η -/
theorem qg8_radius_sq (l η : ℝ) : (l * Real.cos η) ^ 2 = l ^ 2 * Real.cos η ^ 2 := by ring

/-- (ℓ√ε cos η)² = ℓ²εcos²η -/
theorem qg8_radius_sq_eps (l ε η : ℝ) (hε : 0 ≤ ε) :
    (l * Real.sqrt ε * Real.cos η) ^ 2 = l ^ 2 * ε * Real.cos η ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt hε]

/-- 第1段の結論: a²(θ) の cos²θ は古典軌道の cos²η に等しい。
  任意の実数 H (⟨Ĥ_YM⟩ の値) に対して ℓ²cos²θ·H = ℓ²cos²η·H -/
theorem qg8_expectation_bridge (l η H : ℝ) (hη : 0 < Real.cos η) :
    l ^ 2 * Real.cos (Complex.arg (qg8c η)) ^ 2 * H = l ^ 2 * Real.cos η ^ 2 * H := by
  rw [qg8c_cos_sq_arg η hη]

/-- 古典極限の形: ⟨Ĥ_YM⟩ = ε なら ⟨a²(θ)⟩ = (ℓ√ε cos η)² -/
theorem qg8_classical_limit (l ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < Real.cos η) :
    l ^ 2 * Real.cos (Complex.arg (qg8c η)) ^ 2 * ε
      = (l * Real.sqrt ε * Real.cos η) ^ 2 := by
  rw [qg8c_cos_sq_arg η hη, qg8_radius_sq_eps l ε η hε]
  ring

end CFT.QG8
