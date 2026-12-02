/-
  QG8 古典極限・第2段 (2026-11-22): ε は古典 YM エネルギー (QG8-4a)

  命題帳 QG8: 波束の ⟨a²(θ)⟩ が a = ℓ√ε cos η をなぞる (条件4)。
  第1段で cos²θ = cos²η を結んだので、残りは ⟨Ĥ_YM⟩ = ε の検証。
  その古典の入力がこの段: ε は古典 YM エネルギー π² + (1 − f²)² そのもの。

  c = 1 − i tan η について曲率の固有値 λ = c² − 2c = −sec²η (実数・負)。
  p = a²、a = ℓ√ε cos η とすると重力部分 p(c² − 2c) = −ℓ²ε。
  よって拘束 H = p(c² − 2c) + ℓ²[π² + (1 − f²)²] = 0 から
  π² + (1 − f²)² = ε。トールマン解は ε = 1。

  QG1 との整合: λ = −sec²η のとき cos 2θ = −1 − 2/λ = cos 2η (θ = −η)。
  波束の期待値 ⟨Ĥ_YM⟩ = ε の検証そのものは残り (QG8-4b)。
-/
import CFT.Quantum.QG8ClassicalLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace CFT.QG8

/-- 曲率の固有値 λ = c² − 2c = −(1 + tan²η) -/
theorem qg8c_curvature_eigenvalue (η : ℝ) :
    qg8c η ^ 2 - 2 * qg8c η = (-(1 + Real.tan η ^ 2) : ℝ) := by
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := by rw [pow_two]; exact Complex.I_mul_I
  have hI : (Complex.I * (Real.tan η : ℂ)) ^ 2 = (-(Real.tan η ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, hI2]
    push_cast
    ring
  simp only [qg8c]
  calc (1 - Complex.I * (Real.tan η : ℂ)) ^ 2 - 2 * (1 - Complex.I * (Real.tan η : ℂ))
      = -1 + (Complex.I * (Real.tan η : ℂ)) ^ 2 := by ring
    _ = -1 + (-(Real.tan η ^ 2 : ℝ) : ℂ) := by rw [hI]
    _ = (-(1 + Real.tan η ^ 2) : ℝ) := by push_cast; ring

/-- 曲率の固有値 λ = c² − 2c = −sec²η -/
theorem qg8c_curvature_eigenvalue_sec (η : ℝ) (hη : Real.cos η ≠ 0) :
    qg8c η ^ 2 - 2 * qg8c η = (-(1 / Real.cos η ^ 2) : ℝ) := by
  rw [qg8c_curvature_eigenvalue]
  have htan : 1 + Real.tan η ^ 2 = 1 / Real.cos η ^ 2 := by
    have h2 : Real.cos η ^ 2 ≠ 0 := pow_ne_zero 2 hη
    have hsc : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
    rw [Real.tan_eq_sin_div_cos, div_pow, eq_div_iff h2, add_mul, one_mul,
      div_mul_cancel₀ _ h2, add_comm]
    exact hsc
  rw [htan]

/-- 重力部分 p(c² − 2c) = −ℓ²ε (p = a², a = ℓ√ε cos η) -/
theorem qg8_gravity_part (l ε η : ℝ) (hε : 0 ≤ ε) (hη : Real.cos η ≠ 0) :
    (((l * Real.sqrt ε * Real.cos η) ^ 2 : ℝ) : ℂ) * (qg8c η ^ 2 - 2 * qg8c η)
      = (-(l ^ 2 * ε) : ℝ) := by
  rw [qg8c_curvature_eigenvalue_sec η hη, ← Complex.ofReal_mul]
  congr 1
  have h2 : Real.cos η ^ 2 ≠ 0 := pow_ne_zero 2 hη
  rw [mul_pow, mul_pow, Real.sq_sqrt hε]
  field_simp

/-- 拘束 H = 0 (実数形) から YM エネルギー E = ε -/
theorem qg8_ym_energy_of_constraint (l ε E : ℝ) (hl : l ≠ 0)
    (hH : -(l ^ 2 * ε) + l ^ 2 * E = 0) : E = ε := by
  have h2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have h3 : l ^ 2 * E = l ^ 2 * ε := by linarith
  exact mul_left_cancel₀ h2 h3

/-- 複素の拘束から YM エネルギー E = ε -/
theorem qg8_constraint_ym_energy (l ε η E : ℝ) (hε : 0 ≤ ε) (hη : Real.cos η ≠ 0)
    (hl : l ≠ 0)
    (hH : (((l * Real.sqrt ε * Real.cos η) ^ 2 : ℝ) : ℂ) * (qg8c η ^ 2 - 2 * qg8c η)
        + ((l ^ 2 * E : ℝ) : ℂ) = 0) :
    E = ε := by
  rw [qg8_gravity_part l ε η hε hη] at hH
  have hHr : -(l ^ 2 * ε) + l ^ 2 * E = 0 := by
    have h2 : (((-(l ^ 2 * ε) + l ^ 2 * E : ℝ)) : ℂ) = 0 := by
      exact_mod_cast hH
    exact Complex.ofReal_eq_zero.mp h2
  exact qg8_ym_energy_of_constraint l ε E hl hHr

/-- トールマン解 (ε = 1) の YM エネルギーは 1 -/
theorem qg8_tolman_ym_energy (l E : ℝ) (hl : l ≠ 0)
    (hH : -(l ^ 2 * 1) + l ^ 2 * E = 0) : E = 1 :=
  qg8_ym_energy_of_constraint l 1 E hl hH

/-- QG1 との整合: cos 2θ = cos 2η (θ = arg c = −η) -/
theorem qg8c_cos_two_arg (η : ℝ) (hη : η ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos (2 * Complex.arg (qg8c η)) = Real.cos (2 * η) := by
  rw [qg8c_arg η hη, mul_neg, Real.cos_neg]

end CFT.QG8
