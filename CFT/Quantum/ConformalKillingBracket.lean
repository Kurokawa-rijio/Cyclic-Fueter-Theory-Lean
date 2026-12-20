/-
  三つの共形 Killing ベクトル場の交換子。

  座標 `(η, χ)` の上のベクトル場を二つの成分関数の組とし、交換子を
  `[X, Y] = X·∇Y − Y·∇X`（偏微分は `deriv`）で定義する。
  `ξ₀ = ∂_η`、`ξ₁ = (sin η cos χ, cos η sin χ)`、
  `ξ₂ = (cos η cos χ, −sin η sin χ)` に対して
  `[ξ₀, ξ₁] = ξ₂`、`[ξ₀, ξ₂] = −ξ₁`、`[ξ₁, ξ₂] = −ξ₀` が各点で成り立つ。

  ここで示すのは三つの生成子の交換関係だけである。残る対称性がちょうど
  この三つであること（局所の自由度が残らないこと）と、中心拡大の不存在は含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open Real

namespace CFT.ConformalKilling

/-- 二次元のベクトル場：二つの成分関数の組 -/
abbrev VF : Type := (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)

/-- ベクトル場の交換子 `[X, Y] = X·∇Y − Y·∇X`（定義） -/
noncomputable def bracket (X Y : VF) : VF :=
  (fun η χ => X.1 η χ * deriv (fun t => Y.1 t χ) η
      + X.2 η χ * deriv (fun t => Y.1 η t) χ
      - (Y.1 η χ * deriv (fun t => X.1 t χ) η
        + Y.2 η χ * deriv (fun t => X.1 η t) χ),
   fun η χ => X.1 η χ * deriv (fun t => Y.2 t χ) η
      + X.2 η χ * deriv (fun t => Y.2 η t) χ
      - (Y.1 η χ * deriv (fun t => X.2 t χ) η
        + Y.2 η χ * deriv (fun t => X.2 η t) χ))

/-- `ξ₀ = ∂_η` -/
def xiEta : VF := (fun _ _ => 1, fun _ _ => 0)

/-- `ξ₁ = (sin η cos χ, cos η sin χ)` -/
noncomputable def xi1 : VF := (fun η χ => sin η * cos χ, fun η χ => cos η * sin χ)

/-- `ξ₂ = (cos η cos χ, −sin η sin χ)` -/
noncomputable def xi2 : VF := (fun η χ => cos η * cos χ, fun η χ => -(sin η * sin χ))

/-- `[ξ₀, ξ₁] = ξ₂`（各点の両成分） -/
theorem bracket_eta_xi1 (η χ : ℝ) :
    (bracket xiEta xi1).1 η χ = xi2.1 η χ ∧
      (bracket xiEta xi1).2 η χ = xi2.2 η χ := by
  have d1 : deriv (fun t => sin t * cos χ) η = cos η * cos χ :=
    ((hasDerivAt_sin η).mul_const (cos χ)).deriv
  have d2 : deriv (fun t => cos t * sin χ) η = -sin η * sin χ :=
    ((hasDerivAt_cos η).mul_const (sin χ)).deriv
  constructor
  · simp only [bracket, xiEta, xi1, xi2]
    rw [d1]
    simp only [deriv_const, one_mul, zero_mul, mul_zero, add_zero, sub_zero]
  · simp only [bracket, xiEta, xi1, xi2]
    rw [d2]
    simp only [deriv_const, one_mul, zero_mul, mul_zero, add_zero, sub_zero]
    ring

/-- `[ξ₀, ξ₂] = −ξ₁`（各点の両成分） -/
theorem bracket_eta_xi2 (η χ : ℝ) :
    (bracket xiEta xi2).1 η χ = -(xi1.1 η χ) ∧
      (bracket xiEta xi2).2 η χ = -(xi1.2 η χ) := by
  have d1 : deriv (fun t => cos t * cos χ) η = -sin η * cos χ :=
    ((hasDerivAt_cos η).mul_const (cos χ)).deriv
  have d2 : deriv (fun t => -(sin t * sin χ)) η = -(cos η * sin χ) := by
    have h := ((hasDerivAt_sin η).mul_const (sin χ)).neg
    rw [h.deriv]
  constructor
  · simp only [bracket, xiEta, xi1, xi2]
    rw [d1]
    simp only [deriv_const, one_mul, zero_mul, mul_zero, add_zero, sub_zero]
    ring
  · simp only [bracket, xiEta, xi1, xi2]
    rw [d2]
    simp only [deriv_const, one_mul, zero_mul, mul_zero, add_zero, sub_zero]

/-- `[ξ₁, ξ₂] = −ξ₀`（各点の両成分） -/
theorem bracket_xi1_xi2 (η χ : ℝ) :
    (bracket xi1 xi2).1 η χ = -(xiEta.1 η χ) ∧
      (bracket xi1 xi2).2 η χ = -(xiEta.2 η χ) := by
  have d1 : deriv (fun t => cos t * cos χ) η = -sin η * cos χ :=
    ((hasDerivAt_cos η).mul_const (cos χ)).deriv
  have d2 : deriv (fun t => cos η * cos t) χ = cos η * -sin χ :=
    ((hasDerivAt_cos χ).const_mul (cos η)).deriv
  have d3 : deriv (fun t => sin t * cos χ) η = cos η * cos χ :=
    ((hasDerivAt_sin η).mul_const (cos χ)).deriv
  have d4 : deriv (fun t => sin η * cos t) χ = sin η * -sin χ :=
    ((hasDerivAt_cos χ).const_mul (sin η)).deriv
  have d5 : deriv (fun t => -(sin t * sin χ)) η = -(cos η * sin χ) := by
    have h := ((hasDerivAt_sin η).mul_const (sin χ)).neg
    rw [h.deriv]
  have d6 : deriv (fun t => -(sin η * sin t)) χ = -(sin η * cos χ) := by
    have h := ((hasDerivAt_sin χ).const_mul (sin η)).neg
    rw [h.deriv]
  have d7 : deriv (fun t => cos t * sin χ) η = -sin η * sin χ :=
    ((hasDerivAt_cos η).mul_const (sin χ)).deriv
  have d8 : deriv (fun t => cos η * sin t) χ = cos η * cos χ :=
    ((hasDerivAt_sin χ).const_mul (cos η)).deriv
  constructor
  · simp only [bracket, xiEta, xi1, xi2]
    rw [d1, d2, d3, d4]
    linear_combination (-(cos χ ^ 2 + sin χ ^ 2)) * (sin_sq_add_cos_sq η)
      - (sin_sq_add_cos_sq χ)
  · simp only [bracket, xiEta, xi1, xi2]
    rw [d5, d6, d7, d8]
    ring

/-- 三つの交換関係の組立て：`[ξ₀, ξ₁] = ξ₂`、`[ξ₀, ξ₂] = −ξ₁`、`[ξ₁, ξ₂] = −ξ₀` -/
theorem sl2_bracket_relations (η χ : ℝ) :
    ((bracket xiEta xi1).1 η χ = xi2.1 η χ ∧
      (bracket xiEta xi1).2 η χ = xi2.2 η χ) ∧
    ((bracket xiEta xi2).1 η χ = -(xi1.1 η χ) ∧
      (bracket xiEta xi2).2 η χ = -(xi1.2 η χ)) ∧
    ((bracket xi1 xi2).1 η χ = -(xiEta.1 η χ) ∧
      (bracket xi1 xi2).2 η χ = -(xiEta.2 η χ)) :=
  ⟨bracket_eta_xi1 η χ, bracket_eta_xi2 η χ, bracket_xi1_xi2 η χ⟩

end CFT.ConformalKilling
