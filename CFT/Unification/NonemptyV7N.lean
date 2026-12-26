import CFT.Quantum.NeckQuantumHeadline
import CFT.Foundations.HypothesisType

/-!
# V.7-N の定理の仮定をみたす例
-/

open Real

namespace CFT.NonemptyV7N -- 再

theorem nv_Q_rec : hyp% CFT.NeckModes.Q_rec := ⟨2, one_lt_two, 0, trivial⟩
theorem nv_Q_zero : hyp% CFT.NeckModes.Q_zero := ⟨2, one_lt_two, trivial⟩
theorem nv_Q_one : hyp% CFT.NeckModes.Q_one := ⟨2, one_lt_two, trivial⟩
theorem nv_Q_ode : hyp% CFT.NeckModes.Q_ode := ⟨0, 2, one_lt_two, trivial⟩
theorem nv_sum1 : hyp% CFT.NeckModes.sum1 := ⟨2, one_lt_two, trivial⟩
theorem nv_sum2 : hyp% CFT.NeckModes.sum2 := ⟨2, one_lt_two, trivial⟩
theorem nv_Q_log : hyp% CFT.NeckModes.Q_log := by
  nonvac_split
  all_goals exact ⟨0, trivial⟩
theorem nv_heat_orders : hyp% CFT.NeckStress.heat_orders := by
  nonvac_split
  all_goals exact ⟨1, 1, 1, 1, one_ne_zero, one_ne_zero, trivial⟩
theorem nv_dker_deriv : hyp% CFT.NeckStress.dker_deriv := by
  nonvac_split
  all_goals exact ⟨1, 1, 1, one_ne_zero, trivial⟩
theorem nv_dirac_modes : hyp% CFT.NeckStress.dirac_modes := by
  nonvac_split
  all_goals exact ⟨0, 1, one_pos, trivial⟩
theorem nv_dirac_sum : hyp% CFT.NeckStress.dirac_sum := ⟨1, one_pos, trivial⟩
theorem nv_three_fields : hyp% CFT.NeckStress.three_fields := by
  nonvac_split
  all_goals first
    | trivial
    | exact ⟨1, one_pos, trivial⟩
theorem nv_neck_stress : hyp% CFT.NeckQuantumHeadline.neck_stress := by
  nonvac_split
  all_goals first
    | exact ⟨1, 1, one_ne_zero, 1, 1, 1, trivial⟩
    | exact ⟨1, 1, one_ne_zero, 1, 1, 1, 1, one_pos, trivial⟩

/-- g = 1、G = 1/(4π)、ℓ = 1 -/
theorem lg : (1 : ℝ) ^ 2 = 4 * π * (1 / (4 * π)) / 1 ^ 2 := by field_simp

/-- 反作用の方程式の解 r、L > 0 がある -/
theorem sol_ex : ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ 1 / r ^ 2 = (1 + √(1 + 4 * CFT.NeckQuantumHeadline.eps 1 (1 / (4 * π)) 1 1 0 0)) / (2 * 1 ^ 2) ∧
    1 / L ^ 2 = 1 / r ^ 2 + 2 * CFT.NeckQuantumHeadline.eps 1 (1 / (4 * π)) 1 1 0 0 / 1 ^ 2 := by
  have he := ((CFT.NeckQuantumHeadline.v7n_backreaction 1 (1 / (4 * π)) 1 1 1 0 0 one_pos (by positivity) one_ne_zero one_pos lg (by norm_num)).1).1
  set ε := CFT.NeckQuantumHeadline.eps 1 (1 / (4 * π)) 1 1 0 0
  have ha : 0 < (1 + √(1 + 4 * ε)) / (2 * 1 ^ 2) := by positivity
  have hb : 0 < (1 + √(1 + 4 * ε)) / (2 * 1 ^ 2) + 2 * ε / 1 ^ 2 := by positivity
  have k : ∀ x : ℝ, 0 < x → 1 / (√x⁻¹) ^ 2 = x := fun x hx => by rw [Real.sq_sqrt (inv_pos.mpr hx).le, one_div, inv_inv]
  refine ⟨√((1 + √(1 + 4 * ε)) / (2 * 1 ^ 2))⁻¹, √((1 + √(1 + 4 * ε)) / (2 * 1 ^ 2) + 2 * ε / 1 ^ 2)⁻¹, Real.sqrt_pos.mpr (inv_pos.mpr ha),
    Real.sqrt_pos.mpr (inv_pos.mpr hb), k _ ha, ?_⟩
  rw [k _ hb, k _ ha]

theorem nv_v7n_backreaction : hyp% CFT.NeckQuantumHeadline.v7n_backreaction := by
  obtain ⟨r, L, hr, hL, h1, h2⟩ := sol_ex
  have e := ((CFT.NeckQuantumHeadline.v7n_backreaction 1 (1 / (4 * π)) 1 1 1 0 0 one_pos (by positivity) one_ne_zero one_pos lg (by norm_num)).2 r L hr hL).1.mpr ⟨h1, h2⟩
  nonvac_split
  all_goals first
    | exact ⟨1, 1 / (4 * π), 1, 1, 1, 0, 0, one_pos, by positivity, one_ne_zero, one_pos, lg, by norm_num, trivial⟩
    | exact ⟨1, 1 / (4 * π), 1, 1, 1, 0, 0, one_pos, by positivity, one_ne_zero, one_pos, lg, by norm_num, r, L, hr, hL, trivial⟩
    | exact ⟨1, 1 / (4 * π), 1, 1, 1, 0, 0, one_pos, by positivity, one_ne_zero, one_pos, lg, by norm_num, r, L, hr, hL, e, trivial⟩

end CFT.NonemptyV7N
