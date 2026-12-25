import CFT.Quantum.VectorStressCap

/-!
# 三つの場（共形結合のスカラー、Dirac、自由なゲージ場）のエネルギー密度と跡のアノマリー（V.7 の部品）

どの場でも ρ = αX²/(960π²) + β·(□R の部分)/(2880π²)、X = ((a′/a)² + 1)/a²、跡は T = (β□R − (α/2)E)/(2880π²)。
(α, β) = (1, 1)、(11, 6)、(62, −18)。帽子 a = ℓ cos η では □R の部分が消え、ρ = αX²/(960π²)、X = ℓ²/a⁴。
-/

open Real

namespace CFT.ConformalTrace -- 再+

open CFT.ScalarTraceAnomaly

/-- エネルギー密度の形（定義） -/
noncomputable def rhoC (α β a a1 a2 a3 : ℝ) : ℝ :=
  α * (((a1 / a) ^ 2 + 1) / a ^ 2) ^ 2 / (960 * π ^ 2) + β * rhoB a a1 a2 a3 / (2880 * π ^ 2)

/-- 跡の形（定義） -/
noncomputable def TC (α β a a1 a2 a3 a4 : ℝ) : ℝ := (β * boxR a a1 a2 a3 a4 - α / 2 * GB a a1 a2) / (2880 * π ^ 2)

/-- 定理（中）：スカラー場は (1, 1) -/
theorem scalar_form {a : ℝ} (h : a ≠ 0) (a1 a2 a3 : ℝ) : rho a a1 a2 a3 = rhoC 1 1 a a1 a2 a3 := by
  rw [rho_split h]; unfold rhoC; ring

/-- 定理（中）：Dirac 場は (11, 6) -/
theorem dirac_form {a : ℝ} (h : a ≠ 0) (a1 a2 a3 : ℝ) : DiracStressCap.rho a a1 a2 a3 = rhoC 11 6 a a1 a2 a3 := by
  rw [DiracStressCap.rho_split h]; rfl

/-- 定理（中）：自由なゲージ場は (62, −18) -/
theorem vector_form {a : ℝ} (h : a ≠ 0) (a1 a2 a3 : ℝ) : VectorStressCap.rho a a1 a2 a3 = rhoC 62 (-18) a a1 a2 a3 := by
  have hp := pi_ne_zero
  unfold VectorStressCap.rho VectorStressCap.anom rhoC rhoB
  field_simp
  ring

/-- 定理（重・主）：どの (α, β) でも、保存則 ρ′ = −(a′/a)(4ρ + T) が跡 T = (β□R − (α/2)E)/(2880π²) で成り立つ。
    つまり P = (ρ + T)/3 とすると ρ′ = −3(a′/a)(ρ + P)、−ρ + 3P = T -/
theorem conserved (α β : ℝ) {a a1 a2 a3 : ℝ → ℝ} {a4 t : ℝ} (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : ∀ s, HasDerivAt a1 (a2 s) s)
    (h2 : ∀ s, HasDerivAt a2 (a3 s) s) (h3 : HasDerivAt a3 a4 t) (h0 : ∀ s, a s ≠ 0) :
    HasDerivAt (fun s => rhoC α β (a s) (a1 s) (a2 s) (a3 s))
      (-(a1 t / a t) * (4 * rhoC α β (a t) (a1 t) (a2 t) (a3 t) + TC α β (a t) (a1 t) (a2 t) (a3 t) a4)) t := by
  have hp := pi_ne_zero
  have k1 := (trace_anomaly h h1 h2 h3 h0).1
  have k2 := box_part_conserved h h1 h2 h3 h0
  have e : (fun s => rhoC α β (a s) (a1 s) (a2 s) (a3 s))
      = fun s => α * rho (a s) (a1 s) (a2 s) (a3 s) + (β - α) / (2880 * π ^ 2) * rhoB (a s) (a1 s) (a2 s) (a3 s) := by
    funext s
    rw [scalar_form (h0 s)]; unfold rhoC; ring
  rw [e]
  refine ((k1.const_mul α).add (k2.const_mul ((β - α) / (2880 * π ^ 2)))).congr_deriv ?_
  unfold P
  rw [scalar_form (h0 t)]
  unfold rhoC TC T
  ring

/-- 定理（中・主）：帽子 a = ℓ cos η では ρ = αX²/(960π²)、X = ℓ²/a⁴。β（R² の対項の選び方）によらない -/
theorem cap_rho (α β : ℝ) {l η : ℝ} (hl : 0 < l) (hc : 0 < cos η) :
    rhoC α β (l * cos η) (-(l * sin η)) (-(l * cos η)) (l * sin η) = α * (l ^ 2 / (l * cos η) ^ 4) ^ 2 / (960 * π ^ 2) := by
  have h2 := sin_sq_add_cos_sq η
  have e : ((-(l * sin η) / (l * cos η)) ^ 2 + 1) / (l * cos η) ^ 2 = l ^ 2 / (l * cos η) ^ 4 := by
    field_simp
    linear_combination (l ^ 6 * cos η ^ 4) * h2
  unfold rhoC
  rw [(cap_scheme_free 0 l η).1, e, mul_zero, zero_div, add_zero]

end CFT.ConformalTrace
