import CFT.Foundations.TrigFunctionField
import CFT.Quantum.CapStressHeadline

/-!
# V.7 の定理の仮定をみたす例（帽子 a = cos η と、a = e^s）
-/

open Real

namespace CFT.NonemptyV7 -- 再

set_option maxHeartbeats 0

section Cap
open CFT.TrigField

/-- 帽子 a = cos x₀、X = sin x₁、Y = cos x₁、s = sin x₂ -/
theorem frame (K : Type) [Field K] [Algebra P K] [IsFractionRing P K] :
    CFT.FRWCurvature.Frame (d K) (co K 0) (-si K 0) (-co K 0) (si K 1) (co K 1) where
  h1 := by simp [d_co]
  h2 := by simp [d_si]
  ha1 := by simp [d_co]
  ha11 := by simp [d_si]
  hX0 := by simp [d_si]
  hX1 := by simp [d_si]
  hY0 := by simp [d_co]
  hY1 := by simp [d_co]
  hY := si_sq_add_co_sq K 1

theorem exCap (K : Type) [Field K] [Algebra P K] [IsFractionRing P K] : hyp% CFT.FRWCurvature.curvature := by
  haveI := charZeroK K
  nonvac_split
  all_goals first
    | exact ⟨K, inferInstance, inferInstance, d K, co K 0, -si K 0, -co K 0, si K 1, co K 1, si K 2, co K 2, cap_sphD K, frame K, trivial⟩
    | exact ⟨K, inferInstance, inferInstance, d K, co K 0, -si K 0, -co K 0, si K 1, co K 1, si K 2, co K 2, cap_sphD K, frame K, 0, trivial⟩

end Cap

theorem nv_curvature : hyp% CFT.FRWCurvature.curvature := exCap (FractionRing CFT.TrigField.P)

theorem root_ex : ∃ a x : ℝ, a ≠ 0 ∧ CFT.CapStress.gam 1 1 1 0 0 * x ^ 2 - a ^ 2 * x + 1 = 0 ∧ 1 ≤ x ∧
    CFT.CapStress.gam 1 1 1 0 0 * x ^ 2 ≤ 1 := by
  have h := (CFT.CapStress.v7_headline.2.2.2 1 1 1 1 0 0 one_pos one_pos one_pos (by norm_num))
  have h0 := h.1
  have h1 := h.2.1
  have hp := pi_gt_three
  have e : CFT.CapStress.al 1 0 0 = 1 := by norm_num [CFT.CapStress.al]
  have h2 : 1 * 1 * (1 / 360) / π ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [← e, ← h1] at h2
  refine ⟨√(CFT.CapStress.gam 1 1 1 0 0 + 1), 1, (Real.sqrt_pos.mpr (by linarith)).ne', ?_, le_refl _, by rw [e] at h2; linarith⟩
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem gam_le : 4 * CFT.CapStress.gam 1 1 1 0 0 * 1 ≤ ((1 : ℝ) ^ 2) ^ 2 := by
  have h := (CFT.CapStress.v7_headline.2.2.2 1 1 1 1 0 0 one_pos one_pos one_pos (by norm_num)).2.1
  rw [h]
  have hp := pi_gt_three
  have e : CFT.CapStress.al 1 0 0 = 1 := by norm_num [CFT.CapStress.al]
  rw [e]
  have h1 : 1 * 1 * (1 / 360) / π ≤ 1 / 360 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

theorem nv_v7_headline : hyp% CFT.CapStress.v7_headline := by
  obtain ⟨b, x, hb, hx, hx1, hx2⟩ := root_ex
  have hr := (CFT.CapStress.v7_headline.2.2.2 1 1 1 1 0 0 one_pos one_pos one_pos (by norm_num)).2.2.2 1 one_ne_zero
  obtain ⟨y, hy, -⟩ := hr.2.1 gam_le
  nonvac_split
  all_goals first
    | exact ⟨1, 0, 0, 0, one_pos, trivial⟩
    | exact ⟨1, 1, 1, 1, exp, exp, exp, exp, exp 0, 0, hasDerivAt_exp, hasDerivAt_exp, hasDerivAt_exp, hasDerivAt_exp 0,
        fun s => (exp_pos s).ne', _, (exp_pos 0).ne', (CFT.CapStress.v7_headline.2.1 1 1 1 1 exp exp exp exp (exp 0) 0
          hasDerivAt_exp hasDerivAt_exp hasDerivAt_exp (hasDerivAt_exp 0) fun s => (exp_pos s).ne').1, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, b, hb, x, hx, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, b, hb, x, hx, hx1, hx2, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, 1, one_ne_zero, gam_le, y, hy, trivial⟩
    | exact ⟨1, 1, 1, 1, exp, exp, exp, exp, exp 0, 0, hasDerivAt_exp, hasDerivAt_exp, hasDerivAt_exp, hasDerivAt_exp 0,
        fun s => (exp_pos s).ne', trivial⟩
    | exact ⟨1, 1, 1, 1, 1, 0, one_pos, by simp, trivial⟩
    | exact ⟨1, 1, 1, 1, 1, 0, one_pos, by simp, 1, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, 1, 0, 0, 0, one_ne_zero, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, 1, one_ne_zero, trivial⟩
    | exact ⟨1, 1, 1, 1, 0, 0, one_pos, one_pos, one_pos, by norm_num, 1, one_ne_zero, gam_le, trivial⟩

theorem nv_goldstone : hyp% CFT.CapStress.goldstone := ⟨1, one_ne_zero, 1, 1, 1, trivial⟩
theorem nv_small_le : hyp% CFT.CapStress.small_le := ⟨1, 2, 1, 1, by norm_num, by norm_num, by norm_num, trivial⟩
theorem nv_conserved : hyp% CFT.ConformalTrace.conserved :=
  ⟨1, 1, exp, exp, exp, exp, exp 0, 0, hasDerivAt_exp, hasDerivAt_exp, hasDerivAt_exp, hasDerivAt_exp 0,
    fun s => (exp_pos s).ne', trivial⟩
theorem nv_scalar_energy : hyp% CFT.ScalarStressCap.scalar_energy := ⟨1, 0, 0, 0, one_pos, trivial⟩
theorem nv_dirac_energy : hyp% CFT.DiracStressCap.dirac_energy := ⟨1, 0, 0, 0, one_pos, trivial⟩
theorem nv_vector_energy : hyp% CFT.VectorStressCap.vector_energy := ⟨1, 0, 0, 0, one_pos, trivial⟩
theorem nv_wkb_expansion : hyp% CFT.AdiabaticMode.wkb_expansion := ⟨1, 1, 1, 1, 1, 1, 1, one_ne_zero, 0, 0, trivial⟩
theorem nv_mode_iff : hyp% CFT.AdiabaticMode.mode_iff :=
  ⟨exp, exp, exp 0, 1, 0, hasDerivAt_exp, hasDerivAt_exp 0, exp_pos, trivial⟩
theorem nv_algebra : hyp% CFT.DiracMode.algebra := ⟨0, 1, 1, 1, 1, 1, 1, 1, by norm_num, trivial⟩
theorem nv_scalar_exp : hyp% CFT.VectorMode.scalar_exp := ⟨1, 1, 1, 1, 1, 1, 1, 1, one_ne_zero, by norm_num, trivial⟩
theorem nv_long_exp : hyp% CFT.VectorMode.long_exp := ⟨1, 1, 1, 1, 1, 1, 1, 1, one_ne_zero, by norm_num, trivial⟩
theorem nv_longitudinal : hyp% CFT.VectorMode.longitudinal := ⟨1, 1, by norm_num, 0, 0, 0, trivial⟩
theorem nv_expansion : hyp% CFT.VectorMode.IsExp.expansion :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, CFT.VectorMode.scalar_exp 1 1 1 1 1 1 1 1 one_ne_zero (by norm_num), 0, 0, 0, 0, trivial⟩

end CFT.NonemptyV7
