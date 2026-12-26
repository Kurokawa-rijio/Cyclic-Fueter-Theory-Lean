/-
  はじめの波束 u₀(f) = (πε)^{−1/4}exp(−y²/2ε + iPy/ε)、y = f − c（VI.8-B の道具）。

  u₀ = ga + i·gb。u₀′ = ((−y + iP)/ε)u₀。C² 級で、2 階までの微分も Ce^{−|f|} 以下（`ga_nice`・`gb_nice`）。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import CFT.Quantum.EigenEnergy

namespace CFT.ModEnergy

open Set

/-- 規格化 (πε)^{−1/4}（定義） -/
noncomputable def gN (ε : ℝ) : ℝ := 1 / √(√(Real.pi * ε))
/-- e^{−y²/2ε}（定義） -/
noncomputable def gE (ε y : ℝ) : ℝ := Real.exp (-(y ^ 2 / (2 * ε)))
/-- u₀ の実部と虚部（定義） -/
noncomputable def ga (ε c P f : ℝ) : ℝ := gN ε * (gE ε (f - c) * Real.cos (P * (f - c) / ε))
noncomputable def gb (ε c P f : ℝ) : ℝ := gN ε * (gE ε (f - c) * Real.sin (P * (f - c) / ε))
/-- u₀′、u₀″ の実部と虚部（定義） -/
noncomputable def ga1 (ε c P f : ℝ) : ℝ := (-((f - c) * ga ε c P f) - P * gb ε c P f) / ε
noncomputable def gb1 (ε c P f : ℝ) : ℝ := (-((f - c) * gb ε c P f) + P * ga ε c P f) / ε
noncomputable def ga2 (ε c P f : ℝ) : ℝ := (-(1 * ga ε c P f + (f - c) * ga1 ε c P f) - P * gb1 ε c P f) / ε
noncomputable def gb2 (ε c P f : ℝ) : ℝ := (-(1 * gb ε c P f + (f - c) * gb1 ε c P f) + P * ga1 ε c P f) / ε

variable {ε : ℝ} (c P : ℝ)

theorem gE_deriv (hε : ε ≠ 0) (f : ℝ) : HasDerivAt (fun f => gE ε (f - c)) (gE ε (f - c) * -((f - c) / ε)) f := by
  have h1 : HasDerivAt (fun f : ℝ => f - c) 1 f := (hasDerivAt_id f).sub_const _
  have h2 : HasDerivAt (fun f : ℝ => (f - c) ^ 2) _ f := h1.pow 2
  have h3 : HasDerivAt (fun f => gE ε (f - c)) _ f := ((h2.div_const (2 * ε)).neg).exp
  refine h3.congr_deriv ?_
  unfold gE
  push_cast
  field_simp
  ring

theorem ph_deriv (f : ℝ) : HasDerivAt (fun f => P * (f - c) / ε) (P / ε) f := by
  have h1 : HasDerivAt (fun f : ℝ => f - c) 1 f := (hasDerivAt_id f).sub_const _
  simpa using (h1.const_mul P).div_const ε

theorem ga_deriv (hε : ε ≠ 0) (f : ℝ) : HasDerivAt (ga ε c P) (ga1 ε c P f) f := by
  refine (((gE_deriv c hε f).mul (ph_deriv c P f).cos).const_mul (gN ε)).congr_deriv ?_
  unfold ga1 ga gb
  field_simp
  ring

theorem gb_deriv (hε : ε ≠ 0) (f : ℝ) : HasDerivAt (gb ε c P) (gb1 ε c P f) f := by
  refine (((gE_deriv c hε f).mul (ph_deriv c P f).sin).const_mul (gN ε)).congr_deriv ?_
  unfold gb1 ga gb
  field_simp
  ring

theorem ga1_deriv (hε : ε ≠ 0) (f : ℝ) : HasDerivAt (ga1 ε c P) (ga2 ε c P f) f := by
  have h1 : HasDerivAt (fun f : ℝ => f - c) 1 f := (hasDerivAt_id f).sub_const _
  exact (((h1.mul (ga_deriv c P hε f)).neg).sub ((gb_deriv c P hε f).const_mul P)).div_const ε

theorem gb1_deriv (hε : ε ≠ 0) (f : ℝ) : HasDerivAt (gb1 ε c P) (gb2 ε c P f) f := by
  have h1 : HasDerivAt (fun f : ℝ => f - c) 1 f := (hasDerivAt_id f).sub_const _
  exact (((h1.mul (gb_deriv c P hε f)).neg).add ((ga_deriv c P hε f).const_mul P)).div_const ε

theorem g_cont : Continuous (ga ε c P) ∧ Continuous (gb ε c P) := by
  unfold ga gb gE
  constructor <;> fun_prop

theorem g1_cont : Continuous (ga1 ε c P) ∧ Continuous (gb1 ε c P) := by
  obtain ⟨h1, h2⟩ := g_cont (ε := ε) c P
  unfold ga1 gb1
  constructor <;> fun_prop

theorem g2_cont : Continuous (ga2 ε c P) ∧ Continuous (gb2 ε c P) := by
  obtain ⟨h1, h2⟩ := g_cont (ε := ε) c P
  obtain ⟨h3, h4⟩ := g1_cont (ε := ε) c P
  unfold ga2 gb2
  constructor <;> fun_prop

/-- 補題（中）：e^{−y²/2ε} ≤ e^{2ε+2|c|}e^{−2|f|} -/
theorem gE_le (hε : 0 < ε) (f : ℝ) : gE ε (f - c) ≤ Real.exp (2 * ε + 2 * |c|) * Real.exp (-|f|) ^ 2 := by
  unfold gE
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |f| ≤ |f - c| + |c| := by simpa using abs_add (f - c) c
  have h2 : 2 * |f - c| ≤ (f - c) ^ 2 / (2 * ε) + 2 * ε := by
    rw [← sub_nonneg, ← _root_.sq_abs (f - c)]
    generalize |f - c| = t
    have : t ^ 2 / (2 * ε) + 2 * ε - 2 * t = (t - 2 * ε) ^ 2 / (2 * ε) := by field_simp; ring
    rw [this]
    positivity
  push_cast
  linarith

theorem gN_pos (hε : 0 < ε) : 0 < gN ε := by unfold gN; positivity

theorem g_de (hε : 0 < ε) : De 2 (ga ε c P) ∧ De 2 (gb ε c P) := by
  have hn := (gN_pos hε).le
  have k : ∀ t f, |t| ≤ 1 → |gN ε * (gE ε (f - c) * t)| ≤ gN ε * Real.exp (2 * ε + 2 * |c|) * (1 + |f|) ^ 0 * Real.exp (-|f|) ^ 2 := fun t f ht => by
    have hE : 0 ≤ gE ε (f - c) := (Real.exp_pos _).le
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hE, pow_zero, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hE ht).trans (gE_le c hε f)) hn
  exact ⟨⟨0, _, by positivity, fun _ _ f => k _ f (Real.abs_cos_le_one _)⟩, ⟨0, _, by positivity, fun _ _ f => k _ f (Real.abs_sin_le_one _)⟩⟩

theorem De.yc {j : ℕ} {F : ℝ → ℝ} (h : De j F) : De j fun f => (f - c) * F f := (Dm.f.sub (Dm.num c)).cmul h
theorem De.kc {j : ℕ} {F : ℝ → ℝ} (k : ℝ) (h : De j F) : De j fun f => k * F f := (Dm.num k).cmul h
theorem De.dv {j : ℕ} {F : ℝ → ℝ} (k : ℝ) (h : De j F) : De j fun f => F f / k := (De.kc k⁻¹ h).congr fun _ f => div_eq_inv_mul _ _

theorem g1_de (hε : 0 < ε) : De 2 (ga1 ε c P) ∧ De 2 (gb1 ε c P) := by
  obtain ⟨h1, h2⟩ := g_de c P hε
  exact ⟨De.dv ε ((De.yc c h1).neg.sub (De.kc P h2)), De.dv ε ((De.yc c h2).neg.add (De.kc P h1))⟩

theorem g2_de (hε : 0 < ε) : De 2 (ga2 ε c P) ∧ De 2 (gb2 ε c P) := by
  obtain ⟨h1, h2⟩ := g_de c P hε
  obtain ⟨h3, h4⟩ := g1_de c P hε
  exact ⟨De.dv ε (((De.kc 1 h1).add (De.yc c h3)).neg.sub (De.kc P h4)), De.dv ε (((De.kc 1 h2).add (De.yc c h4)).neg.add (De.kc P h3))⟩

theorem Nice.of {g g1 g2 : ℝ → ℝ} (d0 : ∀ f, HasDerivAt g (g1 f) f) (d1 : ∀ f, HasDerivAt g1 (g2 f) f) (c2 : Continuous g2)
    (h0 : De 2 g) (h1 : De 2 g1) (h2 : De 2 g2) : ∃ C, Nice C g g1 g2 := by
  obtain ⟨K0, k0, b0⟩ := h0.two
  obtain ⟨K1, k1, b1⟩ := h1.two
  obtain ⟨K2, k2, b2⟩ := h2.two
  have e : ∀ f : ℝ, 0 ≤ Real.exp (-|f|) := fun f => (Real.exp_pos _).le
  exact ⟨K0 + K1 + K2, by linarith, d0, d1, c2,
    fun f => (b0 0 (mem_univ _) f).trans (mul_le_mul_of_nonneg_right (by linarith) (e f)),
    fun f => (b1 0 (mem_univ _) f).trans (mul_le_mul_of_nonneg_right (by linarith) (e f)),
    fun f => (b2 0 (mem_univ _) f).trans (mul_le_mul_of_nonneg_right (by linarith) (e f))⟩

/-- 定理（中・主）：はじめの波束は C² 級で、2 階までの微分も e^{−|f|} で減る -/
theorem ga_nice (hε : 0 < ε) : ∃ C, Nice C (ga ε c P) (ga1 ε c P) (ga2 ε c P) :=
  Nice.of (ga_deriv c P hε.ne') (ga1_deriv c P hε.ne') (g2_cont c P).1 (g_de c P hε).1 (g1_de c P hε).1 (g2_de c P hε).1

theorem gb_nice (hε : 0 < ε) : ∃ C, Nice C (gb ε c P) (gb1 ε c P) (gb2 ε c P) :=
  Nice.of (gb_deriv c P hε.ne') (gb1_deriv c P hε.ne') (g2_cont c P).2 (g_de c P hε).2 (g1_de c P hε).2 (g2_de c P hε).2

end CFT.ModEnergy
