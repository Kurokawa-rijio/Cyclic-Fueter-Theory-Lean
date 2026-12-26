/-
  ぼかした二点関数と、もとの二点関数の差（積分した形、VI.8 の測度表示の道具）。

  m = μ(半径 Y の球)、N = ‖F‖² として
  （1）‖Jv(v) − Jv(0)‖ ≤ 2mL‖v‖N（`J_diff`）
  （2）‖Jv(0) − ∫Wy‖ ≤ m(L(σ + εY) + Mω)N（`J_zero`）。ω は |∫g(u + σy)g(u)du − 1| の上限
-/
import CFT.Foundations.HusimiSmear

namespace CFT.Husimi

open MeasureTheory Complex Function Module Set Metric
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {g : E → ℝ} {b : E × E → ℂ} {M L Y ε σ : ℝ} {F : E → ℂ}

/-- 球の体積（定義） -/
noncomputable def mb (μ : Measure E) (Y : ℝ) : ℝ := (μ (closedBall 0 Y)).toReal
/-- F の大きさ（定義） -/
noncomputable def NF (μ : Measure E) (F : E → ℂ) : ℝ := ∫ z, ‖F z‖ ^ 2 ∂μ

theorem NF_nn (F : E → ℂ) : 0 ≤ NF μ F := integral_nonneg fun z => sq_nonneg _

/-- 球の指示関数（定義） -/
noncomputable def ib (Y : ℝ) (y : E) : ℝ := (closedBall (0 : E) Y).indicator (fun _ => (1 : ℝ)) y

theorem ib_int (Y : ℝ) (v : E) : Integrable (fun y => ib Y (y + v)) μ ∧ ∫ y, ib Y (y + v) ∂μ = mb μ Y := by
  have i : Integrable (ib Y : E → ℝ) μ := (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const.2 (Or.inr (isCompact_closedBall _ _).measure_lt_top))
  refine ⟨i.comp_add_right v, ?_⟩
  rw [integral_add_right_eq_self (fun y => ib Y y)]
  unfold ib mb
  rw [integral_indicator measurableSet_closedBall, integral_const, smul_eq_mul, mul_one, Measure.restrict_apply_univ]

theorem ib_mem {y : E} (h : ‖y‖ ≤ Y) : ib Y y = 1 := indicator_of_mem (mem_closedBall_zero_iff.2 h) _
theorem ib_nmem {y : E} (h : Y < ‖y‖) : ib Y y = 0 := indicator_of_not_mem (fun hh => absurd (mem_closedBall_zero_iff.1 hh) (not_le.2 h)) _
theorem ib_nn (y : E) : 0 ≤ ib Y y := indicator_nonneg (fun _ _ => zero_le_one) _

section meas
theorem Cz_meas (hb : Sb b M L Y) (hF : Cc F) (v : E) : StronglyMeasurable fun p : E × E => Cz μ ε σ b F v p.1 p.2 := by
  have c0 := hb.c
  have c1 := hF.c
  have c2 : Continuous fun q : (E × E) × E => b (q.2 - σ • q.1.2, q.1.1 + v) := c0.comp (by fun_prop)
  have c3 : Continuous fun q : (E × E) × E => F (q.2 + ε • q.1.1) := c1.comp (by fun_prop)
  have c4 : Continuous fun q : (E × E) × E => conj (F q.2) := continuous_conj.comp (c1.comp continuous_snd)
  exact (c2.mul (c3.mul c4)).stronglyMeasurable.integral_prod_right (f := fun (p : E × E) (z : E) => b (z - σ • p.2, p.1 + v) * (F (z + ε • p.1) * conj (F z)))

theorem Cu_meas (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (v : E) : StronglyMeasurable (Cu μ ε σ g b F v) := by
  have c0 := hg.c
  have c2 : Continuous fun p : E × E => ((g (p.2 + σ • p.1) * g p.2 : ℝ) : ℂ) := continuous_ofReal.comp ((c0.comp (by fun_prop)).mul (c0.comp continuous_snd))
  exact (c2.stronglyMeasurable.mul (Cz_meas hb hF v)).integral_prod_right (f := fun (y u : E) => ((g (u + σ • y) * g u : ℝ) : ℂ) * Cz μ ε σ b F v y u)

theorem Wy_meas (hb : Sb b M L Y) (hF : Cc F) : StronglyMeasurable (Wy μ ε b F) := by
  have c0 := hb.c
  have c1 := hF.c
  have c2 : Continuous fun q : E × E => b (q.2 + (ε / 2) • q.1, q.1) := c0.comp (by fun_prop)
  have c3 : Continuous fun q : E × E => F (q.2 + ε • q.1) := c1.comp (by fun_prop)
  have c4 : Continuous fun q : E × E => conj (F q.2) := continuous_conj.comp (c1.comp continuous_snd)
  exact (c2.mul (c3.mul c4)).stronglyMeasurable.integral_prod_right (f := fun (y z : E) => b (z + (ε / 2) • y, y) * (F (z + ε • y) * conj (F z)))
end meas

theorem Cu_int (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (v y : E) : Integrable (fun u => ((g (u + σ • y) * g u : ℝ) : ℂ) * Cz μ ε σ b F v y u) μ := by
  have m1 : StronglyMeasurable fun u => Cz μ ε σ b F v y u := (Cz_meas hb hF v).comp_measurable measurable_prod_mk_left
  have i1 : Integrable (fun u => ((g (u + σ • y) * g u : ℝ) : ℂ)) μ := (hg.corr (σ • y)).1.ofReal
  have := i1.bdd_mul m1.aestronglyMeasurable ⟨_, fun u => Cz_bd hb hF v y u⟩
  exact this.congr (Filter.Eventually.of_forall fun u => mul_comm _ _)

/-- 補題（中）：u の重みは 1 以下 -/
theorem w_le (hg : Wd μ g) (a : E) {H : E → ℂ} {K : ℝ} (K0 : 0 ≤ K) (h : ∀ u, ‖u‖ ≤ 1 → ‖H u‖ ≤ K) : ‖∫ u, ((g (u + a) * g u : ℝ) : ℂ) * H u ∂μ‖ ≤ K := by
  obtain ⟨i, b1⟩ := hg.corr a
  refine (norm_integral_le_of_norm_le (i.const_mul K) (Filter.Eventually.of_forall fun u => ?_)).trans ?_
  · have w0 : 0 ≤ g (u + a) * g u := mul_nonneg (hg.nn _) (hg.nn _)
    rw [norm_mul, norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg w0, mul_comm]
    rcases le_or_lt ‖u‖ 1 with hu | hu
    · exact mul_le_mul_of_nonneg_right (h u hu) w0
    · rw [hg.s u hu, mul_zero, mul_zero, mul_zero]
  · rw [integral_mul_left]
    exact mul_le_of_le_one_right K0 b1

theorem Cu_bd (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (v y : E) : ‖Cu μ ε σ g b F v y‖ ≤ M * NF μ F * ib Y (y + v) := by
  rcases le_or_lt ‖y + v‖ Y with h | h
  · rw [ib_mem h, mul_one]
    exact w_le hg _ (mul_nonneg hb.M0 (NF_nn F)) fun u _ => Cz_bd hb hF v y u
  · unfold Cu
    simp only [Cz_zero hb h, mul_zero, integral_zero, norm_zero]
    rw [ib_nmem h, mul_zero]

theorem Cu_iy (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (v : E) : Integrable (Cu μ ε σ g b F v) μ :=
  ((ib_int Y v).1.const_mul _).mono' (Cu_meas hg hb hF v).aestronglyMeasurable (Filter.Eventually.of_forall fun y => Cu_bd hg hb hF v y)

theorem Jv_bd (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (v : E) : ‖Jv μ ε σ g b F v‖ ≤ M * NF μ F * mb μ Y := by
  refine (norm_integral_le_of_norm_le ((ib_int Y v).1.const_mul _) (Filter.Eventually.of_forall fun y => Cu_bd hg hb hF v y)).trans (le_of_eq ?_)
  rw [integral_mul_left, (ib_int Y v).2]

/-- 定理（重・主） -/
theorem J_diff (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (v : E) : ‖Jv μ ε σ g b F v - Jv μ ε σ g b F 0‖ ≤ 2 * mb μ Y * L * NF μ F * ‖v‖ := by
  have K0 : 0 ≤ L * ‖v‖ * NF μ F := mul_nonneg (mul_nonneg hb.L0 (norm_nonneg _)) (NF_nn F)
  unfold Jv
  rw [← integral_sub (Cu_iy hg hb hF v) (Cu_iy hg hb hF 0)]
  have iB := (((ib_int (μ := μ) Y v).1).add ((ib_int (μ := μ) Y 0).1)).const_mul (L * ‖v‖ * NF μ F)
  refine (norm_integral_le_of_norm_le iB (Filter.Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · show ‖Cu μ ε σ g b F v y - Cu μ ε σ g b F 0 y‖ ≤ L * ‖v‖ * NF μ F * (ib Y (y + v) + ib Y (y + 0))
    have n1 := ib_nn (Y := Y) (y + v)
    have n2 := ib_nn (Y := Y) (y + 0)
    by_cases h : ‖y + v‖ ≤ Y ∨ ‖y + 0‖ ≤ Y
    · have ge : 1 ≤ ib Y (y + v) + ib Y (y + 0) := by
        rcases h with h | h
        · rw [ib_mem h]; linarith
        · rw [ib_mem h]; linarith
      refine le_trans ?_ (le_mul_of_one_le_right K0 ge)
      unfold Cu
      rw [← integral_sub (Cu_int hg hb hF v y) (Cu_int hg hb hF 0 y)]
      have e : ∀ u, ((g (u + σ • y) * g u : ℝ) : ℂ) * Cz μ ε σ b F v y u - ((g (u + σ • y) * g u : ℝ) : ℂ) * Cz μ ε σ b F 0 y u
          = ((g (u + σ • y) * g u : ℝ) : ℂ) * (Cz μ ε σ b F v y u - Cz μ ε σ b F 0 y u) := fun u => by ring
      simp only [e]
      exact w_le hg _ K0 fun u _ => Cz_diff hb hF v y u
    · push_neg at h
      have z1 : Cu μ ε σ g b F v y = 0 := by unfold Cu; simp only [Cz_zero hb h.1, mul_zero, integral_zero]
      have z2 : Cu μ ε σ g b F 0 y = 0 := by unfold Cu; simp only [Cz_zero hb h.2, mul_zero, integral_zero]
      rw [z1, z2, sub_zero, norm_zero]
      exact mul_nonneg K0 (add_nonneg n1 n2)
  · rw [integral_mul_left, integral_add' (ib_int Y v).1 (ib_int Y 0).1, (ib_int Y v).2, (ib_int Y 0).2]
    ring

theorem Wy_bd (hb : Sb b M L Y) (hF : Cc F) (y : E) : ‖Wy μ ε b F y‖ ≤ M * NF μ F := (hF.corr (hb.c.comp (by fun_prop)) (fun _ => hb.bd _) _).2

theorem Wy_zero (hb : Sb b M L Y) {y : E} (h : Y < ‖y‖) : Wy μ ε b F y = 0 := by
  unfold Wy
  simp only [hb.s _ _ h, zero_mul, integral_zero]

theorem Wy_iy (hb : Sb b M L Y) (hF : Cc F) : Integrable (Wy μ ε b F) μ := by
  have i := (ib_int (μ := μ) Y 0).1.const_mul (M * NF μ F)
  refine i.mono' (Wy_meas hb hF).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  show _ ≤ M * NF μ F * ib Y (y + 0)
  rw [add_zero]
  rcases le_or_lt ‖y‖ Y with h | h
  · rw [ib_mem h, mul_one]; exact Wy_bd hb hF y
  · rw [Wy_zero hb h, norm_zero, ib_nmem h, mul_zero]

/-- 定理（重・主） -/
theorem J_zero (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) {ω : ℝ} (hω : ∀ y : E, ‖y‖ ≤ Y → |(∫ u, g (u + σ • y) * g u ∂μ) - 1| ≤ ω) :
    ‖Jv μ ε σ g b F 0 - ∫ y, Wy μ ε b F y ∂μ‖ ≤ mb μ Y * (L * (σ + ε * Y) + M * ω) * NF μ F := by
  have N0 := NF_nn (μ := μ) F
  have K0 : 0 ≤ L * (σ + ε * Y) * NF μ F := mul_nonneg (mul_nonneg hb.L0 (add_nonneg hσ (mul_nonneg hε hb.Y0))) N0
  unfold Jv
  rw [← integral_sub (Cu_iy hg hb hF 0) (Wy_iy hb hF)]
  have iB := (ib_int (μ := μ) Y 0).1.const_mul ((L * (σ + ε * Y) + M * ω) * NF μ F)
  refine (norm_integral_le_of_norm_le iB (Filter.Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
  · show ‖Cu μ ε σ g b F 0 y - Wy μ ε b F y‖ ≤ (L * (σ + ε * Y) + M * ω) * NF μ F * ib Y (y + 0)
    rcases le_or_lt ‖y‖ Y with h | h
    · rw [add_zero, ib_mem h, mul_one]
      have i1 := Cu_int (ε := ε) (σ := σ) hg hb hF 0 y
      have i2 : Integrable (fun u => ((g (u + σ • y) * g u : ℝ) : ℂ) * Wy μ ε b F y) μ := (hg.corr (σ • y)).1.ofReal.mul_const _
      have e : Cu μ ε σ g b F 0 y - Wy μ ε b F y = (∫ u, ((g (u + σ • y) * g u : ℝ) : ℂ) * (Cz μ ε σ b F 0 y u - Wy μ ε b F y) ∂μ)
          + (((∫ u, g (u + σ • y) * g u ∂μ) - 1 : ℝ) : ℂ) * Wy μ ε b F y := by
        have e1 : ∀ u, ((g (u + σ • y) * g u : ℝ) : ℂ) * (Cz μ ε σ b F 0 y u - Wy μ ε b F y)
            = ((g (u + σ • y) * g u : ℝ) : ℂ) * Cz μ ε σ b F 0 y u - ((g (u + σ • y) * g u : ℝ) : ℂ) * Wy μ ε b F y := fun u => by ring
        have e2 : ∫ u, ((g (u + σ • y) * g u : ℝ) : ℂ) ∂μ = ((∫ u, g (u + σ • y) * g u ∂μ : ℝ) : ℂ) := integral_ofReal
        simp only [e1]
        rw [integral_sub i1 i2, integral_mul_right, e2]
        unfold Cu
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have t1 := w_le hg (σ • y) K0 (H := fun u => Cz μ ε σ b F 0 y u - Wy μ ε b F y) fun u hu => Cz_W hb hF hσ hε h hu
      have t2 : ‖(((∫ u, g (u + σ • y) * g u ∂μ) - 1 : ℝ) : ℂ) * Wy μ ε b F y‖ ≤ ω * (M * NF μ F) := by
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hω y h) (Wy_bd hb hF y) (norm_nonneg _) ((abs_nonneg _).trans (hω y h))
      linarith
    · have z1 : Cu μ ε σ g b F 0 y = 0 := by unfold Cu; simp only [Cz_zero hb (show Y < ‖y + 0‖ by rwa [add_zero]), mul_zero, integral_zero]
      rw [z1, Wy_zero hb h, sub_zero, norm_zero, add_zero, ib_nmem h, mul_zero]
  · rw [integral_mul_left, (ib_int Y 0).2]
    ring

end CFT.Husimi
