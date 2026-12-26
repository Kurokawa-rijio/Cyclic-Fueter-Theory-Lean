/-
  ぼかしの Gauss 関数と窓の具体形（VI.8 の測度表示の道具）。

  （1）∫G_s‖v‖ = √s·(∫G_1‖w‖/∫G_1)·∫G_s（`gs_ratio`）
  （2）窓 g(u) = κmax(0, 1 − ‖u‖)、∫g² = 1（`wd_exists`）。|∫g(u + a)g(u)du − 1| ≤ Cw‖a‖
  （3）まとめ：‖∫G_s·Jv − (∫G_s)∫Wy‖ ≤ (∫G_s)·Cs·√ε·‖F‖²（`smear_est`、s = ε、σ = √ε、ε ≤ 1）
-/
import CFT.Foundations.HusimiDiff

namespace CFT.Husimi

open MeasureTheory Complex Function Module Set Metric
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem Gs_cont (s : ℝ) : Continuous (Gs s : E → ℝ) := by unfold Gs; have := (Te E).continuous; fun_prop
theorem Gs_pos (s : ℝ) (v : E) : 0 < Gs s v := Real.exp_pos _

/-- 補題（中）：伸縮 -/
theorem Gs_scale {s : ℝ} (hs : 0 < s) (w : E) : Gs s (√s • w) = Gs 1 w := by
  unfold Gs
  rw [_root_.map_smul, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs.le]
  congr 1
  field_simp
  ring

/-- 補題（中）：‖v‖G_s は可積分 -/
theorem GsN_int {s : ℝ} (hs : 0 < s) : Integrable (fun v : E => Gs s v * ‖v‖) μ := by
  obtain ⟨K, K0, hK⟩ := (Te E).symm.toContinuousLinearMap.bound
  have i := (Gs_int (E := E) (μ := μ) (by positivity : 0 < 2 * s)).const_mul (K * (2 * √s + 2))
  refine i.mono' ((Gs_cont s).mul continuous_norm).aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have h1 : ‖v‖ ≤ K * ‖Te E v‖ := by simpa using hK (Te E v)
  set x := ‖Te E v‖
  have x0 : 0 ≤ x := norm_nonneg _
  have r0 := Real.sqrt_pos.2 hs
  have r2 := Real.sq_sqrt hs.le
  have h2 : x ≤ (2 * √s + 2) * Real.exp (x ^ 2 / (4 * (2 * s))) := by
    have e1 := Real.add_one_le_exp (x ^ 2 / (4 * (2 * s)))
    have e2 : 0 ≤ x ^ 2 / (4 * (2 * s)) := by positivity
    have e3 : x ≤ 2 * √s * (x ^ 2 / (4 * (2 * s)) + 1) := by
      have key : ∀ r : ℝ, 0 < r → x ≤ 2 * r * (x ^ 2 / (4 * (2 * r ^ 2)) + 1) := fun r hr => by
        have : 2 * r * (x ^ 2 / (4 * (2 * r ^ 2)) + 1) - x = ((x - 2 * r) ^ 2 + 4 * r ^ 2) / (4 * r) := by
          field_simp
          ring
        have h4 : 0 ≤ ((x - 2 * r) ^ 2 + 4 * r ^ 2) / (4 * r) := by positivity
        linarith
      have := key √s r0
      rwa [r2] at this
    have e4 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * √s)
    nlinarith
  have h3 : Gs s v * Real.exp (x ^ 2 / (4 * (2 * s))) = Gs (2 * s) v := by
    unfold Gs
    rw [← Real.exp_add]
    congr 1
    show -(x ^ 2 / (4 * s)) + x ^ 2 / (4 * (2 * s)) = -(x ^ 2 / (4 * (2 * s)))
    field_simp
    ring
  rw [Real.norm_eq_abs, _root_.abs_of_nonneg (mul_nonneg (Gs_pos s v).le (norm_nonneg _)), ← h3]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 K0.le)) (Gs_pos s v).le
  linarith

/-- G_s の積分（定義） -/
noncomputable def Zs (μ : Measure E) (s : ℝ) : ℝ := ∫ v, Gs s v ∂μ
/-- 比（定義） -/
noncomputable def R1 (μ : Measure E) : ℝ := (∫ v, Gs 1 v * ‖v‖ ∂μ) / Zs μ 1

theorem Zs_pos {s : ℝ} (hs : 0 < s) : 0 < Zs μ s :=
  (integral_pos_iff_support_of_nonneg (fun v => (Gs_pos s v).le) (Gs_int hs)).2 (by
    have : support (Gs s : E → ℝ) = univ := eq_univ_of_forall fun v => (Gs_pos s v).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 (NeZero.ne μ))

theorem R1_nn : 0 ≤ R1 μ := div_nonneg (integral_nonneg fun v => mul_nonneg (Gs_pos 1 v).le (norm_nonneg _)) (Zs_pos one_pos).le

/-- 定理（中・主） -/
theorem gs_ratio {s : ℝ} (hs : 0 < s) : ∫ v, Gs s v * ‖v‖ ∂μ = √s * R1 μ * Zs μ s := by
  have r0 := Real.sqrt_pos.2 hs
  have a1 := Measure.integral_comp_smul μ (fun v : E => Gs s v * ‖v‖) √s
  have a2 := Measure.integral_comp_smul μ (fun v : E => Gs s v) √s
  simp only [Gs_scale hs, norm_smul, Real.norm_of_nonneg r0.le, smul_eq_mul] at a1 a2
  have c0 : 0 < |((√s ^ finrank ℝ E)⁻¹ : ℝ)| := by positivity
  have b1 : ∫ w, Gs 1 w * (√s * ‖w‖) ∂μ = √s * ∫ w, Gs 1 w * ‖w‖ ∂μ := by
    rw [← integral_mul_left]; exact integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
  rw [b1] at a1
  have z1 := Zs_pos (μ := μ) one_pos
  unfold R1
  have e2 : Zs μ 1 = |((√s ^ finrank ℝ E)⁻¹ : ℝ)| * Zs μ s := a2
  rw [← mul_div_assoc, a1, div_mul_eq_mul_div, eq_div_iff z1.ne', e2]
  ring

/-- 窓の Lipschitz 定数つきの形（定義） -/
structure WL (μ : Measure E) (g : E → ℝ) (Cw : ℝ) extends Wd μ g : Prop where
  Cw0 : 0 ≤ Cw
  om : ∀ a : E, |(∫ u, g (u + a) * g u ∂μ) - 1| ≤ Cw * ‖a‖

/-- 定理（中・主）：窓の存在 -/
theorem wd_exists (μ : Measure E) [μ.IsAddHaarMeasure] : ∃ (g : E → ℝ) (Cw : ℝ), WL μ g Cw := by
  set g0 : E → ℝ := fun u => max (1 - ‖u‖) 0 with hg0
  have c0 : Continuous g0 := (continuous_const.sub continuous_norm).max continuous_const
  have s0 : ∀ u, 1 < ‖u‖ → g0 u = 0 := fun u hu => max_eq_right (by linarith)
  have cs : HasCompactSupport g0 := HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun u hu => s0 u (by rw [mem_closedBall_zero_iff] at hu; exact not_le.1 hu)
  have n0 : ∀ u, 0 ≤ g0 u := fun u => le_max_right _ _
  have i2 : Integrable (fun u => g0 u ^ 2) μ := (c0.pow 2).integrable_of_hasCompactSupport (cs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have p : 0 < ∫ u, g0 u ^ 2 ∂μ := by
    refine (integral_pos_iff_support_of_nonneg (fun u => sq_nonneg _) i2).2 ?_
    refine lt_of_lt_of_le (measure_ball_pos μ (0 : E) one_pos) (measure_mono fun u hu => ?_)
    have : 0 < g0 u := lt_max_of_lt_left (by have := mem_ball_zero_iff.1 hu; linarith)
    exact (pow_pos this 2).ne'
  set I := ∫ u, g0 u ^ 2 ∂μ
  set k := 1 / √I
  have k0 : 0 < k := by positivity
  have k2 : k ^ 2 * I = 1 := by
    have : k ^ 2 = 1 / I := by rw [div_pow, one_pow, Real.sq_sqrt p.le]
    rw [this, one_div_mul_cancel p.ne']
  have wd : Wd μ fun u => k * g0 u := by
    refine ⟨continuous_const.mul c0, fun u => mul_nonneg k0.le (n0 u), fun u hu => by rw [s0 u hu, mul_zero], ?_⟩
    simp only [mul_pow]
    rw [integral_mul_left, k2]
  have i1 : Integrable (fun u => k * g0 u) μ := wd.c.integrable_of_hasCompactSupport wd.cpt
  have ig : 0 ≤ ∫ u, k * g0 u ∂μ := integral_nonneg fun u => wd.nn u
  refine ⟨_, k * ∫ u, k * g0 u ∂μ, wd, mul_nonneg k0.le ig, fun a => ?_⟩
  have lip : ∀ u, |k * g0 (u + a) - k * g0 u| ≤ k * ‖a‖ := fun u => by
    rw [← mul_sub, abs_mul, _root_.abs_of_pos k0]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) k0.le
    rw [show 1 - ‖u + a‖ - (1 - ‖u‖) = ‖u‖ - ‖u + a‖ by ring, abs_sub_comm]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [add_sub_cancel_left]
  rw [← wd.one, ← integral_sub (wd.corr a).1 wd.i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i1.const_mul (k * ‖a‖)) (Filter.Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
  · rw [show k * g0 (u + a) * (k * g0 u) - (k * g0 u) ^ 2 = (k * g0 (u + a) - k * g0 u) * (k * g0 u) by ring, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (wd.nn u)]
    exact mul_le_mul_of_nonneg_right (lip u) (wd.nn u)
  · rw [integral_mul_left]; ring

variable {g : E → ℝ} {b : E × E → ℂ} {M L Y ε Cw : ℝ} {F : E → ℂ}

/-- 誤差の定数（定義） -/
noncomputable def Cs (μ : Measure E) (M L Y Cw : ℝ) : ℝ := 2 * mb μ Y * L * R1 μ + mb μ Y * (L * (1 + Y) + M * (Cw * Y))

theorem Jv_meas (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) {σ : ℝ} : StronglyMeasurable (Jv μ ε σ g b F) := by
  have cg := hg.c
  have cb := hb.c
  have cF := hF.c
  have c2 : Continuous fun q : ((E × E) × E) × E => b (q.2 - σ • q.1.2, q.1.1.2 + q.1.1.1) := cb.comp (by fun_prop)
  have c3 : Continuous fun q : ((E × E) × E) × E => F (q.2 + ε • q.1.1.2) := cF.comp (by fun_prop)
  have c4 : Continuous fun q : ((E × E) × E) × E => conj (F q.2) := continuous_conj.comp (cF.comp continuous_snd)
  have m1 : StronglyMeasurable fun p : (E × E) × E => Cz μ ε σ b F p.1.1 p.1.2 p.2 :=
    (c2.mul (c3.mul c4)).stronglyMeasurable.integral_prod_right (f := fun (p : (E × E) × E) (z : E) => b (z - σ • p.2, p.1.2 + p.1.1) * (F (z + ε • p.1.2) * conj (F z)))
  have c5 : Continuous fun p : (E × E) × E => ((g (p.2 + σ • p.1.2) * g p.2 : ℝ) : ℂ) := continuous_ofReal.comp ((cg.comp (by fun_prop)).mul (cg.comp continuous_snd))
  have m2 : StronglyMeasurable fun p : E × E => Cu μ ε σ g b F p.1 p.2 :=
    (c5.stronglyMeasurable.mul m1).integral_prod_right (f := fun (p : E × E) (u : E) => ((g (u + σ • p.2) * g u : ℝ) : ℂ) * Cz μ ε σ b F p.1 p.2 u)
  exact m2.integral_prod_right (f := fun (v y : E) => Cu μ ε σ g b F v y)

/-- 定理（重・主） -/
theorem smear_est (hg : WL μ g Cw) (hb : Sb b M L Y) (hF : Cc F) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ‖(∫ v, (Gs ε v : ℂ) * Jv μ ε √ε g b F v ∂μ) - (Zs μ ε : ℂ) * ∫ y, Wy μ ε b F y ∂μ‖ ≤ Zs μ ε * (Cs μ M L Y Cw * √ε * NF μ F) := by
  have r0 := Real.sqrt_nonneg ε
  have r1 : √ε ≤ 1 := Real.sqrt_le_one.2 h1
  have N0 := NF_nn (μ := μ) F
  have m0 : 0 ≤ mb μ Y := ENNReal.toReal_nonneg
  have eε : ε ≤ √ε := by nlinarith [Real.sq_sqrt hε.le]
  set W := ∫ y, Wy μ ε b F y ∂μ
  have iG := Gs_int (E := E) (μ := μ) hε
  have i1 : Integrable (fun v => (Gs ε v : ℂ) * Jv μ ε √ε g b F v) μ :=
    ((iG.ofReal (𝕜 := ℂ)).bdd_mul (Jv_meas hg.toWd hb hF).aestronglyMeasurable ⟨_, fun v => Jv_bd hg.toWd hb hF v⟩).congr (Filter.Eventually.of_forall fun v => mul_comm _ _)
  have i2 : Integrable (fun v => (Gs ε v : ℂ) * W) μ := (iG.ofReal (𝕜 := ℂ)).mul_const W
  have e2 : (Zs μ ε : ℂ) * W = ∫ v, (Gs ε v : ℂ) * W ∂μ := by
    rw [integral_mul_right]
    congr 1
    exact integral_ofReal.symm
  rw [e2, ← integral_sub i1 i2]
  set c1 := 2 * mb μ Y * L * NF μ F
  set c2 := mb μ Y * (L * (√ε + ε * Y) + M * (Cw * (√ε * Y))) * NF μ F
  have iB : Integrable (fun v => c1 * (Gs ε v * ‖v‖) + c2 * Gs ε v) μ := ((GsN_int hε).const_mul c1).add (iG.const_mul c2)
  refine (norm_integral_le_of_norm_le iB (Filter.Eventually.of_forall fun v => ?_)).trans ?_
  · rw [← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (Gs_pos ε v).le]
    have d1 := J_diff (ε := ε) (σ := √ε) hg.toWd hb hF v
    have d2 := J_zero (ε := ε) hg.toWd hb hF r0 hε.le (ω := Cw * (√ε * Y)) fun y hy => (hg.om _).trans (mul_le_mul_of_nonneg_left (by
      rw [norm_smul, Real.norm_of_nonneg r0]; exact mul_le_mul_of_nonneg_left hy r0) hg.Cw0)
    have d3 := (norm_sub_le_norm_sub_add_norm_sub (Jv μ ε √ε g b F v) (Jv μ ε √ε g b F 0) W).trans (add_le_add d1 d2)
    have := mul_le_mul_of_nonneg_left d3 (Gs_pos ε v).le
    refine this.trans (le_of_eq ?_)
    ring
  · rw [integral_add ((GsN_int hε).const_mul c1) (iG.const_mul c2), integral_mul_left, integral_mul_left, gs_ratio hε]
    show 2 * mb μ Y * L * NF μ F * (√ε * R1 μ * Zs μ ε) + c2 * Zs μ ε ≤ _
    have z0 := (Zs_pos (μ := μ) hε).le
    have k : c2 ≤ mb μ Y * (L * (1 + Y) + M * (Cw * Y)) * √ε * NF μ F := by
      have q1 : ε * Y ≤ √ε * Y := mul_le_mul_of_nonneg_right eε hb.Y0
      have q2 := mul_le_mul_of_nonneg_left q1 hb.L0
      have q3 : L * (√ε + ε * Y) + M * (Cw * (√ε * Y)) ≤ (L * (1 + Y) + M * (Cw * Y)) * √ε := by linarith
      have q4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q3 m0) N0
      refine q4.trans (le_of_eq ?_)
      ring
    have k2 := mul_le_mul_of_nonneg_right k z0
    unfold Cs
    linarith

end CFT.Husimi
