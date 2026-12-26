/-
  位相空間の密度での b̂ の積分を、ぼかした二点関数で書く（VI.8 の測度表示の道具）。

  φ_q(z) = F(z)g((z − q)/σ)、σ² = ε として
    ∫_q∫_y b(q, y)A_{φ_q}(y − v) = σⁿJv(v)（`qy_int`）
-/
import CFT.Foundations.HusimiGauss

namespace CFT.Husimi

open MeasureTheory Complex Function Module Set Metric
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {g : E → ℝ} {b : E × E → ℂ} {M L Y Q ε σ : ℝ} {F : E → ℂ}

/-- 窓を掛けた波動関数（定義） -/
noncomputable def ph (σ : ℝ) (g : E → ℝ) (F : E → ℂ) (q z : E) : ℂ := F z * (g (σ⁻¹ • (z - q)) : ℂ)

/-- 有界な連続関数の評価（定義） -/
structure Bd (g : E → ℝ) (F : E → ℂ) (G K : ℝ) : Prop where
  g : ∀ u, ‖g u‖ ≤ G
  F : ∀ z, ‖F z‖ ≤ K

theorem bd_exists (hg : Wd μ g) (hF : Cc F) : ∃ G K, Bd g F G K := by
  obtain ⟨G, h1⟩ := hg.cpt.exists_bound_of_continuous hg.c
  obtain ⟨K, h2⟩ := hF.s.exists_bound_of_continuous hF.c
  exact ⟨G, K, h1, h2⟩

theorem Cc.i1 (h : Cc F) : Integrable F μ := h.c.integrable_of_hasCompactSupport h.s

/-- 三重の核（定義） -/
noncomputable def T3 (ε σ : ℝ) (g : E → ℝ) (b : E × E → ℂ) (F : E → ℂ) (v y q z : E) : ℂ :=
  b (q, y + v) * (ph σ g F q (z + ε • y) * conj (ph σ g F q z))

theorem T3_cont (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) : Continuous fun p : ((E × E) × E) × E => T3 ε σ g b F p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have cg := hg.c
  have cb := hb.c
  have cF := hF.c
  have c1 : Continuous fun p : ((E × E) × E) × E => b (p.1.2, p.1.1.2 + p.1.1.1) := cb.comp (by fun_prop)
  have c2 : Continuous fun p : ((E × E) × E) × E => ph σ g F p.1.2 (p.2 + ε • p.1.1.2) :=
    (cF.comp (by fun_prop)).mul (continuous_ofReal.comp (cg.comp (by fun_prop)))
  have c3 : Continuous fun p : ((E × E) × E) × E => ph σ g F p.1.2 p.2 := (cF.comp (by fun_prop)).mul (continuous_ofReal.comp (cg.comp (by fun_prop)))
  exact c1.mul (c2.mul (continuous_conj.comp c3))

/-- q の球の指示関数で押さえる -/
theorem T3_bd (hb : Sb b M L Y) (hq : ∀ q y, Q < ‖q‖ → b (q, y) = 0) {G K : ℝ} (B : Bd g F G K) (v y q z : E) :
    ‖T3 ε σ g b F v y q z‖ ≤ (M * (K * G * G)) * ib Y (y + v) * (ib Q q * ‖F z‖) := by
  have G0 : 0 ≤ G := (norm_nonneg _).trans (B.g 0)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (B.F 0)
  have n1 := ib_nn (Y := Y) (y + v)
  have n2 := ib_nn (Y := Q) q
  by_cases h1 : ‖y + v‖ ≤ Y
  · by_cases h2 : ‖q‖ ≤ Q
    · rw [ib_mem h1, ib_mem h2, mul_one, one_mul]
      unfold T3 ph
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul, norm_mul, norm_real, norm_real]
      have t1 := mul_le_mul (B.F (z + ε • y)) (B.g (σ⁻¹ • (z + ε • y - q))) (norm_nonneg _) K0
      have t2 := mul_le_mul_of_nonneg_left (B.g (σ⁻¹ • (z - q))) (norm_nonneg (F z))
      have t3 := mul_le_mul t1 t2 (by positivity) (by positivity)
      have t4 := mul_le_mul (hb.bd (q, y + v)) t3 (by positivity) hb.M0
      linarith
    · unfold T3
      rw [hq _ _ (not_le.1 h2), zero_mul, norm_zero]
      have := hb.M0
      positivity
  · unfold T3
    rw [hb.s _ _ (not_le.1 h1), zero_mul, norm_zero]
    have := hb.M0
    positivity

/-- 補題（重）：y と v を止めて、q の積分を u に直す -/
theorem qz_int (hg : Wd μ g) (hb : Sb b M L Y) (hq : ∀ q y, Q < ‖q‖ → b (q, y) = 0) (hF : Cc F) (hσ : 0 < σ) (hε : ε = σ ^ 2) (v y : E) :
    ∫ q, ∫ z, T3 ε σ g b F v y q z ∂μ ∂μ = ((σ ^ finrank ℝ E : ℝ) : ℂ) * Cu μ ε σ g b F v y := by
  obtain ⟨G, K, B⟩ := bd_exists hg hF
  have ib0 : Integrable (ib Q : E → ℝ) μ := by simpa only [add_zero] using (ib_int (μ := μ) Q 0).1
  have cT : Continuous (uncurry fun q z : E => T3 ε σ g b F v y q z) := (T3_cont hg hb hF).comp (by fun_prop : Continuous fun p : E × E => (((v, y), p.1), p.2))
  have i1 : Integrable (uncurry fun q z : E => T3 ε σ g b F v y q z) (μ.prod μ) :=
    ((ib0.prod_mul (hF.i1 (μ := μ)).norm).const_mul ((M * (K * G * G)) * ib Y (y + v))).mono' cT.aestronglyMeasurable (Filter.Eventually.of_forall fun p => T3_bd hb hq B v y p.1 p.2)
  rw [integral_integral_swap i1]
  have sp : 0 < σ ^ finrank ℝ E := by positivity
  -- q = z − σu
  have e1 : ∀ z, ∫ q, T3 ε σ g b F v y q z ∂μ = ((σ ^ finrank ℝ E : ℝ) : ℂ) * ∫ u, ((g (u + σ • y) * g u : ℝ) : ℂ) * (b (z - σ • u, y + v) * (F (z + ε • y) * conj (F z))) ∂μ := fun z => by
    have a1 := integral_sub_left_eq_self (fun q => T3 ε σ g b F v y q z) μ z
    have a2 := Measure.integral_comp_smul μ (fun q => T3 ε σ g b F v y (z - q) z) σ
    rw [← a1]
    have a4 : ∫ q, T3 ε σ g b F v y (z - q) z ∂μ = ((σ ^ finrank ℝ E : ℝ) : ℂ) * ∫ u, T3 ε σ g b F v y (z - σ • u) z ∂μ := by
      rw [a2, _root_.abs_of_pos (inv_pos.2 sp), real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ sp.ne', ofReal_one, one_mul]
    rw [a4]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show T3 ε σ g b F v y (z - σ • u) z = _
    unfold T3 ph
    have s1 : σ⁻¹ • (z + ε • y - (z - σ • u)) = u + σ • y := by
      rw [show z + ε • y - (z - σ • u) = σ • u + ε • y by abel, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, hε]
      congr 2
      field_simp
      ring
    have s2 : σ⁻¹ • (z - (z - σ • u)) = u := by rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    rw [s1, s2, map_mul, conj_ofReal]
    push_cast
    ring
  simp only [e1]
  rw [integral_mul_left]
  congr 1
  have cb := hb.c
  have cF := hF.c
  have cg := hg.c
  have ig : Integrable g μ := cg.integrable_of_hasCompactSupport hg.cpt
  have G0 : 0 ≤ G := (norm_nonneg _).trans (B.g 0)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (B.F 0)
  have c1 : Continuous fun p : E × E => b (p.1 - σ • p.2, y + v) := cb.comp (by fun_prop)
  have c2 : Continuous fun p : E × E => ((g (p.2 + σ • y) * g p.2 : ℝ) : ℂ) := continuous_ofReal.comp ((cg.comp (by fun_prop)).mul (cg.comp continuous_snd))
  have c3 : Continuous fun p : E × E => F (p.1 + ε • y) * conj (F p.1) := (cF.comp (by fun_prop)).mul (continuous_conj.comp (cF.comp continuous_fst))
  have i2 : Integrable (uncurry fun z u : E => ((g (u + σ • y) * g u : ℝ) : ℂ) * (b (z - σ • u, y + v) * (F (z + ε • y) * conj (F z)))) (μ.prod μ) := by
    refine (((hF.i1 (μ := μ)).norm.prod_mul ig.norm).const_mul (G * M * K)).mono' (c2.mul (c1.mul c3)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    show ‖((g (p.2 + σ • y) * g p.2 : ℝ) : ℂ) * (b (p.1 - σ • p.2, y + v) * (F (p.1 + ε • y) * conj (F p.1)))‖ ≤ G * M * K * (‖F p.1‖ * ‖g p.2‖)
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_real, norm_mul]
    have t1 := mul_le_mul (hb.bd (p.1 - σ • p.2, y + v)) (mul_le_mul_of_nonneg_right (B.F (p.1 + ε • y)) (norm_nonneg (F p.1))) (by positivity) hb.M0
    have t2 := mul_le_mul (mul_le_mul_of_nonneg_right (B.g (p.2 + σ • y)) (norm_nonneg (g p.2))) t1 (by positivity) (by positivity)
    linarith
  rw [integral_integral_swap i2]
  unfold Cu Cz
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact integral_mul_left _ _

/-- 定理（重・主） -/
theorem qy_int (hg : Wd μ g) (hb : Sb b M L Y) (hq : ∀ q y, Q < ‖q‖ → b (q, y) = 0) (hF : Cc F) (hσ : 0 < σ) (hε : ε = σ ^ 2) (v : E) :
    ∫ q, ∫ y, b (q, y) * Ac μ ε (ph σ g F q) (y - v) ∂μ ∂μ = ((σ ^ finrank ℝ E : ℝ) : ℂ) * Jv μ ε σ g b F v := by
  obtain ⟨G, K, B⟩ := bd_exists hg hF
  have e1 : ∀ q, ∫ y, b (q, y) * Ac μ ε (ph σ g F q) (y - v) ∂μ = ∫ y, ∫ z, T3 ε σ g b F v y q z ∂μ ∂μ := fun q => by
    rw [← integral_add_right_eq_self (fun y => b (q, y) * Ac μ ε (ph σ g F q) (y - v)) v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show b (q, y + v) * Ac μ ε (ph σ g F q) (y + v - v) = _
    rw [add_sub_cancel_right]
    unfold Ac
    rw [← integral_mul_left]
    rfl
  simp only [e1]
  have m1 : StronglyMeasurable (uncurry fun q y : E => ∫ z, T3 ε σ g b F v y q z ∂μ) := by
    have c : Continuous fun p : (E × E) × E => T3 ε σ g b F v p.1.2 p.1.1 p.2 := (T3_cont hg hb hF).comp (by fun_prop : Continuous fun p : (E × E) × E => (((v, p.1.2), p.1.1), p.2))
    exact c.stronglyMeasurable.integral_prod_right (f := fun (p : E × E) (z : E) => T3 ε σ g b F v p.2 p.1 z)
  have ib0 : Integrable (ib Q : E → ℝ) μ := by simpa only [add_zero] using (ib_int (μ := μ) Q 0).1
  have i1 : Integrable (uncurry fun q y : E => ∫ z, T3 ε σ g b F v y q z ∂μ) (μ.prod μ) := by
    refine ((ib0.prod_mul (ib_int (μ := μ) Y v).1).const_mul (M * (K * G * G) * ∫ z, ‖F z‖ ∂μ)).mono' m1.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    refine (norm_integral_le_of_norm_le ((hF.i1 (μ := μ)).norm.const_mul (M * (K * G * G) * ib Y (p.2 + v) * ib Q p.1)) (Filter.Eventually.of_forall fun z => ?_)).trans (le_of_eq ?_)
    · refine (T3_bd hb hq B v p.2 p.1 z).trans (le_of_eq ?_)
      ring
    · rw [integral_mul_left]; ring
  rw [integral_integral_swap i1]
  simp only [qz_int hg hb hq hF hσ hε v]
  exact integral_mul_left _ _

end CFT.Husimi
