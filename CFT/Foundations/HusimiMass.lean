/-
  位相空間の密度の全質量と局所性（VI.8 の測度表示の道具）。

  （1）∫∫dens dq dP ≤ ‖F‖²（`mass_le`）
  （2）dens(q, ·) は、F の、q を中心とする半径 √ε の球の上の値だけで決まる（`dens_local`）
  （3）F が可測なら dens は (q, P) について可測（`dens_meas`）
-/
import CFT.Foundations.HusimiDensity

namespace CFT.Husimi

open MeasureTheory Complex Function Module Set Metric
open scoped ComplexConjugate ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {g : E → ℝ} {ε : ℝ} {F F' : E → ℂ}

attribute [local irreducible] ex

theorem dens_nn (hε : 0 < ε) (q : E) (P : Vn E) : 0 ≤ dens μ ε g F q P := mul_nonneg (inv_pos.2 (cN_pos hε)).le (D0_nn q P)

/-- 定理（中）：可測性 -/
theorem dens_meas (hg : Wd μ g) (hF : StronglyMeasurable F) : StronglyMeasurable fun p : E × Vn E => dens μ ε g F p.1 p.2 := by
  have cg := hg.c
  have m1 : StronglyMeasurable fun p : (E × Vn E) × E => F p.2 := hF.comp_measurable measurable_snd
  have c1 : Continuous fun p : (E × Vn E) × E => (g ((√ε)⁻¹ • (p.2 - p.1.1)) : ℂ) := continuous_ofReal.comp (cg.comp (by fun_prop))
  have c0 : Continuous fun p : (E × Vn E) × E => (p.1.2, -(ε⁻¹ • p.2)) := by fun_prop
  have c2 : Continuous fun p : (E × Vn E) × E => ex p.1.2 (-(ε⁻¹ • p.2)) := ex_cont.comp c0
  have m2 : StronglyMeasurable fun p : E × Vn E => ov μ ε (ph √ε g F p.1) p.2 :=
    ((m1.mul c1.stronglyMeasurable).mul c2.stronglyMeasurable).integral_prod_right (f := fun (p : E × Vn E) (z : E) => ph √ε g F p.1 z * ex p.2 (-(ε⁻¹ • z)))
  have c : Continuous fun p : E × Vn E => Real.exp (-ε * ‖p.2‖ ^ 2) := by fun_prop
  exact stronglyMeasurable_const.mul (c.stronglyMeasurable.mul (m2.norm.pow 2))

/-- 定理（中）：局所性 -/
theorem dens_local (hg : Wd μ g) (hε : 0 < ε) {q : E} (h : ∀ z, ‖z - q‖ ≤ √ε → F z = F' z) (P : Vn E) : dens μ ε g F q P = dens μ ε g F' q P := by
  have e : ph √ε g F q = ph √ε g F' q := funext fun z => by
    unfold ph
    rcases le_or_lt ‖z - q‖ √ε with hz | hz
    · rw [h z hz]
    · have r0 := Real.sqrt_pos.2 hε
      have : g ((√ε)⁻¹ • (z - q)) = 0 := hg.s _ (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg r0.le, ← div_eq_inv_mul, lt_div_iff₀ r0, one_mul]; exact hz)
      rw [this, ofReal_zero, mul_zero, mul_zero]
  unfold dens D0
  rw [e]

/-- 補題（中）：P の積分の評価 -/
theorem dens_P (hg : Wd μ g) (hF : Cc F) (hε : 0 < ε) (q : E) : ∫ P, dens μ ε g F q P ≤ (√ε ^ finrank ℝ E)⁻¹ * ∫ z, ‖ph √ε g F q z‖ ^ 2 ∂μ := by
  have cc := ph_cc (σ := √ε) hg hF q
  have z0 := Zs_pos (μ := μ) hε
  have c0 := cP_pos (E := E) hε
  have s0 : 0 < √ε ^ finrank ℝ E := pow_pos (Real.sqrt_pos.2 hε) _
  set I := ∫ z, ‖ph √ε g F q z‖ ^ 2 ∂μ
  have h := D0_ex (μ := μ) hg hF hε q 0
  have e0 : ∀ P : Vn E, ex P (0 : E) = 1 := fun P => by
    have := ex_add P (0 : E) 0
    rw [add_zero] at this
    have n : ex P (0 : E) ≠ 0 := fun hh => by have := ex_norm P (0 : E); rw [hh, norm_zero] at this; exact zero_ne_one this
    exact (mul_eq_left₀ n).1 this.symm
  simp only [e0, mul_one] at h
  have r : ∫ P, (D0 μ ε g F q P : ℂ) = ((∫ P, D0 μ ε g F q P : ℝ) : ℂ) := integral_ofReal
  rw [r] at h
  have bA : ∀ w, ‖Ac μ ε (ph √ε g F q) w‖ ≤ I := fun w => by
    have := (cc.corr (μ := μ) (a := fun _ => 1) continuous_const (K := 1) (fun _ => by rw [norm_one]) (ε • w)).2
    simpa only [one_mul] using this
  have b : ‖∫ v, (Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (0 - v) ∂μ‖ ≤ I * Zs μ ε := by
    refine (norm_integral_le_of_norm_le ((Gs_int hε).const_mul I) (Filter.Eventually.of_forall fun v => ?_)).trans (le_of_eq (integral_mul_left _ _))
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Gs_pos ε v).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (bA _) (Gs_pos ε v).le
  have k : ∫ P, D0 μ ε g F q P ≤ cP E ε * (I * Zs μ ε) := by
    have := congrArg norm h
    rw [norm_real, norm_mul, norm_real, Real.norm_of_nonneg c0.le, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.le.trans (mul_le_mul_of_nonneg_left b c0.le))
  unfold dens
  rw [integral_mul_left]
  refine (mul_le_mul_of_nonneg_left k (inv_pos.2 (cN_pos hε)).le).trans (le_of_eq ?_)
  unfold cN
  field_simp
  ring

/-- 定理（重・主）：全質量 -/
theorem mass_le (hg : Wd μ g) (hF : Cc F) (hε : 0 < ε) : ∫⁻ q, (∫⁻ P : Vn E, ENNReal.ofReal (dens μ ε g F q P)) ∂μ ≤ ENNReal.ofReal (NF μ F) := by
  have r0 := Real.sqrt_pos.2 hε
  have s0 : 0 < √ε ^ finrank ℝ E := pow_pos r0 _
  have cg := hg.c
  have cF := hF.c
  -- q ごと
  have a1 : ∀ q, ∫⁻ P : Vn E, ENNReal.ofReal (dens μ ε g F q P) ≤ ENNReal.ofReal (√ε ^ finrank ℝ E)⁻¹ * ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) * ENNReal.ofReal (g ((√ε)⁻¹ • (z - q)) ^ 2) ∂μ := fun q => by
    have iD : Integrable (dens μ ε g F q) := (D0_int hg hF hε q).const_mul _
    have cc := ph_cc (σ := √ε) hg hF q
    rw [← ofReal_integral_eq_lintegral_ofReal iD (Filter.Eventually.of_forall fun P => dens_nn hε q P)]
    refine (ENNReal.ofReal_le_ofReal (dens_P hg hF hε q)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (inv_pos.2 s0).le, ofReal_integral_eq_lintegral_ofReal (cc.i2 (μ := μ)) (Filter.Eventually.of_forall fun z => sq_nonneg _)]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold ph
    rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, _root_.sq_abs]
  refine (lintegral_mono a1).trans ?_
  have mm : Measurable fun p : E × E => ENNReal.ofReal (‖F p.2‖ ^ 2) * ENNReal.ofReal (g ((√ε)⁻¹ • (p.2 - p.1)) ^ 2) := by
    have c1 : Continuous fun p : E × E => ‖F p.2‖ ^ 2 := (cF.comp continuous_snd).norm.pow 2
    have c2 : Continuous fun p : E × E => g ((√ε)⁻¹ • (p.2 - p.1)) ^ 2 := (cg.comp (by fun_prop)).pow 2
    exact c1.measurable.ennreal_ofReal.mul c2.measurable.ennreal_ofReal
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' mm), lintegral_lintegral_swap mm.aemeasurable]
  -- z ごと
  have a2 : ∀ z, ∫⁻ q, ENNReal.ofReal (‖F z‖ ^ 2) * ENNReal.ofReal (g ((√ε)⁻¹ • (z - q)) ^ 2) ∂μ = ENNReal.ofReal (√ε ^ finrank ℝ E) * ENNReal.ofReal (‖F z‖ ^ 2) := fun z => by
    have c2 : Continuous fun q : E => g ((√ε)⁻¹ • (z - q)) ^ 2 := (cg.comp (by fun_prop)).pow 2
    have b1 := integral_sub_left_eq_self (fun q => g ((√ε)⁻¹ • q) ^ 2) μ z
    have b2 := Measure.integral_comp_smul μ (fun u => g u ^ 2) (√ε)⁻¹
    rw [hg.one, smul_eq_mul, mul_one, inv_pow, inv_inv, _root_.abs_of_pos s0] at b2
    have i1 : Integrable (fun q => g ((√ε)⁻¹ • (z - q)) ^ 2) μ := by
      have j : Integrable (fun q => g ((√ε)⁻¹ • q) ^ 2) μ := (integrable_comp_smul_iff μ (fun u => g u ^ 2) (inv_ne_zero r0.ne')).2 hg.i2
      exact j.comp_sub_left z
    rw [lintegral_const_mul _ c2.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal i1 (Filter.Eventually.of_forall fun q => sq_nonneg _), b1, b2, mul_comm]
  simp only [a2]
  rw [lintegral_const_mul _ (cF.norm.pow 2).measurable.ennreal_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 s0).le, inv_mul_cancel₀ s0.ne', ENNReal.ofReal_one, one_mul,
    ← ofReal_integral_eq_lintegral_ofReal (hF.i2 (μ := μ)) (Filter.Eventually.of_forall fun z => sq_nonneg _)]
  exact le_rfl

end CFT.Husimi



