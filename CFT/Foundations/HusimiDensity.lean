/-
  位相空間の正の密度と二点関数（VI.8 の測度表示の道具）。

  dens(q, P) = e^{−ε|P|²}|∫φ_q(z)e^{−i⟪P, Tz⟫/ε}dz|²/規格化 ≥ 0。b̂(q, P) = ∫b(q, y)e^{i⟪P, Ty⟫}dy として
    ‖∫_q∫_P b̂·dens − ∫Wy‖ ≤ Cs·√ε·‖F‖²（`dens_est`）
-/
import CFT.Foundations.HusimiFubini

namespace CFT.Husimi

open MeasureTheory Complex Function Module Set Metric
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {g : E → ℝ} {b : E × E → ℂ} {M L Y Q ε σ Cw : ℝ} {F : E → ℂ}

attribute [local irreducible] ex

/-- P についての Gauss 積分の定数（定義） -/
noncomputable def cP (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) : ℝ := (Real.pi / ε) ^ ((finrank ℝ E : ℝ) / 2) * ε ^ finrank ℝ E

theorem cP_pos (hε : 0 < ε) : 0 < cP E ε := by unfold cP; have := Real.pi_pos; positivity

/-- 規格化の前の密度（定義） -/
noncomputable def D0 (μ : Measure E) (ε : ℝ) (g : E → ℝ) (F : E → ℂ) (q : E) (P : Vn E) : ℝ := Real.exp (-ε * ‖P‖ ^ 2) * ‖ov μ ε (ph √ε g F q) P‖ ^ 2

/-- 規格化の定数（定義） -/
noncomputable def cN (μ : Measure E) (ε : ℝ) : ℝ := √ε ^ finrank ℝ E * Zs μ ε * cP E ε

theorem cN_pos (hε : 0 < ε) : 0 < cN μ ε := mul_pos (mul_pos (pow_pos (Real.sqrt_pos.2 hε) _) (Zs_pos hε)) (cP_pos hε)

/-- b̂（定義） -/
noncomputable def bT (μ : Measure E) (b : E × E → ℂ) (q : E) (P : Vn E) : ℂ := ∫ y, b (q, y) * ex P y ∂μ

/-- 窓を掛けた関数の性質 -/
theorem ph_cc (hg : Wd μ g) (hF : Cc F) (q : E) : Cc (ph σ g F q) := by
  have cg := hg.c
  have cF := hF.c
  exact ⟨cF.mul (continuous_ofReal.comp (cg.comp (by fun_prop))), hF.s.mul_right⟩

theorem ov_meas (hg : Wd μ g) (hF : Cc F) : StronglyMeasurable fun p : E × Vn E => ov μ ε (ph σ g F p.1) p.2 := by
  have cg := hg.c
  have cF := hF.c
  have c1 : Continuous fun p : (E × Vn E) × E => ph σ g F p.1.1 p.2 := (cF.comp continuous_snd).mul (continuous_ofReal.comp (cg.comp (by fun_prop)))
  have c0 : Continuous fun p : (E × Vn E) × E => (p.1.2, -(ε⁻¹ • p.2)) := by fun_prop
  have c2 : Continuous fun p : (E × Vn E) × E => ex p.1.2 (-(ε⁻¹ • p.2)) := ex_cont.comp c0
  exact (c1.mul c2).stronglyMeasurable.integral_prod_right (f := fun (p : E × Vn E) (z : E) => ph σ g F p.1 z * ex p.2 (-(ε⁻¹ • z)))

theorem ov_bd (φ : E → ℂ) (P : Vn E) : ‖ov μ ε φ P‖ ≤ ∫ z, ‖φ z‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)))
  show ‖φ z * ex P (-(ε⁻¹ • z))‖ = ‖φ z‖
  rw [norm_mul, ex_norm, mul_one]

theorem D0_nn (q : E) (P : Vn E) : 0 ≤ D0 μ ε g F q P := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem D0_meas (hg : Wd μ g) (hF : Cc F) : StronglyMeasurable fun p : E × Vn E => D0 μ ε g F p.1 p.2 := by
  have c : Continuous fun p : E × Vn E => Real.exp (-ε * ‖p.2‖ ^ 2) := by fun_prop
  exact c.stronglyMeasurable.mul ((ov_meas hg hF).norm.pow 2)

section sec
attribute [local irreducible] D0

theorem sm_sec {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β → ℝ} (h : StronglyMeasurable fun p : α × β => f p.1 p.2) (a : α) : StronglyMeasurable (f a) :=
  h.comp_measurable (measurable_prod_mk_left (x := a))

theorem D0_sec (hg : Wd μ g) (hF : Cc F) (q : E) : StronglyMeasurable (D0 μ ε g F q) := sm_sec (f := D0 μ ε g F) (D0_meas hg hF) q

end sec

theorem D0_int (hg : Wd μ g) (hF : Cc F) (hε : 0 < ε) (q : E) : Integrable (D0 μ ε g F q) := by
  refine ((gP_int (E := E) hε).mul_const ((∫ z, ‖ph √ε g F q z‖ ∂μ) ^ 2)).mono' ((D0_meas hg hF).comp_measurable measurable_prod_mk_left).aestronglyMeasurable
    (Filter.Eventually.of_forall fun P => ?_)
  rw [Real.norm_of_nonneg (D0_nn q P)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ov_bd _ P) 2) (Real.exp_pos _).le

/-- 定理（中・主）：P の積分は、ぼかした自己相関 -/
theorem D0_ex (hg : Wd μ g) (hF : Cc F) (hε : 0 < ε) (q y : E) :
    ∫ P, (D0 μ ε g F q P : ℂ) * ex P y = (cP E ε : ℂ) * ∫ v, (Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v) ∂μ := by
  have cc := ph_cc (σ := √ε) hg hF q
  obtain ⟨K, hK⟩ := cc.s.exists_bound_of_continuous cc.c
  have h := husimi (μ := μ) hε hε (cc.i1 (μ := μ)) cc.c.stronglyMeasurable hK y
  unfold cP
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun P => ?_)
  show ((Real.exp (-ε * ‖P‖ ^ 2) * ‖ov μ ε (ph √ε g F q) P‖ ^ 2 : ℝ) : ℂ) * ex P y
    = ((Real.exp (-ε * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P y * (ov μ ε (ph √ε g F q) P * conj (ov μ ε (ph √ε g F q) P))
  rw [mul_conj, normSq_eq_abs, ← Complex.norm_eq_abs]
  push_cast
  ring

/-- 補題（中）：P と y の両方についての可積分性 -/
theorem swap_ex {D : Vn E → ℝ} (iD : Integrable D) (mD : StronglyMeasurable D) (D0 : ∀ P, 0 ≤ D P) {β : E → ℂ} (cβ : Continuous β) (iβ : Integrable (fun y => ‖β y‖) μ) :
    Integrable (uncurry fun (P : Vn E) (y : E) => β y * ((D P : ℂ) * ex P y)) (volume.prod μ) := by
  have c2 : Continuous fun p : Vn E × E => ex p.1 p.2 := ex_cont
  have m1 : StronglyMeasurable fun p : Vn E × E => (D p.1 : ℂ) := (continuous_ofReal.comp_stronglyMeasurable mD).comp_measurable measurable_fst
  have m2 : StronglyMeasurable fun p : Vn E × E => β p.2 := (cβ.comp continuous_snd).stronglyMeasurable
  have mm : StronglyMeasurable fun p : Vn E × E => β p.2 * ((D p.1 : ℂ) * ex p.1 p.2) := m2.mul (m1.mul c2.stronglyMeasurable)
  refine (iD.prod_mul iβ).mono' mm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  show ‖β p.2 * ((D p.1 : ℂ) * ex p.1 p.2)‖ ≤ D p.1 * ‖β p.2‖
  rw [norm_mul, norm_mul, ex_norm, mul_one, norm_real, Real.norm_of_nonneg (D0 _), mul_comm]

/-- 補題（中）：b の y についての可積分性 -/
theorem Sb.iy (hb : Sb b M L Y) (q : E) : Integrable (fun y => ‖b (q, y)‖) μ := by
  have cb : Continuous fun y => b (q, y) := hb.c.comp (by fun_prop)
  have i := (ib_int (μ := μ) Y 0).1.const_mul M
  refine i.mono' cb.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_norm]
  show _ ≤ M * ib Y (y + 0)
  rw [add_zero]
  rcases le_or_lt ‖y‖ Y with h | h
  · rw [ib_mem h, mul_one]; exact hb.bd _
  · rw [hb.s _ _ h, norm_zero, ib_nmem h, mul_zero]

/-- 補題（中）：β(y) と密度の積の積分の交換 -/
theorem ex_swap {D : Vn E → ℝ} (iD : Integrable D) (mD : StronglyMeasurable D) (D0 : ∀ P, 0 ≤ D P) {β : E → ℂ} (cβ : Continuous β) (iβ : Integrable (fun y => ‖β y‖) μ) :
    ∫ P : Vn E, (∫ y, β y * ex P y ∂μ) * (D P : ℂ) = ∫ y, β y * (∫ P : Vn E, (D P : ℂ) * ex P y) ∂μ := by
  have i1 := swap_ex (μ := μ) iD mD D0 cβ iβ
  have sw : ∫ P : Vn E, (∫ y, β y * ((D P : ℂ) * ex P y) ∂μ) = ∫ y, (∫ P : Vn E, β y * ((D P : ℂ) * ex P y)) ∂μ := integral_integral_swap i1
  have e1 : ∀ P : Vn E, (∫ y, β y * ex P y ∂μ) * (D P : ℂ) = ∫ y, β y * ((D P : ℂ) * ex P y) ∂μ := fun P => by
    rw [← integral_mul_right]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have e2 : ∀ y, ∫ P : Vn E, β y * ((D P : ℂ) * ex P y) = β y * ∫ P : Vn E, (D P : ℂ) * ex P y := fun y => integral_mul_left _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), sw, integral_congr_ae (Filter.Eventually.of_forall e2)]

/-- 補題（中）：b̂ と密度の積の積分の交換 -/
theorem bT_swap {D : Vn E → ℝ} (iD : Integrable D) (mD : StronglyMeasurable D) (D0 : ∀ P, 0 ≤ D P) (hb : Sb b M L Y) (q : E) :
    ∫ P, bT μ b q P * (D P : ℂ) = ∫ y, b (q, y) * (∫ P, (D P : ℂ) * ex P y) ∂μ :=
  ex_swap (β := fun y => b (q, y)) iD mD D0 (hb.c.comp (by fun_prop)) (hb.iy q)

/-- 補題（中）：b̂ を掛けた P の積分 -/
theorem D0_bT (hg : Wd μ g) (hb : Sb b M L Y) (hF : Cc F) (hε : 0 < ε) (q : E) :
    ∫ P, bT μ b q P * (D0 μ ε g F q P : ℂ) = (cP E ε : ℂ) * ∫ y, b (q, y) * ∫ v, (Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v) ∂μ ∂μ := by
  have iD : Integrable (D0 μ ε g F q) := D0_int hg hF hε q
  have mD : StronglyMeasurable (D0 μ ε g F q) := D0_sec hg hF q
  rw [bT_swap iD mD (D0_nn q) hb q, ← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show b (q, y) * ∫ P, (D0 μ ε g F q P : ℂ) * ex P y = _
  rw [D0_ex hg hF hε]
  ring

/-- 補題（重）：q、y、v の積分の交換 -/
theorem qyv_int (hg : Wd μ g) (hb : Sb b M L Y) (hq : ∀ q y, Q < ‖q‖ → b (q, y) = 0) (hF : Cc F) (hε : 0 < ε) :
    ∫ q, ∫ y, b (q, y) * ∫ v, (Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v) ∂μ ∂μ ∂μ
      = ((√ε ^ finrank ℝ E : ℝ) : ℂ) * ∫ v, (Gs ε v : ℂ) * Jv μ ε √ε g b F v ∂μ := by
  obtain ⟨G, K, B⟩ := bd_exists hg hF
  have G0 : 0 ≤ G := (norm_nonneg _).trans (B.g 0)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (B.F 0)
  have ib0 : ∀ Y, Integrable (ib Y : E → ℝ) μ := fun Y => by simpa only [add_zero] using (ib_int (μ := μ) Y 0).1
  have iF := (hF.i1 (μ := μ)).norm
  -- Ac の可測性と評価
  have mA : StronglyMeasurable fun p : (E × E) × E => b p.1 * ((Gs ε p.2 : ℂ) * Ac μ ε (ph √ε g F p.1.1) (p.1.2 - p.2)) := by
    have cg := hg.c
    have cF := hF.c
    have c1 : Continuous fun p : ((E × E) × E) × E => ph √ε g F p.1.1.1 (p.2 + ε • (p.1.1.2 - p.1.2)) := (cF.comp (by fun_prop)).mul (continuous_ofReal.comp (cg.comp (by fun_prop)))
    have c2 : Continuous fun p : ((E × E) × E) × E => ph √ε g F p.1.1.1 p.2 := (cF.comp (by fun_prop)).mul (continuous_ofReal.comp (cg.comp (by fun_prop)))
    have m1 := (c1.mul (continuous_conj.comp c2)).stronglyMeasurable.integral_prod_right (ν := μ)
      (f := fun (p : (E × E) × E) (z : E) => ph √ε g F p.1.1 (z + ε • (p.1.2 - p.2)) * conj (ph √ε g F p.1.1 z))
    have c3 : Continuous fun p : (E × E) × E => b p.1 := hb.c.comp continuous_fst
    have c4 : Continuous fun p : (E × E) × E => (Gs ε p.2 : ℂ) := continuous_ofReal.comp ((Gs_cont ε).comp continuous_snd)
    exact c3.stronglyMeasurable.mul (c4.stronglyMeasurable.mul m1)
  have bA : ∀ q w, ‖Ac μ ε (ph √ε g F q) w‖ ≤ K * G * G * ∫ z, ‖F z‖ ∂μ := fun q w => by
    refine (norm_integral_le_of_norm_le (iF.const_mul (K * G * G)) (Filter.Eventually.of_forall fun z => ?_)).trans (le_of_eq (integral_mul_left _ _))
    unfold ph
    rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, norm_real, norm_real]
    have t1 := mul_le_mul (B.F (z + ε • w)) (B.g ((√ε)⁻¹ • (z + ε • w - q))) (norm_nonneg _) K0
    have t2 := mul_le_mul_of_nonneg_left (B.g ((√ε)⁻¹ • (z - q))) (norm_nonneg (F z))
    have t3 := mul_le_mul t1 t2 (by positivity) (by positivity)
    linarith
  set I := ∫ z, ‖F z‖ ∂μ
  have I0 : 0 ≤ I := integral_nonneg fun z => norm_nonneg _
  have iG := Gs_int (E := E) (μ := μ) hε
  have i1 : Integrable (uncurry fun (p : E × E) (v : E) => b p * ((Gs ε v : ℂ) * Ac μ ε (ph √ε g F p.1) (p.2 - v))) ((μ.prod μ).prod μ) := by
    refine ((((ib0 Q).prod_mul (ib0 Y)).prod_mul iG).const_mul (M * (K * G * G * I))).mono' mA.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    show ‖b p.1 * ((Gs ε p.2 : ℂ) * Ac μ ε (ph √ε g F p.1.1) (p.1.2 - p.2))‖ ≤ M * (K * G * G * I) * (ib Q p.1.1 * ib Y p.1.2 * Gs ε p.2)
    have gp := (Gs_pos ε p.2).le
    have n1 := ib_nn (Y := Q) p.1.1
    have n2 := ib_nn (Y := Y) p.1.2
    have M0 := hb.M0
    by_cases h1 : ‖p.1.1‖ ≤ Q
    · by_cases h2 : ‖p.1.2‖ ≤ Y
      · rw [ib_mem h1, ib_mem h2, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg gp]
        have := mul_le_mul (hb.bd p.1) (mul_le_mul_of_nonneg_left (bA p.1.1 (p.1.2 - p.2)) gp) (by positivity) M0
        linarith
      · rw [show b p.1 = 0 from hb.s p.1.1 p.1.2 (not_le.1 h2), zero_mul, norm_zero]; positivity
    · rw [show b p.1 = 0 from hq p.1.1 p.1.2 (not_le.1 h1), zero_mul, norm_zero]; positivity
  have i2 : Integrable (fun p : E × E => ∫ v, b p * ((Gs ε v : ℂ) * Ac μ ε (ph √ε g F p.1) (p.2 - v)) ∂μ) (μ.prod μ) := i1.integral_prod_left
  have e1 : ∫ q, ∫ y, b (q, y) * ∫ v, (Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v) ∂μ ∂μ ∂μ
      = ∫ p : E × E, ∫ v, b p * ((Gs ε v : ℂ) * Ac μ ε (ph √ε g F p.1) (p.2 - v)) ∂μ ∂(μ.prod μ) := by
    rw [integral_prod _ i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    exact (integral_mul_left _ _).symm
  rw [e1, integral_integral_swap i1, ← integral_mul_left]
  have i3 := i1.prod_left_ae
  refine integral_congr_ae ?_
  filter_upwards [i3] with v hv
  refine (integral_prod _ hv).trans ?_
  have hv2 := qy_int (Q := Q) hg hb hq hF (Real.sqrt_pos.2 hε) (Real.sq_sqrt hε.le).symm v
  have e2 : ∀ q, ∫ y, b (q, y) * ((Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v)) ∂μ = (Gs ε v : ℂ) * ∫ y, b (q, y) * Ac μ ε (ph √ε g F q) (y - v) ∂μ := fun q => by
    rw [← integral_mul_left]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  show ∫ q, ∫ y, b (q, y) * ((Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v)) ∂μ ∂μ = _
  simp only [e2]
  rw [integral_mul_left, hv2]
  ring

/-- 規格化した密度（定義） -/
noncomputable def dens (μ : Measure E) (ε : ℝ) (g : E → ℝ) (F : E → ℂ) (q : E) (P : Vn E) : ℝ := (cN μ ε)⁻¹ * D0 μ ε g F q P

/-- 定理（重・主） -/
theorem dens_est (hg : WL μ g Cw) (hb : Sb b M L Y) (hq : ∀ q y, Q < ‖q‖ → b (q, y) = 0) (hF : Cc F) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ‖(∫ q, (∫ P, bT μ b q P * (dens μ ε g F q P : ℂ)) ∂μ) - ∫ y, Wy μ ε b F y ∂μ‖ ≤ Cs μ M L Y Cw * √ε * NF μ F := by
  have z0 := Zs_pos (μ := μ) hε
  have c0 := cP_pos (E := E) hε
  have s0 : 0 < √ε ^ finrank ℝ E := pow_pos (Real.sqrt_pos.2 hε) _
  have e : ∫ q, (∫ P, bT μ b q P * (dens μ ε g F q P : ℂ)) ∂μ = ((Zs μ ε)⁻¹ : ℝ) * ∫ v, (Gs ε v : ℂ) * Jv μ ε √ε g b F v ∂μ := by
    have e1 : ∀ q, (∫ P, bT μ b q P * (dens μ ε g F q P : ℂ)) = (((cN μ ε)⁻¹ * cP E ε : ℝ) : ℂ) * ∫ y, b (q, y) * ∫ v, (Gs ε v : ℂ) * Ac μ ε (ph √ε g F q) (y - v) ∂μ ∂μ := fun q => by
      have e2 : ∀ P, bT μ b q P * (dens μ ε g F q P : ℂ) = (((cN μ ε)⁻¹ : ℝ) : ℂ) * (bT μ b q P * (D0 μ ε g F q P : ℂ)) := fun P => by unfold dens; push_cast; ring
      simp only [e2]
      rw [integral_mul_left, D0_bT hg.toWd hb hF hε, ofReal_mul, mul_assoc]
    simp only [e1]
    rw [integral_mul_left, qyv_int hg.toWd hb hq hF hε, ← mul_assoc, ← ofReal_mul]
    congr 2
    unfold cN
    field_simp
    ring
  have k := smear_est hg hb hF hε h1
  have zc : ((Zs μ ε : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr z0.ne'
  have e3 : (((Zs μ ε)⁻¹ : ℝ) : ℂ) * (∫ v, (Gs ε v : ℂ) * Jv μ ε √ε g b F v ∂μ) - ∫ y, Wy μ ε b F y ∂μ
      = (((Zs μ ε)⁻¹ : ℝ) : ℂ) * ((∫ v, (Gs ε v : ℂ) * Jv μ ε √ε g b F v ∂μ) - (Zs μ ε : ℂ) * ∫ y, Wy μ ε b F y ∂μ) := by
    rw [mul_sub, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ zc, one_mul]
  rw [e, e3, norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 z0).le]
  refine (mul_le_mul_of_nonneg_left k (inv_pos.2 z0).le).trans (le_of_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ z0.ne', one_mul]

end CFT.Husimi
