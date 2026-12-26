/-
  ∫‖∫h dν‖² ≤ |ν|²·sup_y∫‖h(y,·)‖²（VI.8-B の道具）。

  Minkowski の積分不等式の代わりに、Cauchy–Schwarz と積分の順の交換だけで示す。
-/
import CFT.Foundations.PacketSuperposition

namespace CFT.Superpose

open MeasureTheory Function Filter

variable {α T : Type*} [MeasurableSpace α] [MeasurableSpace T] {μ : Measure α} {ν : Measure T}

/-- 補題（中）：‖∫g dν‖² ≤ |ν|∫‖g‖²dν -/
theorem norm_sq_le [IsFiniteMeasure ν] {g : T → ℂ} (h1 : Integrable (fun y => ‖g y‖) ν) (h2 : Integrable (fun y => ‖g y‖ ^ 2) ν) :
    ‖∫ y, g y ∂ν‖ ^ 2 ≤ (ν Set.univ).toReal * ∫ y, ‖g y‖ ^ 2 ∂ν := by
  have k := cs_real (μ := ν) (F := fun _ => 1) (G := fun y => ‖g y‖) (integrable_const _) (by simpa only [one_mul] using h1) h2
  have e1 : ∫ _y, (1 : ℝ) ^ 2 ∂ν = (ν Set.univ).toReal := by
    rw [one_pow, integral_const, smul_eq_mul, mul_one]
  rw [e1] at k
  simp only [one_mul] at k
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans k

/-- 定理（中・主） -/
theorem cs_fubini [SFinite μ] [IsFiniteMeasure ν] {h : T → α → ℂ} (hm : StronglyMeasurable (uncurry h))
    (hi : Integrable (uncurry fun y q => ‖h y q‖ ^ 2) (ν.prod μ)) (h1 : ∀ q, Integrable (fun y => ‖h y q‖) ν) (h2 : ∀ q, Integrable (fun y => ‖h y q‖ ^ 2) ν)
    {Q : ℝ} (hQ : ∀ᵐ y ∂ν, ∫ q, ‖h y q‖ ^ 2 ∂μ ≤ Q) :
    Integrable (fun q => ‖∫ y, h y q ∂ν‖ ^ 2) μ ∧ ∫ q, ‖∫ y, h y q ∂ν‖ ^ 2 ∂μ ≤ (ν Set.univ).toReal ^ 2 * Q := by
  set m := (ν Set.univ).toReal
  have m0 : 0 ≤ m := ENNReal.toReal_nonneg
  have iR : Integrable (fun q => m * ∫ y, ‖h y q‖ ^ 2 ∂ν) μ := hi.integral_prod_right.const_mul m
  have le : ∀ q, ‖∫ y, h y q ∂ν‖ ^ 2 ≤ m * ∫ y, ‖h y q‖ ^ 2 ∂ν := fun q => norm_sq_le (h1 q) (h2 q)
  have ms : StronglyMeasurable fun q => ∫ y, h y q ∂ν := hm.integral_prod_left
  have iS : Integrable (fun q => ‖∫ y, h y q ∂ν‖ ^ 2) μ := Integrable.mono' iR (ms.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le q)
  refine ⟨iS, (integral_mono iS iR le).trans ?_⟩
  rw [integral_mul_left]
  have sw : ∫ y, ∫ q, ‖h y q‖ ^ 2 ∂μ ∂ν = ∫ q, ∫ y, ‖h y q‖ ^ 2 ∂ν ∂μ := integral_integral_swap hi
  rw [← sw]
  have b : ∫ y, ∫ q, ‖h y q‖ ^ 2 ∂μ ∂ν ≤ ∫ _y, Q ∂ν := integral_mono_ae hi.integral_prod_left (integrable_const _) hQ
  rw [integral_const, smul_eq_mul] at b
  have := mul_le_mul_of_nonneg_left b m0
  calc _ ≤ _ := this
    _ = _ := by ring

end CFT.Superpose
