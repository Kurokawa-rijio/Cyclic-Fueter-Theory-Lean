/-
  波束の重ね合わせ Ψ = ∫ψ_η dη に作用素をかけたときの期待値（VI.8-B の道具）。

  Φ_η = Tψ_η がほぼ β(η)ψ_η（差の L² ノルムが δ 以下）なら、⟨Ψ, TΨ⟩ は ∫β(η)⟨Ψ, ψ_η⟩dη に、|ν|·δ·‖Ψ‖ の誤差で等しい（`superpose`）。
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.QuadraticDiscriminant

namespace CFT.Superpose

open MeasureTheory Function ComplexConjugate

variable {α T : Type*} [MeasurableSpace α] [MeasurableSpace T] {μ : Measure α} {ν : Measure T}

/-- 補題（軽）：Cauchy–Schwarz -/
theorem cs_real {F G : α → ℝ} (h1 : Integrable (fun f => F f ^ 2) μ) (h2 : Integrable (fun f => F f * G f) μ) (h3 : Integrable (fun f => G f ^ 2) μ) :
    (∫ f, F f * G f ∂μ) ^ 2 ≤ (∫ f, F f ^ 2 ∂μ) * ∫ f, G f ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ f, F f ^ 2 ∂μ) * (t * t) + 2 * (∫ f, F f * G f ∂μ) * t + ∫ f, G f ^ 2 ∂μ := fun t => by
    have i1 : Integrable (fun f => t * t * F f ^ 2) μ := h1.const_mul (t * t)
    have i2 : Integrable (fun f => 2 * t * (F f * G f)) μ := h2.const_mul (2 * t)
    have j : Integrable (fun f => t * t * F f ^ 2 + 2 * t * (F f * G f)) μ := i1.add i2
    have e : ∫ f, (t * F f + G f) ^ 2 ∂μ = (∫ f, F f ^ 2 ∂μ) * (t * t) + 2 * (∫ f, F f * G f ∂μ) * t + ∫ f, G f ^ 2 ∂μ := by
      have e0 : ∀ f, (t * F f + G f) ^ 2 = t * t * F f ^ 2 + 2 * t * (F f * G f) + G f ^ 2 := fun f => by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_add j h3, integral_add i1 i2, integral_mul_left, integral_mul_left]
      ring
    rw [← e]
    exact integral_nonneg fun f => sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  linarith

theorem cs {F G : α → ℂ} (h1 : Integrable (fun q => ‖F q‖ ^ 2) μ) (h2 : Integrable (fun q => ‖F q‖ * ‖G q‖) μ) (h3 : Integrable (fun q => ‖G q‖ ^ 2) μ) :
    ‖∫ q, conj (F q) * G q ∂μ‖ ≤ √(∫ q, ‖F q‖ ^ 2 ∂μ) * √(∫ q, ‖G q‖ ^ 2 ∂μ) := by
  have h0 : 0 ≤ ∫ q, ‖F q‖ ^ 2 ∂μ := integral_nonneg fun q => sq_nonneg _
  rw [← Real.sqrt_mul h0]
  refine (norm_integral_le_integral_norm _).trans ?_
  have e : ∀ q, ‖conj (F q) * G q‖ = ‖F q‖ * ‖G q‖ := fun q => by rw [norm_mul, RCLike.norm_conj]
  rw [integral_congr_ae (Filter.Eventually.of_forall e)]
  exact Real.le_sqrt_of_sq_le (cs_real h1 h2 h3)

/-- 波束の族：可測で、共通の g で押さえられ、g² は可積分（定義） -/
structure Fam (μ : Measure α) (g : α → ℝ) (ψ : T → α → ℂ) : Prop where
  meas : StronglyMeasurable (uncurry ψ)
  bd : ∀ η q, ‖ψ η q‖ ≤ g q
  gi : Integrable (fun q => g q ^ 2) μ

variable {g g' : α → ℝ} {ψ Φ : T → α → ℂ}

theorem Fam.sec (h : Fam μ g ψ) (η : T) : StronglyMeasurable (ψ η) := h.meas.comp_measurable measurable_prod_mk_left
theorem Fam.secT (h : Fam μ g ψ) (q : α) : StronglyMeasurable fun η => ψ η q := h.meas.comp_measurable measurable_prod_mk_right

/-- 重ね合わせ（定義） -/
noncomputable def sup (ν : Measure T) (ψ : T → α → ℂ) (q : α) : ℂ := ∫ η, ψ η q ∂ν

theorem sup_meas [SFinite ν] (h : Fam μ g ψ) : StronglyMeasurable (sup ν ψ) := h.meas.integral_prod_left
theorem sup_le [IsFiniteMeasure ν] (h : Fam μ g ψ) (q : α) : ‖sup ν ψ q‖ ≤ (ν Set.univ).toReal * g q := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall fun η => h.bd η q)
  rwa [mul_comm] at this

/-- 積の可積分性 -/
theorem prod_int {F G : α → ℂ} (hF : StronglyMeasurable F) (hG : StronglyMeasurable G) {k k' : ℝ} (k0 : 0 ≤ k)
    (g0 : ∀ q, 0 ≤ g q) (g1 : ∀ q, 0 ≤ g' q) (gi : Integrable (fun q => g q ^ 2) μ) (gi' : Integrable (fun q => g' q ^ 2) μ)
    (bF : ∀ q, ‖F q‖ ≤ k * g q) (bG : ∀ q, ‖G q‖ ≤ k' * g' q) (k1 : 0 ≤ k') : Integrable (fun q => ‖F q‖ * ‖G q‖) μ := by
  refine Integrable.mono' ((gi.add gi').const_mul (k * k')) (hF.norm.mul hG.norm).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := mul_le_mul (bF q) (bG q) (norm_nonneg _) (mul_nonneg k0 (g0 q))
  refine h1.trans ?_
  have h2 : g q * g' q ≤ g q ^ 2 + g' q ^ 2 := by nlinarith [sq_nonneg (g q - g' q), sq_nonneg (g q), sq_nonneg (g' q)]
  calc k * g q * (k' * g' q) = k * k' * (g q * g' q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg k0 k1)

/-- 定理（中・主）：積分の順の交換 ⟨F, ∫Φ_ηdη⟩ = ∫⟨F, Φ_η⟩dη -/
theorem inner_sup [SFinite μ] [IsFiniteMeasure ν] (h : Fam μ g ψ) (g0 : ∀ q, 0 ≤ g q) {F : α → ℂ} (hF : StronglyMeasurable F) {k : ℝ} (k0 : 0 ≤ k)
    (bF : ∀ q, ‖F q‖ ≤ k * g q) :
    Integrable (uncurry fun η q => conj (F q) * ψ η q) (ν.prod μ) ∧
    ∫ q, conj (F q) * sup ν ψ q ∂μ = ∫ η, ∫ q, conj (F q) * ψ η q ∂μ ∂ν := by
  have hi : Integrable (uncurry fun η q => conj (F q) * ψ η q) (ν.prod μ) := by
    have b : Integrable (fun z : T × α => (1 : ℝ) * (k * g z.2 ^ 2)) (ν.prod μ) := (integrable_const (1 : ℝ)).prod_mul (h.gi.const_mul k)
    refine Integrable.mono' b (((Complex.continuous_conj.comp_stronglyMeasurable hF).comp_measurable measurable_snd).mul h.meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    obtain ⟨η, q⟩ := z
    simp only [uncurry_apply_pair, norm_mul, RCLike.norm_conj, one_mul]
    have := mul_le_mul (bF q) (h.bd η q) (norm_nonneg _) (mul_nonneg k0 (g0 q))
    linarith
  refine ⟨hi, ?_⟩
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  exact (integral_mul_left _ _).symm

/-- 定理（重・主）：⟨Ψ, ∫Φ_η⟩ と ∫β(η)⟨Ψ, ψ_η⟩dη の差は |ν|·δ·‖Ψ‖ 以下 -/
theorem superpose [SFinite μ] [IsFiniteMeasure ν] (h : Fam μ g ψ) (h' : Fam μ g Φ) (g0 : ∀ q, 0 ≤ g q) {β : T → ℂ} (hβ : StronglyMeasurable β)
    {M : ℝ} (bβ : ∀ η, ‖β η‖ ≤ M) {δ : ℝ} (hδ : ∀ η, √(∫ q, ‖Φ η q - β η * ψ η q‖ ^ 2 ∂μ) ≤ δ) :
    ‖(∫ q, conj (sup ν ψ q) * sup ν Φ q ∂μ) - ∫ η, β η * ∫ q, conj (sup ν ψ q) * ψ η q ∂μ ∂ν‖
      ≤ δ * √(∫ q, ‖sup ν ψ q‖ ^ 2 ∂μ) * (ν Set.univ).toReal := by
  set m := (ν Set.univ).toReal
  have m0 : 0 ≤ m := ENNReal.toReal_nonneg
  have sF := sup_meas (ν := ν) h
  have bF := sup_le (ν := ν) h
  obtain ⟨i1, e1⟩ := inner_sup (ν := ν) h' g0 sF m0 bF
  obtain ⟨i2, -⟩ := inner_sup (ν := ν) h g0 sF m0 bF
  have j1 : Integrable (fun η => ∫ q, conj (sup ν ψ q) * Φ η q ∂μ) ν := i1.integral_prod_left
  have j2 : Integrable (fun η => ∫ q, conj (sup ν ψ q) * ψ η q ∂μ) ν := i2.integral_prod_left
  have j3 : Integrable (fun η => β η * ∫ q, conj (sup ν ψ q) * ψ η q ∂μ) ν := j2.bdd_mul hβ.aestronglyMeasurable ⟨M, bβ⟩
  rw [e1, ← integral_sub j1 j3]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun η => ?_)
  have s1 := h.sec η
  have s2 := h'.sec η
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bβ η)
  have c1 : Integrable (fun q => conj (sup ν ψ q) * Φ η q) μ := by
    have := prod_int sF s2 (k' := 1) m0 g0 g0 h.gi h.gi bF (fun q => by rw [one_mul]; exact h'.bd η q) zero_le_one
    exact this.mono' ((Complex.continuous_conj.comp_stronglyMeasurable sF).mul s2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by rw [norm_mul, RCLike.norm_conj])
  have c2 : Integrable (fun q => conj (sup ν ψ q) * ψ η q) μ := by
    have := prod_int sF s1 (k' := 1) m0 g0 g0 h.gi h.gi bF (fun q => by rw [one_mul]; exact h.bd η q) zero_le_one
    exact this.mono' ((Complex.continuous_conj.comp_stronglyMeasurable sF).mul s1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by rw [norm_mul, RCLike.norm_conj])
  have sD : StronglyMeasurable fun q => Φ η q - β η * ψ η q := s2.sub (stronglyMeasurable_const.mul s1)
  have bD : ∀ q, ‖Φ η q - β η * ψ η q‖ ≤ (1 + M) * g q := fun q => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul (bβ η) (h.bd η q) (norm_nonneg _) M0
    linarith [h'.bd η q]
  have e2 : (∫ q, conj (sup ν ψ q) * Φ η q ∂μ) - β η * ∫ q, conj (sup ν ψ q) * ψ η q ∂μ = ∫ q, conj (sup ν ψ q) * (Φ η q - β η * ψ η q) ∂μ := by
    rw [← integral_mul_left, ← integral_sub c1 (c2.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
  rw [e2]
  have q1 := prod_int sF sF m0 g0 g0 h.gi h.gi bF bF m0
  have q3 := prod_int sD sD (by linarith) g0 g0 h.gi h.gi bD bD (by linarith)
  simp only [← sq] at q1 q3
  refine (cs q1 (prod_int sF sD m0 g0 g0 h.gi h.gi bF bD (by linarith)) q3).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hδ η) (Real.sqrt_nonneg _)

end CFT.Superpose
