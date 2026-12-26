/-
  半直線の部分の、x > 0 での全体の大きさ（VI.8-B の道具）。

  ∫_{x>0}|Ψ_r|² ≤ 4e^{−R²/ε}（`psir_half`）。
-/
import CFT.Quantum.PacketSolution

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent CFT.Superpose

variable {ε R A : ℝ} {ι : Type}

/-- x > 0 に限った |Ψ_r|²（定義） -/
noncomputable def halfr (R : ℝ) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun x => ‖psir R S s α β (x, q.2)‖ ^ 2) q.1

theorem psir_meas (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (h : CF A (psi R S s α β)) : StronglyMeasurable (psir R S s α β) := by
  have e : psir R S s α β = fun q => psiT R S s α β q - sup nu0 (psi R S s α β) q := funext fun q => by rw [psiT_split]; ring
  rw [e]
  exact (psiT_c2 hε hR S s α β).continuous.stronglyMeasurable.sub (sup_meas h.fam)

theorem halfr_meas (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (h : CF A (psi R S s α β)) : StronglyMeasurable (halfr R S s α β) := by
  have e : halfr R S s α β = (Prod.fst ⁻¹' Ioi (0 : ℝ)).indicator fun q => ‖psir R S s α β q‖ ^ 2 := funext fun q => by
    unfold halfr
    by_cases hq : 0 < q.1
    · rw [indicator_of_mem (show q.1 ∈ Ioi (0 : ℝ) from hq), indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from hq)]
    · rw [indicator_of_not_mem (show q.1 ∉ Ioi (0 : ℝ) from hq), indicator_of_not_mem (show q ∉ Prod.fst ⁻¹' Ioi (0 : ℝ) from hq)]
  rw [e]
  exact ((psir_meas hε hR S s α β h).norm.pow 2).indicator (measurableSet_Ioi.preimage measurable_fst)

theorem halfr_nn (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (q : ℝ × ℝ) : 0 ≤ halfr R S s α β q := indicator_nonneg (fun _ _ => sq_nonneg _) _

/-- 定理（中・主） -/
theorem psir_half (hε : 0 < ε) (hR : 0 < R) (h1 : ε ≤ (R / 2) ^ 2) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (hs : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1)
    (h : CF A (psi R S s α β)) : Integrable (halfr R S s α β) ∧ ∫ q, halfr R S s α β q ≤ 4 * Real.exp (-(R ^ 2 / ε)) := by
  have m := halfr_meas hε hR S s α β h
  have dχ : ∀ i, De 1 (S.χ i) := fun i => De.of (S.D0 i) (S.b0 i)
  -- f についての可積分性
  have i1 : ∀ x, Integrable fun f => halfr R S s α β (x, f) := fun x => by
    unfold halfr
    by_cases hx : 0 < x
    · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      have key : ∀ g : ι → ℂ, Integrable fun f => ‖∑ i ∈ s, g i * S.χ i f‖ ^ 2 := fun g => by
        have hc : Continuous fun f => ∑ i ∈ s, g i * (S.χ i f : ℂ) :=
          continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_ofReal.comp (S.cont i))
        refine sq_int hc (A := ∑ i ∈ s, ‖g i‖ * S.D i) (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (S.D0 i)) fun f => ?_
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_real, mul_assoc]
        exact mul_le_mul_of_nonneg_left (S.b0 i f) (norm_nonneg _)
      exact key fun i => (Nx ε R : ℂ) * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra ε (R / 2) (nu ε S.E i) x
    · simp only [indicator_of_not_mem (show x ∉ Ioi (0 : ℝ) from hx)]
      exact integrable_zero _ _ _
  have K0 : 0 ≤ 4 * Nx ε R ^ 2 * Real.exp (-(R ^ 2 / (2 * ε))) := by positivity
  have b : ∀ x, ∫ f, halfr R S s α β (x, f) ≤ 4 * Nx ε R ^ 2 * Real.exp (-(R ^ 2 / (2 * ε))) * Real.exp (-(1 / ε) * x ^ 2) := fun x => by
    unfold halfr
    by_cases hx : 0 < x
    · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
      refine (psir_f hε hR h1 S s α β hs hx.le).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have e1 : ((2 : ℕ) : ℝ) * -(x ^ 2 / (2 * ε)) = -(1 / ε) * x ^ 2 := by push_cast; field_simp; ring
      have e2 : ((2 : ℕ) : ℝ) * -((R / 2) ^ 2 / ε) = -(R ^ 2 / (2 * ε)) := by push_cast; field_simp; ring
      rw [e1, e2]
      ring
    · simp only [indicator_of_not_mem (show x ∉ Ioi (0 : ℝ) from hx), integral_zero]
      positivity
  have iG : Integrable fun x : ℝ => 4 * Nx ε R ^ 2 * Real.exp (-(R ^ 2 / (2 * ε))) * Real.exp (-(1 / ε) * x ^ 2) := (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / ε)).const_mul _
  have en : ∀ x f, ‖halfr R S s α β (x, f)‖ = halfr R S s α β (x, f) := fun x f => by rw [Real.norm_eq_abs, _root_.abs_of_nonneg (halfr_nn S s α β _)]
  have i2 : Integrable fun x => ∫ f, halfr R S s α β (x, f) :=
    Integrable.mono' iG m.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, _root_.abs_of_nonneg (integral_nonneg fun f => halfr_nn S s α β _)]; exact b x)
  have iT : Integrable (halfr R S s α β) := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff m.aestronglyMeasurable).2 ⟨Eventually.of_forall i1, ?_⟩
    simp only [en]
    exact i2
  refine ⟨iT, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at iT)]
  refine (integral_mono i2 iG b).trans (le_of_eq ?_)
  rw [integral_mul_left, integral_gaussian]
  have hp : 0 < √(Real.pi * ε) := by positivity
  have e1 : √(Real.pi / (1 / ε)) = √(Real.pi * ε) := by congr 1; field_simp
  have e2 : Nx ε R ^ 2 = 1 / √(Real.pi * ε) * Real.exp (-(R ^ 2 / (2 * ε))) := by
    unfold Nx
    rw [mul_pow, gN_sq hε, ← Real.exp_nat_mul]
    congr 2
    push_cast
    field_simp
    ring
  have e3 : Real.exp (-(R ^ 2 / ε)) = Real.exp (-(R ^ 2 / (2 * ε))) * Real.exp (-(R ^ 2 / (2 * ε))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e1, e2, e3]
  generalize Real.exp (-(R ^ 2 / (2 * ε))) = T
  field_simp
  ring

end CFT.WavePacket
