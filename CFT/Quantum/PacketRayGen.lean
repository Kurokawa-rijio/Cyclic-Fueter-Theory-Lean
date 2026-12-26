/-
  固有関数の和 Σg_i(x)χ_i(f) の、x > 0 での大きさ（VI.8-C の道具）。

  （1）Σ|g_i(x)|² ≤ H(x)（x > 0）なら ∫_{x>0}|Σg_iχ_i|² ≤ ∫H（`half_gen`）
  （2）∫_{x>0}|ε∂_xΨ_r|² ≤ 32εe^{−R²/4ε}（`psirx_half`）
-/
import CFT.Quantum.PacketRayDeriv

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex CFT.ModEnergy CFT.Coherent CFT.Superpose

variable {ε R A : ℝ} {ι : Type}

/-- x > 0 に限った |F|²（定義） -/
noncomputable def halfg (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun x => ‖F (x, q.2)‖ ^ 2) q.1

theorem halfg_nn (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : 0 ≤ halfg F q := indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem halfg_eq (F : ℝ × ℝ → ℂ) {q : ℝ × ℝ} (hq : 0 < q.1) : halfg F q = ‖F q‖ ^ 2 := by
  unfold halfg
  rw [indicator_of_mem (show q.1 ∈ Ioi (0 : ℝ) from hq)]

theorem halfg_meas {F : ℝ × ℝ → ℂ} (hF : StronglyMeasurable F) : StronglyMeasurable (halfg F) := by
  have e : halfg F = (Prod.fst ⁻¹' Ioi (0 : ℝ)).indicator fun q => ‖F q‖ ^ 2 := funext fun q => by
    unfold halfg
    by_cases hq : 0 < q.1
    · rw [indicator_of_mem (show q.1 ∈ Ioi (0 : ℝ) from hq), indicator_of_mem (show q ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from hq)]
    · rw [indicator_of_not_mem (show q.1 ∉ Ioi (0 : ℝ) from hq), indicator_of_not_mem (show q ∉ Prod.fst ⁻¹' Ioi (0 : ℝ) from hq)]
  rw [e]
  exact (hF.norm.pow 2).indicator (measurableSet_Ioi.preimage measurable_fst)

/-- 定理（中・主） -/
theorem half_gen (S : Eig ε ι) (s : Finset ι) {g : ι → ℝ → ℂ} {F : ℝ × ℝ → ℂ} (e : ∀ x f, F (x, f) = ∑ i ∈ s, g i x * S.χ i f) (hF : StronglyMeasurable F)
    {H : ℝ → ℝ} (iH : Integrable H) (H0 : ∀ x, 0 ≤ H x) (b : ∀ x, 0 < x → ∑ i ∈ s, ‖g i x‖ ^ 2 ≤ H x) :
    Integrable (halfg F) ∧ ∫ q, halfg F q ≤ ∫ x, H x := by
  have m := halfg_meas hF
  have key : ∀ g : ι → ℂ, Integrable fun f => ‖∑ i ∈ s, g i * S.χ i f‖ ^ 2 := fun g => by
    have hc : Continuous fun f => ∑ i ∈ s, g i * (S.χ i f : ℂ) :=
      continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_ofReal.comp (S.cont i))
    refine sq_int hc (A := ∑ i ∈ s, ‖g i‖ * S.D i) (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (S.D0 i)) fun f => ?_
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_real, mul_assoc]
    exact mul_le_mul_of_nonneg_left (S.b0 i f) (norm_nonneg _)
  have i1 : ∀ x, Integrable fun f => halfg F (x, f) := fun x => by
    unfold halfg
    by_cases hx : 0 < x
    · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), e]
      exact key fun i => g i x
    · simp only [indicator_of_not_mem (show x ∉ Ioi (0 : ℝ) from hx)]
      exact integrable_zero _ _ _
  have b2 : ∀ x, ∫ f, halfg F (x, f) ≤ H x := fun x => by
    unfold halfg
    by_cases hx : 0 < x
    · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), e]
      rw [coef_sq S s fun i => g i x]
      exact b x hx
    · simp only [indicator_of_not_mem (show x ∉ Ioi (0 : ℝ) from hx), integral_zero]
      exact H0 x
  have en : ∀ x f, ‖halfg F (x, f)‖ = halfg F (x, f) := fun x f => by rw [Real.norm_eq_abs, _root_.abs_of_nonneg (halfg_nn F _)]
  have i2 : Integrable fun x => ∫ f, halfg F (x, f) :=
    Integrable.mono' iH m.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, _root_.abs_of_nonneg (integral_nonneg fun f => halfg_nn F _)]; exact b2 x)
  have iT : Integrable (halfg F) := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff m.aestronglyMeasurable).2 ⟨Eventually.of_forall i1, ?_⟩
    simp only [en]
    exact i2
  refine ⟨iT, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [Measure.volume_eq_prod] at iT)]
  exact integral_mono i2 iH b2

theorem psirx_meas (hε : 0 < ε) (hR : 0 < R) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (h : CF A (psi1 R S s α β)) : StronglyMeasurable (psirx R S s α β) := by
  have e : psirx R S s α β = fun q => psiTx R S s α β q - sup nu0 (psi1 R S s α β) q := funext fun q => by rw [psiTx_split]; ring
  have hr : 0 < R / 2 := by positivity
  have c1 : ∀ ν, Continuous (ph1 ε (R / 2) ν) := fun ν => continuous_iff_continuousAt.2 fun x => (ph1_deriv hε hr x).continuousAt
  have c : Continuous (psiTx R S s α β) :=
    continuous_const.mul (continuous_finset_sum _ fun i _ => (continuous_const.mul ((c1 _).comp continuous_fst)).mul (continuous_ofReal.comp ((S.cont i).comp continuous_snd)))
  rw [e]
  exact c.stronglyMeasurable.sub (sup_meas h.fam)

/-- 定理（中・主） -/
theorem psirx_half (hε : 0 < ε) (hR : 0 < R) (h1 : 2 * ε ≤ (R / 2) ^ 2) (S : Eig ε ι) (s : Finset ι) (α β : ι → ℝ) (hs : ∑ i ∈ s, (α i ^ 2 + β i ^ 2) ≤ 1)
    (h : CF A (psi1 R S s α β)) :
    Integrable (halfg fun q => (ε : ℂ) * psirx R S s α β q) ∧ ∫ q, halfg (fun q => (ε : ℂ) * psirx R S s α β q) q ≤ 32 * ε * Real.exp (-(R ^ 2 / (4 * ε))) := by
  set Q := 16 * ε * Nx ε R ^ 2 * Real.exp (-(R ^ 2 / (4 * ε))) with hQ
  have Q0 : 0 ≤ Q := by positivity
  have hb : 0 < 1 / (2 * ε) := by positivity
  have w := half_gen S s (F := fun q => (ε : ℂ) * psirx R S s α β q)
    (g := fun i x => (ε : ℂ) * (Nx ε R * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra1 ε (R / 2) (nu ε S.E i) x))
    (fun x f => by unfold psirx; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (stronglyMeasurable_const.mul (psirx_meas hε hR S s α β h)) (H := fun x => Q * Real.exp (-(1 / (2 * ε)) * x ^ 2)) ((integrable_exp_neg_mul_sq hb).const_mul Q)
    (fun x => by positivity) (fun x hx => by
      have b : ∀ i ∈ s, ‖(ε : ℂ) * (Nx ε R * ci' α β i * -(2 * Real.sin (Real.pi * nu ε S.E i)) * ra1 ε (R / 2) (nu ε S.E i) x)‖ ^ 2
          ≤ (α i ^ 2 + β i ^ 2) * (Q * Real.exp (-(1 / (2 * ε)) * x ^ 2)) := fun i _ => by
        have r := pow_le_pow_left₀ (norm_nonneg _) (ra1_small hε (by positivity : 0 < R / 2) h1 (nu_ge S hε i) hx.le) 2
        have e2 : (2 / √ε * (Real.exp (-(x ^ 2 / (4 * ε))) * Real.exp (-((R / 2) ^ 2 / (2 * ε))))) ^ 2 = 4 / ε * (Real.exp (-(1 / (2 * ε)) * x ^ 2) * Real.exp (-(R ^ 2 / (4 * ε)))) := by
          rw [mul_pow, div_pow, Real.sq_sqrt hε.le, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          have a1 : ((2 : ℕ) : ℝ) * -(x ^ 2 / (4 * ε)) = -(1 / (2 * ε)) * x ^ 2 := by push_cast; field_simp; ring
          have a2 : ((2 : ℕ) : ℝ) * -((R / 2) ^ 2 / (2 * ε)) = -(R ^ 2 / (4 * ε)) := by push_cast; field_simp; ring
          rw [a1, a2]
          norm_num
        rw [e2] at r
        have c : ‖ci' α β i‖ ^ 2 = α i ^ 2 + β i ^ 2 := by
          unfold ci'; rw [Complex.norm_eq_abs, Complex.sq_abs, normSq_add_mul_I]
        have sn : ‖-(2 * (Real.sin (Real.pi * nu ε S.E i) : ℂ))‖ ^ 2 ≤ 4 := by
          rw [norm_neg, norm_mul, norm_real, mul_pow, Real.norm_eq_abs, _root_.sq_abs]
          norm_num
          exact Real.abs_sin_le_one _
        rw [norm_mul, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, mul_pow, c, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, _root_.sq_abs, _root_.sq_abs]
        have k := mul_le_mul sn r (sq_nonneg _) (by norm_num)
        have k2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ε ^ 2 * Nx ε R ^ 2 * (α i ^ 2 + β i ^ 2))
        have e3 : ε ^ 2 * Nx ε R ^ 2 * (α i ^ 2 + β i ^ 2) * (4 * (4 / ε * (Real.exp (-(1 / (2 * ε)) * x ^ 2) * Real.exp (-(R ^ 2 / (4 * ε))))))
            = (α i ^ 2 + β i ^ 2) * (Q * Real.exp (-(1 / (2 * ε)) * x ^ 2)) := by
          rw [hQ]
          generalize Real.exp (-(1 / (2 * ε)) * x ^ 2) = T1
          generalize Real.exp (-(R ^ 2 / (4 * ε))) = T2
          field_simp
          ring
        rw [e3] at k2
        linarith
      refine (Finset.sum_le_sum b).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) hs)
  refine ⟨w.1, w.2.trans ?_⟩
  rw [integral_mul_left, integral_gaussian]
  have hp : 0 < √(Real.pi * ε) := by positivity
  have e1 : √(Real.pi / (1 / (2 * ε))) = √2 * √(Real.pi * ε) := by rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp; ring
  have e2 : Nx ε R ^ 2 ≤ 1 / √(Real.pi * ε) := by
    unfold Nx
    rw [mul_pow, gN_sq hε]
    refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ R ^ 2 / (4 * ε) := by positivity
    linarith
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [e1, hQ]
  have E0 := Real.exp_pos (-(R ^ 2 / (4 * ε)))
  have t : Nx ε R ^ 2 * √(Real.pi * ε) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right e2 hp.le
    rwa [one_div_mul_cancel hp.ne'] at this
  have t2 : √2 * (Nx ε R ^ 2 * √(Real.pi * ε)) ≤ 2 := by
    have := mul_le_mul h2 t (by positivity) (by norm_num)
    linarith
  have := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ 16 * ε * Real.exp (-(R ^ 2 / (4 * ε))))
  linarith

end CFT.WavePacket
