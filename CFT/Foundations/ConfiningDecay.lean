/-
  閉じ込めの方程式 F″ = pF の L² の解は、微分も含めて指数関数で小さくなる（VI.8-B の道具）。

  p は連続な偶関数で、|x| ≥ a なら p ≥ 1。F ∈ L² なら |F(x)|、|F′(x)| ≤ Ce^{−|x|}（`l2_decay`）。
  多項式を掛けた関数の部分積分に使う。
-/
import CFT.Foundations.ConfiningSpectrum

open MeasureTheory Set Filter Topology

namespace CFT.LinearOde

variable {p : ℝ → ℝ}

theorem inv_cosh_le (y : ℝ) : 1 / Real.cosh y ≤ 2 * Real.exp (-y) := by
  rw [div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq]
  have h1 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos y, Real.exp_pos (-y), mul_pos (Real.exp_pos (-y)) (Real.exp_pos (-y))]

/-- 補題（中）：右の端での形。L² の解は、減衰する解の定数倍 -/
theorem right_multiple (hp : Continuous p) {a : ℝ} (h1 : ∀ x, a ≤ x → 1 ≤ p x) {F F' : ℝ → ℝ} (hF : IsSol p F F')
    (hI : IntegrableOn (fun x => F x ^ 2) (Ici a)) : ∃ r r' : ℝ → ℝ, ∃ α : ℝ, IsSol p r r' ∧
      (∀ x, a ≤ x → 0 < r x ∧ r x ≤ 1 / Real.cosh (x - a)) ∧ (∀ x, F x = α * r x) ∧ ∀ x, F' x = α * r' x := by
  obtain ⟨r, r', s, s', w, hr, hs, hw, W, b⟩ := basis_exists hp h1
  obtain ⟨A, hA⟩ : ∃ A, A = F 0 * s' 0 - F' 0 * s 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = F 0 * r' 0 - F' 0 * r 0 := ⟨_, rfl⟩
  have e : ∀ x, w * F x = A * r x - B * s x := fun x => by
    rw [cramer (F := F x) (F' := F' x) (W x), wronskian_const hF hs x 0, wronskian_const hF hr x 0, hA, hB]
  have hB0 : B = 0 := by
    by_contra hn
    have i1 : IntegrableOn (fun x => r x ^ 2) (Ici a) := by
      refine Integrable.mono' ((lor_int a).integrableOn) ((continuous_iff_continuousAt.2 fun x => (hr x).1.continuousAt).pow 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
      obtain ⟨⟨b1, b2⟩, -⟩ := b x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have b3 := pow_le_pow_left b1.le b2 2
      rw [div_pow, one_pow, one_div] at b3
      exact b3.trans (inv_anti₀ (by positivity) (one_add_sq_le_cosh_sq _))
    have i2 : IntegrableOn (fun x => 2 * A ^ 2 * r x ^ 2 + 2 * w ^ 2 * F x ^ 2) (Ici a) := (i1.const_mul (2 * A ^ 2)).add (hI.const_mul (2 * w ^ 2))
    have i3 : IntegrableOn (fun _ : ℝ => B ^ 2) (Ici a) := by
      refine Integrable.mono' i2 aestronglyMeasurable_const ?_
      refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
      have b1 := (b x hx).2
      have e1 := e x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have e2 : (B * s x) ^ 2 = (A * r x - w * F x) ^ 2 := by rw [e1]; ring
      have e3 : B ^ 2 ≤ (B * s x) ^ 2 := by
        rw [mul_pow]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ b1)
      nlinarith [sq_nonneg (A * r x + w * F x)]
    rw [integrableOn_const] at i3
    rcases i3 with i3 | i3
    · exact hn (pow_eq_zero_iff two_ne_zero |>.1 i3)
    · rw [Real.volume_Ici] at i3
      exact lt_irrefl _ i3
  have e2 : ∀ x, F x = A / w * r x := fun x => by
    have e1 := e x
    rw [hB0, zero_mul, sub_zero] at e1
    field_simp
    linarith
  refine ⟨r, r', A / w, hr, fun x hx => (b x hx).1, e2, fun x => ?_⟩
  have h2 : HasDerivAt F (A / w * r' x) x := by
    rw [show F = fun x => A / w * r x from funext e2]
    exact (hr x).1.const_mul _
  exact (hF x).1.unique h2

/-- 補題（中）：正で減衰する解の微分も小さい：|r′(x)| ≤ r(x − 1)（x − 1 ≥ a） -/
theorem recessive_deriv {r r' : ℝ → ℝ} (hr : IsSol p r r') {a : ℝ} (h1 : ∀ x, a ≤ x → 1 ≤ p x) (hb : ∀ x, a ≤ x → 0 < r x ∧ r x ≤ 1 / Real.cosh (x - a))
    {x : ℝ} (hx : a + 1 ≤ x) : |r' x| ≤ r (x - 1) := by
  -- r′ は [a, ∞) で増加
  have mono : ∀ y z, a ≤ y → y ≤ z → r' y ≤ r' z := fun y z hy hyz => by
    have := mono_Ici (f := r') (f' := fun x => p x * r x) (b := y) (fun x _ => (hr x).2)
      (fun x hx => mul_nonneg (zero_le_one.trans (h1 x (hy.trans hx))) (hb x (hy.trans hx)).1.le)
    exact this z hyz
  -- r′ ≤ 0：正なら r は増大し、減衰に反する
  have neg : r' x ≤ 0 := by
    by_contra hn
    push_neg at hn
    have hxa : a ≤ x := by linarith
    have g := growth hr (fun y hy => h1 y (hxa.trans hy)) (hb x hxa).1 hn.le
    have lim : Tendsto (fun y => 2 * Real.exp (-(y - a))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun y : ℝ => y - a) atTop atTop := tendsto_atTop_add_const_right _ (-a) tendsto_id
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero).comp h2).const_mul 2
      rwa [mul_zero] at this
    have ev := (lim.eventually (gt_mem_nhds (hb x hxa).1)).and (eventually_ge_atTop x)
    obtain ⟨y, hy1, hy2⟩ := ev.exists
    have k1 := (g y hy2).1
    have k2 := (hb y (hxa.trans hy2)).2.trans (inv_cosh_le _)
    have k3 : r x ≤ r x * Real.cosh (y - x) := le_mul_of_one_le_right (hb x hxa).1.le (Real.one_le_cosh _)
    linarith
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope r r' (show x - 1 < x by linarith)
    (continuous_iff_continuousAt.2 fun x => (hr x).1.continuousAt).continuousOn fun y _ => (hr y).1
  have e1 : r' ξ = r x - r (x - 1) := by rw [he]; ring
  have m := mono ξ x (by linarith [hξ.1]) hξ.2.le
  rw [abs_of_nonpos neg]
  have := (hb x (by linarith)).1
  linarith

end CFT.LinearOde
