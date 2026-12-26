/-
  固有関数の有限和の波（VI.8-B の道具）。

  χ_i は −ε²χ″ + Vχ = E_iχ の実の解。u(η, f) = Σ_{i∈s}(α_i + iβ_i)e^{iν_iη}χ_i(f)、ν_i = (E_i − ε)/2ε は
  ∂_ηu = (i/2ε)(h_f − ε)u をみたす（`finite_wave`）。χ_i が指数関数で小さいなら、波も一様に小さい（`finite_small`）。
-/
import CFT.Quantum.ModulatedGrowth

namespace CFT.ModEnergy

open Finset

variable {ι : Type*} {ε : ℝ} (s : Finset ι) (E α β : ι → ℝ) (χ χ1 : ι → ℝ → ℝ)

/-- 振動数 ν = (E − ε)/2ε（定義） -/
noncomputable def nu (ε : ℝ) (E : ι → ℝ) (i : ι) : ℝ := (E i - ε) / (2 * ε)

/-- 係数 (α + iβ)e^{iνη} の実部と虚部（定義） -/
noncomputable def cA (ε : ℝ) (E α β : ι → ℝ) (i : ι) (η : ℝ) : ℝ := α i * Real.cos (nu ε E i * η) - β i * Real.sin (nu ε E i * η)
noncomputable def cB (ε : ℝ) (E α β : ι → ℝ) (i : ι) (η : ℝ) : ℝ := α i * Real.sin (nu ε E i * η) + β i * Real.cos (nu ε E i * η)

theorem cA_deriv (i : ι) (η : ℝ) : HasDerivAt (cA ε E α β i) (-(nu ε E i * cB ε E α β i η)) η := by
  have h : HasDerivAt (fun η : ℝ => nu ε E i * η) (nu ε E i) η := by simpa using (hasDerivAt_id η).const_mul (nu ε E i)
  refine ((h.cos.const_mul (α i)).sub (h.sin.const_mul (β i))).congr_deriv ?_
  unfold cB
  ring

theorem cB_deriv (i : ι) (η : ℝ) : HasDerivAt (cB ε E α β i) (nu ε E i * cA ε E α β i η) η := by
  have h : HasDerivAt (fun η : ℝ => nu ε E i * η) (nu ε E i) η := by simpa using (hasDerivAt_id η).const_mul (nu ε E i)
  refine ((h.sin.const_mul (α i)).add (h.cos.const_mul (β i))).congr_deriv ?_
  unfold cA
  ring

/-- 有限和 Σ_i w_ic_i(η)χ_i(f)（定義） -/
noncomputable def cb (w : ι → ℝ) (c : ι → ℝ → ℝ) (χ : ι → ℝ → ℝ) (η f : ℝ) : ℝ := ∑ i ∈ s, w i * c i η * χ i f

theorem cb_df {w : ι → ℝ} {c : ι → ℝ → ℝ} {χ χ' : ι → ℝ → ℝ} {η f : ℝ} (h : ∀ i ∈ s, HasDerivAt (χ i) (χ' i f) f) :
    HasDerivAt (cb s w c χ η) (cb s w c χ' η f) f :=
  HasDerivAt.sum fun i hi => (h i hi).const_mul (w i * c i η)

theorem cb_dt {w : ι → ℝ} {c c' : ι → ℝ → ℝ} {χ : ι → ℝ → ℝ} {η f : ℝ} (h : ∀ i, HasDerivAt (c i) (c' i η) η) :
    HasDerivAt (fun η => cb s w c χ η f) (cb s w c' χ η f) η :=
  HasDerivAt.sum fun i _ => ((h i).const_mul (w i)).mul_const (χ i f)

/-- 定理（中・主）：有限和は `Wave` -/
theorem finite_wave (hε : ε ≠ 0) (h0 : ∀ i ∈ s, ∀ f, HasDerivAt (χ i) (χ1 i f) f)
    (h1 : ∀ i ∈ s, ∀ f, HasDerivAt (χ1 i) ((V f - E i) / ε ^ 2 * χ i f) f) :
    Wave ε (cb s 1 (cA ε E α β) χ) (cb s 1 (cB ε E α β) χ) (cb s 1 (cA ε E α β) χ1) (cb s 1 (cB ε E α β) χ1)
      (cb s E (cA ε E α β) χ) (cb s E (cB ε E α β) χ) (cb s E (cA ε E α β) χ1) (cb s E (cB ε E α β) χ1) := by
  have e2 : ∀ (c : ι → ℝ → ℝ) (η f : ℝ), cb s 1 c (fun i f => (V f - E i) / ε ^ 2 * χ i f) η f = (V f * cb s 1 c χ η f - cb s E c χ η f) / ε ^ 2 :=
    fun c η f => by
      unfold cb
      rw [mul_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.one_apply]
      ring
  have eA : ∀ (χ : ι → ℝ → ℝ) (η f : ℝ), cb s 1 (fun i η => -(nu ε E i * cB ε E α β i η)) χ η f
      = -(cb s E (cB ε E α β) χ η f - ε * cb s 1 (cB ε E α β) χ η f) / (2 * ε) := fun χ η f => by
    unfold cb
    rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.one_apply, nu]
    ring
  have eB : ∀ (χ : ι → ℝ → ℝ) (η f : ℝ), cb s 1 (fun i η => nu ε E i * cA ε E α β i η) χ η f
      = (cb s E (cA ε E α β) χ η f - ε * cb s 1 (cA ε E α β) χ η f) / (2 * ε) := fun χ η f => by
    unfold cb
    rw [mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.one_apply, nu]
    ring
  exact {
    fa := fun η f => cb_df s fun i hi => h0 i hi f
    fb := fun η f => cb_df s fun i hi => h0 i hi f
    fa1 := fun η f => (cb_df s (χ' := fun i f => (V f - E i) / ε ^ 2 * χ i f) fun i hi => h1 i hi f).congr_deriv (e2 _ η f)
    fb1 := fun η f => (cb_df s (χ' := fun i f => (V f - E i) / ε ^ 2 * χ i f) fun i hi => h1 i hi f).congr_deriv (e2 _ η f)
    fm := fun η f => cb_df s fun i hi => h0 i hi f
    fn := fun η f => cb_df s fun i hi => h0 i hi f
    ta := fun η f => (cb_dt s (c' := fun i η => -(nu ε E i * cB ε E α β i η)) fun i => cA_deriv E α β i η).congr_deriv (eA χ η f)
    tb := fun η f => (cb_dt s (c' := fun i η => nu ε E i * cA ε E α β i η) fun i => cB_deriv E α β i η).congr_deriv (eB χ η f)
    ta1 := fun η f => (cb_dt s (c' := fun i η => -(nu ε E i * cB ε E α β i η)) fun i => cA_deriv E α β i η).congr_deriv (eA χ1 η f)
    tb1 := fun η f => (cb_dt s (c' := fun i η => nu ε E i * cA ε E α β i η) fun i => cB_deriv E α β i η).congr_deriv (eB χ1 η f) }

theorem cA_le (i : ι) (η : ℝ) : |cA ε E α β i η| ≤ |α i| + |β i| := by
  unfold cA
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem cB_le (i : ι) (η : ℝ) : |cB ε E α β i η| ≤ |α i| + |β i| := by
  unfold cB
  refine (abs_add _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem cb_le {w M D : ι → ℝ} {c : ι → ℝ → ℝ} {χ : ι → ℝ → ℝ} (hc : ∀ i η, |c i η| ≤ M i) (hD : ∀ i ∈ s, ∀ f, |χ i f| ≤ D i * Real.exp (-|f|))
    (hw : ∀ i, |w i| ≤ 1 + |E i|) (η f : ℝ) : |cb s w c χ η f| ≤ (∑ i ∈ s, (1 + |E i|) * M i * D i) * Real.exp (-|f|) := by
  unfold cb
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hM : 0 ≤ M i := (abs_nonneg _).trans (hc i 0)
  rw [abs_mul, abs_mul]
  calc |w i| * |c i η| * |χ i f| ≤ (1 + |E i|) * M i * (D i * Real.exp (-|f|)) :=
        mul_le_mul (mul_le_mul (hw i) (hc i η) (abs_nonneg _) (by positivity)) (hD i hi f) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- 定理（中・主）：有限和は一様に小さい -/
theorem finite_small {D : ι → ℝ} (hD0 : ∀ i, 0 ≤ D i) (h0 : ∀ i ∈ s, ∀ f, |χ i f| ≤ D i * Real.exp (-|f|)) (h1 : ∀ i ∈ s, ∀ f, |χ1 i f| ≤ D i * Real.exp (-|f|)) :
    Small (∑ i ∈ s, (1 + |E i|) * (|α i| + |β i|) * D i)
      (cb s 1 (cA ε E α β) χ) (cb s 1 (cB ε E α β) χ) (cb s 1 (cA ε E α β) χ1) (cb s 1 (cB ε E α β) χ1)
      (cb s E (cA ε E α β) χ) (cb s E (cB ε E α β) χ) (cb s E (cA ε E α β) χ1) (cb s E (cB ε E α β) χ1) := by
  have w1 : ∀ i, |(1 : ι → ℝ) i| ≤ 1 + |E i| := fun i => by rw [Pi.one_apply, abs_one]; linarith [abs_nonneg (E i)]
  have w2 : ∀ i, |E i| ≤ 1 + |E i| := fun i => by linarith
  have a := cA_le (ε := ε) E α β
  have b := cB_le (ε := ε) E α β
  exact {
    C0 := sum_nonneg fun i _ => mul_nonneg (by positivity) (hD0 i)
    a := cb_le s E a h0 w1
    b := cb_le s E b h0 w1
    a1 := cb_le s E a h1 w1
    b1 := cb_le s E b h1 w1
    m := cb_le s E a h0 w2
    n := cb_le s E b h0 w2
    m1 := cb_le s E a h1 w2
    n1 := cb_le s E b h1 w2 }

end CFT.ModEnergy
