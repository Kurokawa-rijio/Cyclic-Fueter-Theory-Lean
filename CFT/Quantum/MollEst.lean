/-
  磨きの評価（VI.8、流れによる不変の道具）。

  k ≥ 0、c₀ = ∫k > 0、M₁ = ∫k|τx| < ∞。w が L-Lipschitz で有界なら
      |w_δ(z) − c₀w(z)| ≤ LδM₁（`sm_near`）、
      |S(x − y) − (Sx − y)| ≤ κ|y| なら |w_δ(Sz) − (w ∘ S)_δ(z)| ≤ LκδM₁（`sm_com`）
-/
import CFT.Quantum.MollHat

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {K O : Set E} {δ : ℝ} {w : E × (E →L[ℝ] ℝ) → ℝ}

theorem kk_nn (x : E × Vn E) : 0 ≤ kk μ x := mul_nonneg (bu E).nonneg (kap_nn _)
theorem kk_cont : Continuous (kk (E := E) μ) := ((bu E).continuous.comp continuous_fst).mul (kap_cont.comp continuous_snd)
theorem bu_int : Integrable (fun x => bu E x) μ := (bu E).continuous.integrable_of_hasCompactSupport (bu E).hasCompactSupport
theorem kk_int : Integrable (kk (E := E) μ) (μ.prod volume) := by
  have i : Integrable (kap (E := E) μ) := by simpa using kap_int (μ := μ) 0
  exact bu_int.prod_mul i

/-- c₀（定義） -/
noncomputable def c0 (μ : Measure E) : ℝ := ∫ x : E × Vn E, kk μ x ∂(μ.prod volume)
/-- M₁（定義） -/
noncomputable def M1 (μ : Measure E) : ℝ := ∫ x : E × Vn E, kk μ x * ‖ta x‖ ∂(μ.prod volume)

theorem c0_pos : 0 < c0 (E := E) μ := by
  have e : c0 (E := E) μ = (∫ x, bu E x ∂μ) * ∫ P, kap (E := E) μ P := integral_prod_mul _ _
  rw [e]
  exact mul_pos (bu E).integral_pos kap_pos

theorem dl_norm (P : Vn E) : ‖dl P‖ ≤ ‖(Te E : E →L[ℝ] Vn E)‖ * ‖P‖ := by
  unfold dl
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm, mul_comm]

theorem ta_cont : Continuous (ta : E × Vn E → E × (E →L[ℝ] ℝ)) := ta_emb.continuous

/-- 定理（中）：一次のモーメント -/
theorem mom_int : Integrable (fun x : E × Vn E => kk μ x * ‖ta x‖) (μ.prod volume) := by
  set A := ‖(Te E : E →L[ℝ] Vn E)‖
  have i := (bu_int (μ := μ)).prod_mul (kap_int (μ := μ) 1)
  refine (i.const_mul (2 + A)).mono' (kk_cont.mul ta_cont.norm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (kk_nn x) (norm_nonneg _)), pow_one]
  show bu E x.1 * kap μ x.2 * ‖ta x‖ ≤ (2 + A) * (bu E x.1 * ((1 + ‖x.2‖) * kap μ x.2))
  have A0 : 0 ≤ A := norm_nonneg _
  by_cases hx : ‖x.1‖ ≤ 2
  · have h1 : ‖ta x‖ ≤ (2 + A) * (1 + ‖x.2‖) := by
      refine max_le ?_ ?_
      · show ‖x.1‖ ≤ _; nlinarith [norm_nonneg x.2, mul_nonneg A0 (norm_nonneg x.2)]
      · refine (dl_norm x.2).trans ?_; nlinarith [norm_nonneg x.2, mul_nonneg A0 (norm_nonneg x.2)]
    calc _ ≤ bu E x.1 * kap μ x.2 * ((2 + A) * (1 + ‖x.2‖)) := mul_le_mul_of_nonneg_left h1 (kk_nn x)
      _ = _ := by ring
  · have h1 : bu E x.1 = 0 := (bu E).zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hx).le)
    rw [h1]; simp

theorem M1_nn : 0 ≤ M1 (E := E) μ := integral_nonneg fun x => mul_nonneg (kk_nn x) (norm_nonneg _)

theorem sm_int (hw : Continuous w) {A : ℝ} (hA : ∀ z, |w z| ≤ A) {f : E × Vn E → E × (E →L[ℝ] ℝ)} (hf : Continuous f) :
    Integrable (fun x : E × Vn E => kk μ x * w (f x)) (μ.prod volume) := by
  refine (kk_int.mul_const A).mono' (kk_cont.mul (hw.comp hf)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (kk_nn x), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hA _) (kk_nn x)

theorem sh_cont (δ : ℝ) (z : E × (E →L[ℝ] ℝ)) : Continuous fun x : E × Vn E => z - δ • ta x := continuous_const.sub (ta_cont.const_smul δ)

theorem smz {δ : ℝ} (hδ : 0 ≤ δ) (z : E × (E →L[ℝ] ℝ)) : ‖δ • z‖ = δ * ‖z‖ := by
  have h := norm_smul δ z
  rw [Real.norm_of_nonneg hδ] at h
  exact h

/-- 補題（中）：二つの積分の差 -/
theorem kk_dif {f g : E × Vn E → ℝ} (i : Integrable (fun x => kk μ x * f x) (μ.prod volume)) (j : Integrable (fun x => kk μ x * g x) (μ.prod volume)) {c : ℝ}
    (h : ∀ x, |f x - g x| ≤ c * ‖ta x‖) : |(∫ x, kk μ x * f x ∂(μ.prod volume)) - ∫ x, kk μ x * g x ∂(μ.prod volume)| ≤ c * M1 μ := by
  rw [← integral_sub i j]
  unfold M1
  rw [← integral_mul_left, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (mom_int.const_mul c) (Eventually.of_forall fun x => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (kk_nn x), Real.norm_eq_abs]
  calc _ ≤ kk μ x * (c * ‖ta x‖) := mul_le_mul_of_nonneg_left (h x) (kk_nn x)
    _ = _ := by ring

variable {A L : ℝ}

/-- 定理（中・主）：w_δ は c₀w に近い -/
theorem sm_near (hw : Continuous w) (hA : ∀ z, |w z| ≤ A) (hL : ∀ z z', |w z - w z'| ≤ L * ‖z - z'‖) (hδ : 0 ≤ δ) (z : E × (E →L[ℝ] ℝ)) :
    |sm μ δ w z - c0 μ * w z| ≤ L * δ * M1 μ := by
  have e : c0 μ * w z = ∫ x : E × Vn E, kk μ x * w z ∂(μ.prod volume) := (integral_mul_right _ _).symm
  rw [e]
  refine kk_dif (sm_int hw hA (sh_cont δ z)) (kk_int.mul_const _) fun x => (hL _ _).trans_eq ?_
  rw [sub_sub_cancel_left, norm_neg, smz hδ, mul_assoc]

/-- 定理（重・主）：流れとの交換 -/
theorem sm_com (hw : Continuous w) (hA : ∀ z, |w z| ≤ A) (hL : ∀ z z', |w z - w z'| ≤ L * ‖z - z'‖) (L0 : 0 ≤ L) (hδ : 0 ≤ δ) {S : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)} (cS : Continuous S) {κ : ℝ}
    (hS : ∀ x y, ‖S (x - y) - (S x - y)‖ ≤ κ * ‖y‖) (z : E × (E →L[ℝ] ℝ)) : |sm μ δ (fun z => w (S z)) z - sm μ δ w (S z)| ≤ L * κ * δ * M1 μ := by
  refine kk_dif (sm_int hw hA (cS.comp (sh_cont δ z))) (sm_int hw hA (sh_cont δ (S z))) fun x => (hL _ _).trans ?_
  have h := hS z (δ • ta x)
  rw [smz hδ] at h
  calc _ ≤ L * (κ * (δ * ‖ta x‖)) := mul_le_mul_of_nonneg_left h L0
    _ = _ := by ring

/-- 定理（中）：大きさ -/
theorem sm_bd (hw : Continuous w) (hA : ∀ z, |w z| ≤ A) (z : E × (E →L[ℝ] ℝ)) : |sm μ δ w z| ≤ c0 μ * A := by
  unfold sm c0
  rw [← integral_mul_right, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (kk_int.mul_const A) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (kk_nn x), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hA _) (kk_nn x)

/-- 定理（中）：連続な族では連続 -/
theorem sm_param {T : Type} [TopologicalSpace T] [FirstCountableTopology T] {W : T → E × (E →L[ℝ] ℝ) → ℝ} (hW : Continuous fun p : T × (E × (E →L[ℝ] ℝ)) => W p.1 p.2) (hA : ∀ t z, |W t z| ≤ A) :
    Continuous fun p : T × (E × (E →L[ℝ] ℝ)) => sm μ δ (W p.1) p.2 := by
  unfold sm
  refine continuous_of_dominated (F := fun (p : T × (E × (E →L[ℝ] ℝ))) (x : E × Vn E) => kk μ x * W p.1 (p.2 - δ • ta x)) (bound := fun x => kk μ x * A) (fun p => ?_) (fun p => ?_) (kk_int.mul_const A) (Eventually.of_forall fun x => ?_)
  · have h1 : Continuous fun x : E × Vn E => ((p.1, p.2 - δ • ta x) : T × (E × (E →L[ℝ] ℝ))) := continuous_const.prod_mk (sh_cont δ p.2)
    exact (kk_cont.mul (hW.comp h1)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (kk_nn x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hA _ _) (kk_nn x)
  · have h1 : Continuous fun p : T × (E × (E →L[ℝ] ℝ)) => ((p.1, p.2 - δ • ta x) : T × (E × (E →L[ℝ] ℝ))) := continuous_fst.prod_mk (continuous_snd.sub continuous_const)
    exact continuous_const.mul (hW.comp h1)

/-- 補題（中）：q の台 -/
theorem sm_zero (h : Wt K δ w) (hδ : 0 < δ) {z : E × (E →L[ℝ] ℝ)} (hz : z.1 ∉ K) : sm μ δ w z = 0 := by
  unfold sm
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
  show kk μ x * w (z - δ • ta x) = 0
  by_cases hw : w (z - δ • ta x) = 0
  · rw [hw, mul_zero]
  · have h1 : 2 < ‖x.1‖ := by
      by_contra hn
      refine hz (h.k _ hw z.1 ?_)
      show ‖z.1 - (z.1 - δ • x.1)‖ ≤ 2 * δ
      rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (not_lt.1 hn) hδ.le
    have h2 : bu E x.1 = 0 := (bu E).zero_of_le_dist (by rw [dist_zero_right]; exact h1.le)
    unfold kk
    rw [h2, zero_mul, zero_mul]

end CFT.Semiclassical

