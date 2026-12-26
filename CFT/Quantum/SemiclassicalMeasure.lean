/-
  半古典極限は正の測度の Fourier 変換（VI.8）。

  （1）運動量の切り取り χ_R(P) = max(0, 1 − |P|/R) との差は C/R（`tail`）
  （2）m(b) = ∫b̂ dν、ν は O × V の上の正の測度（`limit_measure`）
  （3）位相空間 E × E* の上の測度に写したもの（`semiclassical_measure`）
-/
import CFT.Quantum.MeasureLimit

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.Riesz
open scoped ENNReal NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O K : Set E} {b : E × E → ℂ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ} {g : E → ℝ} {Cw : ℝ}

/-- 運動量の切り取り（定義） -/
noncomputable def cR (R : ℝ) (P : Vn E) : ℝ := max 0 (1 - ‖P‖ / R)

theorem cR_cont (R : ℝ) : Continuous (cR (E := E) R) := by unfold cR; fun_prop
theorem cR_zero {R : ℝ} (hR : 0 < R) {P : Vn E} (h : R ≤ ‖P‖) : cR (E := E) R P = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hR).2 h))
theorem cR_dif {R : ℝ} (hR : 0 < R) (P : Vn E) : |1 - cR (E := E) R P| ≤ ‖P‖ / R := by
  have h0 : 0 ≤ ‖P‖ / R := by positivity
  unfold cR
  rcases le_total 0 (1 - ‖P‖ / R) with h | h
  · rw [max_eq_right h, sub_sub_cancel, _root_.abs_of_nonneg h0]
  · rw [max_eq_left h, sub_zero, abs_one]; linarith

/-- 切り取った記号（定義） -/
noncomputable def fR (μ : Measure E) (O : Set E) (b : E × E → ℂ) (R : ℝ) (x : ↥O × Vn E) : ℂ := (cR (E := E) R x.2 : ℂ) * bT μ b x.1.1 x.2

theorem bO_cont (hb : Test O b) : Continuous fun x : ↥O × Vn E => bT μ b x.1.1 x.2 := by
  obtain ⟨M, L, Y, Q, sb, -⟩ := test_sb hb
  exact (bT_cont (μ := μ) sb).comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)

theorem fR_cont (hb : Test O b) (R : ℝ) : Continuous (fR μ O b R) :=
  (Complex.continuous_ofReal.comp ((cR_cont R).comp continuous_snd)).mul (bO_cont hb)

theorem fR_supp (hb : Test O b) {R : ℝ} (hR : 0 < R) : HasCompactSupport (fR μ O b R) := by
  have h1 : IsCompact (Subtype.val ⁻¹' qs b : Set ↥O) := (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact qs_sub hb)).2 (qs_cpt hb)
  refine HasCompactSupport.intro (h1.prod (isCompact_closedBall (0 : Vn E) R)) fun x hx => ?_
  unfold fR
  by_cases h : x.1.1 ∈ qs b
  · have : R < ‖x.2‖ := by
      by_contra hn
      exact hx ⟨h, mem_closedBall_zero_iff.2 (not_lt.1 hn)⟩
    rw [cR_zero hR this.le, Complex.ofReal_zero, zero_mul]
  · rw [bT_zero h, mul_zero]

/-- 定理（重・主）：切り取りの誤差 -/
theorem tail (hO : IsOpen O) (hb : Test O b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Measure (↥O × Vn E)) (B : ℝ≥0), l (Kx O (qs b)) ≤ B →
    Integrable (fun x : ↥O × Vn E => bT μ b x.1.1 x.2) l ∧ ∀ R, 0 < R → ‖∫ x, bT μ b x.1.1 x.2 ∂l - ∫ x, fR μ O b R x ∂l‖ ≤ C / R * B := by
  obtain ⟨M, L, Y, Q, sb, -⟩ := test_sb hb
  obtain ⟨C, C0, hC⟩ := bT_decay (μ := μ) hb
  refine ⟨C, C0, fun l B hB => ?_⟩
  have mK : MeasurableSet (Kx O (qs b)) := ((qs_cpt hb).isClosed.measurableSet.preimage measurable_subtype_coe).prod MeasurableSet.univ
  have fin : l (Kx O (qs b)) < ∞ := hB.trans_lt ENNReal.coe_lt_top
  have dom : ∀ (f : ↥O × Vn E → ℂ) (c : ℝ), (∀ x, ‖f x‖ ≤ c) → (∀ x, x.1.1 ∉ qs b → f x = 0) → ∀ x, ‖f x‖ ≤ (Kx O (qs b)).indicator (fun _ => c) x := fun f c h1 h2 x => by
    by_cases hx : x.1.1 ∈ qs b
    · rw [indicator_of_mem (show x ∈ Kx O (qs b) from ⟨hx, mem_univ _⟩)]; exact h1 x
    · rw [indicator_of_not_mem (fun hh : x ∈ Kx O (qs b) => hx hh.1), h2 x hx, norm_zero]
  have ic : ∀ c : ℝ, Integrable ((Kx O (qs b)).indicator fun _ => c) l := fun c => (integrable_indicator_iff mK).2 (integrableOn_const.2 (Or.inr fin))
  have i1 : Integrable (fun x : ↥O × Vn E => bT μ b x.1.1 x.2) l :=
    (ic _).mono' (bO_cont hb).aestronglyMeasurable (Eventually.of_forall (dom _ (M * mb μ Y) (fun x => bT_bd sb _ _) fun x hx => bT_zero hx _))
  refine ⟨i1, fun R hR => ?_⟩
  have c1 : ∀ x : ↥O × Vn E, ‖fR μ O b R x‖ ≤ M * mb μ Y := fun x => by
    unfold fR
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one ?_)).trans (bT_bd sb _ _)
    have : 0 ≤ ‖x.2‖ / R := by positivity
    linarith
  have i2 : Integrable (fR μ O b R) l :=
    (ic _).mono' (fR_cont hb R).aestronglyMeasurable (Eventually.of_forall (dom _ (M * mb μ Y) c1 fun x hx => by unfold fR; rw [bT_zero hx, mul_zero]))
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_of_norm_le (ic (C / R)) (Eventually.of_forall (dom _ (C / R) (fun x => ?_) fun x hx => ?_))).trans ?_
  · have e : bT μ b x.1.1 x.2 - fR μ O b R x = ((1 - cR (E := E) R x.2 : ℝ) : ℂ) * bT μ b x.1.1 x.2 := by unfold fR; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (cR_dif hR x.2) (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC _ _) hR.le
  · unfold fR; rw [bT_zero hx, mul_zero, sub_zero]
  · rw [integral_indicator_const _ mK, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal B.2 (by rwa [ENNReal.ofReal_coe_nnreal])) (by positivity)

/-- 定理（重・主）：極限は正の測度の Fourier 変換（O × V の上） -/
theorem limit_measure (h : SeqL μ O ε Ψ) (hO : IsOpen O) {m : (E × E → ℂ) → ℂ}
    (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε k / 2) (Ψ k) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (↥O × Vn E), (∀ K, IsCompact K → K ⊆ O → ν (Kx O K) < ∞) ∧
      ∀ b, Test O b → Integrable (fun x : ↥O × Vn E => bT μ b x.1.1 x.2) ν ∧ m b = ∫ x, bT μ b x.1.1 x.2 ∂ν := by
  haveI : LocallyCompactSpace ↥O := hO.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨g, Cw, hg⟩ := wd_exists μ
  have lb := h.locbdd (g := g) hO hg.toWd
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨ν, hν⟩ := Vag.exists lb h𝒰
  have ms : ∀ K, IsCompact K → K ⊆ O → ∃ B : ℝ≥0, (∀ᶠ k in atTop, hk μ g O ε Ψ k (Kx O K) ≤ B) ∧ ν (Kx O K) ≤ B := fun K hK hKO => by
    obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK hO hKO
    obtain ⟨B, hB⟩ := h.mass (g := g) hO hg.toWd hL h2
    have oU : IsOpen (Kx O (interior L)) := (isOpen_interior.preimage continuous_subtype_val).prod isOpen_univ
    have s1 : Kx O K ⊆ Kx O (interior L) := fun x hx => ⟨h1 hx.1, hx.2⟩
    have s2 : Kx O (interior L) ⊆ Kx O L := fun x hx => ⟨interior_subset hx.1, hx.2⟩
    exact ⟨B, hB.mono fun k hk => (measure_mono (s1.trans s2)).trans hk.2,
      (measure_mono s1).trans (hν.mass oU (h𝒰 (hB.mono fun k hk => (measure_mono s2).trans hk.2)))⟩
  refine ⟨ν, fun K hK hKO => ?_, fun b hb => ?_⟩
  · obtain ⟨B, -, hB⟩ := ms K hK hKO
    exact hB.trans_lt ENNReal.coe_lt_top
  obtain ⟨B, hB1, hB2⟩ := ms _ (qs_cpt hb) (qs_sub hb)
  obtain ⟨C, C0, hC⟩ := tail (μ := μ) hO hb
  obtain ⟨i, hi⟩ := hC ν B hB2
  refine ⟨i, ?_⟩
  have lm : Tendsto (fun k => ∫ x, bT μ b x.1.1 x.2 ∂(hk μ g O ε Ψ k)) 𝒰 (𝓝 (m b)) := by
    have := ((h.near hO hg hb).add (hm b hb)).mono_left h𝒰
    simpa using this
  have bd : ∀ R, 0 < R → ‖m b - ∫ x, bT μ b x.1.1 x.2 ∂ν‖ ≤ 2 * (C * B) / R := fun R hR => by
    have l1 := hν.cpx (fR_cont hb R) (fR_supp (μ := μ) hb hR)
    have a1 : ‖m b - ∫ x, fR μ O b R x ∂ν‖ ≤ C / R * B :=
      le_of_tendsto (lm.sub l1).norm (h𝒰 (hB1.mono fun k hk => (hC _ B hk).2 R hR))
    have a2 := hi R hR
    calc ‖m b - ∫ x, bT μ b x.1.1 x.2 ∂ν‖ = ‖(m b - ∫ x, fR μ O b R x ∂ν) - (∫ x, bT μ b x.1.1 x.2 ∂ν - ∫ x, fR μ O b R x ∂ν)‖ := by congr 1; ring
      _ ≤ C / R * B + C / R * B := (norm_sub_le _ _).trans (add_le_add a1 a2)
      _ = 2 * (C * B) / R := by ring
  have t : Tendsto (fun R : ℝ => 2 * (C * B) / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto t ((eventually_gt_atTop 0).mono fun R hR => bd R hR)))

/-- 補題（中）：V → E* は閉埋め込み -/
theorem dl_emb : IsClosedEmbedding (dl : Vn E → E →L[ℝ] ℝ) := by
  let l : Vn E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := dl
      map_add' := fun P P' => by ext v; show inner (P + P') (Te E v) = inner P (Te E v) + inner P' (Te E v); exact inner_add_left _ _ _
      map_smul' := fun c P => by ext v; show inner (c • P) (Te E v) = c * inner P (Te E v); exact real_inner_smul_left _ _ _ }
  have h : LinearMap.ker l = ⊥ := LinearMap.ker_eq_bot'.2 fun P hP => by
    have h1 : dl P ((Te E).symm P) = 0 := by rw [show dl P = 0 from hP]; rfl
    have h2 : inner P (Te E ((Te E).symm P)) = (0 : ℝ) := h1
    rw [ContinuousLinearEquiv.apply_symm_apply] at h2
    exact inner_self_eq_zero.1 h2
  exact LinearMap.isClosedEmbedding_of_injective h

/-- 位相空間 E × E* への写像（定義） -/
noncomputable def js (O : Set E) (x : ↥O × Vn E) : E × (E →L[ℝ] ℝ) := (x.1.1, dl x.2)

theorem js_emb (hO : IsOpen O) : MeasurableEmbedding (js O) := by
  have h : IsEmbedding (js O) := IsEmbedding.subtypeVal.prodMap (dl_emb (E := E)).isEmbedding
  have r : range (js O) = O ×ˢ range (dl : Vn E → E →L[ℝ] ℝ) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1.2, ⟨x.2, rfl⟩⟩
    · rintro ⟨h1, P, h2⟩; exact ⟨(⟨p.1, h1⟩, P), Prod.ext rfl h2⟩
  exact h.measurableEmbedding (by rw [r]; exact hO.measurableSet.prod (dl_emb (E := E)).isClosed_range.measurableSet)

/-- 定理（重・主）：m(b) = ∫b̂ dν。ν は位相空間 E × E* の上の正の測度で、O × E* の外では 0、K × E*（K ⊂ O はコンパクト）の上で有限 -/
theorem semiclassical_measure (h : SeqL μ O ε Ψ) (hO : IsOpen O) {m : (E × E → ℂ) → ℂ}
    (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε k / 2) (Ψ k) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (E × (E →L[ℝ] ℝ)), ν (Oᶜ ×ˢ univ) = 0 ∧ (∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ∞) ∧
      ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν ∧ m b = ∫ p, hat μ b p.1 p.2 ∂ν := by
  obtain ⟨ν, h1, h2⟩ := limit_measure h hO hm
  have me := js_emb (E := E) hO
  refine ⟨ν.map (js O), ?_, fun K hK hKO => ?_, fun b hb => ?_⟩
  · rw [me.map_apply]
    convert measure_empty (μ := ν)
    ext x
    exact ⟨fun hx => hx.1 x.1.2, fun hx => hx.elim⟩
  · rw [me.map_apply]
    have su : js O ⁻¹' (K ×ˢ univ) ⊆ Kx O K := fun x hx => ⟨hx.1, mem_univ _⟩
    exact (measure_mono su).trans_lt (h1 K hK hKO)
  · obtain ⟨i, e⟩ := h2 b hb
    have c : ∀ x : ↥O × Vn E, bT μ b x.1.1 x.2 = hat μ b (js O x).1 (js O x).2 := fun x => bT_hat b _ _
    simp only [c] at i e
    exact ⟨(me.integrable_map_iff (f := fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2)).2 i, e.trans (me.integral_map (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2)).symm⟩

end CFT.Semiclassical
