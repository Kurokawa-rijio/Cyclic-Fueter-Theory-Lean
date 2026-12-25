/-
  VI.8-A（時間の出現）の後半：評価と極限。

  * `wig_bound`：|W_ε(c)| ≤ V·B·sup|c|（局所的な L² の有界性から。c の台は固定したコンパクト集合の中）
  * `limit_flow`：どの極限 m も m(G∂_y∂_qb − ½(y·∇U)b) = 0
  * `limit_shell`：どの極限 m も m(G∂_y∂_yb − Ub) = 0
  * `exists_limit`：収束する部分列が必ずある
-/
import CFT.Quantum.SemiclassicalWigner
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Compactness.SigmaCompact

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MeasureTheory Set Filter Topology Metric

namespace CFT.Semiclassical -- 再

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- 補題（中）：O × E のコンパクト集合のまわりの余裕 -/
theorem room {O : Set E} (hO : IsOpen O) {Q : Set (E × E)} (hQ : IsCompact Q) (hs : Q ⊆ O ×ˢ univ) :
    ∃ (K : Set E) (R δ : ℝ), IsCompact K ∧ K ⊆ O ∧ 0 < R ∧ 0 < δ ∧ ∀ p ∈ Q, ‖p.2‖ ≤ R ∧ closedBall p.1 δ ⊆ K := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have h1 : IsCompact (Prod.fst '' Q) := hQ.image continuous_fst
  have h2 : Prod.fst '' Q ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hs hp).1
  obtain ⟨δ, hδ, hδO⟩ := h1.exists_cthickening_subset_open hO h2
  obtain ⟨R, hR⟩ := (hQ.image continuous_snd).isBounded.subset_closedBall (0 : E)
  refine ⟨cthickening δ (Prod.fst '' Q), |R| + 1, δ, h1.cthickening, hδO, by positivity, hδ, fun p hp => ⟨?_, ?_⟩⟩
  · have h := hR ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff] at h
    linarith [le_abs_self R]
  · exact closedBall_subset_cthickening (mem_image_of_mem Prod.fst hp) δ

theorem pt_mem {p : E × E} {K : Set E} {R δ s : ℝ} (h : ‖p.2‖ ≤ R ∧ closedBall p.1 δ ⊆ K) (hs : |s| * R ≤ δ) : pt s p ∈ K := by
  refine h.2 ?_
  rw [mem_closedBall, dist_eq_norm]
  show ‖p.1 + s • p.2 - p.1‖ ≤ δ
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h.1 (abs_nonneg s)).trans hs

/-- 補題（中）：コンパクト集合の上で一様に、U₊ と U₋ の差と和の Taylor の評価 -/
theorem taylor {O : Set E} (hO : IsOpen O) {U : E → ℝ} (hU : ContDiffOn ℝ 1 U O) {Q : Set (E × E)} (hQ : IsCompact Q)
    (hs : Q ⊆ O ×ˢ univ) {η : ℝ} (hη : 0 < η) : ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 → ∀ p ∈ Q,
      |(U (pt (ε / 2) p) - U (pt (-(ε / 2)) p)) / (2 * ε) - fderiv ℝ U p.1 p.2 / 2| ≤ η ∧
      |(U (pt (ε / 2) p) + U (pt (-(ε / 2)) p)) / 2 - U p.1| ≤ η := by
  obtain ⟨K, R, δ, hK, hKO, hR, hδ, hp⟩ := room hO hQ hs
  have cD : ContinuousOn (fderiv ℝ U) K := (hU.continuousOn_fderiv_of_isOpen hO le_rfl).mono hKO
  have u1 := hK.uniformContinuousOn_of_continuous cD
  have u2 := hK.uniformContinuousOn_of_continuous (hU.continuousOn.mono hKO)
  rw [Metric.uniformContinuousOn_iff] at u1 u2
  obtain ⟨d1, hd1, h1⟩ := u1 (η / R) (div_pos hη hR)
  obtain ⟨d2, hd2, h2⟩ := u2 η hη
  obtain ⟨d, hd⟩ : ∃ d, d = min δ (min (d1 / 2) (d2 / 2)) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact lt_min hδ (lt_min (half_pos hd1) (half_pos hd2))
  have dδ : d ≤ δ := by rw [hd]; exact min_le_left _ _
  have dd1 : d < d1 := by
    have : d ≤ d1 / 2 := by rw [hd]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have dd2 : d < d2 := by
    have : d ≤ d2 / 2 := by rw [hd]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  refine ⟨d / R, div_pos hd0 hR, fun ε e0 e1 p hpQ => ?_⟩
  have hεR : ε * R < d := by rwa [lt_div_iff₀ hR] at e1
  have hB : closedBall p.1 d ⊆ K := (closedBall_subset_closedBall dδ).trans (hp p hpQ).2
  have m0 : p.1 ∈ closedBall p.1 d := mem_closedBall_self hd0.le
  have mem : ∀ s : ℝ, |s| ≤ ε → pt s p ∈ closedBall p.1 d := fun s hs => by
    refine pt_mem (K := closedBall p.1 d) (R := R) (δ := d) ⟨(hp p hpQ).1, le_rfl⟩ ?_
    exact (mul_le_mul_of_nonneg_right hs hR.le).trans hεR.le
  have m1 := mem (ε / 2) (by rw [abs_of_pos (half_pos e0)]; linarith)
  have m2 := mem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos e0)]; linarith)
  constructor
  · have k := (convex_closedBall p.1 d).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := U) (f' := fderiv ℝ U)
      (φ := fderiv ℝ U p.1) (C := η / R) (x := pt (-(ε / 2)) p) (y := pt (ε / 2) p)
      (fun x hx => (((hU.differentiableOn le_rfl).differentiableAt (hO.mem_nhds (hKO (hB hx)))).hasFDerivAt).hasFDerivWithinAt)
      (fun x hx => by
        have h := h1 x (hB hx) p.1 (hB m0) (lt_of_le_of_lt hx dd1)
        rw [dist_eq_norm] at h
        exact h.le) m2 m1
    have e2 : pt (ε / 2) p - pt (-(ε / 2)) p = ε • p.2 := by
      show p.1 + (ε / 2) • p.2 - (p.1 + (-(ε / 2)) • p.2) = ε • p.2
      module
    rw [e2, _root_.map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos e0] at k
    have e3 : (U (pt (ε / 2) p) - U (pt (-(ε / 2)) p)) / (2 * ε) - fderiv ℝ U p.1 p.2 / 2
        = (U (pt (ε / 2) p) - U (pt (-(ε / 2)) p) - ε * fderiv ℝ U p.1 p.2) / (2 * ε) := by
      field_simp
      ring
    rw [e3, abs_div, abs_of_pos (by positivity : 0 < 2 * ε), div_le_iff₀ (by positivity)]
    refine k.trans ?_
    have h5 : η / R * (ε * ‖p.2‖) ≤ η / R * (ε * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp p hpQ).1 e0.le) (div_pos hη hR).le
    have h6 : η / R * (ε * R) = η * ε := by
      field_simp
      ring
    nlinarith [mul_pos hη e0]
  · have a1 := h2 _ (hB m1) p.1 (hB m0) (lt_of_le_of_lt m1 dd2)
    have a2 := h2 _ (hB m2) p.1 (hB m0) (lt_of_le_of_lt m2 dd2)
    rw [Real.dist_eq, abs_lt] at a1 a2
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Wigner の対（定義）：W(b) = ∬ b(q, y)Ψ(q + sy)conj Ψ(q − sy)dq dy、s = ε/2 -/
noncomputable def wig (μ : Measure E) (s : ℝ) (Ψ : E → ℂ) (b : E × E → ℂ) : ℂ :=
  ∫ p, b p * two s Ψ (fun q => (starRingEnd ℂ) (Ψ q)) p ∂(μ.prod μ)

theorem two_cont {O : Set E} {s : ℝ} {F g : E → ℂ} (hF : ContinuousOn F O) (hg : ContinuousOn g O) :
    ContinuousOn (two s F g) (dom O s) :=
  (hF.comp (pt_cont s).continuousOn fun _ hp => hp.1).mul (hg.comp (pt_cont (-s)).continuousOn fun _ hp => hp.2)

/-- 補題（重）：∬_{A×B} ‖Ψ(q + sy)‖² ≤ |B|·∫_K‖Ψ‖² -/
theorem shift_int {O : Set E} {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) {A B K : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hK : IsCompact K) (hKO : K ⊆ O) {s : ℝ} (hm : ∀ p ∈ A ×ˢ B, pt s p ∈ K) :
    IntegrableOn (fun p : E × E => ‖Ψ (pt s p)‖ ^ 2) (A ×ˢ B) (μ.prod μ) ∧
    ∫ p in A ×ˢ B, ‖Ψ (pt s p)‖ ^ 2 ∂(μ.prod μ) ≤ (μ B).toReal * ∫ q in K, ‖Ψ q‖ ^ 2 ∂μ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have cK : ContinuousOn (fun q => ‖Ψ q‖ ^ 2) K := ((hΨ.mono hKO).norm).pow 2
  have i0 : IntegrableOn (fun p : E × E => ‖Ψ (pt s p)‖ ^ 2) (A ×ˢ B) (μ.prod μ) :=
    (cK.comp (pt_cont s).continuousOn hm).integrableOn_compact (hA.prod hB)
  refine ⟨i0, ?_⟩
  have i1 : Integrable (fun p : E × E => ‖Ψ (pt s p)‖ ^ 2) ((μ.restrict A).prod (μ.restrict B)) := by
    rw [Measure.prod_restrict]
    exact i0
  haveI : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB.measure_lt_top⟩
  rw [← Measure.prod_restrict, integral_prod_symm _ i1]
  have key : ∀ y ∈ B, ∫ x in A, ‖Ψ (pt s (x, y))‖ ^ 2 ∂μ ≤ ∫ q in K, ‖Ψ q‖ ^ 2 ∂μ := by
    intro y hy
    have e : ∫ x in (fun x => x + s • y) ⁻¹' K, ‖Ψ (x + s • y)‖ ^ 2 ∂μ = ∫ q in K, ‖Ψ q‖ ^ 2 ∂μ :=
      (measurePreserving_add_right μ (s • y)).setIntegral_preimage_emb (Homeomorph.addRight (s • y)).measurableEmbedding
        (fun q => ‖Ψ q‖ ^ 2) K
    rw [← e]
    have hc : IsCompact ((fun x => x + s • y) ⁻¹' K) := (Homeomorph.addRight (s • y)).isCompact_preimage.2 hK
    have hi : IntegrableOn (fun x => ‖Ψ (x + s • y)‖ ^ 2) ((fun x => x + s • y) ⁻¹' K) μ :=
      ((cK.comp (continuous_id.add continuous_const).continuousOn fun x hx => hx)).integrableOn_compact hc
    exact setIntegral_mono_set hi (Eventually.of_forall fun x => sq_nonneg _)
      (HasSubset.Subset.eventuallyLE fun x hx => hm (x, y) ⟨hx, hy⟩)
  calc ∫ y in B, ∫ x in A, ‖Ψ (pt s (x, y))‖ ^ 2 ∂μ ∂μ ≤ ∫ _y in B, (∫ q in K, ‖Ψ q‖ ^ 2 ∂μ) ∂μ :=
        integral_mono_ae i1.integral_prod_right (integrable_const _)
          ((ae_restrict_iff' hB.measurableSet).2 (Eventually.of_forall key))
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- 評価（定理・重）：台がコンパクト集合 Q ⊆ O × E に入る c について |W(c)| ≤ V·B·M。
    V, s₀, K は Q だけで決まる。仮定：∫_K‖Ψ‖² ≤ B、‖c‖ ≤ M -/
theorem wig_bound {O : Set E} (hO : IsOpen O) {Q : Set (E × E)} (hQ : IsCompact Q) (hs : Q ⊆ O ×ˢ univ) :
    ∃ (K : Set E) (s0 V : ℝ), IsCompact K ∧ K ⊆ O ∧ 0 < s0 ∧ 0 ≤ V ∧ ∀ s, |s| ≤ s0 → Q ⊆ dom O s ∧
      ∀ (Ψ : E → ℂ) (B : ℝ), ContinuousOn Ψ O → ∫ q in K, ‖Ψ q‖ ^ 2 ∂μ ≤ B → ∀ (c : E × E → ℂ) (M : ℝ), 0 ≤ M →
        (∀ p, ‖c p‖ ≤ M) → tsupport c ⊆ Q → ‖wig μ s Ψ c‖ ≤ V * B * M := by
  have hA : IsCompact (Prod.fst '' Q) := hQ.image continuous_fst
  have hB : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hAO : (Prod.fst '' Q) ×ˢ (Prod.snd '' Q) ⊆ O ×ˢ (univ : Set E) := by
    rintro ⟨x, y⟩ ⟨⟨p, hp, rfl⟩, -⟩
    exact ⟨(hs hp).1, mem_univ _⟩
  have hQS : Q ⊆ (Prod.fst '' Q) ×ˢ (Prod.snd '' Q) := fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  obtain ⟨K, R, δ, hK, hKO, hR, hδ, hp⟩ := room hO (hA.prod hB) hAO
  refine ⟨K, δ / R, (μ (Prod.snd '' Q)).toReal, hK, hKO, div_pos hδ hR, ENNReal.toReal_nonneg, fun s hs0 => ?_⟩
  have h1 : |s| * R ≤ δ := by rwa [le_div_iff₀ hR] at hs0
  have m1 : ∀ p ∈ (Prod.fst '' Q) ×ˢ (Prod.snd '' Q), pt s p ∈ K := fun p h => pt_mem (hp p h) h1
  have m2 : ∀ p ∈ (Prod.fst '' Q) ×ˢ (Prod.snd '' Q), pt (-s) p ∈ K := fun p h => pt_mem (hp p h) (by rwa [abs_neg])
  refine ⟨fun p h => ⟨hKO (m1 p (hQS h)), hKO (m2 p (hQS h))⟩, fun Ψ B hΨ hBd c M hM hc hcQ => ?_⟩
  obtain ⟨i1, j1⟩ := shift_int (μ := μ) hΨ hA hB hK hKO m1
  obtain ⟨i2, j2⟩ := shift_int (μ := μ) hΨ hA hB hK hKO m2
  have hSm : MeasurableSet ((Prod.fst '' Q) ×ˢ (Prod.snd '' Q)) := (hA.prod hB).measurableSet
  have ig : IntegrableOn (fun p : E × E => M / 2 * (‖Ψ (pt s p)‖ ^ 2 + ‖Ψ (pt (-s) p)‖ ^ 2))
      ((Prod.fst '' Q) ×ˢ (Prod.snd '' Q)) (μ.prod μ) := (i1.add i2).const_mul _
  have bd : ‖wig μ s Ψ c‖ ≤ ∫ p in (Prod.fst '' Q) ×ˢ (Prod.snd '' Q), M / 2 * (‖Ψ (pt s p)‖ ^ 2 + ‖Ψ (pt (-s) p)‖ ^ 2) ∂(μ.prod μ) := by
    unfold wig
    rw [← integral_indicator hSm]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff hSm).2 ig) (Eventually.of_forall fun p => ?_)
    by_cases h : p ∈ (Prod.fst '' Q) ×ˢ (Prod.snd '' Q)
    · rw [indicator_of_mem h, norm_mul]
      unfold two
      rw [norm_mul, RCLike.norm_conj]
      have k1 := mul_le_mul_of_nonneg_right (hc p) (mul_nonneg (norm_nonneg (Ψ (pt s p))) (norm_nonneg (Ψ (pt (-s) p))))
      nlinarith [mul_nonneg hM (sq_nonneg (‖Ψ (pt s p)‖ - ‖Ψ (pt (-s) p)‖))]
    · rw [indicator_of_not_mem h, image_eq_zero_of_nmem_tsupport fun hn => h (hQS (hcQ hn)), zero_mul, norm_zero]
  refine bd.trans ?_
  rw [integral_mul_left, integral_add i1 i2]
  have hV : 0 ≤ (μ (Prod.snd '' Q)).toReal := ENNReal.toReal_nonneg
  have j3 : (∫ p in (Prod.fst '' Q) ×ˢ (Prod.snd '' Q), ‖Ψ (pt s p)‖ ^ 2 ∂(μ.prod μ))
      + ∫ p in (Prod.fst '' Q) ×ˢ (Prod.snd '' Q), ‖Ψ (pt (-s) p)‖ ^ 2 ∂(μ.prod μ) ≤ 2 * ((μ (Prod.snd '' Q)).toReal * B) := by
    have := mul_le_mul_of_nonneg_left hBd hV
    linarith
  calc _ ≤ M / 2 * (2 * ((μ (Prod.snd '' Q)).toReal * B)) := mul_le_mul_of_nonneg_left j3 (by positivity)
    _ = _ := by ring

/-- 半古典の解の族（定義）：ε_k → 0、各 Ψ_k は O で ε_k²G∂∂Ψ = UΨ の解、各コンパクト集合の上で L² 有界 -/
structure Family {ι : Type} [Fintype ι] (μ : Measure E) (O : Set E) (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (ε : ℕ → ℝ)
    (Ψ : ℕ → E → ℂ) : Prop where
  pos : ∀ k, 0 < ε k
  lim : Tendsto ε atTop (𝓝 0)
  sol : ∀ k, Sol O e G U (ε k) (Ψ k)
  bdd : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ k, ∫ q in K, ‖Ψ k q‖ ^ 2 ∂μ ≤ B

variable {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ}

/-- 族についての評価（定理・中） -/
theorem Family.bound (hO : IsOpen O) (h : Family μ O e G U ε Ψ) {Q : Set (E × E)} (hQ : IsCompact Q) (hs : Q ⊆ O ×ˢ univ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ k in atTop, Q ⊆ dom O (ε k / 2) ∧ ∀ (c : E × E → ℂ) (M : ℝ), 0 ≤ M → (∀ p, ‖c p‖ ≤ M) → tsupport c ⊆ Q →
      ‖wig μ (ε k / 2) (Ψ k) c‖ ≤ C * M := by
  obtain ⟨K, s0, V, hK, hKO, hs0, hV, hb⟩ := wig_bound (μ := μ) hO hQ hs
  obtain ⟨B, hB⟩ := h.bdd K hK hKO
  have hB0 : 0 ≤ B := (integral_nonneg fun q => sq_nonneg _).trans (hB 0)
  refine ⟨V * B, mul_nonneg hV hB0, ?_⟩
  filter_upwards [h.lim.eventually (gt_mem_nhds hs0)] with k hk
  have h1 : |ε k / 2| ≤ s0 := by
    rw [abs_of_pos (half_pos (h.pos k))]
    linarith [h.pos k]
  obtain ⟨a, b⟩ := hb (ε k / 2) h1
  exact ⟨a, fun c M hM hc hcQ => b (Ψ k) B (h.sol k).c2.continuousOn (hB k) c M hM hc hcQ⟩

/-- 補題（中）：一様に 0 へ近づく試験関数の列では W → 0 -/
theorem Family.small (hO : IsOpen O) (h : Family μ O e G U ε Ψ) {Q : Set (E × E)} (hQ : IsCompact Q) (hs : Q ⊆ O ×ˢ univ)
    {r : ℕ → E × E → ℂ} (hr : ∀ k, tsupport (r k) ⊆ Q) (h0 : ∀ η > 0, ∀ᶠ k in atTop, ∀ p, ‖r k p‖ ≤ η) :
    Tendsto (fun k => wig μ (ε k / 2) (Ψ k) (r k)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := h.bound hO hQ hs
  rw [Metric.tendsto_atTop']
  intro η hη
  have hη' : 0 < η / (C + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.and (h0 _ hη'))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨⟨-, b⟩, b0⟩ := hN k hk.le
  rw [dist_zero_right]
  refine (b (r k) _ hη'.le b0 (hr k)).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem wig_int (hO : IsOpen O) {s : ℝ} {F : E → ℂ} (hF : ContinuousOn F O) {b : E × E → ℂ} (hb : Test O b)
    (hs : tsupport b ⊆ dom O s) : Integrable (fun p => b p * two s F (fun q => (starRingEnd ℂ) (F q)) p) (μ.prod μ) :=
  mul_int (dom_open hO s) (hb.smooth 0).continuous hb.cpt hs
    (two_cont hF (Complex.continuous_conj.comp_continuousOn hF))

/-- Σ_{A,B} G_AB ∂_{w B}∂_{z A}b（定義） -/
noncomputable def quad (G : ι → ι → ℝ) (z w : ι → E × E) (b : E × E → ℂ) : E × E → ℂ := fun p =>
  ∑ A, ∑ B, (G A B : ℂ) * dd (w B) (dd (z A) b) p

theorem quad_test {b : E × E → ℂ} (hb : Test O b) (z w : ι → E × E) : Test O (quad G z w b) :=
  Test.sum _ fun A => Test.sum _ fun B => ((hb.dd (z A)).dd (w B)).smul _

theorem quad_supp (b : E × E → ℂ) (z w : ι → E × E) : tsupport (quad G z w b) ⊆ tsupport b := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport b)
  by_contra hn
  refine hp (Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_)
  have h1 : dd (w B) (dd (z A) b) p = 0 := image_eq_zero_of_nmem_tsupport fun h =>
    hn (((tsupport_dir _ (w B)).trans (tsupport_dir b (z A))) h)
  rw [h1, mul_zero]

/-- 部分積分した形（補題・重） -/
theorem wig_quad (hO : IsOpen O) {s ε : ℝ} {F : E → ℂ} (hF : Sol O e G U ε F) {b : E × E → ℂ} (hb : Test O b)
    (hs : tsupport b ⊆ dom O s) (z w : ι → E × E) :
    wig μ s F (quad G z w b) = ∫ p, b p * ∑ A, ∑ B, (G A B : ℂ) * two2 s F (fun q => (starRingEnd ℂ) (F q)) (w B) (z A) p ∂(μ.prod μ) := by
  have hc := (hF.conj hO).c2
  have cF := hF.c2.continuousOn
  have i1 : ∀ A B, Integrable (fun p => (G A B : ℂ) * (dd (w B) (dd (z A) b) p * two s F (fun q => (starRingEnd ℂ) (F q)) p)) (μ.prod μ) :=
    fun A B => (wig_int hO cF ((hb.dd (z A)).dd (w B)) (((tsupport_dir _ (w B)).trans (tsupport_dir b (z A))).trans hs)).const_mul _
  have i2 : ∀ A B, Integrable (fun p => (G A B : ℂ) * (b p * two2 s F (fun q => (starRingEnd ℂ) (F q)) (w B) (z A) p)) (μ.prod μ) :=
    fun A B => (mul_int (dom_open hO s) (hb.smooth 0).continuous hb.cpt hs (two2_cont hO hF.c2 hc (w B) (z A))).const_mul _
  unfold wig quad
  have e1 : ∀ p, (∑ A, ∑ B, (G A B : ℂ) * dd (w B) (dd (z A) b) p) * two s F (fun q => (starRingEnd ℂ) (F q)) p
      = ∑ A, ∑ B, (G A B : ℂ) * (dd (w B) (dd (z A) b) p * two s F (fun q => (starRingEnd ℂ) (F q)) p) := fun p => by
    simp only [Finset.sum_mul, mul_assoc]
  have e2 : ∀ p, b p * ∑ A, ∑ B, (G A B : ℂ) * two2 s F (fun q => (starRingEnd ℂ) (F q)) (w B) (z A) p
      = ∑ A, ∑ B, (G A B : ℂ) * (b p * two2 s F (fun q => (starRingEnd ℂ) (F q)) (w B) (z A) p) := fun p => by
    simp only [Finset.mul_sum, mul_left_comm]
  simp_rw [e1, e2]
  rw [integral_finset_sum _ fun A _ => integrable_finset_sum _ fun B _ => i1 A B,
    integral_finset_sum _ fun A _ => integrable_finset_sum _ fun B _ => i2 A B]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_finset_sum _ fun B _ => i1 A B, integral_finset_sum _ fun B _ => i2 A B]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [integral_mul_left, integral_mul_left, ibp2 hO hF.c2 hc hb hs (w B) (z A)]
where
  two2_cont {O : Set E} (hO : IsOpen O) {s : ℝ} {F g : E → ℂ} (hF : ContDiffOn ℝ 2 F O) (hg : ContDiffOn ℝ 2 g O)
      (z w : E × E) : ContinuousOn (two2 s F g z w) (dom O s) := by
    have cF : ContDiffOn ℝ 1 (fderiv ℝ F) O := hF.fderiv_of_isOpen hO (by norm_num)
    have cg : ContDiffOn ℝ 1 (fderiv ℝ g) O := hg.fderiv_of_isOpen hO (by norm_num)
    have m1 : MapsTo (pt s) (dom O s) O := fun p hp => hp.1
    have m2 : MapsTo (pt (-s)) (dom O s) O := fun p hp => hp.2
    have kF := hF.continuousOn.comp (pt_cont s).continuousOn m1
    have kg := hg.continuousOn.comp (pt_cont (-s)).continuousOn m2
    have kF1 := cF.continuousOn.comp (pt_cont s).continuousOn m1
    have kg1 := cg.continuousOn.comp (pt_cont (-s)).continuousOn m2
    have kF2 := (cF.continuousOn_fderiv_of_isOpen hO le_rfl).comp (pt_cont s).continuousOn m1
    have kg2 := (cg.continuousOn_fderiv_of_isOpen hO le_rfl).comp (pt_cont (-s)).continuousOn m2
    have a : ∀ v : E, ContinuousOn (fun _ : E × E => v) (dom O s) := fun v => continuousOn_const
    exact ((((kF2.clm_apply (a _)).clm_apply (a _)).mul kg).add ((kF1.clm_apply (a _)).mul (kg1.clm_apply (a _)))).add
      (((kF1.clm_apply (a _)).mul (kg1.clm_apply (a _))).add (kF.mul ((kg2.clm_apply (a _)).clm_apply (a _))))

/-- (ii) の試験関数（定義）：G∂_y∂_qb − ½(y·∇U)b -/
noncomputable def flowOp (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (b : E × E → ℂ) : E × E → ℂ := fun p =>
  quad G (fun A => (e A, 0)) (fun B => (0, e B)) b p + b p * ((-(fderiv ℝ U p.1 p.2 / 2) : ℝ) : ℂ)

/-- (i) の試験関数（定義）：G∂_y∂_yb − Ub -/
noncomputable def shellOp (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (b : E × E → ℂ) : E × E → ℂ := fun p =>
  quad G (fun A => (0, e A)) (fun B => (0, e B)) b p + b p * ((-U p.1 : ℝ) : ℂ)

theorem flow_test (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) : Test O (flowOp e G U b) := by
  refine (quad_test hb _ _).add (hb.mul hO fun n => ?_)
  have h1 : ContDiffOn ℝ n (fderiv ℝ U) O := (hU (n + 1)).fderiv_of_isOpen hO (by norm_cast)
  have h2 : ContDiffOn ℝ n (fun p : E × E => fderiv ℝ U p.1 p.2) (O ×ˢ univ) :=
    (h1.comp contDiff_fst.contDiffOn fun p hp => hp.1).clm_apply contDiff_snd.contDiffOn
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (h2.div_const 2).neg

theorem shell_test (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) : Test O (shellOp e G U b) := by
  refine (quad_test hb _ _).add (hb.mul hO fun n => ?_)
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((hU n).comp contDiff_fst.contDiffOn fun p hp => hp.1).neg

/-- 補題（軽）：b と有界な関数の積の評価 -/
theorem mul_small {b : E × E → ℂ} {Mb : ℝ} (hM : 0 < Mb) (hb : ∀ p, ‖b p‖ ≤ Mb) {η : ℝ} {v : E × E → ℝ}
    (hv : ∀ p ∈ tsupport b, |v p| ≤ η / Mb) (hη : 0 ≤ η) (p : E × E) : ‖b p * (v p : ℂ)‖ ≤ η := by
  by_cases h : p ∈ tsupport b
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖b p‖ * |v p| ≤ Mb * (η / Mb) := mul_le_mul (hb p) (hv p h) (abs_nonneg _) hM.le
      _ = η := mul_div_cancel₀ _ hM.ne'
  · rw [image_eq_zero_of_nmem_tsupport h, zero_mul, norm_zero]
    exact hη

theorem Test.bdd {b : E × E → ℂ} (hb : Test O b) : ∃ M, 0 < M ∧ ∀ p, ‖b p‖ ≤ M := by
  obtain ⟨C, hC⟩ := hb.cpt.exists_bound_of_continuous (hb.smooth 0).continuous
  exact ⟨|C| + 1, by positivity, fun p => (hC p).trans (by linarith [le_abs_self C])⟩

/-- 流れの方程式（定理・重）：W_ε(G∂_y∂_qb − ½(y·∇U)b) → 0。仮定：G は対称、U は O で滑らかな実数値関数 -/
theorem flow_tendsto (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (h : Family μ O e G U ε Ψ)
    {b : E × E → ℂ} (hb : Test O b) : Tendsto (fun k => wig μ (ε k / 2) (Ψ k) (flowOp e G U b)) atTop (𝓝 0) := by
  obtain ⟨Mb, hMb, hbM⟩ := hb.bdd
  let v : ℕ → E × E → ℝ := fun k p =>
    (U (pt (ε k / 2) p) - U (pt (-(ε k / 2)) p)) / (2 * ε k) - fderiv ℝ U p.1 p.2 / 2
  have hU1 : ContDiffOn ℝ 1 U O := by exact_mod_cast hU 1
  have s0 := h.small hO hb.cpt hb.sub (r := fun k p => b p * (v k p : ℂ))
    (fun k => closure_mono (Function.support_mul_subset_left _ _)) fun η hη => by
      obtain ⟨ε0, hε0, ht⟩ := taylor hO hU1 hb.cpt hb.sub (η := η / Mb) (by positivity)
      filter_upwards [h.lim.eventually (gt_mem_nhds hε0)] with k hk
      exact mul_small hMb hbM (fun p hp => (ht (ε k) (h.pos k) hk p hp).1) hη.le
  obtain ⟨C, -, hd⟩ := h.bound hO hb.cpt hb.sub
  refine s0.congr' ?_
  filter_upwards [hd] with k hk
  have hs := hk.1
  have hε : (ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos k).ne'
  have cF := (h.sol k).c2.continuousOn
  have t1 := quad_test (G := G) hb (fun A => ((e A, 0) : E × E)) (fun B => ((0, e B) : E × E))
  have cD : ContinuousOn (fun p : E × E => ((-(fderiv ℝ U p.1 p.2 / 2) : ℝ) : ℂ)) (dom O (ε k / 2) ∩ O ×ˢ univ) := by
    have h1 := (hU1.continuousOn_fderiv_of_isOpen hO le_rfl).comp continuous_fst.continuousOn
      (fun p (hp : p ∈ dom O (ε k / 2) ∩ O ×ˢ univ) => hp.2.1)
    exact Complex.continuous_ofReal.comp_continuousOn ((h1.clm_apply continuous_snd.continuousOn).div_const 2).neg
  have hΩ : IsOpen (dom O (ε k / 2) ∩ O ×ˢ univ) := (dom_open hO _).inter (hO.prod isOpen_univ)
  have hsΩ : tsupport b ⊆ dom O (ε k / 2) ∩ O ×ˢ univ := fun p hp => ⟨hs hp, hb.sub hp⟩
  have cT := two_cont (s := ε k / 2) cF (Complex.continuous_conj.comp_continuousOn cF)
  have i1 := wig_int (μ := μ) hO cF t1 ((quad_supp b _ _).trans hs)
  have i2 : Integrable (fun p => b p * (((-(fderiv ℝ U p.1 p.2 / 2) : ℝ) : ℂ)
      * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p)) (μ.prod μ) :=
    mul_int hΩ (hb.smooth 0).continuous hb.cpt hsΩ (cD.mul (cT.mono inter_subset_left))
  have e1 : wig μ (ε k / 2) (Ψ k) (flowOp e G U b)
      = wig μ (ε k / 2) (Ψ k) (quad G (fun A => (e A, 0)) (fun B => (0, e B)) b)
        + ∫ p, b p * (((-(fderiv ℝ U p.1 p.2 / 2) : ℝ) : ℂ) * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p) ∂(μ.prod μ) := by
    unfold wig
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show (_ + _) * _ = _ * _ + _
    ring
  have i3 : Integrable (fun p => b p * ∑ A, ∑ B, (G A B : ℂ)
      * two2 (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) (0, e B) (e A, 0) p) (μ.prod μ) := by
    refine mul_int (dom_open hO _) (hb.smooth 0).continuous hb.cpt hs ?_
    exact continuousOn_finset_sum _ fun A _ => continuousOn_finset_sum _ fun B _ =>
      continuousOn_const.mul (wig_quad.two2_cont hO (h.sol k).c2 ((h.sol k).conj hO).c2 _ _)
  rw [e1, wig_quad hO (h.sol k) hb hs, ← integral_add i3 i2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show b p * (v k p : ℂ) * _ = b p * _ + b p * _
  by_cases hp : p ∈ tsupport b
  · have key := two2_qy hG (h.sol k) ((h.sol k).conj hO) (hs hp)
    have k2 : ∑ A, ∑ B, (G A B : ℂ) * two2 (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) (0, e B) (e A, 0) p
        = (U (pt (ε k / 2) p) - U (pt (-(ε k / 2)) p)) / (2 * ε k) * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hε) (key.trans ?_)
      push_cast
      field_simp
      ring
    rw [k2]
    show b p * (((U (pt (ε k / 2) p) - U (pt (-(ε k / 2)) p)) / (2 * ε k) - fderiv ℝ U p.1 p.2 / 2 : ℝ) : ℂ) * _ = _
    push_cast
    ring
  · rw [image_eq_zero_of_nmem_tsupport hp]
    ring

/-- 拘束面の方程式（定理・重）：W_ε(G∂_y∂_yb − Ub) → 0 -/
theorem shell_tendsto (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (h : Family μ O e G U ε Ψ)
    {b : E × E → ℂ} (hb : Test O b) : Tendsto (fun k => wig μ (ε k / 2) (Ψ k) (shellOp e G U b)) atTop (𝓝 0) := by
  obtain ⟨Mb, hMb, hbM⟩ := hb.bdd
  let v : ℕ → E × E → ℝ := fun k p => (U (pt (ε k / 2) p) + U (pt (-(ε k / 2)) p)) / 2 - U p.1
  have hU1 : ContDiffOn ℝ 1 U O := by exact_mod_cast hU 1
  have tq := quad_test (G := G) hb (fun A => ((e A, 0) : E × E)) (fun B => ((e B, 0) : E × E))
  have ty := quad_test (G := G) hb (fun A => ((0, e A) : E × E)) (fun B => ((0, e B) : E × E))
  have s0 := h.small hO hb.cpt hb.sub (r := fun k p => b p * (v k p : ℂ))
    (fun k => closure_mono (Function.support_mul_subset_left _ _)) fun η hη => by
      obtain ⟨ε0, hε0, ht⟩ := taylor hO hU1 hb.cpt hb.sub (η := η / Mb) (by positivity)
      filter_upwards [h.lim.eventually (gt_mem_nhds hε0)] with k hk
      exact mul_small hMb hbM (fun p hp => (ht (ε k) (h.pos k) hk p hp).2) hη.le
  -- ε²G∂_q∂_qb の項は 0 に近づく
  have s1 : Tendsto (fun k => (((ε k / 2) ^ 2 : ℝ) : ℂ)
      * wig μ (ε k / 2) (Ψ k) (quad G (fun A => (e A, 0)) (fun B => (e B, 0)) b)) atTop (𝓝 0) := by
    obtain ⟨Mq, hMq, hq⟩ := tq.bdd
    obtain ⟨C, hC, hb'⟩ := h.bound hO hb.cpt hb.sub
    have l1 : Tendsto (fun k => (ε k / 2) ^ 2 * (C * Mq)) atTop (𝓝 0) := by
      have := ((h.lim.div_const 2).pow 2).mul_const (C * Mq)
      simpa using this
    refine squeeze_zero_norm' ?_ l1
    filter_upwards [hb'] with k hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hk.2 _ Mq hMq.le hq (quad_supp b _ _)) (sq_nonneg _)
  obtain ⟨C, -, hd⟩ := h.bound hO hb.cpt hb.sub
  have s2 := s0.sub s1
  rw [sub_zero] at s2
  refine s2.congr' ?_
  filter_upwards [hd] with k hk
  have hs := hk.1
  have hε : (ε k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos k).ne'
  have cF := (h.sol k).c2.continuousOn
  have cU : ContinuousOn (fun p : E × E => ((-U p.1 : ℝ) : ℂ)) (dom O (ε k / 2) ∩ O ×ˢ univ) := by
    have h1 := hU1.continuousOn.comp continuous_fst.continuousOn (fun p (hp : p ∈ dom O (ε k / 2) ∩ O ×ˢ univ) => hp.2.1)
    exact Complex.continuous_ofReal.comp_continuousOn h1.neg
  have hΩ : IsOpen (dom O (ε k / 2) ∩ O ×ˢ univ) := (dom_open hO _).inter (hO.prod isOpen_univ)
  have hsΩ : tsupport b ⊆ dom O (ε k / 2) ∩ O ×ˢ univ := fun p hp => ⟨hs hp, hb.sub hp⟩
  have cT := two_cont (s := ε k / 2) cF (Complex.continuous_conj.comp_continuousOn cF)
  have i1 := wig_int (μ := μ) hO cF ty ((quad_supp b _ _).trans hs)
  have i2 : Integrable (fun p => b p * (((-U p.1 : ℝ) : ℂ)
      * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p)) (μ.prod μ) :=
    mul_int hΩ (hb.smooth 0).continuous hb.cpt hsΩ (cU.mul (cT.mono inter_subset_left))
  have e1 : wig μ (ε k / 2) (Ψ k) (shellOp e G U b)
      = wig μ (ε k / 2) (Ψ k) (quad G (fun A => (0, e A)) (fun B => (0, e B)) b)
        + ∫ p, b p * (((-U p.1 : ℝ) : ℂ) * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p) ∂(μ.prod μ) := by
    unfold wig
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show (_ + _) * _ = _ * _ + _
    ring
  have i3 : ∀ z w : ι → E × E, Integrable (fun p => b p * ∑ A, ∑ B, (G A B : ℂ)
      * two2 (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) (w B) (z A) p) (μ.prod μ) := fun z w => by
    refine mul_int (dom_open hO _) (hb.smooth 0).continuous hb.cpt hs ?_
    exact continuousOn_finset_sum _ fun A _ => continuousOn_finset_sum _ fun B _ =>
      continuousOn_const.mul (wig_quad.two2_cont hO (h.sol k).c2 ((h.sol k).conj hO).c2 _ _)
  have iv : Integrable (fun p => b p * (v k p : ℂ) * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p) (μ.prod μ) := by
    have cv : ContinuousOn (fun p => (v k p : ℂ)) (dom O (ε k / 2) ∩ O ×ˢ univ) := by
      have h1 := hU1.continuousOn.comp continuous_fst.continuousOn (fun p (hp : p ∈ dom O (ε k / 2) ∩ O ×ˢ univ) => hp.2.1)
      have h2 := hU1.continuousOn.comp (pt_cont (ε k / 2)).continuousOn (fun p (hp : p ∈ dom O (ε k / 2) ∩ O ×ˢ univ) => hp.1.1)
      have h3 := hU1.continuousOn.comp (pt_cont (-(ε k / 2))).continuousOn (fun p (hp : p ∈ dom O (ε k / 2) ∩ O ×ˢ univ) => hp.1.2)
      exact Complex.continuous_ofReal.comp_continuousOn (((h2.add h3).div_const 2).sub h1)
    have := mul_int (ν := μ.prod μ) hΩ (hb.smooth 0).continuous hb.cpt hsΩ (cv.mul (cT.mono inter_subset_left))
    simpa only [mul_assoc] using this
  rw [e1, wig_quad hO (h.sol k) hb hs, wig_quad hO (h.sol k) hb hs, ← integral_mul_left]
  show (∫ p, b p * (v k p : ℂ) * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p ∂(μ.prod μ)) - _ = _
  rw [← integral_sub iv ((i3 _ _).const_mul _), ← integral_add (i3 _ _) i2]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  by_cases hp : p ∈ tsupport b
  · have key := two2_yy (h.sol k) ((h.sol k).conj hO) (hs hp)
    have k2 : ∑ A, ∑ B, (G A B : ℂ) * two2 (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) (0, e B) (0, e A) p
          + (((ε k / 2 : ℝ) : ℂ)) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * two2 (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) (e B, 0) (e A, 0) p
        = (U (pt (ε k / 2) p) + U (pt (-(ε k / 2)) p)) / 2 * two (ε k / 2) (Ψ k) (fun q => (starRingEnd ℂ) (Ψ k q)) p := by
      refine mul_left_cancel₀ (pow_ne_zero 2 hε) (key.trans ?_)
      push_cast
      ring
    have k3 : ((v k p : ℝ) : ℂ) = (U (pt (ε k / 2) p) + U (pt (-(ε k / 2)) p)) / 2 - U p.1 := by
      show (((U (pt (ε k / 2) p) + U (pt (-(ε k / 2)) p)) / 2 - U p.1 : ℝ) : ℂ) = _
      push_cast
      ring
    rw [k3, Complex.ofReal_pow]
    push_cast at k2 ⊢
    linear_combination (-(b p)) * k2
  · rw [image_eq_zero_of_nmem_tsupport hp]
    ring

/-! ### 収束する部分列 -/

/-- 収束する部分列の存在（定理・重）：どの解の族にも、すべての試験関数について W_ε が収束する部分列がある -/
theorem exists_limit (hO : IsOpen O) (h : Family μ O e G U ε Ψ) :
    ∃ (φ : ℕ → ℕ) (m : (E × E → ℂ) → ℂ), StrictMono φ ∧
      ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b)) := by
  classical
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let X : Set (E × E) := O ×ˢ univ
  have hX : IsOpen X := hO.prod isOpen_univ
  haveI : LocallyCompactSpace X := hX.isLocallyClosed.locallyCompactSpace
  haveI : SigmaCompactSpace X := inferInstance
  let KX : CompactExhaustion X := CompactExhaustion.choice X
  let Kn : ℕ → Set (E × E) := fun n => Subtype.val '' KX n
  have hKn : ∀ n, IsCompact (Kn n) := fun n => (KX.isCompact n).image continuous_subtype_val
  have hKX : ∀ n, Kn n ⊆ X := fun n => by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have cov : ∀ b, Test O b → ∃ n, tsupport b ⊆ Kn n := fun b hb => by
    have hc : IsCompact (Subtype.val ⁻¹' tsupport b : Set X) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hb.sub) |>.2 hb.cpt
    obtain ⟨n, hn⟩ := KX.exists_superset_of_isCompact hc
    exact ⟨n, fun p hp => ⟨⟨p, hb.sub hp⟩, hn hp, rfl⟩⟩
  -- 可算な稠密な集合
  let S : ℕ → Set C(E × E, ℂ) := fun n => {f | Test O f ∧ tsupport f ⊆ Kn n}
  have hD : ∀ n, ∃ t : Set C(E × E, ℂ), t.Countable ∧ t ⊆ S n ∧ S n ⊆ closure t := fun n => by
    obtain ⟨t, h1, h2⟩ := TopologicalSpace.exists_countable_dense (S n)
    refine ⟨Subtype.val '' t, h1.image _, ?_, Subtype.dense_iff.1 h2⟩
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  choose t ht1 ht2 ht3 using hD
  let D : Set C(E × E, ℂ) := ⋃ n, t n
  haveI : Countable D := (countable_iUnion ht1).to_subtype
  have hDT : ∀ d : D, Test O (d : C(E × E, ℂ)) := fun d => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 d.2
    exact (ht2 n hn).1
  -- 各試験関数で有界
  have bd : ∀ b, Test O b → ∃ B, ∀ k, ‖wig μ (ε k / 2) (Ψ k) b‖ ≤ B := fun b hb => by
    obtain ⟨M, hM, hbM⟩ := hb.bdd
    obtain ⟨C, hC, hc⟩ := h.bound hO hb.cpt hb.sub
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    refine ⟨C * M + ∑ j ∈ Finset.range N, ‖wig μ (ε j / 2) (Ψ j) b‖, fun k => ?_⟩
    have p1 : 0 ≤ C * M := mul_nonneg hC hM.le
    have p2 : 0 ≤ ∑ j ∈ Finset.range N, ‖wig μ (ε j / 2) (Ψ j) b‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    rcases le_or_lt N k with hk | hk
    · linarith [(hN k hk).2 b M hM.le hbM le_rfl]
    · have p3 := Finset.single_le_sum (f := fun j => ‖wig μ (ε j / 2) (Ψ j) b‖) (fun j _ => norm_nonneg _) (Finset.mem_range.2 hk)
      linarith
  choose Bd hBd using fun d : D => bd _ (hDT d)
  have hcomp : IsCompact (Set.pi univ fun d : D => closedBall (0 : ℂ) (Bd d)) := isCompact_univ_pi fun d => isCompact_closedBall _ _
  obtain ⟨l, -, φ, hφ, hl⟩ := hcomp.tendsto_subseq (x := fun k (d : D) => wig μ (ε k / 2) (Ψ k) (d : C(E × E, ℂ)))
    fun k d _ => mem_closedBall_zero_iff.2 (hBd d k)
  rw [tendsto_pi_nhds] at hl
  -- すべての試験関数で Cauchy 列
  have conv : ∀ b, Test O b → ∃ a, Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 a) := by
    intro b hb
    refine cauchySeq_tendsto_of_complete ?_
    obtain ⟨n, hn⟩ := cov b hb
    obtain ⟨C, hC, hc⟩ := h.bound hO (hKn n) (hKX n)
    let f : C(E × E, ℂ) := ⟨b, (hb.smooth 0).continuous⟩
    have hf : f ∈ closure (t n) := ht3 n ⟨hb, hn⟩
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_seq_limit.1 hf
    have hu := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hx2) (Kn n) (hKn n)
    rw [Metric.cauchySeq_iff']
    intro η hη
    have hη' : 0 < η / (6 * (C + 1)) := by positivity
    obtain ⟨j, hj⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu) _ hη').exists
    obtain ⟨hxT, hxK⟩ := ht2 n (hx1 j)
    -- 差の評価
    have hsup : ∀ p, ‖b p - x j p‖ ≤ η / (6 * (C + 1)) := fun p => by
      by_cases hp : p ∈ Kn n
      · have := hj p hp
        rw [dist_eq_norm] at this
        exact this.le
      · rw [image_eq_zero_of_nmem_tsupport fun hh => hp (hn hh), image_eq_zero_of_nmem_tsupport fun hh => hp (hxK hh), sub_zero, norm_zero]
        exact hη'.le
    have near : ∀ᶠ k in atTop, ‖wig μ (ε k / 2) (Ψ k) b - wig μ (ε k / 2) (Ψ k) (x j)‖ ≤ η / 6 := by
      filter_upwards [hc] with k hk
      have cF := (h.sol k).c2.continuousOn
      have e1 : wig μ (ε k / 2) (Ψ k) b - wig μ (ε k / 2) (Ψ k) (x j) = wig μ (ε k / 2) (Ψ k) fun p => b p - x j p := by
        unfold wig
        rw [← integral_sub (wig_int hO cF hb (hn.trans hk.1)) (wig_int hO cF hxT (hxK.trans hk.1))]
        exact integral_congr_ae (Eventually.of_forall fun p => (sub_mul _ _ _).symm)
      rw [e1]
      refine (hk.2 _ _ hη'.le hsup ?_).trans ?_
      · refine closure_minimal (fun p hp => ?_) (hKn n).isClosed
        by_contra hq
        refine hp ?_
        show b p - x j p = 0
        rw [image_eq_zero_of_nmem_tsupport fun hh => hq (hn hh), image_eq_zero_of_nmem_tsupport fun hh => hq (hxK hh), sub_zero]
      · rw [mul_div_assoc', div_le_div_iff (by positivity) (by norm_num)]
        nlinarith
    have hd := hl ⟨x j, mem_iUnion.2 ⟨n, hx1 j⟩⟩
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually near)
    obtain ⟨N2, hN2⟩ := (Metric.cauchySeq_iff.1 hd.cauchySeq) (η / 3) (by positivity)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    have a1 := hN1 k ((le_max_left _ _).trans hk)
    have a2 := hN1 (max N1 N2) (le_max_left _ _)
    have a3 := hN2 k ((le_max_right _ _).trans hk) (max N1 N2) (le_max_right _ _)
    rw [dist_eq_norm] at a3 ⊢
    have e2 : wig μ (ε (φ k) / 2) (Ψ (φ k)) b - wig μ (ε (φ (max N1 N2)) / 2) (Ψ (φ (max N1 N2))) b
        = (wig μ (ε (φ k) / 2) (Ψ (φ k)) b - wig μ (ε (φ k) / 2) (Ψ (φ k)) (x j))
          + (wig μ (ε (φ k) / 2) (Ψ (φ k)) (x j) - wig μ (ε (φ (max N1 N2)) / 2) (Ψ (φ (max N1 N2))) (x j))
          - (wig μ (ε (φ (max N1 N2)) / 2) (Ψ (φ (max N1 N2))) b - wig μ (ε (φ (max N1 N2)) / 2) (Ψ (φ (max N1 N2))) (x j)) := by ring
    rw [e2]
    have a4 : ‖wig μ (ε (φ k) / 2) (Ψ (φ k)) (x j) - wig μ (ε (φ (max N1 N2)) / 2) (Ψ (φ (max N1 N2))) (x j)‖ < η / 3 := a3
    refine (norm_sub_le _ _).trans_lt ?_
    refine (add_le_add_right (norm_add_le _ _) _).trans_lt ?_
    linarith
  refine ⟨φ, fun b => if hb : Test O b then (conv b hb).choose else 0, hφ, fun b hb => ?_⟩
  beta_reduce
  rw [dif_pos hb]
  exact (conv b hb).choose_spec

/-- VI.8-A（定理・重）：どの半古典の解の族にも収束する部分列があり、どの部分列の極限 m も
    (i) 拘束面の方程式 m(G∂_y∂_yb − Ub) = 0 (ii) 流れの方程式 m(G∂_y∂_qb − ½(y·∇U)b) = 0 をみたす。
    部分列は b によらない。時計は選ばない。極限が 0 でないことは主張しない（m = 0 もありうる）。仮定：O は開集合、G は実対称、U は O で滑らかな実数値関数 -/
theorem time_emergence (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O)
    (h : Family μ O e G U ε Ψ) :
    (∃ (φ : ℕ → ℕ) (m : (E × E → ℂ) → ℂ), StrictMono φ ∧
      ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) ∧
    ∀ (φ : ℕ → ℕ) (m : (E × E → ℂ) → ℂ), StrictMono φ →
      (∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) →
      ∀ b, Test O b → m (shellOp e G U b) = 0 ∧ m (flowOp e G U b) = 0 := by
  refine ⟨exists_limit hO h, fun φ m hφ hm b hb => ⟨?_, ?_⟩⟩
  · exact tendsto_nhds_unique (hm _ (shell_test hO hU hb)) ((shell_tendsto hO hU h hb).comp hφ.tendsto_atTop)
  · exact tendsto_nhds_unique (hm _ (flow_test hO hU hb)) ((flow_tendsto hO hG hU h hb).comp hφ.tendsto_atTop)

end CFT.Semiclassical
