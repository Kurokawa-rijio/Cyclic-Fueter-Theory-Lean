/-
  極限の測度の一意性：有限の条件を可積分の条件に弱め、載る条件を外したときの測度の全体を決める（VI.8）。

  `measure_unique` は、測度 ν が K × E*（K ⊂ O はコンパクト）の上で有限、O × E* の上に載る、という二つの条件を使う。
  （1）「K × E* で有限」は「すべての試験関数 b で b̂ が ν で可積分」に弱められる（`measure_unique_int`）。
      W の Fourier 変換 g(P) = (Re J(P))² ≥ 0 をかけると、gν は K × E* で有限で、g·b̂ はまた試験関数（y についての畳み込み W ⋆ b）の Fourier 変換。
      だから gν₁ = gν₂。g は中心 P₀ の近くで正で、P₀ を動かした可算個の g で E* を覆う。
      有限なら可積分（`finite_int`）で、逆は成り立たない：q = 0 の上の dP は、0 ∈ K なら K × E* で無限大だが、すべての b̂ が可積分（`tempered_not_finite`、E ≠ 0、O = E の例）。
      可積分の条件は、m = ∫b̂ dν が 0 でなければ自動的に成り立つ（`int_auto`）。m = 0 のときは要る（O ≠ ∅。積分できないとき積分を 0 とする約束のため。`int_needed`）。
  （2）「O × E* に載る」は外せない。すべての b̂ が ν′ で可積分で m(b) = ∫b̂ dν′ をみたす ν′ の全体は、O × E* への制限がただ一つの ν に等しいものの全体（`limit_measure_class`）。
      b̂ は O × E* の外で 0 なので、外に何を足しても m は変わらない。載る条件だけを外しても一意なのは O = E のときだけ（`carrier_needed`）。
-/
import CFT.Quantum.FlowInvOpen

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O : Set E} {ν ν₁ ν₂ : Measure (E × (E →L[ℝ] ℝ))} {P0 : E →L[ℝ] ℝ} {b : E × E → ℂ}

/-! ### y についての畳み込み -/

/-- (W ⋆ b)(q, y) = ∫W(t)b(q, y − t)dt（定義） -/
noncomputable def cv (μ : Measure E) (P0 : E →L[ℝ] ℝ) (b : E × E → ℂ) (p : E × E) : ℂ :=
  MeasureTheory.convolution (wc μ P0) (fun y => b (p.1, y)) (ContinuousLinearMap.mul ℝ ℂ) μ p.2

theorem wc_li : Integrable (wc μ P0) μ := (wc_smooth 0).continuous.integrable_of_hasCompactSupport wc_cpt

/-- 補題（重）：W ⋆ b も試験関数 -/
theorem cv_test (hb : Test O b) : Test O (cv μ P0 b) := by
  have z1 : ∀ q y, q ∉ Prod.fst '' tsupport b → b (q, y) = 0 := fun q y h => image_eq_zero_of_nmem_tsupport fun k => h ⟨_, k, rfl⟩
  have z2 : ∀ q y, y ∉ Prod.snd '' tsupport b → b (q, y) = 0 := fun q y h => image_eq_zero_of_nmem_tsupport fun k => h ⟨_, k, rfl⟩
  have k1 : IsCompact (Prod.fst '' tsupport b) := hb.cpt.isCompact.image continuous_fst
  have k2 : IsCompact (Prod.snd '' tsupport b) := hb.cpt.isCompact.image continuous_snd
  have c1 : ∀ p : E × E, p.1 ∉ Prod.fst '' tsupport b → cv μ P0 b p = 0 := fun p h => by
    unfold cv
    rw [convolution_def]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    show wc μ P0 t * b (p.1, p.2 - t) = 0
    rw [z1 _ _ h, mul_zero]
  refine ⟨fun n => ?_, ?_, ?_⟩
  · have co := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (n := n) (μ := μ) (f := wc μ P0) (g := fun q y => b (q, y))
      (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ k2 (fun q y _ hy => z2 q y hy) (wc_li (μ := μ)).locallyIntegrable (hb.smooth n).contDiffOn
    rw [univ_prod_univ, contDiffOn_univ] at co
    exact co
  · refine HasCompactSupport.intro (k1.prod ((wc_cpt (μ := μ) (P0 := P0)).isCompact.add k2)) fun p hp => ?_
    by_cases h1 : p.1 ∈ Prod.fst '' tsupport b
    · unfold cv
      rw [convolution_def]
      refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
      show wc μ P0 t * b (p.1, p.2 - t) = 0
      by_cases h2 : t ∈ tsupport (wc μ P0)
      · have h3 : p.2 - t ∉ Prod.snd '' tsupport b := fun h3 => hp ⟨h1, Set.mem_add.2 ⟨t, h2, _, h3, add_sub_cancel _ _⟩⟩
        rw [z2 _ _ h3, mul_zero]
      · rw [image_eq_zero_of_nmem_tsupport h2, zero_mul]
    · exact c1 p h1
  · refine (closure_minimal (t := (Prod.fst '' tsupport b) ×ˢ univ) (fun p hp => ?_) (k1.isClosed.prod isClosed_univ)).trans (prod_mono ?_ Subset.rfl)
    · by_contra hn
      exact hp (c1 p fun h => hn ⟨h, mem_univ _⟩)
    · rintro _ ⟨p, hp, rfl⟩
      exact (hb.sub hp).1

/-- 重み g(P) = (Re J(P))² ≥ 0（定義） -/
noncomputable def gg (μ : Measure E) (P0 : E →L[ℝ] ℝ) (p : E × (E →L[ℝ] ℝ)) : NNReal := Real.toNNReal ((Jp μ P0 p.2).re ^ 2)

theorem gg_coe (p : E × (E →L[ℝ] ℝ)) : ((gg μ P0 p : NNReal) : ℝ) = (Jp μ P0 p.2).re ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)

theorem gg_meas : Measurable (gg (E := E) μ P0) :=
  (continuous_real_toNNReal.comp ((Complex.continuous_re.comp (J_cont.comp continuous_snd)).pow 2)).measurable

/-- 補題（重）：W ⋆ b の Fourier 変換は g·b̂ -/
theorem cv_hat (hb : Test O b) (q : E) (P : E →L[ℝ] ℝ) : hat μ (cv μ P0 b) q P = gg μ P0 (q, P) • hat μ b q P := by
  have i1 : Integrable (fun y => wc μ P0 y * Complex.exp (Complex.I * P y)) μ :=
    ((wc_smooth 0).continuous.mul (exp_cont P)).integrable_of_hasCompactSupport (wc_cpt (μ := μ) (P0 := P0)).mul_right
  have i2 : Integrable (fun y => b (q, y) * Complex.exp (Complex.I * P y)) μ := by
    have k := hat_int (μ := μ) hb q P (V := fun _ => 1) continuous_const
    simpa only [mul_one] using k
  have k := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) i1 i2
  have e : ∀ y, cv μ P0 b (q, y) * Complex.exp (Complex.I * P y) = MeasureTheory.convolution (fun y => wc μ P0 y * Complex.exp (Complex.I * P y))
      (fun y => b (q, y) * Complex.exp (Complex.I * P y)) (ContinuousLinearMap.mul ℝ ℂ) μ y := fun y => by
    unfold cv
    rw [convolution_def, convolution_def, ← integral_mul_right]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show wc μ P0 t * b (q, y - t) * Complex.exp (Complex.I * P y)
      = wc μ P0 t * Complex.exp (Complex.I * P t) * (b (q, y - t) * Complex.exp (Complex.I * P (y - t)))
    have x : Complex.exp (Complex.I * P y) = Complex.exp (Complex.I * P t) * Complex.exp (Complex.I * P (y - t)) := by
      rw [← Complex.exp_add, map_sub]
      congr 1
      push_cast
      ring
    rw [x]
    ring
  unfold hat
  simp only [e]
  rw [k, ContinuousLinearMap.mul_apply', w_hat, J_real, NNReal.smul_def, gg_coe, Complex.real_smul]
  push_cast
  rfl

/-! ### 一意性 -/

/-- gν（定義） -/
noncomputable def gν (μ : Measure E) (P0 : E →L[ℝ] ℝ) (ν : Measure (E × (E →L[ℝ] ℝ))) : Measure (E × (E →L[ℝ] ℝ)) :=
  ν.withDensity fun p => (gg μ P0 p : ENNReal)

/-- 補題（重）：すべての b̂ が可積分なら、gν は K × E* で有限 -/
theorem gν_fin (hO : IsOpen O) (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O) :
    gν μ P0 ν (K ×ˢ univ) < ⊤ := by
  refine hK.induction_on (p := fun s => gν μ P0 ν (s ×ˢ univ) < ⊤) ?_ (fun s t hst ht => (measure_mono (prod_mono hst Subset.rfl)).trans_lt ht)
    (fun s t hs ht => ?_) fun q hq => ?_
  · beta_reduce
    rw [empty_prod, measure_empty]
    exact ENNReal.zero_lt_top
  · beta_reduce at hs ht ⊢
    rw [union_prod]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩)
  · obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hO q (hKO hq)
    let χ : ContDiffBump q := ⟨r / 3, r / 2, by positivity, by linarith⟩
    have hs : closedBall q χ.rOut ⊆ O := (closedBall_subset_ball (show r / 2 < r by linarith)).trans hr
    have i := hi _ (b1_test (μ := μ) (P0 := P0) χ hs)
    refine ⟨closedBall q (r / 3), mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q (by positivity)), ?_⟩
    have mS : MeasurableSet (closedBall q (r / 3) ×ˢ (univ : Set (E →L[ℝ] ℝ))) := isClosed_ball.measurableSet.prod MeasurableSet.univ
    show ν.withDensity _ _ < ⊤
    rw [withDensity_apply _ mS]
    refine lt_of_le_of_lt ?_ i.2
    refine (setLIntegral_mono' mS fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)
    show ((gg μ P0 p : NNReal) : ENNReal) ≤ (‖hat μ (b1 μ P0 χ) p.1 p.2‖₊ : ENNReal)
    rw [b1_hat, χ.one_of_mem_closedBall hp.1, one_mul]
    refine ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 ?_)
    rw [coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), gg_coe]

/-- 定理（重）：重みをかけた測度は等しい -/
theorem gν_eq (hO : IsOpen O) (i1 : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν₁)
    (i2 : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν₂) (o1 : ∀ᵐ p ∂ν₁, p.1 ∈ O) (o2 : ∀ᵐ p ∂ν₂, p.1 ∈ O)
    (heq : ∀ b, Test O b → ∫ p, hat μ b p.1 p.2 ∂ν₁ = ∫ p, hat μ b p.1 p.2 ∂ν₂) (P0 : E →L[ℝ] ℝ) : gν μ P0 ν₁ = gν μ P0 ν₂ := by
  refine measure_unique (μ := μ) hO (fun K hK hKO => gν_fin hO i1 hK hKO) (fun K hK hKO => gν_fin hO i2 hK hKO)
    ((withDensity_absolutelyContinuous ν₁ _).ae_le o1) ((withDensity_absolutelyContinuous ν₂ _).ae_le o2) fun b hb => ?_
  have e : ∀ ν : Measure (E × (E →L[ℝ] ℝ)), ∫ p, hat μ b p.1 p.2 ∂(gν μ P0 ν) = ∫ p, hat μ (cv μ P0 b) p.1 p.2 ∂ν := fun ν => by
    unfold gν
    rw [integral_withDensity_eq_integral_smul gg_meas]
    exact integral_congr_ae (Eventually.of_forall fun p => (cv_hat hb p.1 p.2).symm)
  rw [e, e]
  exact heq _ (cv_test hb)

/-- 定理（重・主）：O × E* に載り、すべての b̂ が可積分な測度は、b̂ の積分から決まる。K × E* での有限性は仮定しない -/
theorem measure_unique_int (hO : IsOpen O) (i1 : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν₁)
    (i2 : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν₂) (o1 : ∀ᵐ p ∂ν₁, p.1 ∈ O) (o2 : ∀ᵐ p ∂ν₂, p.1 ∈ O)
    (heq : ∀ b, Test O b → ∫ p, hat μ b p.1 p.2 ∂ν₁ = ∫ p, hat μ b p.1 p.2 ∂ν₂) : ν₁ = ν₂ := by
  have cR : ∀ P0 : E →L[ℝ] ℝ, Continuous fun P : E →L[ℝ] ℝ => (Jp μ P0 P).re := fun P0 => Complex.continuous_re.comp J_cont
  have pos : ∀ P0 : E →L[ℝ] ℝ, {P : E →L[ℝ] ℝ | (Jp μ P0 P).re ≠ 0} ∈ 𝓝 P0 := fun P0 =>
    (cR P0).continuousAt.eventually_ne fun h => J_pos (μ := μ) (P0 := P0) (by rw [J_real, h, Complex.ofReal_zero])
  haveI : SecondCountableTopology (E →L[ℝ] ℝ) := inferInstance
  obtain ⟨s, sc, su⟩ := TopologicalSpace.countable_cover_nhds pos
  let A : (E →L[ℝ] ℝ) → Set (E × (E →L[ℝ] ℝ)) := fun P0 => {p | (Jp μ P0 p.2).re ≠ 0}
  have mA : ∀ P0, MeasurableSet (A P0) := fun P0 => (isOpen_ne_fun ((cR P0).comp continuous_snd) continuous_const).measurableSet
  have cov : ⋃ P0 ∈ s, A P0 = univ := by
    refine eq_univ_of_forall fun p => ?_
    have h : p.2 ∈ ⋃ P0 ∈ s, {P : E →L[ℝ] ℝ | (Jp μ P0 P).re ≠ 0} := by
      rw [su]
      exact mem_univ _
    obtain ⟨P0, h0, h1⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨P0, h0, h1⟩
  refine (Measure.ext_iff_of_biUnion_eq_univ sc cov).2 fun P0 _ => ?_
  have inv : ∀ ν : Measure (E × (E →L[ℝ] ℝ)), ((gν μ P0 ν).restrict (A P0)).withDensity (fun p => (gg μ P0 p : ENNReal))⁻¹ = ν.restrict (A P0) := fun ν => by
    unfold gν
    rw [restrict_withDensity (mA P0)]
    refine withDensity_inv_same gg_meas.coe_nnreal_ennreal ?_ (Eventually.of_forall fun p => ENNReal.coe_ne_top)
    refine (ae_restrict_iff' (mA P0)).2 (Eventually.of_forall fun p hp h => ?_)
    have h' : gg μ P0 p = 0 := ENNReal.coe_eq_zero.1 h
    have k := gg_coe (μ := μ) (P0 := P0) p
    rw [h', NNReal.coe_zero] at k
    exact hp (pow_eq_zero_iff two_ne_zero |>.1 k.symm)
  rw [← inv ν₁, ← inv ν₂, gν_eq hO i1 i2 o1 o2 heq P0]

/-! ### O × E* の外 -/

theorem hat_off (hb : Test O b) {p : E × (E →L[ℝ] ℝ)} (hp : p ∉ O ×ˢ (univ : Set (E →L[ℝ] ℝ))) : hat μ b p.1 p.2 = 0 := by
  unfold hat
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  show b (p.1, y) * _ = 0
  rw [image_eq_zero_of_nmem_tsupport fun h => hp ⟨(hb.sub h).1, mem_univ _⟩, zero_mul]

/-- 補題（中）：b̂ の積分は、O × E* への制限だけで決まる -/
theorem hat_restrict (hb : Test O b) (ν : Measure (E × (E →L[ℝ] ℝ))) :
    (Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) (ν.restrict (O ×ˢ univ)) ↔ Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν) ∧
    ∫ p, hat μ b p.1 p.2 ∂(ν.restrict (O ×ˢ univ)) = ∫ p, hat μ b p.1 p.2 ∂ν := by
  refine ⟨integrableOn_iff_integrable_of_support_subset fun p hp => ?_, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => hat_off hb hp⟩
  by_contra hn
  exact hp (hat_off hb hn)

variable {ι : Type} [Fintype ι] {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ}

/-- VI.8 A（定理・重・主）：半古典極限 m を表す測度の全体。ただ一つの ν（O × E* に載る）があって、任意の測度 ν′ について
    「すべての b̂ が ν′ で可積分で m(b) = ∫b̂ dν′」⇔「ν′ の O × E* への制限が ν」。とくに O × E* に載る ν′ は ν だけ。有限性は仮定しない -/
theorem limit_measure_class (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (h : Family μ O e G U ε Ψ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : (E × E → ℂ) → ℂ} (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (E × (E →L[ℝ] ℝ)), ((∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) ∧ (∀ᵐ p ∂ν, p.1 ∈ O ∧ sym e G U p.1 p.2 = 0) ∧ FlowInvO O e G U ν) ∧
      ∀ ν' : Measure (E × (E →L[ℝ] ℝ)),
        (∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν' ∧ m b = ∫ p, hat μ b p.1 p.2 ∂ν') ↔ ν'.restrict (O ×ˢ univ) = ν := by
  obtain ⟨ν, ⟨h1, h2, h3, h4⟩, -⟩ := limit_measure_open hO hG hU h hφ hm
  refine ⟨ν, ⟨h1, h3, h4⟩, fun ν' => ⟨fun r => ?_, fun r b hb => ?_⟩⟩
  · refine measure_unique_int (μ := μ) hO (fun b hb => (hat_restrict hb ν').1.2 (r b hb).1) (fun b hb => (h2 b hb).1) ?_ (h3.mono fun _ hp => hp.1)
      fun b hb => (hat_restrict hb ν').2.trans ((r b hb).2.symm.trans (h2 b hb).2)
    filter_upwards [ae_restrict_mem (hO.measurableSet.prod MeasurableSet.univ)] with p hp using hp.1
  · have k := hat_restrict (μ := μ) hb ν'
    rw [r] at k
    exact ⟨k.1.1 (h2 b hb).1, (h2 b hb).2.trans k.2⟩

/-- 定理（中）：「O × E* に載る」を外してよいのは O が全体のときだけ。O ≠ E なら、同じ m を表す別の測度がある -/
theorem carrier_needed (hO : IsOpen O) (ho : ∀ᵐ p ∂ν, p.1 ∈ O) (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν) :
    (∀ ν' : Measure (E × (E →L[ℝ] ℝ)), (∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν' ∧
      ∫ p, hat μ b p.1 p.2 ∂ν' = ∫ p, hat μ b p.1 p.2 ∂ν) → ν' = ν) ↔ O = univ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨q, hq⟩ := (ne_univ_iff_exists_not_mem O).1 hn
    have mO : MeasurableSet (O ×ˢ (univ : Set (E →L[ℝ] ℝ))) := hO.measurableSet.prod MeasurableSet.univ
    have r : (ν + Measure.dirac (q, (0 : E →L[ℝ] ℝ))).restrict (O ×ˢ univ) = ν.restrict (O ×ˢ univ) := by
      have z0 : (Measure.dirac (q, (0 : E →L[ℝ] ℝ))).restrict (O ×ˢ univ) = 0 := by
        rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ mO]
        exact indicator_of_not_mem (fun k => hq k.1) _
      rw [Measure.restrict_add, z0, add_zero]
    have k := h (ν + Measure.dirac (q, 0)) fun b hb => by
      have a := hat_restrict (μ := μ) hb (ν + Measure.dirac (q, (0 : E →L[ℝ] ℝ)))
      have c := hat_restrict (μ := μ) hb ν
      rw [r] at a
      exact ⟨a.1.1 (c.1.2 (hi b hb)), a.2.symm.trans c.2⟩
    have z : ν {(q, (0 : E →L[ℝ] ℝ))} = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.1 ho)
      rw [mem_singleton_iff.1 hp]
      exact hq
    have t := congrArg (fun ν : Measure (E × (E →L[ℝ] ℝ)) => ν {(q, (0 : E →L[ℝ] ℝ))}) k
    simp only [Measure.add_apply, z, zero_add] at t
    rw [Measure.dirac_apply_of_mem (mem_singleton _)] at t
    exact one_ne_zero t
  · rintro rfl ν' h
    exact measure_unique_int (μ := μ) hO (fun b hb => (h b hb).1) hi (Eventually.of_forall fun _ => mem_univ _) ho fun b hb => (h b hb).2

/-! ### 可積分の条件 -/

/-- 補題（中）：K × E* で有限なら、すべての b̂ が可積分 -/
theorem finite_int (hf : ∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) (hb : Test O b) :
    Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν := by
  have k1 : IsCompact (Prod.fst '' tsupport b) := hb.cpt.isCompact.image continuous_fst
  have k2 : Prod.fst '' tsupport b ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hb.sub hp).1
  obtain ⟨M, -, hM⟩ := hat_bd (μ := μ) hb
  have i : IntegrableOn (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ((Prod.fst '' tsupport b) ×ˢ univ) ν :=
    Measure.integrableOn_of_bounded (hf _ k1 k2).ne (hat_cont hb).aestronglyMeasurable (M := M) (Eventually.of_forall fun p => hM p.1 p.2)
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 i
  by_contra hn
  refine hp ?_
  show hat μ b p.1 p.2 = 0
  unfold hat
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  show b (p.1, y) * _ = 0
  rw [image_eq_zero_of_nmem_tsupport fun h => hn ⟨⟨_, h, rfl⟩, mem_univ _⟩, zero_mul]

/-- 定理（中）：m(b) = ∫b̂ dν が 0 でなければ、同じ m を表す ν′ ですべての b̂ は自動的に可積分 -/
theorem int_auto (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν₁)
    (heq : ∀ b, Test O b → ∫ p, hat μ b p.1 p.2 ∂ν₂ = ∫ p, hat μ b p.1 p.2 ∂ν₁) (h0 : ∃ b, Test O b ∧ ∫ p, hat μ b p.1 p.2 ∂ν₁ ≠ 0) :
    ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν₂ := by
  intro u hu
  by_contra nu
  obtain ⟨v, hv, v0⟩ := h0
  have mu : ∫ p, hat μ u p.1 p.2 ∂ν₁ = 0 := (heq u hu).symm.trans (integral_undef nu)
  have iv : Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ v p.1 p.2) ν₂ := by
    by_contra nv
    exact v0 ((heq v hv).symm.trans (integral_undef nv))
  have a : (fun p : E × (E →L[ℝ] ℝ) => hat μ (fun p => u p + v p) p.1 p.2) = fun p => hat μ u p.1 p.2 + hat μ v p.1 p.2 :=
    funext fun p => hat_add hu hv p.1 p.2
  have nw : ¬Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ (fun p => u p + v p) p.1 p.2) ν₂ := fun h => nu (by
    rw [a] at h
    refine (h.sub iv).congr (Eventually.of_forall fun p => ?_)
    show hat μ u p.1 p.2 + hat μ v p.1 p.2 - hat μ v p.1 p.2 = _
    rw [add_sub_cancel_right])
  have mw := (heq _ (hu.add hv)).symm.trans (integral_undef nw)
  rw [a, integral_add (hi u hu) (hi v hv), mu, zero_add] at mw
  exact v0 mw

/-- 補題（中）：可積分の条件がないと、0 でない測度が m = 0 を表す（積分できないとき積分を 0 とする約束のため） -/
theorem int_needed (hO : O.Nonempty) : ∃ ν : Measure (E × (E →L[ℝ] ℝ)), (∀ᵐ p ∂ν, p.1 ∈ O) ∧ ν ≠ 0 ∧ ∀ b : E × E → ℂ, ∫ p, hat μ b p.1 p.2 ∂ν = 0 := by
  obtain ⟨q, hq⟩ := hO
  refine ⟨(⊤ : ENNReal) • Measure.dirac (q, 0), ?_, fun h => ?_, fun b => ?_⟩
  · have a : ∀ᵐ p ∂(Measure.dirac (q, (0 : E →L[ℝ] ℝ))), p.1 ∈ O := by
      refine ae_iff.2 ?_
      have z := Measure.dirac_apply (q, (0 : E →L[ℝ] ℝ)) {p : E × (E →L[ℝ] ℝ) | ¬p.1 ∈ O}
      rw [z]
      exact indicator_of_not_mem (fun k : (q, (0 : E →L[ℝ] ℝ)) ∈ {p : E × (E →L[ℝ] ℝ) | ¬p.1 ∈ O} => (show ¬q ∈ O from k) hq) _
    exact (Measure.smul_absolutelyContinuous).ae_le a
  · have t := congrArg (fun ν : Measure (E × (E →L[ℝ] ℝ)) => ν univ) h
    simp at t
  · rw [integral_smul_measure, ENNReal.top_toReal, zero_smul]

/-! ### 例 -/

/-- 定理（中）：q = 0 の上の dP は、すべての b̂ が可積分だが、0 ∈ K なら K × E* で無限大。だから可積分の条件は有限の条件より本当に弱い -/
theorem tempered_not_finite [Nontrivial E] : ∃ ν : Measure (E × (E →L[ℝ] ℝ)),
    (∀ b, Test (univ : Set E) b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν) ∧ ∀ K : Set E, IsCompact K → 0 ∈ K → ν (K ×ˢ univ) = ⊤ := by
  have c : Continuous fun P : Vn E => ((0 : E), dl P) := continuous_const.prod_mk dl_cont
  refine ⟨Measure.map (fun P : Vn E => ((0 : E), dl P)) volume, fun b hb => ?_, fun K hK h0 => ?_⟩
  · refine (integrable_map_measure (hat_cont (μ := μ) hb).aestronglyMeasurable c.measurable.aemeasurable).2 ?_
    set n := Module.finrank ℝ (Vn E)
    obtain ⟨C, C0, hC⟩ := bT_poly (μ := μ) (n + 1) hb
    have i : Integrable fun P : Vn E => C * (1 + ‖P‖) ^ (-((n + 1 : ℕ) : ℝ)) := (integrable_one_add_norm (by push_cast; linarith)).const_mul C
    refine i.mono' ((hat_cont (μ := μ) hb).comp c).aestronglyMeasurable (Eventually.of_forall fun P => ?_)
    have p1 : 0 < 1 + ‖P‖ := by positivity
    rw [Real.rpow_neg p1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos p1 _), mul_comm]
    show (1 + ‖P‖) ^ (n + 1) * ‖hat μ b 0 (dl P)‖ ≤ C
    rw [← bT_hat]
    exact hC 0 P
  · rw [Measure.map_apply c.measurable (hK.isClosed.measurableSet.prod MeasurableSet.univ),
      show (fun P : Vn E => ((0 : E), dl P)) ⁻¹' (K ×ˢ univ) = univ from eq_univ_of_forall fun P => ⟨h0, mem_univ _⟩]
    haveI : Nontrivial (Vn E) := (Te E).toEquiv.symm.nontrivial
    haveI : NoncompactSpace (Vn E) := NormedSpace.noncompactSpace ℝ (Vn E)
    exact measure_univ_of_isAddLeftInvariant _

theorem finite_int_nonempty : hyp% finite_int :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, univ, Measure.dirac 0, fun _ => 0,
    fun _ _ _ => measure_lt_top _ _, Test.zero _, trivial⟩

/-- ν₁ = ν₂ = 点測度。b̂1(0, 0) = (∫β)² ≠ 0 -/
theorem int_auto_nonempty : hyp% int_auto := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have tb : Test (univ : Set ℝ) (b1 volume 0 χ) := b1_test χ (subset_univ _)
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, univ, Measure.dirac 0, Measure.dirac 0,
    fun b hb => finite_int (fun _ _ _ => measure_lt_top _ _) hb, fun _ _ => rfl, ⟨_, tb, ?_⟩, fun _ => 0, Test.zero _, trivial⟩
  rw [integral_dirac' _ _ (hat_cont tb).stronglyMeasurable]
  show hat volume (b1 volume 0 χ) 0 0 ≠ 0
  rw [b1_hat, χ.one_of_mem_closedBall (mem_closedBall_self zero_le_one), one_mul]
  exact Complex.ofReal_ne_zero.2 (pow_ne_zero 2 fun h => J_pos (μ := volume) (P0 := (0 : ℝ →L[ℝ] ℝ)) (by rw [J_real, h, Complex.ofReal_zero]))

theorem int_needed_nonempty : hyp% int_needed :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, univ, univ_nonempty, trivial⟩

theorem tempered_not_finite_nonempty : hyp% tempered_not_finite :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, inferInstance, trivial⟩

/-- 有限でない測度 dP の例 -/
theorem measure_unique_int_nonempty : hyp% measure_unique_int := by
  obtain ⟨ν, i, -⟩ := tempered_not_finite (E := ℝ) (μ := volume)
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, univ, ν, ν, isOpen_univ,
    i, i, Eventually.of_forall fun _ => mem_univ _, Eventually.of_forall fun _ => mem_univ _, fun _ _ => rfl, trivial⟩

theorem carrier_needed_nonempty : hyp% carrier_needed := by
  have i : ∀ b, Test (univ : Set ℝ) b → Integrable (fun p : ℝ × (ℝ →L[ℝ] ℝ) => hat volume b p.1 p.2) (Measure.dirac 0) := fun b hb =>
    (integrable_const (hat volume b 0 0)).congr (ae_eq_dirac' (hat_cont hb).measurable).symm
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, univ, Measure.dirac 0, isOpen_univ,
    Eventually.of_forall fun _ => mem_univ _, i, trivial⟩

open CFT.NonemptyVI8 in
theorem limit_measure_class_nonempty : hyp% limit_measure_class := by
  obtain ⟨ε, Ψ, φ, m, h, hφ, hm⟩ := fam1
  exact ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, haar2, O1, Fin 2, inferInstance, e2, G2, U2, ε, Ψ, O1_open, G2_symm, fun n => U2_smooth n _, h, φ, hφ, m, hm, trivial⟩

end CFT.Semiclassical
