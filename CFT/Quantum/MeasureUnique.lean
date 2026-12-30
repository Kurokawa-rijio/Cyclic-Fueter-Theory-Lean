/-
  極限の測度は一つ（VI.8）。

  位相空間 E × E* の上の測度 ν で、K × E*（K ⊂ O はコンパクト）の上で有限、q ∈ O の上に載るものは、
  試験関数 b ∈ C_c^∞(O × E) の Fourier 変換の積分 ∫b̂ dν だけで決まる（`measure_unique`）。有限の条件は可積分の条件に弱められる（`MeasureTempered`）。
  だから、半古典極限 m を m(b) = ∫b̂ dν と書く、上の二つの条件をみたす測度 ν は、m ごとにただ一つ（`limit_measure_unique`。
  部分列が違えば m と ν は違いうる）。
  証明：Lipschitz でコンパクトな台の w に対し、磨いた関数 w_δ は b̂ の形（`sm_hat`）で、∫w_δ dν → c₀∫w dν。
  コンパクト集合の指示関数を w で近似し、コンパクト集合の測度、可測集合の測度の順に決まる。
-/
import CFT.Quantum.SemiclassicalFinal
import CFT.Foundations.HypothesisType

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O K : Set E} {ν ν₁ ν₂ : Measure (E × (E →L[ℝ] ℝ))} {δ : ℝ} {w : E × (E →L[ℝ] ℝ) → ℝ}

/-- 補題（中）：K の外では w も w_δ も 0 -/
theorem sm_off (h : Wt K δ w) (hδ : 0 < δ) {z : E × (E →L[ℝ] ℝ)} (hz : z.1 ∉ K) : w z = 0 ∧ sm μ δ w z = 0 := by
  constructor
  · by_contra hn
    exact hz (h.k z hn z.1 (by rw [sub_self, norm_zero]; positivity))
  · unfold sm
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    show bu E x.1 * kap μ x.2 * w (z - δ • ta x) = 0
    by_contra hn
    have h1 : w (z - δ • ta x) ≠ 0 := right_ne_zero_of_mul hn
    have h2 : bu E x.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
    have h3 : ‖x.1‖ ≤ 2 := by
      by_contra hx
      exact h2 ((bu E).zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hx).le))
    refine hz (h.k _ h1 z.1 ?_)
    show ‖z.1 - (z.1 - δ • x.1)‖ ≤ 2 * δ
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hδ.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 hδ.le

/-- 補題（重）：∫w_δ dν は c₀∫w dν に近い -/
theorem sm_integral (hf : ν (K ×ˢ univ) < ⊤) (hK : IsCompact K) (h : Wt K δ w) (hδ : 0 < δ) {A L : ℝ} (hA : ∀ z, |w z| ≤ A)
    (hL : ∀ z z', |w z - w z'| ≤ L * ‖z - z'‖) :
    |(∫ z, sm μ δ w z ∂ν) - c0 μ * ∫ z, w z ∂ν| ≤ L * δ * M1 μ * (ν (K ×ˢ univ)).toReal := by
  haveI : IsFiniteMeasure (ν.restrict (K ×ˢ univ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hf⟩
  have e1 : ∫ z, sm μ δ w z ∂(ν.restrict (K ×ˢ univ)) = ∫ z, sm μ δ w z ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => (sm_off h hδ fun hq => hz ⟨hq, mem_univ _⟩).2
  have e2 : ∫ z, w z ∂(ν.restrict (K ×ˢ univ)) = ∫ z, w z ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => (sm_off (μ := μ) h hδ fun hq => hz ⟨hq, mem_univ _⟩).1
  have c1 : Continuous fun z => sm μ δ w z := (sm_param (μ := μ) (δ := δ) (T := ℝ) (W := fun _ => w) (h.c.comp continuous_snd) (fun _ => hA)).comp
    (continuous_const.prod_mk continuous_id : Continuous fun z => ((0 : ℝ), z))
  have i1 : Integrable (fun z => sm μ δ w z) (ν.restrict (K ×ˢ univ)) :=
    (integrable_const (c0 μ * A)).mono' c1.aestronglyMeasurable (Eventually.of_forall fun z => sm_bd h.c hA z)
  have i2 : Integrable w (ν.restrict (K ×ˢ univ)) := (integrable_const A).mono' h.c.aestronglyMeasurable (Eventually.of_forall hA)
  rw [← e1, ← e2, ← integral_mul_left, ← integral_sub i1 (i2.const_mul _), ← Real.norm_eq_abs, ← Measure.restrict_apply_univ (K ×ˢ univ)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => sm_near h.c hA hL hδ.le z)

/-- 定理（重）：Lipschitz でコンパクトな台の関数の積分は、b̂ の積分から決まる -/
theorem lip_determined (hK : IsCompact K) (hKO : K ⊆ O) (f1 : ν₁ (K ×ˢ univ) < ⊤) (f2 : ν₂ (K ×ˢ univ) < ⊤)
    (heq : ∀ b, Test O b → ∫ p, hat μ b p.1 p.2 ∂ν₁ = ∫ p, hat μ b p.1 p.2 ∂ν₂) {δ0 : ℝ} (hδ0 : 0 < δ0) (h : Wt K δ0 w) {A L : ℝ}
    (hA : ∀ z, |w z| ≤ A) (hL : ∀ z z', |w z - w z'| ≤ L * ‖z - z'‖) : ∫ z, w z ∂ν₁ = ∫ z, w z ∂ν₂ := by
  have key : ∀ δ, 0 < δ → δ ≤ δ0 → |c0 μ * (∫ z, w z ∂ν₁) - c0 μ * ∫ z, w z ∂ν₂|
      ≤ L * M1 μ * ((ν₁ (K ×ˢ univ)).toReal + (ν₂ (K ×ˢ univ)).toReal) * δ := fun δ hδ hδ1 => by
    have h' := h.mono hδ1
    have t : Test O (bm μ (cX E δ * cE E δ) w δ) := bm_test h' hδ hK hKO
    have q := heq _ t
    have e : ∀ p : E × (E →L[ℝ] ℝ), hat μ (bm μ (cX E δ * cE E δ) w δ) p.1 p.2 = ((sm μ δ w p : ℝ) : ℂ) := fun p => sm_hat h' hδ p
    simp only [e] at q
    have o : ∀ ν : Measure (E × (E →L[ℝ] ℝ)), ∫ p, ((sm μ δ w p : ℝ) : ℂ) ∂ν = ((∫ p, sm μ δ w p ∂ν : ℝ) : ℂ) := fun ν => integral_ofReal
    rw [o, o, Complex.ofReal_inj] at q
    have a1 := abs_le.1 (sm_integral (μ := μ) f1 hK h' hδ hA hL)
    have a2 := abs_le.1 (sm_integral (μ := μ) f2 hK h' hδ hA hL)
    rw [q] at a1
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [a1.1, a1.2, a2.1, a2.2]
  refine mul_left_cancel₀ (c0_pos (μ := μ)).ne' (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))))
  have l : Tendsto (fun δ : ℝ => L * M1 μ * ((ν₁ (K ×ˢ univ)).toReal + (ν₂ (K ×ˢ univ)).toReal) * δ) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsGT hδ0] with δ hδ
  exact key δ hδ.1 hδ.2.le

/-- 補題（重）：コンパクト集合の測度は、近似の関数の積分の極限 -/
theorem apx_measure {B : Set (E × (E →L[ℝ] ℝ))} (hB : IsCompact B) (hn : B.Nonempty) (hK : IsCompact K) (hf : ν (K ×ˢ univ) < ⊤) {r : ℕ → ℝ}
    (rp : ∀ n, 0 < r n) (rt : Tendsto r atTop (𝓝 0)) (hr : ∀ n z, apx B (r n) z ≠ 0 → z.1 ∈ K) :
    Tendsto (fun n => ∫ z, apx B (r n) z ∂ν) atTop (𝓝 (ν B).toReal) := by
  have mK : MeasurableSet (K ×ˢ (univ : Set (E →L[ℝ] ℝ))) := hK.isClosed.measurableSet.prod MeasurableSet.univ
  have ib : Integrable ((K ×ˢ (univ : Set (E →L[ℝ] ℝ))).indicator fun _ => (1 : ℝ)) ν := (integrable_indicator_iff mK).2 (integrableOn_const.2 (Or.inr hf))
  have ca : ∀ n, Continuous (apx B (r n)) := fun n => ((continuous_const.sub ((continuous_infDist_pt _).div_const (r n))).max continuous_const)
  have l : Tendsto (fun n => ∫ z, apx B (r n) z ∂ν) atTop (𝓝 (∫ z, B.indicator (fun _ => (1 : ℝ)) z ∂ν)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (ca n).aestronglyMeasurable) ib (fun n => Eventually.of_forall fun z => by
      by_cases hz : apx B (r n) z = 0
      · rw [hz, norm_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_mem (show z ∈ K ×ˢ (univ : Set (E →L[ℝ] ℝ)) from ⟨hr n z hz, mem_univ _⟩)]
        exact apx_abs (rp n) _) (Eventually.of_forall fun z => apx_lim hB.isClosed hn _ rp rt)
  rwa [integral_indicator_const _ hB.isClosed.measurableSet, smul_eq_mul, mul_one] at l

/-- 定理（重）：O × E* の中のコンパクト集合の測度は、b̂ の積分から決まる -/
theorem compact_determined (hO : IsOpen O) (f1 : ∀ K, IsCompact K → K ⊆ O → ν₁ (K ×ˢ univ) < ⊤) (f2 : ∀ K, IsCompact K → K ⊆ O → ν₂ (K ×ˢ univ) < ⊤)
    (heq : ∀ b, Test O b → ∫ p, hat μ b p.1 p.2 ∂ν₁ = ∫ p, hat μ b p.1 p.2 ∂ν₂) {B : Set (E × (E →L[ℝ] ℝ))} (hB : IsCompact B) (hBO : ∀ z ∈ B, z.1 ∈ O) :
    ν₁ B = ν₂ B := by
  rcases B.eq_empty_or_nonempty with rfl | hn
  · rw [measure_empty, measure_empty]
  have hK0 : IsCompact (Prod.fst '' B) := hB.image continuous_fst
  have hKO : Prod.fst '' B ⊆ O := by rintro _ ⟨z, hz, rfl⟩; exact hBO z hz
  obtain ⟨ρ, ρ0, hρ⟩ := hK0.exists_cthickening_subset_open hO hKO
  have hK : IsCompact (cthickening ρ (Prod.fst '' B)) := hK0.cthickening
  have inK : ∀ q : E, ∀ y ∈ B, ‖q - y.1‖ ≤ ρ → q ∈ cthickening ρ (Prod.fst '' B) := fun q y hy h =>
    mem_cthickening_of_dist_le q y.1 ρ _ ⟨y, hy, rfl⟩ (by rwa [dist_eq_norm])
  let r : ℕ → ℝ := fun n => ρ / 2 * (1 / ((n : ℝ) + 1))
  have rp : ∀ n, 0 < r n := fun n => by positivity
  have rl : ∀ n, r n ≤ ρ / 2 := fun n => mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have rt : Tendsto r atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ρ / 2)
    rwa [mul_zero] at this
  have near : ∀ n z, apx B (r n) z ≠ 0 → ∃ y ∈ B, ‖z - y‖ ≤ ρ / 2 := fun n z hz => by
    obtain ⟨y, hy, h1⟩ := apx_ne (rp n) hn hz
    exact ⟨y, hy, h1.le.trans (rl n)⟩
  have W : ∀ n, Wt (cthickening ρ (Prod.fst '' B)) (ρ / 4) (apx B (r n)) := fun n => by
    refine ⟨?_, ?_, fun z hz q hq => ?_⟩
    · exact (continuous_const.sub ((continuous_infDist_pt _).div_const (r n))).max continuous_const
    · refine HasCompactSupport.intro (hB.cthickening (r := ρ / 2)) fun z hz => ?_
      by_contra hne
      obtain ⟨y, hy, h1⟩ := near n z hne
      exact hz (mem_cthickening_of_dist_le _ y _ _ hy (by rw [dist_eq_norm]; exact h1))
    · obtain ⟨y, hy, h1⟩ := near n z hz
      refine inK q y hy ?_
      have e1 : q - y.1 = (q - z.1) + (z - y).1 := by rw [Prod.fst_sub]; abel
      rw [e1]
      exact (norm_add_le _ _).trans (by linarith [norm_fst_le (z - y)])
  have hr : ∀ n z, apx B (r n) z ≠ 0 → z.1 ∈ cthickening ρ (Prod.fst '' B) := fun n z hz => by
    obtain ⟨y, hy, h1⟩ := near n z hz
    exact inK _ y hy ((norm_fst_le (z - y)).trans (by linarith))
  have l1 := apx_measure hB hn hK (f1 _ hK hρ) rp rt hr
  have l2 := apx_measure hB hn hK (f2 _ hK hρ) rp rt hr
  have q := tendsto_nhds_unique (l1.congr fun n => lip_determined (μ := μ) hK hρ (f1 _ hK hρ) (f2 _ hK hρ) heq (by positivity) (W n) (apx_abs (rp n)) (apx_lip (rp n))) l2
  have sB : B ⊆ cthickening ρ (Prod.fst '' B) ×ˢ univ := fun z hz => ⟨inK _ z hz (by rw [sub_self, norm_zero]; exact ρ0.le), mem_univ _⟩
  exact (ENNReal.toReal_eq_toReal ((measure_mono sB).trans_lt (f1 _ hK hρ)).ne ((measure_mono sB).trans_lt (f2 _ hK hρ)).ne).1 q

/-- 補題（中）：開集合 O は、増えるコンパクト集合の列の合併 -/
theorem open_exhaust (hO : IsOpen O) : ∃ F : ℕ → Set E, (∀ n, IsCompact (F n)) ∧ (∀ n, F n ⊆ O) ∧ ⋃ n, F n = O ∧ Monotone F := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hO.exists_iUnion_isClosed
  refine ⟨fun n => F n ∩ closedBall 0 n, fun n => (isCompact_closedBall _ _).inter_left (h1 n), fun n => inter_subset_left.trans (h2 n), ?_, fun a b hab => ?_⟩
  · refine Subset.antisymm (iUnion_subset fun n => inter_subset_left.trans (h2 n)) fun x hx => ?_
    rw [← h3] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨max n k, h4 (le_max_left _ _) hn, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact hk.trans (Nat.cast_le.2 (le_max_right _ _))
  · exact inter_subset_inter (h4 hab) (closedBall_subset_closedBall (Nat.cast_le.2 hab))

/-- 定理（重・主）：K × E*（K ⊂ O はコンパクト）の上で有限で、O × E* の上に載る測度は、b̂ の積分から決まる -/
theorem measure_unique (hO : IsOpen O) (f1 : ∀ K, IsCompact K → K ⊆ O → ν₁ (K ×ˢ univ) < ⊤) (f2 : ∀ K, IsCompact K → K ⊆ O → ν₂ (K ×ˢ univ) < ⊤)
    (o1 : ∀ᵐ p ∂ν₁, p.1 ∈ O) (o2 : ∀ᵐ p ∂ν₂, p.1 ∈ O)
    (heq : ∀ b, Test O b → ∫ p, hat μ b p.1 p.2 ∂ν₁ = ∫ p, hat μ b p.1 p.2 ∂ν₂) : ν₁ = ν₂ := by
  obtain ⟨F, hc, hs, hu, hm⟩ := open_exhaust hO
  have sup : ∀ ν : Measure (E × (E →L[ℝ] ℝ)), (∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) → ∀ (n : ℕ) (C : Set (E × (E →L[ℝ] ℝ))), MeasurableSet C →
      (∀ z ∈ C, z.1 ∈ F n) → ν C = ⨆ (Q : Set (E × (E →L[ℝ] ℝ))) (_ : Q ⊆ C) (_ : IsCompact Q), ν Q := fun ν hf n C mC hC => by
    haveI : IsFiniteMeasure (ν.restrict (F n ×ˢ univ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hf _ (hc n) (hs n)⟩
    have s1 : ∀ Q ⊆ C, ν.restrict (F n ×ˢ univ) Q = ν Q := fun Q hQ => Measure.restrict_eq_self _ fun z hz => ⟨hC z (hQ hz), mem_univ _⟩
    rw [← s1 C Subset.rfl, mC.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    exact iSup_congr fun Q => iSup_congr fun hQ => iSup_congr fun _ => s1 Q hQ
  have mF : ∀ n, MeasurableSet (F n ×ˢ (univ : Set (E →L[ℝ] ℝ))) := fun n => (hc n).isClosed.measurableSet.prod MeasurableSet.univ
  have lim : ∀ ν : Measure (E × (E →L[ℝ] ℝ)), (∀ᵐ p ∂ν, p.1 ∈ O) → ∀ C : Set (E × (E →L[ℝ] ℝ)),
      Tendsto (fun n => ν (C ∩ F n ×ˢ univ)) atTop (𝓝 (ν C)) := fun ν ho C => by
    have e : ν C = ν (⋃ n, C ∩ F n ×ˢ univ) := by
      refine measure_congr ?_
      filter_upwards [ho] with z hz
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · rw [← hu] at hz
        obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨n, h, hn, mem_univ _⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact hn.1
    rw [e]
    exact tendsto_measure_iUnion_atTop fun a b hab => inter_subset_inter_right _ (prod_mono (hm hab) Subset.rfl)
  refine Measure.ext fun C mC => tendsto_nhds_unique ((lim ν₁ o1 C).congr fun n => ?_) (lim ν₂ o2 C)
  have mD := mC.inter (mF n)
  rw [sup ν₁ f1 n _ mD fun z hz => hz.2.1, sup ν₂ f2 n _ mD fun z hz => hz.2.1]
  exact iSup_congr fun Q => iSup_congr fun hQ => iSup_congr fun cQ => compact_determined hO f1 f2 heq cQ fun z hz => hs n (hQ hz).2.1

/-- 仮定をみたす例：原点の点測度 -/
theorem measure_unique_nonempty : hyp% measure_unique := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume, inferInstance, univ, Measure.dirac 0, Measure.dirac 0, isOpen_univ,
    fun K _ _ => measure_lt_top _ _, fun K _ _ => measure_lt_top _ _, Eventually.of_forall fun _ => mem_univ _, Eventually.of_forall fun _ => mem_univ _, fun _ _ => rfl, trivial⟩

variable {ι : Type} [Fintype ι] {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ}

/-- VI.8 A（定理・重）：半古典極限 m を m(b) = ∫b̂ dν と書く測度 ν ≥ 0（K × E* の上で有限、O × E* の上に載るもの）は、ただ一つ。
    そのただ一つの ν は h = 0 の上に載り、流れで不変 -/
theorem limit_measure_unique (hO : IsOpen O) (hG : ∀ A B, G A B = G B A) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (h : Family μ O e G U ε Ψ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {m : (E × E → ℂ) → ℂ} (hm : ∀ b, Test O b → Tendsto (fun k => wig μ (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) :
    ∃ ν : Measure (E × (E →L[ℝ] ℝ)), ((∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤) ∧
      (∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν ∧ m b = ∫ p, hat μ b p.1 p.2 ∂ν) ∧
      (∀ᵐ p ∂ν, p.1 ∈ O ∧ sym e G U p.1 p.2 = 0) ∧ FlowInv O e G U ν) ∧
      ∀ ν' : Measure (E × (E →L[ℝ] ℝ)), (∀ K, IsCompact K → K ⊆ O → ν' (K ×ˢ univ) < ⊤) → (∀ᵐ p ∂ν', p.1 ∈ O) →
        (∀ b, Test O b → m b = ∫ p, hat μ b p.1 p.2 ∂ν') → ν' = ν := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := limit_measure_full hO hG hU h hφ hm
  refine ⟨ν, ⟨h1, h2, h3, h4⟩, fun ν' f' o' r' => ?_⟩
  exact measure_unique (μ := μ) hO f' h1 o' (h3.mono fun _ hp => hp.1) fun b hb => (r' b hb).symm.trans (h2 b hb).2

end CFT.Semiclassical
