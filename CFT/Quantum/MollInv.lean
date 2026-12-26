/-
  流れで積分は変わらない（VI.8）。

  ν は、すべての試験関数で ∫(flowOp b)^ dν = 0 をみたし、K × E*（K ⊂ O はコンパクト）の上で有限とする。
  X が大域 Lipschitz で、a が有界で Lipschitz、[0, T] の間 a ∘ S_t の q の台が K の中（余裕 2δ₀）にあるなら
      ∫a ∘ S_T dν = ∫a dν（`moll_inv`）。
-/
import CFT.Quantum.MollStep
import CFT.Foundations.SlopeBound

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow
open scoped NNReal

section Abstract
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V : Z → Z} {Kl : ℝ≥0} {S : ℝ → Z → Z}

theorem Fl_cont (h : Fl V S) (hV : LipschitzWith Kl V) (hK : 0 < Kl) : Continuous fun p : ℝ × Z => S (max p.1 0) p.2 := by
  refine continuous_iff_continuousAt.2 fun p0 => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have c1 : Continuous fun t => S t p0.2 := continuous_iff_continuousAt.2 fun t => (h.der p0.2 t).continuousAt
  have c2 : Continuous fun p : ℝ × Z => Real.exp (Kl * max p.1 0) * ‖p.2 - p0.2‖ + ‖S (max p.1 0) p0.2 - S (max p0.1 0) p0.2‖ := by
    have c3 : Continuous fun p : ℝ × Z => S (max p.1 0) p0.2 := c1.comp (continuous_fst.max continuous_const)
    fun_prop
  refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) (c2.tendsto' p0 0 (by simp))
  have e : S (max p.1 0) p.2 - S (max p0.1 0) p0.2 = (S (max p.1 0) p.2 - S (max p.1 0) p0.2) + (S (max p.1 0) p0.2 - S (max p0.1 0) p0.2) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_right (h.lip hV hK (le_max_right _ _) _ _) _)

theorem exp_sub {k h : ℝ} (hk : 0 ≤ k) (h0 : 0 ≤ h) (h1 : h ≤ 1) : Real.exp (k * h) - 1 ≤ k * Real.exp k * h := by
  have a := Real.add_one_le_exp (-(k * h))
  have b : Real.exp (-(k * h)) * Real.exp (k * h) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have c : Real.exp (k * h) ≤ Real.exp k := Real.exp_le_exp.2 (mul_le_of_le_one_right hk h1)
  have d : 0 ≤ k * h := mul_nonneg hk h0
  have p := Real.exp_pos (k * h)
  have e1 : (-(k * h) + 1) * Real.exp (k * h) ≤ 1 := (mul_le_mul_of_nonneg_right a p.le).trans_eq b
  have e2 : k * h * Real.exp (k * h) ≤ k * h * Real.exp k := mul_le_mul_of_nonneg_left c d
  nlinarith

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O K : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {S : ℝ → E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)} {Kl : ℝ≥0} {ν : Measure (E × (E →L[ℝ] ℝ))}

theorem Wt.mono {δ δ0 : ℝ} {w : E × (E →L[ℝ] ℝ) → ℝ} (h : Wt K δ0 w) (hδ : δ ≤ δ0) : Wt K δ w := ⟨h.c, h.s, fun z hz q hq => h.k z hz q (by linarith)⟩

/-- 補題（重・主）：h 進めたときの差 -/
theorem step (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (hV : LipschitzWith Kl (Xh e G U)) (hKl : 0 < Kl) (h : Fl (Xh e G U) S)
    (hz : ∀ b, Test O b → ∫ p, hat μ (flowOp e G U b) p.1 p.2 ∂ν = 0) (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν)
    {K1 : Set E} (hK : IsCompact K) (hK1 : IsCompact K1) (k1 : K ⊆ interior K1) (k2 : K1 ⊆ O) [IsFiniteMeasure (ν.restrict (K1 ×ˢ univ))]
    {δ : ℝ} (hδ : 0 < δ) {w : E × (E →L[ℝ] ℝ) → ℝ} (hw : Wt K δ w) {A L : ℝ} (hA : ∀ z, |w z| ≤ A) (L0 : 0 ≤ L) (hL : ∀ z z', |w z - w z'| ≤ L * ‖z - z'‖) :
    ∃ M : ℝ, ∀ t, 0 ≤ t → t ≤ 1 → |(∫ z, sm μ δ (fun z => w (S t z)) z ∂(ν.restrict (K1 ×ˢ univ))) - ∫ z, sm μ δ w z ∂(ν.restrict (K1 ×ˢ univ))|
      ≤ (L * (Kl * Real.exp Kl) * M1 μ * (ν.restrict (K1 ×ˢ univ) univ).toReal) * δ * t + M * t ^ 2 := by
  set ν' := ν.restrict (K1 ×ˢ univ) with hν'
  set b := bm μ (cX E δ * cE E δ) w δ
  have t1 : Test (interior K1) b := bm_test hw hδ hK k1
  have tO : Test O b := bm_test hw hδ hK (k1.trans (interior_subset.trans k2))
  have t2 : Test (interior K1) (flowOp e G U b) := flow_test isOpen_interior (fun n => (hU n).mono (interior_subset.trans k2)) t1
  have t2O := flow_test (e := e) (G := G) hO hU tO
  obtain ⟨M, M0, hM⟩ := hat_second (μ := μ) hO hU tO h
  have mK : MeasurableSet (K1 ×ˢ (univ : Set (E →L[ℝ] ℝ))) := hK1.isClosed.measurableSet.prod MeasurableSet.univ
  have iD : Integrable (fun p : E × (E →L[ℝ] ℝ) => -Complex.I * hat μ (flowOp e G U b) p.1 p.2) ν' := ((hi _ t2O).const_mul _).restrict
  have zD : ∫ p, -Complex.I * hat μ (flowOp e G U b) p.1 p.2 ∂ν' = 0 := by
    rw [integral_mul_left, hν', setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => ?_), hz _ tO, mul_zero]
    obtain ⟨P, hP⟩ := dl_surj p.2
    rw [← hP, ← bT_hat]
    exact bT_zero (fun hq => hp ⟨interior_subset (qs_sub t2 hq), mem_univ _⟩) _
  have cw := hw.c
  have bi : ∀ f : E × (E →L[ℝ] ℝ) → ℝ, Continuous f → (∀ z, |f z| ≤ A) → Integrable (fun z => ((sm μ δ f z : ℝ) : ℂ)) ν' := fun f cf hf => by
    have c1 : Continuous fun z => sm μ δ f z := (sm_param (μ := μ) (δ := δ) (T := ℝ) (W := fun _ => f) (cf.comp continuous_snd) (fun _ => hf)).comp (continuous_const.prod_mk continuous_id : Continuous fun z => ((0 : ℝ), z))
    refine (integrable_const (c0 μ * A)).mono' (Complex.continuous_ofReal.comp c1).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    show ‖((sm μ δ f z : ℝ) : ℂ)‖ ≤ c0 μ * A
    rw [Complex.norm_real]
    exact sm_bd cf hf z
  set N := (ν' univ).toReal
  have N0 : 0 ≤ N := ENNReal.toReal_nonneg
  refine ⟨M * N, fun t h0 h1 => ?_⟩
  have cS : Continuous (S t) := by
    have := (Fl_cont h hV hKl).comp (continuous_const.prod_mk continuous_id : Continuous fun z : E × (E →L[ℝ] ℝ) => (t, z))
    simpa [Function.comp_def, max_eq_left h0] using this
  have pw : ∀ z, ‖((sm μ δ (fun z => w (S t z)) z : ℝ) : ℂ) - ((sm μ δ w z : ℝ) : ℂ) - (t : ℂ) * (-Complex.I * hat μ (flowOp e G U b) z.1 z.2)‖
      ≤ L * (Kl * Real.exp Kl * t) * δ * M1 μ + M * t ^ 2 := fun z => by
    have a1 := sm_com (μ := μ) cw hA hL L0 hδ.le cS (κ := Real.exp (Kl * t) - 1) (fun x y => h.com hV hKl h0 x y) z
    have a2 : L * (Real.exp (Kl * t) - 1) * δ * M1 μ ≤ L * (Kl * Real.exp Kl * t) * δ * M1 μ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_sub Kl.2 h0 h1) L0) hδ.le) M1_nn
    have a3 := hM z t h0
    rw [sm_hat hw hδ, sm_hat hw hδ] at a3
    have e1 : ((sm μ δ (fun z => w (S t z)) z : ℝ) : ℂ) - ((sm μ δ w z : ℝ) : ℂ) - (t : ℂ) * (-Complex.I * hat μ (flowOp e G U b) z.1 z.2)
        = ((sm μ δ (fun z => w (S t z)) z - sm μ δ w (S t z) : ℝ) : ℂ) + (((sm μ δ w (S t z) : ℝ) : ℂ) - ((sm μ δ w z : ℝ) : ℂ) - (t : ℂ) * (-Complex.I * hat μ (flowOp e G U b) z.1 z.2)) := by
      push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ a3)
    rw [Complex.norm_real]
    exact a1.trans a2
  have i1 := bi (fun z => w (S t z)) (cw.comp cS) fun z => hA _
  have i2 := bi w cw hA
  have k := norm_integral_le_of_norm_le_const (μ := ν') (Eventually.of_forall pw)
  have c3 : ∫ z, (t : ℂ) * (-Complex.I * hat μ (flowOp e G U b) z.1 z.2) ∂ν' = 0 := by rw [integral_mul_left, zD, mul_zero]
  have k0 : ∫ z, (((sm μ δ (fun z => w (S t z)) z : ℝ) : ℂ) - ((sm μ δ w z : ℝ) : ℂ) - (t : ℂ) * (-Complex.I * hat μ (flowOp e G U b) z.1 z.2)) ∂ν'
      = (∫ z, ((sm μ δ (fun z => w (S t z)) z : ℝ) : ℂ) ∂ν') - ∫ z, ((sm μ δ w z : ℝ) : ℂ) ∂ν' :=
    ((integral_sub (i1.sub i2) (iD.const_mul (t : ℂ))).trans (congrArg₂ (fun x y => x - y) (integral_sub i1 i2) c3)).trans (sub_zero _)
  rw [k0] at k
  have o : ∀ f : E × (E →L[ℝ] ℝ) → ℝ, ∫ z, ((f z : ℝ) : ℂ) ∂ν' = ((∫ z, f z ∂ν' : ℝ) : ℂ) := fun f => integral_ofReal
  rw [o, o, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at k
  refine k.trans (le_of_eq ?_)
  ring

/-- 定理（重・主）：流れで積分は変わらない -/
theorem moll_inv (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) (hV : LipschitzWith Kl (Xh e G U)) (hKl : 0 < Kl) (h : Fl (Xh e G U) S)
    (hf : ∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤)
    (hz : ∀ b, Test O b → ∫ p, hat μ (flowOp e G U b) p.1 p.2 ∂ν = 0) (hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν)
    (hK : IsCompact K) (hKO : K ⊆ O) {δ0 : ℝ} (hδ0 : 0 < δ0) {a : E × (E →L[ℝ] ℝ) → ℝ} {A La : ℝ} (hA : ∀ z, |a z| ≤ A) (La0 : 0 ≤ La)
    (hLa : ∀ z z', |a z - a z'| ≤ La * ‖z - z'‖) {T : ℝ} (hT : 0 ≤ T) (hW : ∀ t ∈ Icc 0 T, Wt K δ0 fun z => a (S t z)) :
    ∫ z, a (S T z) ∂ν = ∫ z, a z ∂ν := by
  obtain ⟨K1, hK1, k1, k2⟩ := exists_compact_between hK hO hKO
  have mK : MeasurableSet (K1 ×ˢ (univ : Set (E →L[ℝ] ℝ))) := hK1.isClosed.measurableSet.prod MeasurableSet.univ
  haveI : IsFiniteMeasure (ν.restrict (K1 ×ˢ univ)) := ⟨by rw [Measure.restrict_apply_univ]; exact hf K1 hK1 k2⟩
  have e0 : ∀ z, a (S 0 z) = a z := fun z => by rw [h.zero]
  have ca : Continuous a := by simpa only [e0] using (hW 0 ⟨le_rfl, hT⟩).c
  set L := La * Real.exp (Kl * T)
  have L0 : 0 ≤ L := mul_nonneg La0 (Real.exp_pos _).le
  have hL : ∀ t ∈ Icc 0 T, ∀ z z', |a (S t z) - a (S t z')| ≤ L * ‖z - z'‖ := fun t ht z z' => by
    refine (hLa _ _).trans ?_
    have h1 := h.lip hV hKl ht.1 z z'
    have h2 : Real.exp (Kl * t) ≤ Real.exp (Kl * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 Kl.2)
    calc _ ≤ La * (Real.exp (Kl * T) * ‖z - z'‖) := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) La0
      _ = _ := by ring
  set N := (ν.restrict (K1 ×ˢ univ) univ).toReal
  have N0 : 0 ≤ N := ENNReal.toReal_nonneg
  let Φ : ℝ → ℝ → ℝ := fun δ t => ∫ z, sm μ δ (fun z => a (S (max t 0) z)) z ∂(ν.restrict (K1 ×ˢ univ))
  have jc : Continuous fun p : ℝ × (E × (E →L[ℝ] ℝ)) => a (S (max p.1 0) p.2) := ca.comp (Fl_cont h hV hKl)
  have cΦ : ∀ δ, Continuous (Φ δ) := fun δ => by
    have c1 := sm_param (μ := μ) (δ := δ) (T := ℝ) (W := fun t z => a (S (max t 0) z)) jc fun _ _ => hA _
    refine continuous_of_dominated (bound := fun _ => c0 μ * A) (fun t => ?_) (fun t => Eventually.of_forall fun z => ?_) (integrable_const _) (Eventually.of_forall fun z => ?_)
    · exact (c1.comp (continuous_const.prod_mk continuous_id : Continuous fun z : E × (E →L[ℝ] ℝ) => (t, z))).aestronglyMeasurable
    · exact sm_bd (jc.comp (continuous_const.prod_mk continuous_id : Continuous fun z : E × (E →L[ℝ] ℝ) => (t, z))) (fun z => hA _) z
    · exact c1.comp (continuous_id.prod_mk continuous_const : Continuous fun t : ℝ => (t, z))
  set C := L * (Kl * Real.exp Kl) * M1 μ * N
  have sl : ∀ δ, 0 < δ → δ ≤ δ0 → |Φ δ T - Φ δ 0| ≤ C * δ * T := fun δ hδ hδ1 => by
    refine CFT.SlopeBound.slope_bound hT (cΦ δ).continuousOn fun t ht => ?_
    obtain ⟨M, hM⟩ := step hO hU hV hKl h hz hi hK hK1 k1 k2 hδ ((hW t ⟨ht.1, ht.2.le⟩).mono hδ1) (fun z => hA _) L0 (hL t ⟨ht.1, ht.2.le⟩)
    refine ⟨M, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show t < t + 1 by linarith)] with s hs
    have q := hM (s - t) (by linarith [hs.1]) (by linarith [hs.2])
    have e1 : (fun z => a (S t (S (s - t) z))) = fun z => a (S (max s 0) z) := funext fun z => by
      rw [← h.add hV, add_sub_cancel, max_eq_left (ht.1.trans hs.1.le)]
    have e2 : (fun z => a (S t z)) = fun z => a (S (max t 0) z) := by rw [max_eq_left ht.1]
    rw [e1, e2] at q
    exact q
  have bi : ∀ t ∈ Icc 0 T, Integrable (fun z => a (S t z)) (ν.restrict (K1 ×ˢ univ)) := fun t ht =>
    (integrable_const A).mono' (hW t ht).c.aestronglyMeasurable (Eventually.of_forall fun z => hA _)
  have nr : ∀ δ, 0 < δ → ∀ t ∈ Icc 0 T, |Φ δ t - c0 μ * ∫ z, a (S t z) ∂(ν.restrict (K1 ×ˢ univ))| ≤ L * δ * M1 μ * N := fun δ hδ t ht => by
    have cc := (hW t ht).c
    have s1 : Integrable (fun z => sm μ δ (fun z => a (S t z)) z) (ν.restrict (K1 ×ˢ univ)) := by
      have c1 : Continuous fun z => sm μ δ (fun z => a (S t z)) z := (sm_param (μ := μ) (δ := δ) (T := ℝ) (W := fun _ z => a (S t z)) (cc.comp continuous_snd) (fun _ _ => hA _)).comp (continuous_const.prod_mk continuous_id : Continuous fun z => ((0 : ℝ), z))
      exact (integrable_const (c0 μ * A)).mono' c1.aestronglyMeasurable (Eventually.of_forall fun z => sm_bd cc (fun _ => hA _) z)
    show |(∫ z, sm μ δ (fun z => a (S (max t 0) z)) z ∂(ν.restrict (K1 ×ˢ univ))) - _| ≤ _
    rw [max_eq_left ht.1, ← integral_mul_left, ← integral_sub s1 ((bi t ht).const_mul _), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => sm_near cc (fun _ => hA _) (hL t ht) hδ.le z)
  have mT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have m0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have fin : c0 μ * (∫ z, a (S T z) ∂(ν.restrict (K1 ×ˢ univ))) = c0 μ * ∫ z, a (S 0 z) ∂(ν.restrict (K1 ×ˢ univ)) := by
    refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
    have l : Tendsto (fun δ : ℝ => (C * T + 2 * (L * M1 μ * N)) * δ) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun δ : ℝ => (C * T + 2 * (L * M1 μ * N)) * δ).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto l ?_
    filter_upwards [Ioo_mem_nhdsGT hδ0] with δ hδ
    have q1 := abs_le.1 (sl δ hδ.1 hδ.2.le)
    have q2 := abs_le.1 (nr δ hδ.1 T mT)
    have q3 := abs_le.1 (nr δ hδ.1 0 m0)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
  have full : ∀ t ∈ Icc 0 T, ∫ z, a (S t z) ∂(ν.restrict (K1 ×ˢ univ)) = ∫ z, a (S t z) ∂ν := fun t ht =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      by_contra hn
      exact hz ⟨interior_subset (k1 ((hW t ht).k z hn z.1 (by rw [sub_self, norm_zero]; positivity))), mem_univ _⟩
  have r := mul_left_cancel₀ (c0_pos (μ := μ)).ne' fin
  rw [full T mT, full 0 m0] at r
  simpa only [e0] using r

end CFT.Semiclassical

