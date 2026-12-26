/-
  磨いた関数の、もとの試験関数（VI.8、流れによる不変の道具）。

  w は位相空間の上の連続でコンパクト台の実数値関数、δ > 0 とする。
      B(q, y) = ∫w(x₁, x₂)ρ(δ⁻¹(q − x₁))e^{−ix₂·y}dx、  b(q, y) = c W(δy)B(q, y)
  は C_c^∞ 級で、q の台は w の台から 2δ 以内（`bm_test`）。
-/
import CFT.Quantum.MollKernel
import CFT.Quantum.SemiclassicalMeasure

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- E × V → E × E*（定義） -/
noncomputable def ta (x : E × Vn E) : E × (E →L[ℝ] ℝ) := (x.1, dl x.2)

theorem ta_emb : IsClosedEmbedding (ta : E × Vn E → E × (E →L[ℝ] ℝ)) := by
  refine ⟨IsEmbedding.id.prodMap dl_emb.isEmbedding, ?_⟩
  have r : range (ta : E × Vn E → E × (E →L[ℝ] ℝ)) = univ ×ˢ range dl := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨mem_univ _, ⟨x.2, rfl⟩⟩
    · rintro ⟨-, P, h⟩; exact ⟨(p.1, P), Prod.ext rfl h⟩
  rw [r]
  exact isClosed_univ.prod dl_emb.isClosed_range

theorem dl_surj (p : E →L[ℝ] ℝ) : ∃ P : Vn E, dl P = p := by
  refine ⟨(InnerProductSpace.toDual ℝ (Vn E)).symm (p.comp ((Te E).symm : Vn E →L[ℝ] E)), ?_⟩
  ext v
  show inner ((InnerProductSpace.toDual ℝ (Vn E)).symm (p.comp ((Te E).symm : Vn E →L[ℝ] E))) (Te E v) = p v
  rw [InnerProductSpace.toDual_symm_apply]
  show p ((Te E).symm (Te E v)) = p v
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem ex_smooth {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {n : ℕ} {f : α → Vn E} {g : α → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun a => ex (f a) (g a) := by
  have h1 : ContDiff ℝ n fun a => Te E (g a) := (Te E).contDiff.comp hg
  have h2 : ContDiff ℝ n fun a => (inner (f a) (Te E (g a)) : ℝ) := hf.inner ℝ h1
  have h3 : ContDiff ℝ n fun a => ((inner (f a) (Te E (g a)) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp h2
  exact (h3.mul contDiff_const).cexp

/-- 磨いた記号（定義） -/
noncomputable def Bm (μ : Measure E) (w : E × (E →L[ℝ] ℝ) → ℝ) (δ : ℝ) (q y : E) : ℂ :=
  ∫ x : E × Vn E, (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ex (-x.2) y) ∂(μ.prod volume)

/-- もとの試験関数（定義） -/
noncomputable def bm (μ : Measure E) (c : ℝ) (w : E × (E →L[ℝ] ℝ) → ℝ) (δ : ℝ) (p : E × E) : ℂ := (c : ℂ) * wc μ 0 (δ • p.2) * Bm μ w δ p.1 p.2

/-- w の条件（定義） -/
structure Wt (K : Set E) (δ : ℝ) (w : E × (E →L[ℝ] ℝ) → ℝ) : Prop where
  c : Continuous w
  s : HasCompactSupport w
  k : ∀ z, w z ≠ 0 → ∀ q, ‖q - z.1‖ ≤ 2 * δ → q ∈ K

variable {K O : Set E} {δ c : ℝ} {w : E × (E →L[ℝ] ℝ) → ℝ}

theorem Wt.wt (h : Wt K δ w) : Continuous (fun x : E × Vn E => (w (ta x) : ℂ)) ∧ HasCompactSupport (fun x : E × Vn E => (w (ta x) : ℂ)) :=
  ⟨Complex.continuous_ofReal.comp (h.c.comp ta_emb.continuous), (h.s.comp_isClosedEmbedding ta_emb).comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

theorem bu_far (hδ : 0 < δ) {v : E} (h : 2 * δ < ‖v‖) : bu E (δ⁻¹ • v) = 0 := by
  refine (bu E).zero_of_le_dist ?_
  show (2 : ℝ) ≤ dist (δ⁻¹ • v) 0
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_eq_div, le_div_iff₀ hδ]
  exact h.le

theorem Bm_zero (h : Wt K δ w) (hδ : 0 < δ) {q : E} (hq : q ∉ K) (y : E) : Bm μ w δ q y = 0 := by
  unfold Bm
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
  show (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ex (-x.2) y) = 0
  by_cases hw : w (ta x) = 0
  · rw [hw, Complex.ofReal_zero, zero_mul]
  · have : 2 * δ < ‖q - x.1‖ := by
      by_contra hn
      exact hq (h.k _ hw q (not_lt.1 hn))
    rw [bu_far hδ this, Complex.ofReal_zero, zero_mul, mul_zero]

/-- 畳み込みの核（定義） -/
noncomputable def gc (χ : ContDiffBump (0 : Vn E)) (δ : ℝ) (y : E) (x : E × Vn E) : ℂ := ((bu E (δ⁻¹ • x.1) : ℝ) : ℂ) * ((χ x.2 : ℝ) : ℂ) * ex x.2 y

theorem gc_smooth (χ : ContDiffBump (0 : Vn E)) (δ : ℝ) (n : ℕ) : ContDiff ℝ n (Function.uncurry (gc χ δ)) := by
  have p1 : ContDiff ℝ n fun z : E × (E × Vn E) => z.2.1 := contDiff_fst.comp contDiff_snd
  have p2 : ContDiff ℝ n fun z : E × (E × Vn E) => z.2.2 := contDiff_snd.comp contDiff_snd
  have p3 : ContDiff ℝ n fun z : E × (E × Vn E) => z.1 := contDiff_fst
  have h1 : ContDiff ℝ n fun z : E × (E × Vn E) => ((bu E (δ⁻¹ • z.2.1) : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp ((bu E).contDiff.comp (p1.const_smul δ⁻¹))
  have h2 : ContDiff ℝ n fun z : E × (E × Vn E) => ((χ z.2.2 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp p2)
  exact (h1.mul h2).mul (ex_smooth p2 p3)

theorem gc_zero (χ : ContDiffBump (0 : Vn E)) (hδ : 0 < δ) (y : E) (x : E × Vn E) (hx : x ∉ closedBall (0 : E) (2 * δ) ×ˢ closedBall (0 : Vn E) χ.rOut) : gc χ δ y x = 0 := by
  unfold gc
  by_cases h1 : ‖x.1‖ ≤ 2 * δ
  · have h2 : χ x.2 = 0 := χ.zero_of_le_dist (not_le.1 fun hh => hx ⟨mem_closedBall_zero_iff.2 h1, hh⟩).le
    rw [h2, Complex.ofReal_zero, mul_zero, zero_mul]
  · rw [bu_far hδ (not_le.1 h1), Complex.ofReal_zero, zero_mul, zero_mul]

/-- 畳み込み（定義） -/
noncomputable def Cv (μ : Measure E) (χ : ContDiffBump (0 : Vn E)) (δ : ℝ) (f : E × Vn E → ℂ) (p : E × (E × Vn E)) : ℂ :=
  MeasureTheory.convolution f (gc χ δ p.1) (ContinuousLinearMap.mul ℝ ℂ) (μ.prod volume) p.2

/-- 補題（重）：畳み込みは滑らか -/
theorem gc_conv (χ : ContDiffBump (0 : Vn E)) (hδ : 0 < δ) {f : E × Vn E → ℂ} (hf : LocallyIntegrable f (μ.prod volume)) (n : ℕ) :
    ContDiff ℝ n (Cv μ χ δ f) := by
  have hk : IsCompact (closedBall (0 : E) (2 * δ) ×ˢ closedBall (0 : Vn E) χ.rOut) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have co := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (n := n) (ContinuousLinearMap.mul ℝ ℂ) isOpen_univ hk (fun y x _ hx => gc_zero χ hδ y x hx) hf (gc_smooth χ δ n).contDiffOn
  rwa [univ_prod_univ, contDiffOn_univ] at co

/-- 補題（中）：B は畳み込みの値 -/
theorem Bm_conv (h : Wt K δ w) : ∃ χ : ContDiffBump (0 : Vn E), ∀ q y, Bm μ w δ q y
    = Cv μ χ δ (fun x : E × Vn E => (w (ta x) : ℂ)) (y, (q, 0)) := by
  obtain ⟨cw, sw⟩ := h.wt
  obtain ⟨R, hR⟩ := sw.isCompact.exists_bound_of_continuousOn (f := fun x : E × Vn E => x) continuousOn_id
  have R0 : (0 : ℝ) < max R 1 := lt_max_of_lt_right one_pos
  let χ : ContDiffBump (0 : Vn E) := ⟨max R 1, max R 1 + 1, R0, lt_add_one _⟩
  refine ⟨χ, fun q y => ?_⟩
  unfold Cv
  rw [convolution_def]
  unfold Bm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ex (-x.2) y) = (w (ta x) : ℂ) * (((bu E (δ⁻¹ • (q - x.1)) : ℝ) : ℂ) * ((χ (0 - x.2) : ℝ) : ℂ) * ex (0 - x.2) y)
  by_cases hw : (w (ta x) : ℂ) = 0
  · rw [hw, zero_mul, zero_mul]
  · have hx : ‖x.2‖ ≤ max R 1 := ((norm_snd_le x).trans (hR x (subset_tsupport _ hw))).trans (le_max_left _ _)
    have h1 : χ (0 - x.2) = 1 := χ.one_of_mem_closedBall (by rw [zero_sub, mem_closedBall_zero_iff, norm_neg]; exact hx)
    rw [h1, Complex.ofReal_one, mul_one, zero_sub]

/-- 定理（重）：滑らか -/
theorem Bm_smooth (h : Wt K δ w) (hδ : 0 < δ) (n : ℕ) : ContDiff ℝ n fun p : E × E => Bm μ w δ p.1 p.2 := by
  obtain ⟨cw, sw⟩ := h.wt
  obtain ⟨χ, hχ⟩ := Bm_conv (μ := μ) h
  have li : LocallyIntegrable (fun x : E × Vn E => (w (ta x) : ℂ)) (μ.prod volume) := (cw.integrable_of_hasCompactSupport sw).locallyIntegrable
  have l : ContDiff ℝ n fun p : E × E => ((p.2, (p.1, 0)) : E × (E × Vn E)) := contDiff_snd.prod (contDiff_fst.prod contDiff_const)
  have g := gc_conv χ hδ li n
  have e : (fun p : E × E => Bm μ w δ p.1 p.2) = Cv μ χ δ (fun x : E × Vn E => (w (ta x) : ℂ)) ∘ fun p : E × E => ((p.2, (p.1, 0)) : E × (E × Vn E)) := funext fun p => hχ _ _
  rw [e]
  exact g.comp l

/-- 定理（重・主）：試験関数 -/
theorem bm_test (h : Wt K δ w) (hδ : 0 < δ) (hK : IsCompact K) (hKO : K ⊆ O) : Test O (bm μ c w δ) where
  smooth n := by
    have h1 : ContDiff ℝ n fun p : E × E => wc μ 0 (δ • p.2) := (wc_smooth n).comp (contDiff_snd.const_smul δ)
    exact (contDiff_const.mul h1).mul (Bm_smooth h hδ n)
  cpt := by
    have s : HasCompactSupport fun y : E => wc μ 0 (δ • y) := (wc_cpt (μ := μ) (P0 := 0)).comp_smul hδ.ne'
    refine HasCompactSupport.intro (hK.prod s.isCompact) fun p hp => ?_
    unfold bm
    by_cases h1 : p.1 ∈ K
    · have h2 : wc μ 0 (δ • p.2) = 0 := image_eq_zero_of_nmem_tsupport (f := fun y : E => wc μ 0 (δ • y)) fun h2 => hp ⟨h1, h2⟩
      rw [h2, mul_zero, zero_mul]
    · rw [Bm_zero h hδ h1, mul_zero]
  sub := by
    refine (closure_minimal (t := K ×ˢ univ) (fun p hp => ?_) (hK.isClosed.prod isClosed_univ)).trans (prod_mono hKO Subset.rfl)
    by_contra hn
    refine hp ?_
    unfold bm
    rw [Bm_zero h hδ (fun h1 => hn ⟨h1, mem_univ _⟩), mul_zero]

end CFT.Semiclassical
