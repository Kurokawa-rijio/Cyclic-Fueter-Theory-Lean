/-
  測度は流れで不変（VI.8）：大域 Lipschitz な場の場合。

  A が可測で、A の点の軌道が [0, T] の間 K₀ × E*（K₀ ⊂ O はコンパクト）にとどまるなら ν(S_T A) = ν(A)（`inv_borel`）。
-/
import CFT.Quantum.MollInv

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.LipFlow
open scoped NNReal ENNReal

section Abstract
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V : Z → Z} {Kl : ℝ≥0} {S : ℝ → Z → Z}

theorem Fl.neg (h : Fl V S) : Fl (fun x => -V x) (fun t => S (-t)) where
  zero x := by show S (-0) x = x; rw [neg_zero, h.zero]
  der x t := by
    have := (h.der x (-t)).scomp t (hasDerivAt_neg t)
    rwa [neg_one_smul] at this

theorem Fl.lipn (h : Fl V S) (hV : LipschitzWith Kl V) (hK : 0 < Kl) {t : ℝ} (ht : 0 ≤ t) (x x' : Z) : ‖S (-t) x - S (-t) x'‖ ≤ Real.exp (Kl * t) * ‖x - x'‖ :=
  (Fl.neg h).lip hV.neg hK ht x x'

theorem Fl.cont (h : Fl V S) (hV : LipschitzWith Kl V) (hK : 0 < Kl) {t : ℝ} (ht : 0 ≤ t) : Continuous (S t) ∧ Continuous (S (-t)) :=
  ⟨(LipschitzWith.of_dist_le_mul (K := ⟨_, (Real.exp_pos (Kl * t)).le⟩) fun x x' => by rw [dist_eq_norm, dist_eq_norm]; exact h.lip hV hK ht x x').continuous,
   (LipschitzWith.of_dist_le_mul (K := ⟨_, (Real.exp_pos (Kl * t)).le⟩) fun x x' => by rw [dist_eq_norm, dist_eq_norm]; exact Fl.lipn h hV hK ht x x').continuous⟩

theorem Fl.inv' (h : Fl V S) (hV : LipschitzWith Kl V) (t : ℝ) (x : Z) : S t (S (-t) x) = x := by rw [← h.add hV, add_neg_cancel, h.zero]

/-- 集合 B を近似する関数（定義） -/
noncomputable def apx (B : Set Z) (r : ℝ) (z : Z) : ℝ := max (1 - infDist z B / r) 0

variable {B : Set Z} {r : ℝ}

theorem apx_abs (hr : 0 < r) (z : Z) : |apx B r z| ≤ 1 := by
  unfold apx
  have : 0 ≤ infDist z B / r := div_nonneg infDist_nonneg hr.le
  rw [_root_.abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) zero_le_one

theorem apx_lip (hr : 0 < r) (z z' : Z) : |apx B r z - apx B r z'| ≤ 1 / r * ‖z - z'‖ := by
  unfold apx
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := (lipschitz_infDist_pt B).dist_le_mul z z'
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h
  rw [show 1 - infDist z B / r - (1 - infDist z' B / r) = -((infDist z B - infDist z' B) / r) by ring, abs_neg, abs_div, abs_of_pos hr, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h hr.le

theorem apx_ne (hr : 0 < r) (hB : B.Nonempty) {z : Z} (hz : apx B r z ≠ 0) : ∃ y ∈ B, ‖z - y‖ < r := by
  have h : infDist z B < r := by
    by_contra hn
    refine hz (max_eq_right ?_)
    have := (one_le_div hr).2 (not_lt.1 hn)
    linarith
  obtain ⟨y, hy, h1⟩ := (infDist_lt_iff hB).1 h
  exact ⟨y, hy, by rwa [dist_eq_norm] at h1⟩

theorem apx_lim (hB : IsClosed B) (hn : B.Nonempty) (z : Z) {r : ℕ → ℝ} (h0 : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => apx B (r n) z) atTop (𝓝 (B.indicator (fun _ => (1 : ℝ)) z)) := by
  by_cases hz : z ∈ B
  · rw [indicator_of_mem hz]
    refine tendsto_const_nhds.congr fun n => ?_
    unfold apx
    rw [infDist_zero_of_mem hz, zero_div, sub_zero, max_eq_left zero_le_one]
  · rw [indicator_of_not_mem hz]
    have p : 0 < infDist z B := (hB.not_mem_iff_infDist_pos hn).1 hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually_lt_const p] with n hn
    refine (max_eq_right ?_).symm
    have := (one_le_div (h0 n)).2 hn.le
    linarith

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] {O K0 : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ} {S : ℝ → E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)} {Kl : ℝ≥0} {ν : Measure (E × (E →L[ℝ] ℝ))}

/-- 仮定をまとめたもの（定義） -/
structure InvH (μ : Measure E) (O : Set E) (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (S : ℝ → E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ)) (Kl : ℝ≥0) (ν : Measure (E × (E →L[ℝ] ℝ))) : Prop where
  hO : IsOpen O
  hU : ∀ n : ℕ, ContDiffOn ℝ n U O
  hV : LipschitzWith Kl (Xh e G U)
  hKl : 0 < Kl
  h : Fl (Xh e G U) S
  hf : ∀ K, IsCompact K → K ⊆ O → ν (K ×ˢ univ) < ⊤
  hz : ∀ b, Test O b → ∫ p, hat μ (flowOp e G U b) p.1 p.2 ∂ν = 0
  hi : ∀ b, Test O b → Integrable (fun p : E × (E →L[ℝ] ℝ) => hat μ b p.1 p.2) ν

/-- 定理（重）：近似の関数では不変 -/
theorem InvH.near_fn (H : InvH μ O e G U S Kl ν) {T : ℝ} (hT : 0 ≤ T) {A : Set (E × (E →L[ℝ] ℝ))} (hA : IsCompact A) (hn : A.Nonempty) (hK0 : IsCompact K0) (hKO : K0 ⊆ O)
    (ht : ∀ z ∈ A, ∀ t ∈ Icc 0 T, (S t z).1 ∈ K0) :
    ∃ (K : Set E) (r0 : ℝ), IsCompact K ∧ K ⊆ O ∧ 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 →
      (∫ z, apx (S T '' A) r (S T z) ∂ν = ∫ z, apx (S T '' A) r z ∂ν) ∧ ∀ t ∈ Icc 0 T, ∀ z, apx (S T '' A) r (S t z) ≠ 0 → z.1 ∈ K := by
  obtain ⟨ρ, ρ0, hρ⟩ := hK0.exists_cthickening_subset_open H.hO hKO
  set x := Real.exp (Kl * T)
  have x0 : 0 < x := Real.exp_pos _
  have cT := Fl.cont H.h H.hV H.hKl hT
  have hB : IsCompact (S T '' A) := hA.image cT.1
  have hBn : (S T '' A).Nonempty := hn.image _
  have near : ∀ r, 0 < r → r ≤ ρ / 2 / x → ∀ t ∈ Icc 0 T, ∀ z, apx (S T '' A) r (S t z) ≠ 0 → ∃ k ∈ K0, ‖z.1 - k‖ ≤ ρ / 2 := fun r r0 hr t ht' z hz => by
    obtain ⟨_, ⟨y, hy, rfl⟩, h1⟩ := apx_ne r0 hBn hz
    refine ⟨(S (T - t) y).1, ht y hy _ ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ?_⟩
    have e1 : S (-t) (S t z) = z := H.h.inv H.hV t z
    have e2 : S (-t) (S T y) = S (T - t) y := by rw [← H.h.add H.hV]; congr 1; ring
    have h2 := Fl.lipn H.h H.hV H.hKl ht'.1 (S t z) (S T y)
    rw [e1, e2] at h2
    have h3 : Real.exp (Kl * t) ≤ x := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht'.2 Kl.2)
    calc ‖z.1 - (S (T - t) y).1‖ ≤ ‖z - S (T - t) y‖ := norm_fst_le (z - S (T - t) y)
      _ ≤ x * (ρ / 2 / x) := h2.trans (mul_le_mul h3 (h1.le.trans hr) (norm_nonneg _) x0.le)
      _ = ρ / 2 := mul_div_cancel₀ _ x0.ne'
  have inK : ∀ q k : E, k ∈ K0 → ‖q - k‖ ≤ ρ → q ∈ cthickening ρ K0 := fun q k hk h => mem_cthickening_of_dist_le q k ρ K0 hk (by rwa [dist_eq_norm])
  have hKc : IsCompact (cthickening ρ K0) := hK0.cthickening
  refine ⟨cthickening ρ K0, ρ / 2 / x, hKc, hρ, by positivity, fun r r0 hr => ⟨?_, fun t ht' z hz => ?_⟩⟩
  · refine moll_inv (μ := μ) H.hO H.hU H.hV H.hKl H.h H.hf H.hz H.hi hKc hρ (δ0 := ρ / 4) (by positivity) (apx_abs r0) (by positivity) (apx_lip r0) hT fun t ht' => ⟨?_, ?_, fun z hz q hq => ?_⟩
    · have c : Continuous (apx (S T '' A) r) := ((continuous_const.sub ((continuous_infDist_pt _).div_const r)).max continuous_const)
      exact c.comp (Fl.cont H.h H.hV H.hKl ht'.1).1
    · refine HasCompactSupport.intro ((hB.cthickening (r := r)).image (Fl.cont H.h H.hV H.hKl ht'.1).2) fun z hz => ?_
      by_contra hne
      obtain ⟨y, hy, h1⟩ := apx_ne r0 hBn hne
      exact hz ⟨S t z, mem_cthickening_of_dist_le _ y r _ hy (by rw [dist_eq_norm]; exact h1.le), H.h.inv H.hV t z⟩
    · obtain ⟨k, hk, h1⟩ := near r r0 hr t ht' z hz
      refine inK q k hk ?_
      have e1 : q - k = (q - z.1) + (z.1 - k) := by abel
      rw [e1]
      exact (norm_add_le _ _).trans (by linarith)
  · obtain ⟨k, hk, h1⟩ := near r r0 hr t ht' z hz
    exact inK _ k hk (h1.trans (by linarith))

/-- 定理（重・主）：コンパクト集合 -/
theorem InvH.cpt (H : InvH μ O e G U S Kl ν) {T : ℝ} (hT : 0 ≤ T) {A : Set (E × (E →L[ℝ] ℝ))} (hA : IsCompact A) (hK0 : IsCompact K0) (hKO : K0 ⊆ O)
    (ht : ∀ z ∈ A, ∀ t ∈ Icc 0 T, (S t z).1 ∈ K0) : ν (S T '' A) = ν A := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · rw [image_empty]
  obtain ⟨K, r0, hK, hKO', r00, hr⟩ := H.near_fn hT hA hn hK0 hKO ht
  have cT := Fl.cont H.h H.hV H.hKl hT
  have hB : IsCompact (S T '' A) := hA.image cT.1
  let r : ℕ → ℝ := fun n => r0 * (1 / ((n : ℝ) + 1))
  have rp : ∀ n, 0 < r n := fun n => by positivity
  have rl : ∀ n, r n ≤ r0 := fun n => mul_le_of_le_one_right r00.le (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have rt : Tendsto r atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r0
    rwa [mul_zero] at this
  have mK : MeasurableSet (K ×ˢ (univ : Set (E →L[ℝ] ℝ))) := hK.isClosed.measurableSet.prod MeasurableSet.univ
  have ib : Integrable ((K ×ˢ (univ : Set (E →L[ℝ] ℝ))).indicator fun _ => (1 : ℝ)) ν := (integrable_indicator_iff mK).2 (integrableOn_const.2 (Or.inr (H.hf K hK hKO')))
  have dm : ∀ t ∈ Icc 0 T, ∀ n z, ‖apx (S T '' A) (r n) (S t z)‖ ≤ (K ×ˢ (univ : Set (E →L[ℝ] ℝ))).indicator (fun _ => (1 : ℝ)) z := fun t ht' n z => by
    by_cases hz : apx (S T '' A) (r n) (S t z) = 0
    · rw [hz, norm_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [indicator_of_mem (show z ∈ K ×ˢ (univ : Set (E →L[ℝ] ℝ)) from ⟨(hr (r n) (rp n) (rl n)).2 t ht' z hz, mem_univ _⟩)]
      exact apx_abs (rp n) _
  have ca : ∀ n, Continuous (apx (S T '' A) (r n)) := fun n => ((continuous_const.sub ((continuous_infDist_pt _).div_const (r n))).max continuous_const)
  have l1 : Tendsto (fun n => ∫ z, apx (S T '' A) (r n) (S T z) ∂ν) atTop (𝓝 (∫ z, (S T '' A).indicator (fun _ => (1 : ℝ)) (S T z) ∂ν)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => ((ca n).comp cT.1).aestronglyMeasurable) ib (fun n => Eventually.of_forall (dm T ⟨hT, le_rfl⟩ n))
      (Eventually.of_forall fun z => apx_lim hB.isClosed (hn.image _) _ rp rt)
  have l2 : Tendsto (fun n => ∫ z, apx (S T '' A) (r n) z ∂ν) atTop (𝓝 (∫ z, (S T '' A).indicator (fun _ => (1 : ℝ)) z ∂ν)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (ca n).aestronglyMeasurable) ib (fun n => Eventually.of_forall fun z => by
      have := dm 0 ⟨le_rfl, hT⟩ n z
      rwa [H.h.zero] at this) (Eventually.of_forall fun z => apx_lim hB.isClosed (hn.image _) _ rp rt)
  have q := tendsto_nhds_unique (l1.congr fun n => (hr (r n) (rp n) (rl n)).1) l2
  have e1 : ∀ z, (S T '' A).indicator (fun _ => (1 : ℝ)) (S T z) = A.indicator (fun _ => (1 : ℝ)) z := fun z => by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, indicator_of_mem (mem_image_of_mem _ hz)]
    · rw [indicator_of_not_mem hz, indicator_of_not_mem]
      rintro ⟨y, hy, h1⟩
      refine hz ?_
      rw [← H.h.inv H.hV T z, ← h1, H.h.inv H.hV]
      exact hy
  simp only [e1] at q
  rw [integral_indicator_const _ hA.isClosed.measurableSet, integral_indicator_const _ hB.isClosed.measurableSet, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at q
  have f0 : ∀ C : Set (E × (E →L[ℝ] ℝ)), (∀ z ∈ C, z.1 ∈ K0) → ν C ≠ ⊤ := fun C hC => ((measure_mono fun z hz => ⟨hC z hz, mem_univ _⟩ : ν C ≤ ν (K0 ×ˢ univ)).trans_lt (H.hf K0 hK0 hKO)).ne
  refine ((ENNReal.toReal_eq_toReal (f0 A fun z hz => ?_) (f0 _ ?_)).1 q).symm
  · have := ht z hz 0 ⟨le_rfl, hT⟩
    rwa [H.h.zero] at this
  · rintro _ ⟨y, hy, rfl⟩
    exact ht y hy T ⟨hT, le_rfl⟩

/-- 定理（重・主）：可測集合 -/
theorem InvH.borel (H : InvH μ O e G U S Kl ν) {T : ℝ} (hT : 0 ≤ T) {A : Set (E × (E →L[ℝ] ℝ))} (hA : MeasurableSet A) (hK0 : IsCompact K0) (hKO : K0 ⊆ O)
    (ht : ∀ z ∈ A, ∀ t ∈ Icc 0 T, (S t z).1 ∈ K0) : ν (S T '' A) = ν A := by
  have cT := Fl.cont H.h H.hV H.hKl hT
  have eB : S T '' A = S (-T) ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; show S (-T) (S T y) ∈ A; rwa [H.h.inv H.hV]
    · intro hz; exact ⟨S (-T) z, hz, Fl.inv' H.h H.hV T z⟩
  have mB : MeasurableSet (S T '' A) := by rw [eB]; exact cT.2.measurable hA
  haveI : IsFiniteMeasure (ν.restrict (K0 ×ˢ univ)) := ⟨by rw [Measure.restrict_apply_univ]; exact H.hf K0 hK0 hKO⟩
  have sup : ∀ C : Set (E × (E →L[ℝ] ℝ)), MeasurableSet C → (∀ z ∈ C, z.1 ∈ K0) → ν C = ⨆ (Q : Set (E × (E →L[ℝ] ℝ))) (_ : Q ⊆ C) (_ : IsCompact Q), ν Q := fun C mC hC => by
    have s1 : ∀ Q ⊆ C, ν.restrict (K0 ×ˢ univ) Q = ν Q := fun Q hQ => Measure.restrict_eq_self _ fun z hz => ⟨hC z (hQ hz), mem_univ _⟩
    rw [← s1 C Subset.rfl, mC.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    exact iSup_congr fun Q => iSup_congr fun hQ => iSup_congr fun _ => s1 Q hQ
  refine le_antisymm ?_ ?_
  · rw [sup _ mB (by rintro _ ⟨y, hy, rfl⟩; exact ht y hy T ⟨hT, le_rfl⟩)]
    refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun cQ => ?_
    have cC : IsCompact (S (-T) '' Q) := cQ.image cT.2
    have sC : S (-T) '' Q ⊆ A := by
      rintro _ ⟨z, hz, rfl⟩
      have := hQ hz
      rwa [eB] at this
    have eQ : S T '' (S (-T) '' Q) = Q := by
      rw [image_image]
      simp only [Fl.inv' H.h H.hV, image_id']
    rw [← eQ, H.cpt hT cC hK0 hKO fun z hz => ht z (sC hz)]
    exact measure_mono sC
  · rw [sup _ hA fun z hz => by have := ht z hz 0 ⟨le_rfl, hT⟩; rwa [H.h.zero] at this]
    refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun cQ => ?_
    rw [← H.cpt hT cQ hK0 hKO fun z hz => ht z (hQ hz)]
    exact measure_mono (image_subset _ hQ)

end CFT.Semiclassical
