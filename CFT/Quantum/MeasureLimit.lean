/-
  半古典極限の測度表示（VI.8）。

  Ψ_k は開集合 O の上で連続、ε_k → 0、各コンパクト集合の上で L² 有界とし、W_{ε_k}(b) がすべての試験関数 b で m(b) に収束するとする。
  定理（`limit_measure`）：O × V（V は運動量の空間）の上の測度 ν ≥ 0 があって、m(b) = ∫b̂ dν。ν は K × V（K ⊂ O はコンパクト）の上で有限。
-/
import CFT.Quantum.MeasureSymbol
import CFT.Foundations.VagueComplex

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi CFT.Riesz
open scoped ENNReal NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O K : Set E} {b : E × E → ℂ} {ε : ℕ → ℝ} {Ψ : ℕ → E → ℂ} {g : E → ℝ} {Cw : ℝ}

/-- 波動関数の列（定義） -/
structure SeqL (μ : Measure E) (O : Set E) (ε : ℕ → ℝ) (Ψ : ℕ → E → ℂ) : Prop where
  pos : ∀ k, 0 < ε k
  lim : Tendsto ε atTop (𝓝 0)
  c : ∀ k, ContinuousOn (Ψ k) O
  bdd : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ k, ∫ q in K, ‖Ψ k q‖ ^ 2 ∂μ ≤ B

/-- 埋め込み O × V → E × V（定義） -/
def io (O : Set E) (x : ↥O × Vn E) : E × Vn E := (x.1.1, x.2)

theorem io_open (hO : IsOpen O) : IsOpenEmbedding (io O) := hO.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id

theorem io_range : range (io O) = O ×ˢ (univ : Set (Vn E)) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.1.2, mem_univ _⟩
  · rintro ⟨h, -⟩; exact ⟨(⟨p.1, h⟩, p.2), rfl⟩

/-- O × V の上の測度の列（定義） -/
noncomputable def hk (μ : Measure E) (g : E → ℝ) (O : Set E) (ε : ℕ → ℝ) (Ψ : ℕ → E → ℂ) (k : ℕ) : Measure (↥O × Vn E) := (Hm μ g O (ε k) (Ψ k)).comap (io O)

/-- K の上の部分（定義） -/
def Kx (O K : Set E) : Set (↥O × Vn E) := (Subtype.val ⁻¹' K) ×ˢ univ

/-- 補題（中）：√ε が小さくなること -/
theorem SeqL.small (h : SeqL μ O ε Ψ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, √(ε k) ≤ δ := by
  have : Tendsto (fun k => √(ε k)) atTop (𝓝 0) := by simpa using h.lim.sqrt
  exact (this.eventually_lt_const hδ).mono fun k hk => hk.le

/-- 定理（中）：質量の評価 -/
theorem SeqL.mass (h : SeqL μ O ε Ψ) (hO : IsOpen O) (hg : Wd μ g) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ B : ℝ≥0, ∀ᶠ k in atTop, Hm μ g O (ε k) (Ψ k) (K ×ˢ univ) ≤ B ∧ hk μ g O ε Ψ k (Kx O K) ≤ B := by
  obtain ⟨θ, δ, hθ⟩ := cut hO hK hKO
  obtain ⟨B, hB⟩ := h.bdd _ hθ.s hθ.O
  refine ⟨B.toNNReal, (h.small hθ.δ0).mono fun k hk' => ?_⟩
  have a : Hm μ g O (ε k) (Ψ k) (K ×ˢ univ) ≤ (B.toNNReal : ℝ≥0∞) :=
    (Hm_mass hθ hK hg hO (h.c k) (h.pos k) hk').trans (ENNReal.ofReal_le_ofReal ((cutF_NF hθ hO (h.c k)).trans (hB k)))
  refine ⟨a, le_trans ?_ a⟩
  unfold hk
  rw [(io_open hO).measurableEmbedding.comap_apply]
  refine measure_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx.1, mem_univ _⟩

theorem SeqL.locbdd (h : SeqL μ O ε Ψ) (hO : IsOpen O) (hg : Wd μ g) : LocBdd (hk μ g O ε Ψ) := fun A hA => by
  have hK : IsCompact ((fun x : ↥O × Vn E => x.1.1) '' A) := hA.image (continuous_subtype_val.comp continuous_fst)
  obtain ⟨B, hB⟩ := h.mass (g := g) hO hg hK (by rintro _ ⟨x, -, rfl⟩; exact x.1.2)
  have su : A ⊆ Kx O ((fun x : ↥O × Vn E => x.1.1) '' A) := fun x hx => ⟨⟨x, hx, rfl⟩, mem_univ _⟩
  exact ⟨B, hB.mono fun k hk => (measure_mono su).trans hk.2⟩

/-- 補題（中）：Hm での積分 -/
theorem Hm_int (hg : Wd μ g) (hO : IsOpen O) {Φ : E → ℂ} (hΦ : ContinuousOn Φ O) {e : ℝ} (he : 0 < e) {f : E × Vn E → ℂ} (i : Integrable f (Hm μ g O e Φ)) :
    ∫ p, f p ∂(Hm μ g O e Φ) = ∫ q, (∫ P, f (q, P) * (dens μ e g (ext0 O Φ) q P : ℂ)) ∂μ := by
  have md : Measurable fun p : E × Vn E => (dens μ e g (ext0 O Φ) p.1 p.2).toNNReal := (dens_meas hg (ext0_meas hO hΦ)).measurable.real_toNNReal
  have e0 : Hm μ g O e Φ = (μ.prod volume).withDensity fun p => (((dens μ e g (ext0 O Φ) p.1 p.2).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  have e1 : ∀ p : E × Vn E, (dens μ e g (ext0 O Φ) p.1 p.2).toNNReal • f p = f p * (dens μ e g (ext0 O Φ) p.1 p.2 : ℂ) := fun p => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (dens_nn he p.1 p.2), Complex.real_smul, mul_comm]
  rw [e0] at i ⊢
  have i2 := (integrable_withDensity_iff_integrable_smul md).1 i
  rw [integral_withDensity_eq_integral_smul md]
  simp only [e1] at i2 ⊢
  exact integral_prod _ i2

/-- 定理（重・主）：密度での b̂ の積分は W_ε(b) に近い -/
theorem SeqL.near (h : SeqL μ O ε Ψ) (hO : IsOpen O) (hg : WL μ g Cw) (hb : Test O b) :
    Tendsto (fun k => (∫ x, bT μ b x.1.1 x.2 ∂(hk μ g O ε Ψ k)) - wig μ (ε k / 2) (Ψ k) b) atTop (𝓝 0) := by
  obtain ⟨M, L, Y, Q, sb, hq⟩ := test_sb hb
  have hK := qs_cpt hb
  obtain ⟨θ, δ, hθ⟩ := cut hO hK (qs_sub hb)
  obtain ⟨B, hB⟩ := h.bdd _ hθ.s hθ.O
  obtain ⟨B1, hB1⟩ := h.mass (g := g) hO hg.toWd hK (qs_sub hb)
  have me := (io_open hO).measurableEmbedding
  have C0 : 0 ≤ Cs μ M L Y Cw := by
    have := R1_nn (μ := μ)
    have m0 : 0 ≤ mb μ Y := ENNReal.toReal_nonneg
    have := hg.Cw0
    have := sb.M0
    have := sb.L0
    have := sb.Y0
    unfold Cs
    positivity
  have t1 : Tendsto (fun k => Cs μ M L Y Cw * √(ε k) * B) atTop (𝓝 0) := by
    have := (h.lim.sqrt.const_mul (Cs μ M L Y Cw)).mul_const B
    simpa using this
  have t2 : Tendsto (fun k => ε k / 2 * Y) atTop (𝓝 0) := by simpa using (h.lim.div_const 2).mul_const Y
  refine squeeze_zero_norm' ?_ t1
  filter_upwards [h.small hθ.δ0, t2.eventually_lt_const hθ.δ0, h.lim.eventually_lt_const one_pos, hB1] with k k1 k2 k3 k4
  set F := cutF θ (Ψ k)
  have cc : Cc F := cutF_cc hθ hO (h.c k)
  have i : Integrable (fun p : E × Vn E => bT μ b p.1 p.2) (Hm μ g O (ε k) (Ψ k)) := by
    have ms : MeasurableSet (qs b ×ˢ (univ : Set (Vn E))) := hK.isClosed.measurableSet.prod MeasurableSet.univ
    have i1 : IntegrableOn (fun _ : E × Vn E => M * mb μ Y) (qs b ×ˢ univ) (Hm μ g O (ε k) (Ψ k)) := integrableOn_const.2 (Or.inr (k4.1.trans_lt ENNReal.coe_lt_top))
    refine ((integrable_indicator_iff ms).2 i1).mono' (bT_cont sb).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    by_cases hp : p.1 ∈ qs b
    · rw [indicator_of_mem (show p ∈ qs b ×ˢ univ from ⟨hp, mem_univ _⟩)]; exact bT_bd sb _ _
    · rw [indicator_of_not_mem (fun hh : p ∈ qs b ×ˢ univ => hp hh.1), bT_zero hp, norm_zero]
  have e1 : ∫ x, bT μ b x.1.1 x.2 ∂(hk μ g O ε Ψ k) = ∫ p, bT μ b p.1 p.2 ∂(Hm μ g O (ε k) (Ψ k)) := by
    have a := me.integral_map (μ := hk μ g O ε Ψ k) (fun p : E × Vn E => bT μ b p.1 p.2)
    have a2 : (hk μ g O ε Ψ k).map (io O) = (Hm μ g O (ε k) (Ψ k)).restrict (range (io O)) := me.map_comap _
    rw [a2] at a
    refine a.symm.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_)
    rw [io_range] at hp
    exact bT_zero (fun hh => hp ⟨qs_sub hb hh, mem_univ _⟩) _
  have e2 : ∫ p, bT μ b p.1 p.2 ∂(Hm μ g O (ε k) (Ψ k)) = ∫ q, (∫ P, bT μ b q P * (dens μ (ε k) g F q P : ℂ)) ∂μ := by
    rw [Hm_int hg.toWd hO (h.c k) (h.pos k) i]
    refine integral_congr_ae (Eventually.of_forall fun q => integral_congr_ae (Eventually.of_forall fun P => ?_))
    show bT μ b q P * (dens μ (ε k) g (ext0 O (Ψ k)) q P : ℂ) = bT μ b q P * (dens μ (ε k) g F q P : ℂ)
    by_cases hp : q ∈ qs b
    · rw [dens_cut hθ hg.toWd (h.pos k) k1 hp P]
    · rw [bT_zero hp, zero_mul, zero_mul]
  rw [e1, e2, wig_Wy hb sb hθ hO (h.c k) (h.pos k) k2.le]
  refine (dens_est hg sb hq cc (h.pos k) k3.le).trans ?_
  exact mul_le_mul_of_nonneg_left ((cutF_NF hθ hO (h.c k)).trans (hB k)) (mul_nonneg C0 (Real.sqrt_nonneg _))

end CFT.Semiclassical
