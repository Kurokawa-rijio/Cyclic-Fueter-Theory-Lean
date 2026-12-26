/-
  半古典極限の測度表示：局所化（VI.8）。

  K ⊂ O がコンパクトなら、O の中に台をもつ連続関数 θ（K の近くで 1）があり、F = θΨ は全体で連続、コンパクト台（`cut`・`cutF_cc`）。
  K の近くでは dens(Ψ) = dens(F) なので、位相空間の密度の K の上の質量は、k によらない数で押さえられる（`massK`）。
-/
import CFT.Foundations.HusimiMass
import CFT.Quantum.SemiclassicalLimit

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O K : Set E} {Ψ : ℕ → E → ℂ} {ε : ℕ → ℝ} {g : E → ℝ} {θ : E → ℝ} {δ : ℝ}

/-- 切り取りの関数（定義） -/
structure Cut (O K : Set E) (θ : E → ℝ) (δ : ℝ) : Prop where
  c : Continuous θ
  s : HasCompactSupport θ
  O : tsupport θ ⊆ O
  b : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1
  δ0 : 0 < δ
  one : ∀ q ∈ K, ∀ z, ‖z - q‖ ≤ δ → θ z = 1

/-- 定理（中）：切り取りの関数の存在 -/
theorem cut (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) : ∃ θ δ, Cut O K θ δ := by
  obtain ⟨δ, δ0, hδ⟩ := hK.exists_cthickening_subset_open hO hKO
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨L, hL, h1, h2⟩ := exists_compact_between hK' hO hδ
  obtain ⟨f, f1, f0, fs, fi⟩ := exists_continuous_one_zero_of_isCompact hK' isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 h1)
  refine ⟨f, δ, f.continuous, fs, ?_, fun z => fi z, δ0, fun q hq z hz => f1 ?_⟩
  · refine (closure_minimal (fun z hz => ?_) hL.isClosed).trans h2
    by_contra hn
    exact hz (f0 (fun h => hn (interior_subset h)))
  · exact mem_cthickening_of_dist_le z q δ K hq (by rwa [dist_eq_norm])

/-- 切り取った波動関数（定義） -/
noncomputable def cutF (θ : E → ℝ) (Ψ : E → ℂ) (z : E) : ℂ := (θ z : ℂ) * Ψ z

theorem cutF_cc (h : Cut O K θ δ) (hO : IsOpen O) {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) : Cc (cutF θ Ψ) := by
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, (h.s.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right⟩
  by_cases hz : z ∈ tsupport θ
  · exact (Complex.continuous_ofReal.comp h.c).continuousAt.mul (hΨ.continuousAt (hO.mem_nhds (h.O hz)))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.1 hz] with w hw
    unfold cutF
    rw [hw]
    simp

/-- 補題（中）：大きさ -/
theorem cutF_NF (h : Cut O K θ δ) (hO : IsOpen O) {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) : NF μ (cutF θ Ψ) ≤ ∫ z in tsupport θ, ‖Ψ z‖ ^ 2 ∂μ := by
  have cc := cutF_cc h hO hΨ
  have ms : MeasurableSet (tsupport θ) := (isClosed_tsupport θ).measurableSet
  have z0 : ∀ z, z ∉ tsupport θ → ‖cutF θ Ψ z‖ ^ 2 = 0 := fun z hz => by
    unfold cutF; rw [image_eq_zero_of_nmem_tsupport hz]; simp
  unfold NF
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z0]
  have i2 : IntegrableOn (fun z => ‖Ψ z‖ ^ 2) (tsupport θ) μ := ((hΨ.mono h.O).norm.pow 2).integrableOn_compact h.s
  refine setIntegral_mono_on (cc.i2 (μ := μ)).integrableOn i2 ms fun z _ => ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold cutF
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.b z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.b z).2

/-- O の外を 0 にしたもの（定義） -/
noncomputable def ext0 (O : Set E) (Ψ : E → ℂ) : E → ℂ := O.indicator Ψ

theorem ext0_meas (hO : IsOpen O) {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) : StronglyMeasurable (ext0 O Ψ) := by
  classical
  have e : ext0 O Ψ = O.piecewise Ψ fun _ => 0 := by
    ext z
    by_cases hz : z ∈ O
    · rw [piecewise_eq_of_mem _ _ _ hz]; exact indicator_of_mem hz _
    · rw [piecewise_eq_of_not_mem _ _ _ hz]; exact indicator_of_not_mem hz _
  rw [e]
  exact (hΨ.measurable_piecewise continuousOn_const hO.measurableSet).stronglyMeasurable

/-- 補題（中）：K の近くでは同じ -/
theorem cut_eq (h : Cut O K θ δ) {Ψ : E → ℂ} {q z : E} (hq : q ∈ K) (hz : ‖z - q‖ ≤ δ) : cutF θ Ψ z = Ψ z ∧ ext0 O Ψ z = Ψ z := by
  have t := h.one q hq z hz
  have hO : z ∈ O := h.O (subset_tsupport _ (by rw [Function.mem_support, t]; exact one_ne_zero))
  refine ⟨?_, indicator_of_mem hO _⟩
  unfold cutF
  rw [t, Complex.ofReal_one, one_mul]

theorem dens_cut (h : Cut O K θ δ) (hg : Wd μ g) {e : ℝ} (he : 0 < e) (hδ : √e ≤ δ) {Ψ : E → ℂ} {q : E} (hq : q ∈ K) (P : Vn E) :
    dens μ e g (ext0 O Ψ) q P = dens μ e g (cutF θ Ψ) q P :=
  dens_local hg he (fun z hz => by
    obtain ⟨a, b⟩ := cut_eq (Ψ := Ψ) h hq (hz.trans hδ)
    rw [a, b]) P

/-- 位相空間の測度（定義） -/
noncomputable def Hm (μ : Measure E) (g : E → ℝ) (O : Set E) (e : ℝ) (Ψ : E → ℂ) : Measure (E × Vn E) :=
  (μ.prod volume).withDensity fun p => ENNReal.ofReal (dens μ e g (ext0 O Ψ) p.1 p.2)

theorem Hm_meas (hg : Wd μ g) (hO : IsOpen O) {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) (e : ℝ) :
    Measurable fun p : E × Vn E => ENNReal.ofReal (dens μ e g (ext0 O Ψ) p.1 p.2) :=
  (dens_meas hg (ext0_meas hO hΨ)).measurable.ennreal_ofReal

/-- 定理（重・主）：K の上の質量 -/
theorem Hm_mass (h : Cut O K θ δ) (hK : IsCompact K) (hg : Wd μ g) (hO : IsOpen O) {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) {e : ℝ} (he : 0 < e) (hδ : √e ≤ δ) :
    Hm μ g O e Ψ (K ×ˢ univ) ≤ ENNReal.ofReal (NF μ (cutF θ Ψ)) := by
  have mK := hK.isClosed.measurableSet
  have mH := Hm_meas (μ := μ) hg hO hΨ e
  unfold Hm
  rw [withDensity_apply _ (mK.prod MeasurableSet.univ), ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ mH.aemeasurable]
  refine le_trans ?_ (mass_le hg (cutF_cc h hO hΨ) he)
  refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral K _)
  refine setLIntegral_congr_fun mK (Eventually.of_forall fun q hq => lintegral_congr fun P => ?_)
  show ENNReal.ofReal (dens μ e g (ext0 O Ψ) q P) = _
  rw [dens_cut h hg he hδ hq P]

end CFT.Semiclassical
