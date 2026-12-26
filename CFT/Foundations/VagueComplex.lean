/-
  弱い極限の測度：複素数値の連続でコンパクト台の関数（VI.8 の測度表示の道具）。

  各 μ_k がコンパクト集合の上で（最後のほうの k で）有界なら、C_c の複素数値関数でも ∫f dμ_k → ∫f dν（`vague_c`）。
-/
import CFT.Foundations.VagueLimit
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace CFT.Riesz

open MeasureTheory Set Filter TopologicalSpace CompactlySupported Topology
open scoped NNReal ENNReal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : ℕ → Measure X} {𝒰 : Ultrafilter ℕ} {ν : Measure X}

/-- 弱い収束（定義） -/
structure Vag (μ : ℕ → Measure X) (𝒰 : Ultrafilter ℕ) (ν : Measure X) : Prop where
  le : (𝒰 : Filter ℕ) ≤ atTop
  bd : LocBdd μ
  reg : ν.Regular
  lim : ∀ f : C_c(X, ℝ≥0), Tendsto (fun k => ∫⁻ x, f x ∂(μ k)) 𝒰 (𝓝 (∫⁻ x, f x ∂ν))

theorem Vag.exists (h : LocBdd μ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : ∃ ν : Measure X, Vag μ 𝒰 ν := by
  obtain ⟨ν, h1, h2⟩ := vague 𝒰 h𝒰 h
  exact ⟨ν, h𝒰, h, h1, h2⟩

/-- 補題（中）：0 以上の実数値の関数 -/
theorem Vag.pos (h : Vag μ 𝒰 ν) {f : X → ℝ} (cf : Continuous f) (sf : HasCompactSupport f) (f0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun k => ∫ x, f x ∂(μ k)) 𝒰 (𝓝 (∫ x, f x ∂ν)) := by
  haveI := h.reg
  have cs : HasCompactSupport fun x => (f x).toNNReal := sf.comp_left (g := Real.toNNReal) Real.toNNReal_zero
  set F : C_c(X, ℝ≥0) := CFT.Riesz.mk (fun x => (f x).toNNReal) (continuous_real_toNNReal.comp cf) cs
  have e : ∀ m : Measure X, ∫ x, f x ∂m = (∫⁻ x, F x ∂m).toReal := fun m => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall f0) (cf.measurable.aestronglyMeasurable)]
    rfl
  have fin : ∫⁻ x, F x ∂ν ≠ ∞ := by
    obtain ⟨C, hC⟩ := h.bd.bound F
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_of_tendsto (h.lim F) (hC.filter_mono h.le))
  simp only [e]
  exact (ENNReal.tendsto_toReal fin).comp (h.lim F)

/-- 補題（中）：最後のほうの k で可積分 -/
theorem Vag.int (h : Vag μ 𝒰 ν) {f : X → ℂ} (cf : Continuous f) (sf : HasCompactSupport f) : ∀ᶠ k in (𝒰 : Filter ℕ), Integrable f (μ k) := by
  obtain ⟨C, hC⟩ := h.bd _ sf
  obtain ⟨M, hM⟩ := sf.exists_bound_of_continuous cf
  filter_upwards [hC.filter_mono h.le] with k hk
  have i1 : IntegrableOn (fun _ => M) (tsupport f) (μ k) := integrableOn_const.2 (Or.inr (hk.trans_lt ENNReal.coe_lt_top))
  have ms : MeasurableSet (tsupport f) := (isClosed_tsupport f).measurableSet
  refine ((integrable_indicator_iff ms).2 i1).mono' cf.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport f
  · rw [indicator_of_mem hx]; exact hM x
  · rw [indicator_of_not_mem hx, image_eq_zero_of_nmem_tsupport hx, norm_zero]

/-- 補題（中）：実数値の関数 -/
theorem Vag.real (h : Vag μ 𝒰 ν) {f : X → ℝ} (cf : Continuous f) (sf : HasCompactSupport f) : Tendsto (fun k => ∫ x, f x ∂(μ k)) 𝒰 (𝓝 (∫ x, f x ∂ν)) := by
  haveI := h.reg
  have c1 : Continuous fun x => max (f x) 0 := cf.max continuous_const
  have c2 : Continuous fun x => max (-f x) 0 := cf.neg.max continuous_const
  have s1 : HasCompactSupport fun x => max (f x) 0 := sf.comp_left (g := fun t => max t 0) (max_self 0)
  have s2 : HasCompactSupport fun x => max (-f x) 0 := sf.comp_left (g := fun t => max (-t) 0) (by simp)
  have t := (h.pos c1 s1 fun x => le_max_right _ _).sub (h.pos c2 s2 fun x => le_max_right _ _)
  have e : ∀ x, f x = max (f x) 0 - max (-f x) 0 := fun x => by
    rcases le_total 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have k1 : ∀ m : Measure X, Integrable (fun x => max (f x) 0) m → Integrable (fun x => max (-f x) 0) m → ∫ x, f x ∂m = (∫ x, max (f x) 0 ∂m) - ∫ x, max (-f x) 0 ∂m := fun m i1 i2 => by
    rw [← integral_sub i1 i2]; exact integral_congr_ae (Eventually.of_forall e)
  rw [k1 ν (c1.integrable_of_hasCompactSupport s1) (c2.integrable_of_hasCompactSupport s2)]
  refine t.congr' ?_
  have j1 := h.int (Complex.continuous_ofReal.comp c1) (s1.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  have j2 := h.int (Complex.continuous_ofReal.comp c2) (s2.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  filter_upwards [j1, j2] with k i1 i2
  exact (k1 (μ k) (by simpa using i1.re) (by simpa using i2.re)).symm

/-- 定理（中・主）：複素数値の関数 -/
theorem Vag.cpx (h : Vag μ 𝒰 ν) {f : X → ℂ} (cf : Continuous f) (sf : HasCompactSupport f) : Tendsto (fun k => ∫ x, f x ∂(μ k)) 𝒰 (𝓝 (∫ x, f x ∂ν)) := by
  haveI := h.reg
  have s1 : HasCompactSupport fun x => (f x).re := sf.comp_left (g := Complex.re) Complex.zero_re
  have s2 : HasCompactSupport fun x => (f x).im := sf.comp_left (g := Complex.im) Complex.zero_im
  have t1 := h.real (Complex.continuous_re.comp cf) s1
  have t2 := h.real (Complex.continuous_im.comp cf) s2
  have t := ((Complex.continuous_ofReal.tendsto _).comp t1).add (((Complex.continuous_ofReal.tendsto _).comp t2).mul_const Complex.I)
  have k1 : ∀ m : Measure X, Integrable f m → ∫ x, f x ∂m = ((∫ x, (f x).re ∂m : ℝ) : ℂ) + ((∫ x, (f x).im ∂m : ℝ) : ℂ) * Complex.I := fun m i =>
    (integral_re_add_im (𝕜 := ℂ) i).symm
  rw [k1 ν (cf.integrable_of_hasCompactSupport sf)]
  refine t.congr' ?_
  filter_upwards [h.int cf sf] with k i
  exact (k1 (μ k) i).symm

/-- 定理（中）：開集合の上の質量の評価 -/
theorem Vag.mass (h : Vag μ 𝒰 ν) {U : Set X} (hU : IsOpen U) {C : ℝ≥0∞} (hC : ∀ᶠ k in (𝒰 : Filter ℕ), μ k U ≤ C) : ν U ≤ C := by
  haveI := h.reg
  rw [hU.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨f, f1, f0, fs, fi⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
  have cs : HasCompactSupport fun x => (f x).toNNReal := fs.comp_left (g := Real.toNNReal) Real.toNNReal_zero
  set F : C_c(X, ℝ≥0) := CFT.Riesz.mk (fun x => (f x).toNNReal) (continuous_real_toNNReal.comp f.continuous) cs
  have a : ν K ≤ ∫⁻ x, F x ∂ν := by
    rw [← setLIntegral_one]
    refine (setLIntegral_mono' hK.measurableSet fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    show (1 : ℝ≥0∞) ≤ ((f x).toNNReal : ℝ≥0∞)
    rw [f1 hx]
    simp
  refine a.trans (le_of_tendsto (h.lim F) (hC.mono fun k hk => le_trans ?_ hk))
  rw [← setLIntegral_one, ← lintegral_indicator hU.measurableSet]
  refine lintegral_mono fun x => ?_
  show ((f x).toNNReal : ℝ≥0∞) ≤ U.indicator (fun _ => (1 : ℝ≥0∞)) x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    have := Real.toNNReal_le_one.2 (fi x).2
    exact_mod_cast this
  · rw [indicator_of_not_mem hx, f0 hx]
    simp

end CFT.Riesz
