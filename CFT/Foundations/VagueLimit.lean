/-
  局所有界な測度の列の、弱い極限の測度（VI.8 の測度表示の道具）。

  各コンパクト集合 K の上で μ_k(K) が（最後のほうの k で）有界なら、ℕ の超フィルター 𝒰 に沿った極限の測度 ν があって、
  C_c の f ≥ 0 で ∫f dμ_k → ∫f dν（`vague`）。
-/
import CFT.Foundations.RieszMeasure
import Mathlib.Topology.Compactification.OnePoint
import Mathlib.Order.Filter.Ultrafilter

namespace CFT.Riesz

open MeasureTheory Set Filter TopologicalSpace CompactlySupported Topology
open scoped NNReal ENNReal

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- 局所有界（定義） -/
def LocBdd (μ : ℕ → Measure X) : Prop := ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ k in atTop, μ k K ≤ C

variable {μ : ℕ → Measure X}

/-- 補題（中）：C_c の関数の積分は（最後のほうの k で）有界 -/
theorem LocBdd.bound (h : LocBdd μ) (f : C_c(X, ℝ≥0)) : ∃ C : ℝ≥0, ∀ᶠ k in atTop, ∫⁻ x, f x ∂(μ k) ≤ C := by
  have hK : IsCompact (tsupport f) := f.hasCompactSupport'
  obtain ⟨C, hC⟩ := h _ hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x => (f x : ℝ)) (NNReal.continuous_coe.comp f.continuous).continuousOn
  refine ⟨M.toNNReal * C, hC.mono fun k hk => ?_⟩
  have le : ∀ x, (f x : ℝ≥0∞) ≤ (tsupport f).indicator (fun _ => (M.toNNReal : ℝ≥0∞)) x := fun x => by
    by_cases hx : x ∈ tsupport f
    · rw [indicator_of_mem hx]
      have h1 := hM x hx
      rw [Real.norm_eq_abs, NNReal.abs_eq] at h1
      exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (h1.trans (Real.le_coe_toNNReal M)))
    · rw [image_eq_zero_of_nmem_tsupport hx]; exact zero_le _
  calc ∫⁻ x, f x ∂(μ k) ≤ ∫⁻ x, (tsupport f).indicator (fun _ => (M.toNNReal : ℝ≥0∞)) x ∂(μ k) := lintegral_mono le
    _ = M.toNNReal * μ k (tsupport f) := by rw [lintegral_indicator hK.isClosed.measurableSet, setLIntegral_const]
    _ ≤ M.toNNReal * C := mul_le_mul_left' hk _
    _ = ((M.toNNReal * C : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm

variable (𝒰 : Ultrafilter ℕ)

/-- 超フィルターに沿った極限（定義） -/
noncomputable def ulim (F : ℕ → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map F).lim

theorem ulim_t (F : ℕ → ℝ≥0∞) : Tendsto F 𝒰 (𝓝 (ulim 𝒰 F)) := (𝒰.map F).le_nhds_lim

theorem ulim_eq {F : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (h : Tendsto F 𝒰 (𝓝 a)) : ulim 𝒰 F = a := tendsto_nhds_unique (ulim_t 𝒰 F) h

/-- 補題（中）：極限は有限 -/
theorem ulim_fin (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (h : LocBdd μ) (f : C_c(X, ℝ≥0)) : ulim 𝒰 (fun k => ∫⁻ x, f x ∂(μ k)) ≠ ∞ := by
  obtain ⟨C, hC⟩ := h.bound f
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_of_tendsto (ulim_t 𝒰 _) (hC.filter_mono h𝒰))

/-- 極限の汎関数（定義） -/
noncomputable def limF (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (h : LocBdd μ) : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (ulim 𝒰 fun k => ∫⁻ x, f x ∂(μ k)).toNNReal
  map_add' f g := by
    show (ulim 𝒰 fun k => ∫⁻ x, (f + g) x ∂(μ k)).toNNReal = (ulim 𝒰 fun k => ∫⁻ x, f x ∂(μ k)).toNNReal + (ulim 𝒰 fun k => ∫⁻ x, g x ∂(μ k)).toNNReal
    rw [← ENNReal.toNNReal_add (ulim_fin 𝒰 h𝒰 h f) (ulim_fin 𝒰 h𝒰 h g)]
    congr 1
    refine ulim_eq 𝒰 (((ulim_t 𝒰 _).add (ulim_t 𝒰 _)).congr fun k => ?_)
    rw [← lintegral_add_left (f := fun x => (f x : ℝ≥0∞)) (measurable_coe_nnreal_ennreal.comp f.continuous.measurable)]
    exact lintegral_congr fun x => (ENNReal.coe_add _ _).symm
  map_smul' c f := by
    show (ulim 𝒰 fun k => ∫⁻ x, (c • f) x ∂(μ k)).toNNReal = c * (ulim 𝒰 fun k => ∫⁻ x, f x ∂(μ k)).toNNReal
    have t : c * (ulim 𝒰 fun k => ∫⁻ x, f x ∂(μ k)).toNNReal = ((c : ℝ≥0∞) * ulim 𝒰 fun k => ∫⁻ x, f x ∂(μ k)).toNNReal := by
      rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
    rw [t]
    congr 1
    refine ulim_eq 𝒰 ((ENNReal.Tendsto.const_mul (ulim_t 𝒰 _) (Or.inr ENNReal.coe_ne_top)).congr fun k => ?_)
    rw [← lintegral_const_mul (f := fun x => (f x : ℝ≥0∞)) _ (measurable_coe_nnreal_ennreal.comp f.continuous.measurable)]
    exact lintegral_congr fun x => (ENNReal.coe_mul _ _).symm

/-- 定理（重・主） -/
theorem vague (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (h : LocBdd μ) :
    ∃ ν : Measure X, ν.Regular ∧ ∀ f : C_c(X, ℝ≥0), Tendsto (fun k => ∫⁻ x, f x ∂(μ k)) 𝒰 (𝓝 (∫⁻ x, f x ∂ν)) := by
  obtain ⟨ν, h1, h2⟩ := riesz (limF 𝒰 h𝒰 h)
  refine ⟨ν, h1, fun f => ?_⟩
  rw [h2]
  have e : ((limF 𝒰 h𝒰 h f : ℝ≥0) : ℝ≥0∞) = ulim 𝒰 fun k => ∫⁻ x, f x ∂(μ k) := ENNReal.coe_toNNReal (ulim_fin 𝒰 h𝒰 h f)
  rw [e]
  exact ulim_t 𝒰 _

end CFT.Riesz
