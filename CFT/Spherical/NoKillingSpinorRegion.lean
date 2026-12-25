import CFT.Spherical.NoKillingSpinorAssembly
import CFT.Foundations.HypothesisType

/-!
# 帽子の Killing スピノルの不存在：曲率の微分を領域の中だけで仮定する

`no_killing_spinor_local`・`no_killing_spinor_cap_assembly` は、曲率の不変量 K = 24ℓ⁴/a⁸ がすべての (η, χ) で
微分できると仮定する。K は η → π/2 で発散するので、この仮定は Killing の条件がなくても矛盾する
（`old_hypotheses_inconsistent`）。ここでは微分を領域 0 < η < π/2、0 < χ < π/2 − η の中だけで仮定する。
-/

open Real Set Filter Topology

namespace CFT.NoKillingSpinorRegion

/-- 定理（中）：旧い仮定（Killing の条件を除く）は矛盾する。K(η, 0) = 24ℓ⁴/(ℓ cos η)⁸ となり、η = π/2 で連続でない -/
theorem old_hypotheses_inconsistent (l : ℝ) (hl : 0 < l) (a : ℝ → ℝ)
    (ha : ∀ η ∈ Ico 0 (π / 2), a η = l * cos η) (Kr : ℝ → ℝ → ℝ)
    (hKr : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η), Kr η χ = 24 * l ^ 4 * ((a η) ^ 8)⁻¹)
    (dKη dKχ : ℝ → ℝ → ℝ) (hdη : ∀ η χ, HasDerivAt (fun s => Kr s χ) (dKη η χ) η)
    (hdχ : ∀ η χ, HasDerivAt (fun s => Kr η s) (dKχ η χ) χ) : False := by
  have hpi := pi_pos
  have h0 : ∀ η ∈ Ioo 0 (π / 2), Kr η 0 = 24 * l ^ 4 * ((a η) ^ 8)⁻¹ := by
    intro η hη
    have h1 : Tendsto (fun s => Kr η s) (𝓝[>] 0) (𝓝 (Kr η 0)) :=
      ((hdχ η 0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => Kr η s) (𝓝[>] 0) (𝓝 (24 * l ^ 4 * ((a η) ^ 8)⁻¹)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsWithin_Ioi (left_mem_Ico.mpr (sub_pos.mpr hη.2))] with s hs
      exact (hKr η hη s hs).symm
    exact tendsto_nhds_unique h1 h2
  have h3 : Tendsto (fun η => (l * cos η) ^ 8 * Kr η 0) (𝓝[<] (π / 2)) (𝓝 ((l * cos (π / 2)) ^ 8 * Kr (π / 2) 0)) := by
    have hc : ContinuousAt (fun η => (l * cos η) ^ 8 * Kr η 0) (π / 2) :=
      ((continuous_const.mul continuous_cos).pow 8).continuousAt.mul (hdη (π / 2) 0).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun η => (l * cos η) ^ 8 * Kr η 0) (𝓝[<] (π / 2)) (𝓝 (24 * l ^ 4)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsWithin_Iio (right_mem_Ioc.mpr (by positivity : (0 : ℝ) < π / 2))] with η hη
    have hc : l * cos η ≠ 0 := (mul_pos hl (cos_pos_of_mem_Ioo ⟨by linarith [hη.1], hη.2⟩)).ne'
    rw [h0 η hη, ha η ⟨hη.1.le, hη.2⟩, mul_comm (24 * l ^ 4), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 8 hc),
      one_mul]
  have h5 := tendsto_nhds_unique h3 h4
  rw [cos_pi_div_two, mul_zero, zero_pow (by norm_num), zero_mul] at h5
  have : 0 < 24 * l ^ 4 := by positivity
  linarith

/-- 定理（重）：帽子の場の方程式（tt・θθ 成分）と時間対称な初期値のもとで、Killing スピノルは存在しない。
    曲率の不変量 K = 24ℓ⁴/a⁸ とその微分、Killing の条件 K^η ∂_ηK + K^χ ∂_χK = 0 は、
    領域 0 < η < π/2、0 < χ < π/2 − η の中だけで仮定する -/
theorem no_killing_spinor_region (l : ℝ) (hl : 0 < l) (a ad add : ℝ → ℝ)
    (ha : ∀ η ∈ Ico 0 (π / 2), HasDerivAt a (ad η) η)
    (hadd : ∀ η ∈ Ico 0 (π / 2), HasDerivAt ad (add η) η)
    (hane : ∀ η ∈ Ico 0 (π / 2), a η ≠ 0)
    (h00 : ∀ η ∈ Ico 0 (π / 2), ad η ^ 2 + a η ^ 2 = l ^ 2)
    (h22 : ∀ η ∈ Ico 0 (π / 2), 2 * a η * add η - ad η ^ 2 + a η ^ 2 + l ^ 2 = 0)
    (h0 : a 0 = l) (hd0 : ad 0 = 0) (Kr : ℝ → ℝ → ℝ)
    (hKr : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η), Kr η χ = 24 * l ^ 4 * ((a η) ^ 8)⁻¹)
    (Kη Kχ : ℝ → ℝ → ℝ) (ε : ℝ → ℝ → Fin 4 → ℝ × ℝ) (hε : ∀ η χ, ε η χ ≠ 0)
    (hKη : ∀ η χ, Kη η χ = (∑ i, ((ε η χ i).1 ^ 2 + (ε η χ i).2 ^ 2)) / a η)
    (dKη dKχ : ℝ → ℝ → ℝ)
    (hdη : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η), HasDerivAt (fun s => Kr s χ) (dKη η χ) η)
    (hdχ : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η), HasDerivAt (fun s => Kr η s) (dKχ η χ) χ)
    (hKill : ∀ η ∈ Ioo 0 (π / 2), ∀ χ ∈ Ioo 0 (π / 2 - η), Kη η χ * dKη η χ + Kχ η χ * dKχ η χ = 0) :
    False := by
  have had : ∀ η ∈ Ico 0 (π / 2), HasDerivAt ad (-a η) η := by
    intro η hη
    have h := hadd η hη
    rwa [CFT.S5.cap_accel (a η) (ad η) (add η) l (hane η hη) (h00 η hη) (h22 η hη)] at h
  have hcap := CFT.FixGeo.cap_unique_local l a ad ha had h0 hd0
  have hpi := pi_pos
  have h1 : (0 : ℝ) < π / 4 := by positivity
  have h2 : π / 4 < π / 2 := by linarith
  have hχ : π / 8 ∈ Ioo 0 (π / 2 - π / 4) := ⟨by positivity, by linarith⟩
  have hc : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hx : dKχ (π / 4) (π / 8) = 0 := by
    have hev : (fun s => Kr (π / 4) s) =ᶠ[𝓝 (π / 8)] fun _ => 24 * l ^ 4 * ((a (π / 4)) ^ 8)⁻¹ := by
      filter_upwards [Ioo_mem_nhds hχ.1 hχ.2] with s hs
      exact hKr _ ⟨h1, h2⟩ s hs
    exact (hdχ _ ⟨h1, h2⟩ _ hχ).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev)
  have hy : dKη (π / 4) (π / 8) ≠ 0 := by
    have hev : (fun s => Kr s (π / 8)) =ᶠ[𝓝 (π / 4)] fun s => 24 * l ^ 4 * ((l * cos s) ^ 8)⁻¹ := by
      filter_upwards [Ioo_mem_nhds (show π / 8 < π / 4 by linarith) (show π / 4 < 3 * π / 8 by linarith)] with s hs
      have hs1 : s ∈ Ioo 0 (π / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      show Kr s (π / 8) = 24 * l ^ 4 * ((l * cos s) ^ 8)⁻¹
      rw [hKr s hs1 _ ⟨hχ.1, by linarith [hs.2]⟩, hcap s ⟨hs1.1.le, hs1.2⟩]
    rw [(hdη _ ⟨h1, h2⟩ _ hχ).unique
      ((CFT.Z44Cap.kret_hasDeriv l (π / 4) (mul_pos hl hc).ne').congr_of_eventuallyEq hev)]
    exact CFT.Z44Cap.kret_deriv_ne l _ hl h1 h2
  have hK : 0 < Kη (π / 4) (π / 8) := by
    rw [hKη, hcap _ ⟨h1.le, h2⟩]
    exact div_pos (CFT.Z44.killing_time_pos (ε _ _) (hε _ _)) (mul_pos hl hc)
  have h := hKill _ ⟨h1, h2⟩ _ hχ
  rw [hx, mul_zero, add_zero] at h
  exact (mul_ne_zero hK.ne' hy) h

/-- 定理（中）：Killing の条件（14 番目の仮定）だけを外せば、残りの仮定は帽子 a = cos η がみたす -/
theorem region_nonempty : hypExcept% no_killing_spinor_region 14 := by
  have hc : ∀ η ∈ Ico (0 : ℝ) (π / 2), 0 < cos η := fun η h =>
    cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩
  refine ⟨1, one_pos, cos, fun η => -sin η, fun η => -cos η, fun η _ => hasDerivAt_cos η,
    fun η _ => (hasDerivAt_sin η).neg, fun η h => (hc η h).ne',
    fun η _ => by have := sin_sq_add_cos_sq η; beta_reduce; linarith,
    fun η _ => by have := sin_sq_add_cos_sq η; beta_reduce; nlinarith, cos_zero, by simp,
    fun η _ => 24 * 1 ^ 4 * ((1 * cos η) ^ 8)⁻¹, fun η _ χ _ => by simp,
    fun η _ => (∑ i : Fin 4, (((fun _ => (1, 0) : Fin 4 → ℝ × ℝ) i).1 ^ 2 + ((fun _ => (1, 0) : Fin 4 → ℝ × ℝ) i).2 ^ 2)) / cos η,
    fun _ _ => 0, fun _ _ _ => (1, 0), fun _ _ h => ?_, fun _ _ => rfl, _, fun _ _ => 0,
    fun η h χ _ => CFT.Z44Cap.kret_hasDeriv 1 η ?_, fun η _ χ _ => hasDerivAt_const _ _, trivial⟩
  · have := congrFun h 0
    simp at this
  · rw [one_mul]
    exact (hc η ⟨h.1.le, h.2⟩).ne'

end CFT.NoKillingSpinorRegion
