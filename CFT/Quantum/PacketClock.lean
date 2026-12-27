/-
  VI.8-C：x を時計として読むと、f は古典の軌道の値をとる。

  枝 σ（σ = 1 は x が減る枝、σ = −1 は増える枝）での条件つき期待値 cond σ = br σ χ g / br σ χ 1 について（`clock_reading`）：
  0 < x_* < R、σ = ±1、有界で Lipschitz 連続な g、δ > 0 に対し、窓 χ の台が x_* の十分近くにあれば、ε → 0 で
  |cond σ − g(f(η_*))| < δ。η_* は枝 σ の上で x(η_*) = x_* となる時刻。
-/
import CFT.Quantum.PacketBranch

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy
open scoped Interval

variable {R B : ℝ} {c P : ℝ → ℝ} {χ g : ℝ → ℝ}

/-- 条件つき期待値（定義） -/
noncomputable def cond (σ ε R : ℝ) (χ g : ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) : ℝ := br σ ε R χ g Ψ / br σ ε R χ (fun _ => 1) Ψ

/-- 補題（中）：窓の重みは正 -/
theorem win_pos (hR : 0 < R) (hw : Win R χ) (h0 : ∃ x, χ x ≠ 0) : 0 < ∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * 1 := by
  obtain ⟨x, hx⟩ := h0
  have hs : x ∈ Ioo 0 R := hw.sub (subset_tsupport _ hx)
  have cχ := hw.c1.continuous
  have e : R * Real.cos (Real.arccos (x / R)) = x := by
    rw [Real.cos_arccos (by have : 0 ≤ x / R := div_nonneg hs.1.le hR.le
                            linarith) ((div_le_one hR).2 hs.2.le), mul_div_cancel₀ _ hR.ne']
  have a0 : 0 < Real.arccos (x / R) := Real.arccos_pos.2 ((div_lt_one hR).2 hs.2)
  have a1 : Real.arccos (x / R) < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 (div_pos hs.1 hR)
  refine intervalIntegral.integral_pos (by positivity) (by fun_prop : Continuous fun η => χ (R * Real.cos η) * 1).continuousOn (fun η _ => by rw [mul_one]; exact hw.nn _)
    ⟨Real.arccos (x / R), ⟨a0.le, a1.le⟩, ?_⟩
  show 0 < χ (R * Real.cos (Real.arccos (x / R))) * 1
  rw [e, mul_one]
  exact lt_of_le_of_ne (hw.nn x) (Ne.symm hx)

/-- 定理（重・主）：条件つき期待値の極限 -/
theorem cond_limit (hR : 0 < R) (ho : Orb R B c P) {Ψ : ℝ → ℝ × ℝ → ℂ} (h : ∀ ε, 0 < ε → ε ≤ e1 R B → IsPkt ε R B c P (Ψ ε)) (hw : Win R χ) (h0 : ∃ x, χ x ≠ 0)
    (hg : BL g) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun ε => cond σ ε R χ g (Ψ ε)) (𝓝[>] 0)
      (𝓝 ((∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c (-(σ * η)))) / ∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * 1)) :=
  (br_limit hR ho h hw hg hσ).div (br_limit hR ho h hw BL.one hσ) (win_pos hR hw h0).ne'

/-- 補題（中）：窓を縮めると、平均は一点の値に近づく -/
theorem avg_near (hR : 0 < R) (cc : Continuous c) (hg : BL g) {x0 : ℝ} (hx : x0 ∈ Ioo 0 R) (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w, 0 < w ∧ ∀ χ, Win R χ → (∃ x, χ x ≠ 0) → (∀ x, χ x ≠ 0 → |x - x0| < w) →
      |(∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c (-(σ * η)))) / (∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * 1)
        - g (c (-(σ * Real.arccos (x0 / R))))| ≤ δ := by
  have cg := hg.cont
  have pp := Real.pi_pos
  set H : ℝ → ℝ := fun x => g (c (-(σ * Real.arccos (x / R)))) with hH
  have cH : Continuous H := by
    have := Real.continuous_arccos
    exact cg.comp (cc.comp ((continuous_const.mul (this.comp (continuous_id.div_const R))).neg))
  obtain ⟨w, w0, hw⟩ := Metric.continuousAt_iff.1 (cH.continuousAt (x := x0)) δ hδ
  refine ⟨w, w0, fun χ hχ h0 hs => ?_⟩
  have cχ := hχ.c1.continuous
  have pos := win_pos hR hχ h0
  set D := ∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * 1
  have c1 : Continuous fun η => χ (R * Real.cos η) * g (c (-(σ * η))) := by fun_prop
  have c2 : Continuous fun η => χ (R * Real.cos η) * 1 := by fun_prop
  have e : (∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c (-(σ * η)))) / D - H x0
      = (∫ η in (0 : ℝ)..(Real.pi / 2), (χ (R * Real.cos η) * g (c (-(σ * η))) - H x0 * (χ (R * Real.cos η) * 1))) / D := by
    rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) ((continuous_const.mul c2).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    show _ = (_ - H x0 * D) / D
    rw [sub_div, mul_div_cancel_right₀ _ pos.ne']
  show |_ / D - H x0| ≤ δ
  rw [e, abs_div, _root_.abs_of_pos pos, div_le_iff₀ pos]
  have b : ∀ η ∈ Ioc 0 (Real.pi / 2), ‖χ (R * Real.cos η) * g (c (-(σ * η))) - H x0 * (χ (R * Real.cos η) * 1)‖ ≤ δ * (χ (R * Real.cos η) * 1) := fun η hη => by
    have v : H (R * Real.cos η) = g (c (-(σ * η))) := by
      simp only [hH]
      rw [mul_div_cancel_left₀ _ hR.ne', Real.arccos_cos hη.1.le (by linarith [hη.2])]
    rw [← v, show χ (R * Real.cos η) * H (R * Real.cos η) - H x0 * (χ (R * Real.cos η) * 1) = χ (R * Real.cos η) * (H (R * Real.cos η) - H x0) by ring,
      Real.norm_eq_abs, abs_mul, _root_.abs_of_nonneg (hχ.nn _), mul_one, mul_comm δ]
    by_cases hz : χ (R * Real.cos η) = 0
    · rw [hz, zero_mul, zero_mul]
    · have := hw (x := R * Real.cos η) (by rw [Real.dist_eq]; exact hs _ hz)
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_left this.le (hχ.nn _)
  have b' : ∀ᵐ η ∂volume.restrict (Ι (0 : ℝ) (Real.pi / 2)), ‖χ (R * Real.cos η) * g (c (-(σ * η))) - H x0 * (χ (R * Real.cos η) * 1)‖ ≤ δ * (χ (R * Real.cos η) * 1) := by
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun η hη => b η ?_)
    rwa [uIoc_of_le (by linarith : (0 : ℝ) ≤ Real.pi / 2)] at hη
  have f := intervalIntegral.norm_integral_le_of_norm_le b' ((continuous_const.mul c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, _root_.abs_of_nonneg (mul_nonneg hδ.le pos.le), Real.norm_eq_abs] at f
  exact f

/-- 定理（重・主）：時計の読み -/
theorem clock_reading (hR : 0 < R) (ho : Orb R B c P) {Ψ : ℝ → ℝ × ℝ → ℂ} (h : ∀ ε, 0 < ε → ε ≤ e1 R B → IsPkt ε R B c P (Ψ ε)) (hg : BL g)
    {x0 : ℝ} (hx : x0 ∈ Ioo 0 R) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w, 0 < w ∧ ∀ χ, Win R χ → (∃ x, χ x ≠ 0) → (∀ x, χ x ≠ 0 → |x - x0| < w) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), |cond σ ε R χ g (Ψ ε) - g (c (-(σ * Real.arccos (x0 / R))))| < δ := by
  obtain ⟨w, w0, hw⟩ := avg_near hR ho.cont.1 hg hx σ (by positivity : 0 < δ / 2)
  refine ⟨w, w0, fun χ hχ h0 hs => ?_⟩
  have a := hw χ hχ h0 hs
  filter_upwards [Metric.tendsto_nhds.1 (cond_limit hR ho h hχ h0 hg hσ) (δ / 2) (by positivity)] with ε hε
  rw [Real.dist_eq] at hε
  exact (_root_.abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le hε a).trans_eq (add_halves δ))

end CFT.WavePacket

