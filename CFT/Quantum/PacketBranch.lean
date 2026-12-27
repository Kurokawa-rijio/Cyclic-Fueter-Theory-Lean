/-
  時計 x の窓と、σ = 1 は x が減る枝、σ = −1 は増える枝の二つの枝（VI.8-C の道具）。

  窓 χ（C¹ 級、≥ 0、台は 0 < x < R の中のコンパクト集合）と f の関数 g（有界、Lipschitz 連続）について
    br σ = ½(∫χg|Ψ|² + σ∫χg·Im(conjΨ·ε∂_xΨ)/√(R² − x²)) → ∫_0^{π/2}χ(R cos η)g(c(−ση))dη（σ = ±1、`br_limit`）
  古典の軌道では |P_x| = √(R² − x²) なので、σ は P_x の符号、つまり枝を選ぶ。
-/
import CFT.Quantum.PacketClockLimit

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Topology CFT.ModEnergy

variable {ε R B : ℝ} {c P : ℝ → ℝ} {χ g : ℝ → ℝ}

/-- 時計の窓（定義） -/
structure Win (R : ℝ) (χ : ℝ → ℝ) : Prop where
  c1 : ContDiff ℝ 1 χ
  cpt : HasCompactSupport χ
  sub : tsupport χ ⊆ Ioo 0 R
  nn : ∀ x, 0 ≤ χ x

/-- 有界で Lipschitz 連続な f の関数（定義） -/
def BL (g : ℝ → ℝ) : Prop := ∃ M L : ℝ, 0 ≤ L ∧ (∀ f, |g f| ≤ M) ∧ ∀ f f', |g f - g f'| ≤ L * |f - f'|

theorem BL.cont (h : BL g) : Continuous g := by
  obtain ⟨M, L, L0, -, h⟩ := h
  exact (LipschitzWith.of_dist_le_mul (K := ⟨L, L0⟩) fun x y => by rw [Real.dist_eq, Real.dist_eq]; exact h x y).continuous

theorem BL.one : BL fun _ => 1 := ⟨1, 0, le_rfl, fun _ => by rw [_root_.abs_one], fun _ _ => by rw [sub_self, abs_zero, zero_mul]⟩

/-- 補題（中）：積は `Pos` -/
theorem pos_prod (c1 : ContDiff ℝ 1 χ) (cpt : HasCompactSupport χ) (hg : BL g) : ∃ M L : ℝ, Pos M L fun q => χ q.1 * g q.2 := by
  have cg := hg.cont
  have cχ := c1.continuous
  obtain ⟨Mg, Lg, Lg0, bg, lg⟩ := hg
  obtain ⟨Mx, bx⟩ := cpt.exists_bound_of_continuous cχ
  obtain ⟨Lx, lx⟩ := c1.lipschitzWith_of_hasCompactSupport cpt le_rfl
  have Mg0 : 0 ≤ Mg := (abs_nonneg _).trans (bg 0)
  have Mx0 : 0 ≤ Mx := (norm_nonneg _).trans (bx 0)
  refine ⟨Mx * Mg, Mg * Lx + Mx * Lg, by positivity, by fun_prop, fun q => ?_, fun q q' => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (bx q.1) (bg q.2) (abs_nonneg _) Mx0
  · have l1 := lx.dist_le_mul q.1 q'.1
    rw [Real.dist_eq, Real.dist_eq] at l1
    have e : χ q.1 * g q.2 - χ q'.1 * g q'.2 = g q.2 * (χ q.1 - χ q'.1) + χ q'.1 * (g q.2 - g q'.2) := by ring
    show |χ q.1 * g q.2 - χ q'.1 * g q'.2| ≤ _
    rw [e]
    refine (_root_.abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul (bg q.2) l1 (abs_nonneg _) Mg0
    have t2 : |χ q'.1| * |g q.2 - g q'.2| ≤ Mx * (Lg * |q.2 - q'.2|) := mul_le_mul (bx q'.1) (lg q.2 q'.2) (abs_nonneg _) Mx0
    have t3 : 0 ≤ Mg * Lx * |q.2 - q'.2| := by positivity
    have t4 : 0 ≤ Mx * Lg * |q.1 - q'.1| := by positivity
    linarith

/-- 窓を √(R² − x²) で割ったもの（定義） -/
noncomputable def dv (R : ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℝ := χ x / √(R ^ 2 - x ^ 2)

theorem dv_c1 (h : Win R χ) : ContDiff ℝ 1 (dv R χ) ∧ HasCompactSupport (dv R χ) := by
  have s : Function.support (dv R χ) ⊆ Function.support χ := fun x hx h0 => hx (by unfold dv; rw [h0, zero_div])
  have ts : tsupport (dv R χ) ⊆ tsupport χ := closure_mono s
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, h.cpt.mono s⟩
  by_cases hx : x ∈ tsupport (dv R χ)
  swap
  · exact contDiffAt_const.congr_of_eventuallyEq (not_mem_tsupport_iff_eventuallyEq.1 hx)
  obtain ⟨h0, h1⟩ := h.sub (ts hx)
  have p : 0 < R ^ 2 - x ^ 2 := by nlinarith
  exact h.c1.contDiffAt.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt p.ne') (Real.sqrt_pos.2 p).ne'

theorem Win.zero (h : Win R χ) {x : ℝ} (hx : x ≤ 0) : χ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => absurd (h.sub hh).1 (not_lt.2 hx)

/-- 枝ごとの重み（定義） -/
noncomputable def br (σ ε R : ℝ) (χ g : ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) : ℝ :=
  ((∫ q : ℝ × ℝ, χ q.1 * g q.2 * ‖Ψ q‖ ^ 2)
    + σ * ∫ q : ℝ × ℝ, χ q.1 / √(R ^ 2 - q.1 ^ 2) * g q.2 * ((starRingEnd ℂ) (Ψ q) * (ε * deriv (fun x => Ψ (x, q.2)) q.1)).im) / 2

theorem lim_u (C : ℝ) : Tendsto (fun ε : ℝ => C * √(√ε)) (𝓝[>] 0) (𝓝 0) := by
  have := (by fun_prop : Continuous fun ε : ℝ => C * √(√ε)).tendsto' 0 0 (by simp)
  exact this.mono_left nhdsWithin_le_nhds

/-- 補題（中）：軌道の上での値 -/
theorem half_vals (hR : 0 < R) (cc : Continuous c) (hw : Win R χ) (hg : BL g) :
    (∫ η in (-(Real.pi / 2))..(Real.pi / 2), χ (R * Real.cos η) * g (c η))
      = (∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c (-η))) + ∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c η) ∧
    (∫ η in (-(Real.pi / 2))..(Real.pi / 2), dv R χ (R * Real.cos η) * g (c η) * -(R * Real.sin η))
      = (∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c (-η))) - ∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c η) := by
  have pp := Real.pi_pos
  have cg := hg.cont
  have cχ := hw.c1.continuous
  have cd := (dv_c1 hw).1.continuous
  have ii : ∀ {F : ℝ → ℝ}, Continuous F → ∀ a b : ℝ, IntervalIntegrable F volume a b := fun h a b => h.intervalIntegrable a b
  have c1 : Continuous fun η => χ (R * Real.cos η) * g (c η) := by fun_prop
  have c2 : Continuous fun η => dv R χ (R * Real.cos η) * g (c η) * -(R * Real.sin η) := by fun_prop
  have rt : ∀ η ∈ Ioc 0 (Real.pi / 2), dv R χ (R * Real.cos η) * (R * Real.sin η) = χ (R * Real.cos η) := fun η hη => by
    have s0 : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [hη.2])
    have : R ^ 2 - (R * Real.cos η) ^ 2 = (R * Real.sin η) ^ 2 := by linear_combination (-(R ^ 2)) * Real.sin_sq_add_cos_sq η
    unfold dv
    rw [this, Real.sqrt_sq (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have neg : ∀ F : ℝ → ℝ, ∫ η in (-(Real.pi / 2))..0, F η = ∫ η in (0 : ℝ)..(Real.pi / 2), F (-η) := fun F => by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (ii c1 (-(Real.pi / 2)) 0) (ii c1 0 (Real.pi / 2)), neg]
    simp only [Real.cos_neg]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (ii c2 (-(Real.pi / 2)) 0) (ii c2 0 (Real.pi / 2)), neg, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun η hη => ?_)
      rw [uIoc_of_le (by linarith)] at hη
      rw [Real.cos_neg, Real.sin_neg, ← rt η hη]
      ring
    · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun η hη => ?_)
      rw [uIoc_of_le (by linarith)] at hη
      rw [← rt η hη]
      ring

/-- 定理（重・主）：枝ごとの重みの極限 -/
theorem br_limit (hR : 0 < R) (ho : Orb R B c P) {Ψ : ℝ → ℝ × ℝ → ℂ} (h : ∀ ε, 0 < ε → ε ≤ e1 R B → IsPkt ε R B c P (Ψ ε)) (hw : Win R χ) (hg : BL g)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun ε => br σ ε R χ g (Ψ ε)) (𝓝[>] 0) (𝓝 (∫ η in (0 : ℝ)..(Real.pi / 2), χ (R * Real.cos η) * g (c (-(σ * η))))) := by
  obtain ⟨d1, d2⟩ := dv_c1 hw
  obtain ⟨M1, L1, p1⟩ := pos_prod hw.c1 hw.cpt hg
  obtain ⟨M2, L2, p2⟩ := pos_prod d1 d2 hg
  have z1 : ∀ q : ℝ × ℝ, q.1 ≤ 0 → (fun q : ℝ × ℝ => χ q.1 * g q.2) q = 0 := fun q hq => by simp only [hw.zero hq, zero_mul]
  have z2 : ∀ q : ℝ × ℝ, q.1 ≤ 0 → (fun q : ℝ × ℝ => dv R χ q.1 * g q.2) q = 0 := fun q hq => by simp only [dv, hw.zero hq, zero_div, zero_mul]
  have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ e1 R B ∧ 2 * ε ≤ (R / 2) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsWithin_Ioi (left_mem_Ico.2 (e1_pos hR B)), Ioc_mem_nhdsWithin_Ioi (left_mem_Ico.2 (by positivity : 0 < (R / 2) ^ 2 / 2))] with ε a b c
    exact ⟨a, b.2, by linarith [c.2]⟩
  have t1 : Tendsto (fun ε => ∫ q : ℝ × ℝ, χ q.1 * g q.2 * ‖Ψ ε q‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ η in (-(Real.pi / 2))..(Real.pi / 2), χ (R * Real.cos η) * g (c η))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (lim_u (Co R (Dd1 L1 B) (M1 * 1) (4 * M1 ^ 2 / R ^ 4) / k0 R B))
    filter_upwards [near] with ε ⟨a, b, _⟩
    exact dens_est a hR b ho (h ε a b) p1 z1
  have t2 : Tendsto (fun ε => ∫ q : ℝ × ℝ, dv R χ q.1 * g q.2 * ((starRingEnd ℂ) (Ψ ε q) * (ε * deriv (fun x => Ψ ε (x, q.2)) q.1)).im) (𝓝[>] 0)
      (𝓝 (∫ η in (-(Real.pi / 2))..(Real.pi / 2), dv R χ (R * Real.cos η) * g (c η) * -(R * Real.sin η))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (lim_u (Co R (Dd2 R M2 L2 B) (M2 * R) (128 * M2 ^ 2 / R ^ 2) / k0 R B))
    filter_upwards [near] with ε ⟨a, b, d⟩
    exact cur_est' a hR b d ho (h ε a b) p2 z2
  obtain ⟨v1, v2⟩ := half_vals hR ho.cont.1 hw hg
  rw [v1] at t1
  rw [v2] at t2
  have t := (t1.add (t2.const_mul σ)).div_const 2
  refine (tendsto_congr fun ε => ?_).1 (le_trans t (le_of_eq (congrArg 𝓝 ?_)))
  · rfl
  · rcases hσ with rfl | rfl
    · simp only [one_mul]; ring
    · simp only [neg_mul, one_mul, neg_neg]; ring

end CFT.WavePacket
