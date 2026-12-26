/-
  厳密な解の、半直線の部分の方程式（VI.8-B の道具）。

  ρ(x) = ∫_0^∞ a(−re^τ; x)e^{−ντ}dτ。2 回微分できる（`ra_deriv`・`ra1_deriv`）。
-/
import CFT.Quantum.CoherentRay

namespace CFT.Coherent

open Complex MeasureTheory Set Filter Topology

variable {ε r ν : ℝ}

/-- 半直線の部分とその微分（定義） -/
noncomputable def ra (ε r ν x : ℝ) : ℂ := ∫ τ in Ioi (0 : ℝ), 1 * ck ε (rz r τ) x * rw' ν τ
noncomputable def ra1 (ε r ν x : ℝ) : ℂ := ∫ τ in Ioi (0 : ℝ), (2 * rz r τ - x) / (ε : ℂ) * ck ε (rz r τ) x * rw' ν τ
noncomputable def ra2 (ε r ν x : ℝ) : ℂ := ∫ τ in Ioi (0 : ℝ), (((2 * rz r τ - x) / (ε : ℂ)) ^ 2 - 1 / ε) * ck ε (rz r τ) x * rw' ν τ

attribute [local irreducible] ck rw' rz

theorem ck_ray_cont (ε r x : ℝ) : Continuous fun τ : ℝ => ck ε (rz r τ) x := by
  have h : Continuous fun τ : ℝ => (rz r τ, x) := (rz_cont r).prod_mk continuous_const
  exact (ck_cont ε).comp h

theorem lin_ray_cont (ε r x : ℝ) : Continuous fun τ : ℝ => (2 * rz r τ - x) / (ε : ℂ) :=
  ((continuous_const.mul (rz_cont r)).sub continuous_const).div_const _

theorem c_ray0 (ε r ν x : ℝ) : Continuous fun τ : ℝ => 1 * ck ε (rz r τ) x * rw' ν τ :=
  (continuous_const.mul (ck_ray_cont ε r x)).mul (rw_cont ν)
theorem c_ray1 (ε r ν x : ℝ) : Continuous fun τ : ℝ => (2 * rz r τ - x) / (ε : ℂ) * ck ε (rz r τ) x * rw' ν τ :=
  ((lin_ray_cont ε r x).mul (ck_ray_cont ε r x)).mul (rw_cont ν)
theorem c_ray2 (ε r ν x : ℝ) : Continuous fun τ : ℝ => (((2 * rz r τ - x) / (ε : ℂ)) ^ 2 - 1 / ε) * ck ε (rz r τ) x * rw' ν τ :=
  ((((lin_ray_cont ε r x).pow 2).sub continuous_const).mul (ck_ray_cont ε r x)).mul (rw_cont ν)

theorem exp_int (K : ℝ) : IntegrableOn (fun τ : ℝ => K * Real.exp (-τ)) (Ioi 0) := by
  have h := exp_neg_integrableOn_Ioi (0 : ℝ) one_pos
  simp only [neg_mul, one_mul] at h
  exact h.const_mul K

/-- 補題（中）：半直線の上の積分と x の微分の交換 -/
theorem ray_param {F F' : ℝ → ℝ → ℂ} (hd : ∀ x τ, HasDerivAt (fun x => F x τ) (F' x τ) x) (c0 : ∀ x, Continuous (F x)) (c1 : ∀ x, Continuous (F' x))
    (x : ℝ) {K : ℝ} (h0 : ∀ τ, 0 ≤ τ → ‖F x τ‖ ≤ K * Real.exp (-τ)) (h1 : ∀ τ y, 0 ≤ τ → |y| ≤ |x| + 1 → ‖F' y τ‖ ≤ K * Real.exp (-τ)) :
    HasDerivAt (fun x => ∫ τ in Ioi (0 : ℝ), F x τ) (∫ τ in Ioi (0 : ℝ), F' x τ) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (μ := volume.restrict (Ioi 0)) (bound := fun τ => K * Real.exp (-τ)) one_pos
    (Eventually.of_forall fun y => (c0 y).aestronglyMeasurable) ?_ (c1 x).aestronglyMeasurable ?_ (exp_int K)
    (Eventually.of_forall fun τ y _ => hd y τ)).2
  · refine Integrable.mono' (exp_int K) (c0 x).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => h0 τ (le_of_lt hτ))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ y hy => h1 τ y (le_of_lt hτ) ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have := abs_sub_abs_le_abs_sub y x
    linarith

theorem ra_deriv (hε : 0 < ε) (hr : 0 < r) (x : ℝ) : HasDerivAt (ra ε r ν) (ra1 ε r ν x) x := by
  obtain ⟨M, hM, h⟩ := coef_norm hε hr (|x| + 1)
  obtain ⟨K, -, hK⟩ := ray_dom hε hr ν (|x| + 1) M hM
  refine ray_param (F := fun x τ => 1 * ck ε (rz r τ) x * rw' ν τ) (F' := fun x τ => (2 * rz r τ - x) / (ε : ℂ) * ck ε (rz r τ) x * rw' ν τ)
    (fun y τ => ?_) (c_ray0 ε r ν) (c_ray1 ε r ν) x (K := K)
    (fun τ hτ => hK _ τ x hτ (by linarith) (h τ x (by linarith)).1) fun τ y hτ hy => hK _ τ y hτ hy (h τ y hy).2.1
  have := ((ck_deriv hε.ne' (rz r τ) y).const_mul 1).mul_const (rw' ν τ)
  rw [one_mul] at this
  exact this

theorem ra1_deriv (hε : 0 < ε) (hr : 0 < r) (x : ℝ) : HasDerivAt (ra1 ε r ν) (ra2 ε r ν x) x := by
  obtain ⟨M, hM, h⟩ := coef_norm hε hr (|x| + 1)
  obtain ⟨K, -, hK⟩ := ray_dom hε hr ν (|x| + 1) M hM
  refine ray_param (F := fun x τ => (2 * rz r τ - x) / (ε : ℂ) * ck ε (rz r τ) x * rw' ν τ)
    (F' := fun x τ => (((2 * rz r τ - x) / (ε : ℂ)) ^ 2 - 1 / ε) * ck ε (rz r τ) x * rw' ν τ)
    (fun y τ => ?_) (c_ray1 ε r ν) (c_ray2 ε r ν) x (K := K)
    (fun τ hτ => hK _ τ x hτ (by linarith) (h τ x (by linarith)).2.1) fun τ y hτ hy => hK _ τ y hτ hy (h τ y hy).2.2
  exact (ck1_deriv hε.ne' (rz r τ) y).mul_const (rw' ν τ)

theorem ray_int (hε : 0 < ε) (hr : 0 < r) (ν x : ℝ) : IntegrableOn (fun τ => 1 * ck ε (rz r τ) x * rw' ν τ) (Ioi 0) ∧
    IntegrableOn (fun τ => (((2 * rz r τ - x) / (ε : ℂ)) ^ 2 - 1 / ε) * ck ε (rz r τ) x * rw' ν τ) (Ioi 0) ∧
    Tendsto (fun τ => ck ε (rz r τ) x * rw' ν τ) atTop (𝓝 0) := by
  obtain ⟨M, hM, h⟩ := coef_norm hε hr |x|
  obtain ⟨K, -, hK⟩ := ray_dom hε hr ν |x| M hM
  refine ⟨?_, ?_, ?_⟩
  · refine Integrable.mono' (exp_int K) (c_ray0 ε r ν x).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => hK _ τ x (le_of_lt hτ) le_rfl (h τ x le_rfl).1)
  · refine Integrable.mono' (exp_int K) (c_ray2 ε r ν x).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ => hK _ τ x (le_of_lt hτ) le_rfl (h τ x le_rfl).2.2)
  · refine squeeze_zero_norm' (a := fun τ => K * Real.exp (-τ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with τ hτ
      have := hK 1 τ x hτ le_rfl (h τ x le_rfl).1
      rwa [one_mul] at this
    · have := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
      rwa [mul_zero] at this

end CFT.Coherent
