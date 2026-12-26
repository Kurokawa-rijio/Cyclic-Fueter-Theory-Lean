/-
  重なりの関数 h（‖h(s)‖ ≤ e^{−k(1−cos s)}）の、窓での積分（VI.8-B の道具）。

  （1）|η| ≤ π/2 なら ‖∫_{−π}^{π}h(η − η′)dη′ − ∫_{−π/2}^{π/2}h‖ ≤ πe^{−k}（`win`）
  （2）|η| ≤ π なら ‖∫_{−π}^{π}h(η − η′)dη′‖ ≤ 3√(5π/k)（`tot`）
  （3）∫_{−π/2}^{π/2}F は実数（`F_real`）
-/
import CFT.Foundations.GaussOverlapInt

namespace CFT.Overlap

open MeasureTheory Set

/-- 重なりの関数の評価（定義） -/
structure Lap (k : ℝ) (h : ℝ → ℂ) : Prop where
  c : Continuous h
  b : ∀ s, ‖h s‖ ≤ Real.exp (-(k * (1 - Real.cos s)))

variable {k : ℝ} {h : ℝ → ℂ}

theorem Lap.tail (H : Lap k h) (hk : 0 ≤ k) {s : ℝ} (h1 : Real.cos s ≤ 0) : ‖h s‖ ≤ Real.exp (-k) := by
  refine (H.b s).trans (Real.exp_le_exp.2 ?_)
  nlinarith

/-- 定理（中・主）：窓の積分 -/
theorem Lap.win (H : Lap k h) (hk : 0 ≤ k) {η : ℝ} (hη : |η| ≤ Real.pi / 2) :
    ‖(∫ η' in (-Real.pi)..Real.pi, h (η - η')) - ∫ s in (-(Real.pi / 2))..(Real.pi / 2), h s‖ ≤ Real.pi * Real.exp (-k) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hη
  have hp := Real.pi_pos
  rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]
  have ii : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b => H.c.intervalIntegrable a b
  have e : (∫ s in (η - Real.pi)..(η + Real.pi), h s) - ∫ s in (-(Real.pi / 2))..(Real.pi / 2), h s
      = (∫ s in (η - Real.pi)..(-(Real.pi / 2)), h s) + ∫ s in (Real.pi / 2)..(η + Real.pi), h s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii (η - Real.pi) (-(Real.pi / 2))) (ii (-(Real.pi / 2)) (η + Real.pi)),
      ← intervalIntegral.integral_add_adjacent_intervals (ii (-(Real.pi / 2)) (Real.pi / 2)) (ii (Real.pi / 2) (η + Real.pi))]
    ring
  rw [e]
  have b1 : ‖∫ s in (η - Real.pi)..(-(Real.pi / 2)), h s‖ ≤ Real.exp (-k) * |(-(Real.pi / 2)) - (η - Real.pi)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => H.tail hk ?_
    rw [uIoc_of_le (by linarith)] at hs
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.2]) (by linarith [hs.1])
  have b2 : ‖∫ s in (Real.pi / 2)..(η + Real.pi), h s‖ ≤ Real.exp (-k) * |(η + Real.pi) - Real.pi / 2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => H.tail hk ?_
    rw [uIoc_of_le (by linarith)] at hs
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2])
  rw [abs_of_nonneg (by linarith)] at b1 b2
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

/-- 補題（中）：|s| ≤ π で s²/5 ≤ 1 − cos s -/
theorem cos_quad {s : ℝ} (hs : |s| ≤ Real.pi) : s ^ 2 / 5 ≤ 1 - Real.cos s := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi → t ^ 2 / 5 ≤ 1 - Real.cos t := fun t h0 h1 => by
    have hp := Real.pi_pos
    have hp2 := Real.pi_lt_d2
    have k := Real.mul_le_sin (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ Real.pi / 2)
    have e : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_sq' (t / 2)
      have h3 := Real.cos_two_mul (t / 2)
      rw [mul_div_cancel₀ t (two_ne_zero)] at h3
      linarith
    have p : t * (32 / 100) ≤ 2 / Real.pi * (t / 2) * 1.01 := by
      have : 1 / 3.15 ≤ 1 / Real.pi := one_div_le_one_div_of_le hp hp2.le
      have h4 := mul_le_mul_of_nonneg_left this h0
      have h5 : 2 / Real.pi * (t / 2) = t * (1 / Real.pi) := by field_simp; ring
      rw [h5]
      norm_num at h4 ⊢
      linarith
    have q := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / Real.pi * (t / 2)) k 2
    have r := pow_le_pow_left₀ (by positivity : 0 ≤ t * (32 / 100)) p 2
    rw [e]
    nlinarith [sq_nonneg t]
  have := key |s| (abs_nonneg s) hs
  rwa [Real.cos_abs, sq_abs] at this

/-- 補題（中）：|s| ≤ 2π での、三つの Gauss 関数による評価 -/
theorem Lap.three (H : Lap k h) (hk : 0 ≤ k) {s : ℝ} (hs : |s| ≤ 2 * Real.pi) :
    ‖h s‖ ≤ Real.exp (-(k / 5) * s ^ 2) + Real.exp (-(k / 5) * (s - 2 * Real.pi) ^ 2) + Real.exp (-(k / 5) * (s + 2 * Real.pi) ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hp := Real.pi_pos
  have key : ∀ t : ℝ, |t| ≤ Real.pi → Real.cos t = Real.cos s → ‖h s‖ ≤ Real.exp (-(k / 5) * t ^ 2) := fun t ht hc => by
    refine (H.b s).trans (Real.exp_le_exp.2 ?_)
    rw [← hc]
    have := mul_le_mul_of_nonneg_left (cos_quad ht) hk
    linarith
  have p1 := Real.exp_pos (-(k / 5) * s ^ 2)
  have p2 := Real.exp_pos (-(k / 5) * (s - 2 * Real.pi) ^ 2)
  have p3 := Real.exp_pos (-(k / 5) * (s + 2 * Real.pi) ^ 2)
  rcases le_total |s| Real.pi with h | h
  · linarith [key s h rfl]
  · rcases le_total 0 s with h0 | h0
    · rw [abs_of_nonneg h0] at h
      linarith [key (s - 2 * Real.pi) (abs_le.2 ⟨by linarith, by linarith⟩) (Real.cos_sub_two_pi s)]
    · rw [abs_of_nonpos h0] at h
      linarith [key (s + 2 * Real.pi) (abs_le.2 ⟨by linarith, by linarith⟩) (Real.cos_add_two_pi s)]

/-- 定理（中・主）：全体の評価 -/
theorem Lap.tot (H : Lap k h) (hk : 0 < k) {η : ℝ} (hη : |η| ≤ Real.pi) :
    ‖∫ η' in Ioc (-Real.pi) Real.pi, h (η - η')‖ ≤ 3 * √(5 * Real.pi / k) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hη
  have hb : 0 < k / 5 := by positivity
  have g : ∀ a : ℝ, Integrable fun x : ℝ => Real.exp (-(k / 5) * (a - x) ^ 2) := fun a => (integrable_exp_neg_mul_sq hb).comp_sub_left a
  have v : ∀ a : ℝ, ∫ x : ℝ, Real.exp (-(k / 5) * (a - x) ^ 2) = √(5 * Real.pi / k) := fun a => by
    rw [integral_sub_left_eq_self (fun x : ℝ => Real.exp (-(k / 5) * x ^ 2)), integral_gaussian]
    congr 1
    field_simp
    ring
  have iG : Integrable fun x : ℝ => Real.exp (-(k / 5) * (η - x) ^ 2) + Real.exp (-(k / 5) * (η - 2 * Real.pi - x) ^ 2) + Real.exp (-(k / 5) * (η + 2 * Real.pi - x) ^ 2) :=
    ((g η).add (g (η - 2 * Real.pi))).add (g (η + 2 * Real.pi))
  have g0 : ∀ x : ℝ, 0 ≤ Real.exp (-(k / 5) * (η - x) ^ 2) + Real.exp (-(k / 5) * (η - 2 * Real.pi - x) ^ 2) + Real.exp (-(k / 5) * (η + 2 * Real.pi - x) ^ 2) := fun x => by positivity
  refine (norm_integral_le_of_norm_le iG.integrableOn (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)).trans ?_
  · have := H.three hk.le (s := η - x) (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    refine this.trans (le_of_eq ?_)
    rw [sub_right_comm η x, show η - x + 2 * Real.pi = η + 2 * Real.pi - x by ring]
  · refine (setIntegral_le_integral iG (Filter.Eventually.of_forall g0)).trans (le_of_eq ?_)
    have i12 : Integrable fun x : ℝ => Real.exp (-(k / 5) * (η - x) ^ 2) + Real.exp (-(k / 5) * (η - 2 * Real.pi - x) ^ 2) := (g η).add (g (η - 2 * Real.pi))
    rw [integral_add i12 (g _), integral_add (g _) (g _), v, v, v]
    ring

/-- 定理（中）：F の窓の積分は実数 -/
theorem F_real (k δ : ℝ) : (starRingEnd ℂ) (∫ s in (-(Real.pi / 2))..(Real.pi / 2), F k δ s) = ∫ s in (-(Real.pi / 2))..(Real.pi / 2), F k δ s := by
  have e : ∀ s : ℝ, (starRingEnd ℂ) (F k δ s) = F k δ (-s) := fun s => by
    unfold F
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, map_sub, map_one, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj, map_neg]
    push_cast
    ring_nf
  have h1 : (starRingEnd ℂ) (∫ s in (-(Real.pi / 2))..(Real.pi / 2), F k δ s) = ∫ s in (-(Real.pi / 2))..(Real.pi / 2), (starRingEnd ℂ) (F k δ s) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact integral_conj.symm
  rw [h1]
  simp only [e]
  rw [intervalIntegral.integral_comp_neg, neg_neg]

end CFT.Overlap
