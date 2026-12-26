/-
  二つの波束の積の位置の集中（VI.8-B の道具）。

  ∫((x + εy₁ − x0)² + (f + εy₂ − f0)²)|w(x + εy₁)u(f + εy₂)|² ≤ (K + K′)ε（`pos2`）。
-/
import CFT.Quantum.PacketShiftInt

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex Function

variable {C ε K x0 P : ℝ} {w w1 : ℝ → ℂ} {C' K' f0 P' : ℝ} {u u1 : ℝ → ℂ}

/-- 補題（中）：(x − x0)²|w|² は可積分 -/
theorem Loc.int1 (h : Loc C ε K x0 P w w1) : Integrable fun x => (x - x0) ^ 2 * ‖w x‖ ^ 2 := by
  have cw := h.cont
  refine Integrable.mono' (CFT.ModEnergy.exp_abs_int.const_mul (C ^ 2 * (4 * (1 + |x0|) ^ 2))) (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, _root_.abs_of_nonneg (by positivity)]
  have b := pow_le_pow_left₀ (norm_nonneg _) (h.b0 x) 2
  have e0 := Real.exp_pos (-|x|)
  have k1 := Real.add_one_le_exp (|x| / 2)
  have k2 : (|x| + 2) ^ 2 * Real.exp (-|x|) ≤ 4 := by
    have h1 : (|x| + 2) ^ 2 ≤ (2 * Real.exp (|x| / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (2 * Real.exp (|x| / 2)) ^ 2 = 4 * Real.exp |x| := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2 <;> [norm_num; (push_cast; ring)]
    have h3 : Real.exp |x| * Real.exp (-|x|) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := mul_le_mul_of_nonneg_right (h1.trans (le_of_eq h2)) e0.le
    linarith
  have k3 : (x - x0) ^ 2 ≤ (1 + |x0|) ^ 2 * (|x| + 2) ^ 2 := by
    rw [← mul_pow, ← _root_.sq_abs (x - x0)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((_root_.abs_sub _ _).trans ?_) 2
    nlinarith [abs_nonneg x, abs_nonneg x0, mul_nonneg (abs_nonneg x) (abs_nonneg x0)]
  calc (x - x0) ^ 2 * ‖w x‖ ^ 2 ≤ ((1 + |x0|) ^ 2 * (|x| + 2) ^ 2) * (C * Real.exp (-|x|)) ^ 2 := mul_le_mul k3 b (by positivity) (by positivity)
    _ = C ^ 2 * (1 + |x0|) ^ 2 * Real.exp (-|x|) * ((|x| + 2) ^ 2 * Real.exp (-|x|)) := by ring
    _ ≤ C ^ 2 * (1 + |x0|) ^ 2 * Real.exp (-|x|) * 4 := mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = _ := by ring

/-- 定理（中・主）：積の波束の位置の集中 -/
theorem pos2 (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) (y1 y2 : ℝ) :
    Integrable (fun q : ℝ × ℝ => ((q.1 + ε * y1 - x0) ^ 2 + (q.2 + ε * y2 - f0) ^ 2) * ‖w (q.1 + ε * y1) * u (q.2 + ε * y2)‖ ^ 2) ∧
    ∫ q : ℝ × ℝ, ((q.1 + ε * y1 - x0) ^ 2 + (q.2 + ε * y2 - f0) ^ 2) * ‖w (q.1 + ε * y1) * u (q.2 + ε * y2)‖ ^ 2 ≤ K * ε + K' * ε := by
  have a0 : Integrable fun x => ‖w (x + ε * y1)‖ ^ 2 := h.int0.comp_add_right (ε * y1)
  have a1 : Integrable fun x => (x + ε * y1 - x0) ^ 2 * ‖w (x + ε * y1)‖ ^ 2 := h.int1.comp_add_right (ε * y1)
  have b0 : Integrable fun x => ‖u (x + ε * y2)‖ ^ 2 := h'.int0.comp_add_right (ε * y2)
  have b1 : Integrable fun x => (x + ε * y2 - f0) ^ 2 * ‖u (x + ε * y2)‖ ^ 2 := h'.int1.comp_add_right (ε * y2)
  have p1 : Integrable fun q : ℝ × ℝ => ((q.1 + ε * y1 - x0) ^ 2 * ‖w (q.1 + ε * y1)‖ ^ 2) * ‖u (q.2 + ε * y2)‖ ^ 2 := a1.prod_mul b0
  have p2 : Integrable fun q : ℝ × ℝ => ‖w (q.1 + ε * y1)‖ ^ 2 * ((q.2 + ε * y2 - f0) ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2) := a0.prod_mul b1
  have e : ∀ q : ℝ × ℝ, ((q.1 + ε * y1 - x0) ^ 2 + (q.2 + ε * y2 - f0) ^ 2) * ‖w (q.1 + ε * y1) * u (q.2 + ε * y2)‖ ^ 2
      = ((q.1 + ε * y1 - x0) ^ 2 * ‖w (q.1 + ε * y1)‖ ^ 2) * ‖u (q.2 + ε * y2)‖ ^ 2 + ‖w (q.1 + ε * y1)‖ ^ 2 * ((q.2 + ε * y2 - f0) ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2) := fun q => by
    rw [norm_mul]; ring
  refine ⟨(p1.add p2).congr (Eventually.of_forall fun q => (e q).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall e), integral_add p1 p2]
  have v1 : ∫ q : ℝ × ℝ, ((q.1 + ε * y1 - x0) ^ 2 * ‖w (q.1 + ε * y1)‖ ^ 2) * ‖u (q.2 + ε * y2)‖ ^ 2
      = (∫ x, (x + ε * y1 - x0) ^ 2 * ‖w (x + ε * y1)‖ ^ 2) * ∫ f, ‖u (f + ε * y2)‖ ^ 2 :=
    integral_prod_mul (fun x => (x + ε * y1 - x0) ^ 2 * ‖w (x + ε * y1)‖ ^ 2) fun f => ‖u (f + ε * y2)‖ ^ 2
  have v2 : ∫ q : ℝ × ℝ, ‖w (q.1 + ε * y1)‖ ^ 2 * ((q.2 + ε * y2 - f0) ^ 2 * ‖u (q.2 + ε * y2)‖ ^ 2)
      = (∫ x, ‖w (x + ε * y1)‖ ^ 2) * ∫ f, (f + ε * y2 - f0) ^ 2 * ‖u (f + ε * y2)‖ ^ 2 :=
    integral_prod_mul (fun x => ‖w (x + ε * y1)‖ ^ 2) fun f => (f + ε * y2 - f0) ^ 2 * ‖u (f + ε * y2)‖ ^ 2
  rw [v1, v2, integral_add_right_eq_self (fun x => (x - x0) ^ 2 * ‖w x‖ ^ 2), integral_add_right_eq_self (fun x => ‖u x‖ ^ 2),
    integral_add_right_eq_self (fun x => ‖w x‖ ^ 2), integral_add_right_eq_self (fun x => (x - f0) ^ 2 * ‖u x‖ ^ 2)]
  have z1 : 0 ≤ ∫ x, (x - x0) ^ 2 * ‖w x‖ ^ 2 := integral_nonneg fun x => by positivity
  have z2 : 0 ≤ ∫ x, (x - f0) ^ 2 * ‖u x‖ ^ 2 := integral_nonneg fun x => by positivity
  have c1 := mul_le_mul_of_nonneg_left h'.m0 z1
  have c2 := mul_le_mul_of_nonneg_right h.m0 z2
  linarith [h.m1, h'.m1]

end CFT.WavePacket
