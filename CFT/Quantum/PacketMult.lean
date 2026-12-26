/-
  位置の関数 m(x, f) と運動量 −iε∂_x を、集まった波束にかける（VI.8-C の道具）。

  （1）∫|m·wu − m(x0, f0)wu|² ≤ 2L²(K + K′)ε（`mult_est`）
  （2）∫|m·(−iεw′)u − m(x0, f0)P·wu|² ≤ (2M²K + 4P²L²(K + K′))ε（`cur_est`）
-/
import CFT.Quantum.PacketRealize

namespace CFT.WavePacket

open MeasureTheory Set Filter Complex

/-- 有界で Lipschitz 連続な位置の関数（定義） -/
structure Pos (M L : ℝ) (m : ℝ × ℝ → ℝ) : Prop where
  L0 : 0 ≤ L
  c : Continuous m
  bd : ∀ q, |m q| ≤ M
  lip : ∀ q q', |m q - m q'| ≤ L * (|q.1 - q'.1| + |q.2 - q'.2|)

variable {C ε K x0 P : ℝ} {w w1 : ℝ → ℂ} {C' K' f0 P' : ℝ} {u u1 : ℝ → ℂ} {M L : ℝ} {m : ℝ × ℝ → ℝ}

/-- 補題（中）：m のずれの 2 乗 -/
theorem Pos.sq (hm : Pos M L m) (q : ℝ × ℝ) (x0 f0 : ℝ) : (m q - m (x0, f0)) ^ 2 ≤ 2 * L ^ 2 * ((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) := by
  have l := pow_le_pow_left₀ (abs_nonneg _) (hm.lip q (x0, f0)) 2
  rw [_root_.sq_abs, mul_pow] at l
  have g : (|q.1 - x0| + |q.2 - f0|) ^ 2 ≤ 2 * ((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) := by
    rw [← _root_.sq_abs (q.1 - x0), ← _root_.sq_abs (q.2 - f0)]
    nlinarith [sq_nonneg (|q.1 - x0| - |q.2 - f0|)]
  have := mul_le_mul_of_nonneg_left g (sq_nonneg L)
  simp only at l
  linarith

theorem pos0 (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) :
    Integrable (fun q : ℝ × ℝ => ((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) * ‖w q.1 * u q.2‖ ^ 2) ∧
    ∫ q : ℝ × ℝ, ((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) * ‖w q.1 * u q.2‖ ^ 2 ≤ K * ε + K' * ε := by
  simpa only [mul_zero, add_zero] using pos2 h h' 0 0

/-- 定理（中・主） -/
theorem mult_est (hm : Pos M L m) (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) :
    ∫ q : ℝ × ℝ, ‖(m q : ℂ) * (w q.1 * u q.2) - (m (x0, f0) : ℂ) * (w q.1 * u q.2)‖ ^ 2 ≤ 2 * L ^ 2 * (K + K') * ε := by
  obtain ⟨i, b⟩ := pos0 h h'
  refine (integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _) (i.const_mul (2 * L ^ 2)) (Eventually.of_forall fun q => ?_)).trans ?_
  · show ‖(m q : ℂ) * (w q.1 * u q.2) - (m (x0, f0) : ℂ) * (w q.1 * u q.2)‖ ^ 2 ≤ 2 * L ^ 2 * (((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) * ‖w q.1 * u q.2‖ ^ 2)
    rw [← sub_mul, norm_mul, mul_pow, ← ofReal_sub, norm_real, Real.norm_eq_abs, _root_.sq_abs]
    have := mul_le_mul_of_nonneg_right (hm.sq q x0 f0) (sq_nonneg ‖w q.1 * u q.2‖)
    linarith
  · rw [integral_mul_left]
    have := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2 * L ^ 2)
    linarith

/-- 定理（中・主） -/
theorem cur_est (hm : Pos M L m) (h : Loc C ε K x0 P w w1) (h' : Loc C' ε K' f0 P' u u1) (hKε : 0 ≤ K * ε) :
    ∫ q : ℝ × ℝ, ‖(m q : ℂ) * (-I * ε * w1 q.1 * u q.2) - ((m (x0, f0) * P : ℝ) : ℂ) * (w q.1 * u q.2)‖ ^ 2 ≤ (2 * M ^ 2 * K + 4 * P ^ 2 * L ^ 2 * (K + K')) * ε := by
  obtain ⟨i, b⟩ := pos0 h h'
  have iD : Integrable fun x => ‖Dd ε P w w1 x‖ ^ 2 := sq_int h.Dc (mul_nonneg (by positivity) h.C0) h.Db
  have i2 : Integrable fun q : ℝ × ℝ => ‖Dd ε P w w1 q.1‖ ^ 2 * ‖u q.2‖ ^ 2 := iD.prod_mul h'.int0
  have b2 : ∫ q : ℝ × ℝ, ‖Dd ε P w w1 q.1‖ ^ 2 * ‖u q.2‖ ^ 2 ≤ K * ε := by
    have v : ∫ q : ℝ × ℝ, ‖Dd ε P w w1 q.1‖ ^ 2 * ‖u q.2‖ ^ 2 = (∫ x, ‖Dd ε P w w1 x‖ ^ 2) * ∫ f, ‖u f‖ ^ 2 :=
      integral_prod_mul (fun x => ‖Dd ε P w w1 x‖ ^ 2) fun f => ‖u f‖ ^ 2
    rw [v]
    have m2 : ∫ x, ‖Dd ε P w w1 x‖ ^ 2 ≤ K * ε := h.m2
    have := mul_le_mul m2 h'.m0 (integral_nonneg fun f => sq_nonneg _) hKε
    linarith
  have le : ∀ q : ℝ × ℝ, ‖(m q : ℂ) * (-I * ε * w1 q.1 * u q.2) - ((m (x0, f0) * P : ℝ) : ℂ) * (w q.1 * u q.2)‖ ^ 2
      ≤ 2 * M ^ 2 * (‖Dd ε P w w1 q.1‖ ^ 2 * ‖u q.2‖ ^ 2) + 4 * P ^ 2 * L ^ 2 * (((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) * ‖w q.1 * u q.2‖ ^ 2) := fun q => by
    have e : (m q : ℂ) * (-I * ε * w1 q.1 * u q.2) - ((m (x0, f0) * P : ℝ) : ℂ) * (w q.1 * u q.2)
        = (m q : ℂ) * (-I * (Dd ε P w w1 q.1 * u q.2)) + ((P * (m q - m (x0, f0)) : ℝ) : ℂ) * (w q.1 * u q.2) := by
      unfold Dd
      push_cast
      linear_combination (-(m q : ℂ) * P * w q.1 * u q.2) * I_sq
    rw [e]
    have t := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((m q : ℂ) * (-I * (Dd ε P w w1 q.1 * u q.2))) (((P * (m q - m (x0, f0)) : ℝ) : ℂ) * (w q.1 * u q.2))) 2
    refine t.trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_mul (Dd ε P w w1 q.1), norm_mul (((P * (m q - m (x0, f0)) : ℝ) : ℂ)), norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    set a := |m q| * (‖Dd ε P w w1 q.1‖ * ‖u q.2‖) with ha
    set d := |P * (m q - m (x0, f0))| * ‖w q.1 * u q.2‖ with hd
    have a2 : a ^ 2 ≤ M ^ 2 * (‖Dd ε P w w1 q.1‖ ^ 2 * ‖u q.2‖ ^ 2) := by
      rw [ha, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hm.bd q) 2) (by positivity)
    have d2 : d ^ 2 ≤ 2 * P ^ 2 * L ^ 2 * (((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) * ‖w q.1 * u q.2‖ ^ 2) := by
      rw [hd, mul_pow, _root_.sq_abs, mul_pow]
      have := mul_le_mul_of_nonneg_left (hm.sq q x0 f0) (sq_nonneg P)
      have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖w q.1 * u q.2‖)
      linarith
    nlinarith [sq_nonneg (a - d)]
  have iB : Integrable fun q : ℝ × ℝ => 2 * M ^ 2 * (‖Dd ε P w w1 q.1‖ ^ 2 * ‖u q.2‖ ^ 2) + 4 * P ^ 2 * L ^ 2 * (((q.1 - x0) ^ 2 + (q.2 - f0) ^ 2) * ‖w q.1 * u q.2‖ ^ 2) :=
    (i2.const_mul _).add (i.const_mul _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _) iB (Eventually.of_forall le)).trans ?_
  rw [integral_add (i2.const_mul _) (i.const_mul _), integral_mul_left, integral_mul_left]
  have r1 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 2 * M ^ 2)
  have r2 := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4 * P ^ 2 * L ^ 2)
  linarith

end CFT.WavePacket
