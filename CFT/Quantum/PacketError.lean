/-
  誤差 Er は ε^{3/4} 以下の大きさ（VI.8-B の道具）。κ は √ε の大きさなので、Er/κ → 0。

  Er ≤ Ce·(√√ε)³（`Er_le`）。
-/
import CFT.Quantum.PacketMain

namespace CFT.WavePacket

open CFT.ModEnergy

variable {ε R B M L Y : ℝ}

/-- 補題（軽）：e^{−x} ≤ 1/x、e^{−x} ≤ 1/x² -/
theorem exp_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x ∧ Real.exp (-x) ≤ 1 / x ^ 2 := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (x / 2)
  have h3 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have q := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ x / 2)
  have h4 : x ≤ Real.exp (x / 2) := by nlinarith [sq_nonneg (x / 2 - 1)]
  rw [Real.exp_neg, ← one_div]
  exact ⟨one_div_le_one_div_of_le hx (by linarith), one_div_le_one_div_of_le (by positivity) (by rw [h3]; exact pow_le_pow_left₀ hx.le h4 2)⟩

/-- 誤差の定数（定義） -/
noncomputable def Ce (M L Y R B : ℝ) : ℝ :=
  M * mB Y * (8 / R ^ 4 + 126 / R) + (mB Y * √(Qc M L Y 4 (Ku B)) * √(126 / R) * 7 + 56 * (M * mB Y) / R ^ 2)

theorem Qc_nn (hK : 0 ≤ Ku B) : 0 ≤ Qc M L Y 4 (Ku B) := by unfold Qc; positivity

/-- 定理（中・主） -/
theorem Er_le (hε : 0 < ε) (h1 : ε ≤ 1) (hR : 0 < R) (M0 : 0 ≤ M) : Er M L Y R B ε ≤ Ce M L Y R B * √(√ε) ^ 3 := by
  set t := √ε with ht
  set u := √t with hu
  have t0 : 0 < t := Real.sqrt_pos.2 hε
  have u0 : 0 < u := Real.sqrt_pos.2 t0
  have et : ε = t ^ 2 := (Real.sq_sqrt hε.le).symm
  have eu : t = u ^ 2 := (Real.sq_sqrt t0.le).symm
  have t1 : t ≤ 1 := Real.sqrt_le_one.2 h1
  have u1 : u ≤ 1 := Real.sqrt_le_one.2 t1
  have e4 : ε = u ^ 4 := by rw [et, eu]; ring
  have u4 : u ^ 4 ≤ u ^ 3 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have u6 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have m0 : 0 ≤ mB Y := ENNReal.toReal_nonneg
  have pi3 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  have pp := Real.pi_pos
  -- Nk
  have n1 : Nk ε R * (2 * Real.pi) ≤ 126 / R * u ^ 2 := by
    have a : √(5 * Real.pi / (R ^ 2 / (2 * ε))) ≤ 6 * t / R := by
      rw [Real.sqrt_le_left (by positivity)]
      have : 5 * Real.pi / (R ^ 2 / (2 * ε)) = 10 * Real.pi * t ^ 2 / R ^ 2 := by rw [et]; field_simp; ring
      rw [this, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [Real.pi_lt_d2, sq_nonneg t]
    unfold Nk
    calc 3 * √(5 * Real.pi / (R ^ 2 / (2 * ε))) * (2 * Real.pi) ≤ 3 * (6 * t / R) * 7 := by gcongr
      _ = 126 / R * u ^ 2 := by rw [eu]; ring
  have n0 : 0 ≤ Nk ε R * (2 * Real.pi) := by unfold Nk; positivity
  have a1 : 2 / ε * (4 * Real.exp (-(R ^ 2 / ε))) ≤ 8 / R ^ 4 * u ^ 3 := by
    have k := (exp_inv (by positivity : 0 < R ^ 2 / ε)).2
    calc 2 / ε * (4 * Real.exp (-(R ^ 2 / ε))) ≤ 2 / ε * (4 * (1 / (R ^ 2 / ε) ^ 2)) := by gcongr
      _ = 8 / R ^ 4 * u ^ 4 := by rw [← e4]; field_simp; ring
      _ ≤ _ := by gcongr
  have a2 : ε * (Nk ε R * (2 * Real.pi)) ≤ 126 / R * u ^ 3 := by
    calc ε * (Nk ε R * (2 * Real.pi)) ≤ u ^ 4 * (126 / R * u ^ 2) := by rw [← e4]; gcongr
      _ = 126 / R * u ^ 6 := by ring
      _ ≤ _ := by gcongr
  have a3 : √(mB Y ^ 2 * (Qc M L Y 4 (Ku B) * ε)) * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi) ≤ mB Y * √(Qc M L Y 4 (Ku B)) * √(126 / R) * 7 * u ^ 3 := by
    have q := Qc_nn (M := M) (L := L) (Y := Y) (Ku_nn B)
    have b1 : √(mB Y ^ 2 * (Qc M L Y 4 (Ku B) * ε)) = mB Y * (√(Qc M L Y 4 (Ku B)) * u ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq m0, Real.sqrt_mul q, ← ht, eu]
    have b2 : √(Nk ε R * (2 * Real.pi)) ≤ √(126 / R) * u := by
      refine (Real.sqrt_le_sqrt n1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq u0.le]
    rw [b1]
    calc mB Y * (√(Qc M L Y 4 (Ku B)) * u ^ 2) * √(Nk ε R * (2 * Real.pi)) * (2 * Real.pi)
        ≤ mB Y * (√(Qc M L Y 4 (Ku B)) * u ^ 2) * (√(126 / R) * u) * 7 := by gcongr
      _ = _ := by ring
  have a4 : M * mB Y * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi) ≤ 56 * (M * mB Y) / R ^ 2 * u ^ 3 := by
    have k := (exp_inv (by positivity : 0 < R ^ 2 / (2 * ε))).1
    calc M * mB Y * (Real.pi * Real.exp (-(R ^ 2 / (2 * ε)))) * (2 * Real.pi) ≤ M * mB Y * (4 * (1 / (R ^ 2 / (2 * ε)))) * 7 := by
          have := Real.pi_le_four
          gcongr
      _ = 56 * (M * mB Y) / R ^ 2 * u ^ 4 := by rw [← e4]; field_simp; ring
      _ ≤ _ := by gcongr
  unfold Er
  have a12 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (mul_nonneg M0 m0)
  refine (add_le_add a12 (add_le_add a3 a4)).trans (le_of_eq ?_)
  unfold Ce
  ring

end CFT.WavePacket
