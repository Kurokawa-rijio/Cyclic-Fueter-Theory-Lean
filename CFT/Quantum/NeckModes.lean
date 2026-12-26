import Mathlib

/-!
# 首 AdS₂ × S² の上の場のモード（V.7-N の部品）

S² の水準 l の成分は、AdS₂ の上の質量² l(l+1)/ℓ² の場になる。不変な真空の 2 点関数は (1/2π)Q_l(z)、z = cosh σ（σ は AdS₂ の測地距離/ℓ）。
  Q_l(z) = ∫₀^∞ u^{−l−1} dt、u = z + √(z²−1) cosh t
ここで示すこと（z > 1）：
* 漸化式 (l+2)Q_{l+2} = (2l+3)zQ_{l+1} − (l+1)Q_l、Q₀ = ½ln((z+1)/(z−1))、Q₁ = zQ₀ − 1
* 場の方程式 ((z²−1)Q_l′)′ = l(l+1)Q_l
* 和：Σ(2l+1)Q_l = 1/(z−1)、Σ(2l+1)l(l+1)Q_l = 2/(z−1)²（部分和が Q_N、Q_{N+1} だけで書ける）
* 近距離の対数：Q_l = P_l(z)Q₀ − W_l(z)、P_l、W_l は多項式、P_l(1) = 1
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.NeckModes

/-- u = z + √(z²−1) cosh t（定義） -/
noncomputable def u (z t : ℝ) : ℝ := z + √(z ^ 2 - 1) * cosh t

/-- Q_l(z)（定義） -/
noncomputable def Q (l : ℕ) (z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), (u z t)⁻¹ ^ (l + 1)

section
variable {z : ℝ} (hz : 1 < z)
include hz

theorem s_pos : 0 < √(z ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
theorem s_sq : √(z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
theorem s_lt : √(z ^ 2 - 1) < z := by
  have := s_sq hz; have := s_pos hz; nlinarith

theorem u_ge (t : ℝ) : z + √(z ^ 2 - 1) ≤ u z t := by
  have := s_pos hz; have := one_le_cosh t; unfold u; nlinarith
theorem u_pos (t : ℝ) : 0 < u z t := by have := u_ge hz t; have := s_pos hz; linarith

theorem u_deriv (t : ℝ) : HasDerivAt (u z) (√(z ^ 2 - 1) * sinh t) t := ((hasDerivAt_cosh t).const_mul _).const_add z

theorem ui_deriv (t : ℝ) : HasDerivAt (fun t => (u z t)⁻¹) (-(√(z ^ 2 - 1) * sinh t) / u z t ^ 2) t := (u_deriv hz t).inv (u_pos hz t).ne'

/-- 補題（中）：1/u の原始関数 ln((z−1+s eᵗ)/(z+1+s eᵗ)) -/
theorem log_deriv (t : ℝ) : HasDerivAt (fun t => log (z - 1 + √(z ^ 2 - 1) * exp t) - log (z + 1 + √(z ^ 2 - 1) * exp t)) (u z t)⁻¹ t := by
  have hs := s_pos hz
  have h2 := s_sq hz
  have he := exp_pos t
  have p1 : 0 < z - 1 + √(z ^ 2 - 1) * exp t := by have := mul_pos hs he; linarith
  have p2 : 0 < z + 1 + √(z ^ 2 - 1) * exp t := by linarith
  have d1 := (((hasDerivAt_exp t).const_mul (√(z ^ 2 - 1))).const_add (z - 1)).log p1.ne'
  have d2 := (((hasDerivAt_exp t).const_mul (√(z ^ 2 - 1))).const_add (z + 1)).log p2.ne'
  refine (d1.sub d2).congr_deriv ?_
  have hu := (u_pos hz t).ne'
  have e : u z t * (2 * exp t) = 2 * z * exp t + √(z ^ 2 - 1) * (exp t ^ 2 + 1) := by
    unfold u; rw [cosh_eq, exp_neg]; field_simp; ring
  rw [div_sub_div _ _ p1.ne' p2.ne', eq_comm, inv_eq_one_div, div_eq_div_iff hu (mul_pos p1 p2).ne']
  linear_combination -h2 - √(z ^ 2 - 1) * e

theorem log_tendsto : Tendsto (fun t => log (z - 1 + √(z ^ 2 - 1) * exp t) - log (z + 1 + √(z ^ 2 - 1) * exp t)) atTop (𝓝 0) := by
  have hs := s_pos hz
  have h1 : Tendsto (fun t => exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun t => ((z - 1) * exp (-t) + √(z ^ 2 - 1)) / ((z + 1) * exp (-t) + √(z ^ 2 - 1))) atTop (𝓝 1) := by
    have := ((h1.const_mul (z - 1)).add_const (√(z ^ 2 - 1))).div ((h1.const_mul (z + 1)).add_const (√(z ^ 2 - 1))) (by simpa using hs.ne')
    simpa [hs.ne'] using this
  have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
  rw [log_one] at h3
  refine h3.congr fun t => ?_
  have he := exp_pos t
  have p1 : 0 < z - 1 + √(z ^ 2 - 1) * exp t := by have := mul_pos hs he; linarith
  have p2 : 0 < z + 1 + √(z ^ 2 - 1) * exp t := by linarith
  rw [Function.comp_apply, ← log_div p1.ne' p2.ne']
  congr 1
  rw [exp_neg]
  have p4 : 0 < (z + 1) * (exp t)⁻¹ := by positivity
  have p3 : (z + 1) * (exp t)⁻¹ + √(z ^ 2 - 1) ≠ 0 := by linarith
  rw [div_eq_div_iff p3 p2.ne']
  field_simp
  ring

theorem ui_integrable : IntegrableOn (fun t => (u z t)⁻¹) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => log_deriv hz t) (fun t _ => (inv_pos.mpr (u_pos hz t)).le) (log_tendsto hz)

/-- 定理（中）：Q₀ = ½ ln((z+1)/(z−1)) -/
theorem Q_zero : Q 0 z = 1 / 2 * log ((z + 1) / (z - 1)) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t ∈ Ici (0 : ℝ)) => log_deriv hz t) (ui_integrable hz) (log_tendsto hz)
  unfold Q
  simp only [zero_add, pow_one]
  rw [h, exp_zero, mul_one]
  have hs := s_pos hz
  have h2 := s_sq hz
  have p1 : 0 < z - 1 := by linarith
  have p2 : 0 < z + 1 := by linarith
  rw [← log_div (by linarith) (by linarith), zero_sub, ← log_inv, inv_div]
  have e : (z + 1) / (z - 1) = ((z + 1 + √(z ^ 2 - 1)) / (z - 1 + √(z ^ 2 - 1))) ^ 2 := by
    rw [div_pow, div_eq_div_iff p1.ne' (by positivity)]
    linear_combination 2 * h2
  rw [e, log_pow]
  push_cast; ring

/-- r = 1/(z + √(z²−1)) < 1 -/
theorem r_facts : 0 < (z + √(z ^ 2 - 1))⁻¹ ∧ (z + √(z ^ 2 - 1))⁻¹ < 1 := by
  have := s_pos hz
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem ui_le (t : ℝ) : (u z t)⁻¹ ≤ (z + √(z ^ 2 - 1))⁻¹ := inv_anti₀ (by have := s_pos hz; linarith) (u_ge hz t)

theorem pow_le (l : ℕ) (t : ℝ) : (u z t)⁻¹ ^ (l + 1) ≤ (z + √(z ^ 2 - 1))⁻¹ ^ l * (u z t)⁻¹ := by
  have h0 := (inv_pos.mpr (u_pos hz t)).le
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (ui_le hz t) l) h0

theorem u_cont : Continuous (u z) := by unfold u; fun_prop

theorem pow_integrable (l : ℕ) : IntegrableOn (fun t => (u z t)⁻¹ ^ (l + 1)) (Ioi 0) := by
  refine Integrable.mono' ((ui_integrable hz).const_mul ((z + √(z ^ 2 - 1))⁻¹ ^ l))
    (((u_cont hz).inv₀ fun t => (u_pos hz t).ne').pow (l + 1)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h0 := (inv_pos.mpr (u_pos hz t)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
  exact pow_le hz l t

theorem Q_nonneg (l : ℕ) : 0 ≤ Q l z := setIntegral_nonneg measurableSet_Ioi fun t _ => pow_nonneg (inv_pos.mpr (u_pos hz t)).le _

/-- 補題（中）：指数的に減る：Q_l ≤ r^l Q₀ -/
theorem Q_le (l : ℕ) : Q l z ≤ (z + √(z ^ 2 - 1))⁻¹ ^ l * Q 0 z := by
  unfold Q
  rw [← integral_mul_left]
  refine setIntegral_mono (pow_integrable hz l) ?_ fun t => ?_
  · simpa using (ui_integrable hz).const_mul ((z + √(z ^ 2 - 1))⁻¹ ^ l)
  · simpa using pow_le hz l t

/-- 補題（中）：部分積分の恒等式 -/
theorem parts_deriv (l : ℕ) (t : ℝ) : HasDerivAt (fun t => √(z ^ 2 - 1) * sinh t * (u z t)⁻¹ ^ (l + 1))
    (-(l : ℝ) * (u z t)⁻¹ ^ l + (2 * l + 1) * z * (u z t)⁻¹ ^ (l + 1) - (l + 1) * (u z t)⁻¹ ^ (l + 2)) t := by
  have hu := (u_pos hz t).ne'
  refine (((hasDerivAt_sinh t).const_mul _).mul ((ui_deriv hz t).pow (l + 1))).congr_deriv ?_
  have h1 : √(z ^ 2 - 1) * cosh t = u z t - z := by unfold u; ring
  have h2 : (√(z ^ 2 - 1) * sinh t) ^ 2 = (u z t - z) ^ 2 - (z ^ 2 - 1) := by
    rw [← h1, mul_pow, mul_pow, sinh_sq, s_sq hz]; ring
  rw [h1, Nat.add_sub_cancel]
  generalize √(z ^ 2 - 1) * sinh t = S at h2
  generalize u z t = v at *
  have e : S * (((l + 1 : ℕ) : ℝ) * v⁻¹ ^ l * (-S / v ^ 2)) = -((l : ℝ) + 1) * v⁻¹ ^ l * (S ^ 2 / v ^ 2) := by push_cast; ring
  rw [e, h2, pow_succ, pow_succ, pow_succ]
  field_simp
  ring

theorem parts_tendsto (l : ℕ) : Tendsto (fun t => √(z ^ 2 - 1) * sinh t * (u z t)⁻¹ ^ (l + 2)) atTop (𝓝 0) := by
  have hs := s_pos hz
  have hu : Tendsto (fun t => (u z t)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hs))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 : t ≤ cosh t := (self_le_sinh_iff.mpr ht).trans (sinh_lt_cosh t).le
    show √(z ^ 2 - 1) * t ≤ z + √(z ^ 2 - 1) * cosh t
    nlinarith
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (mul_nonneg hs.le (sinh_nonneg_iff.mpr ht)) (pow_nonneg (inv_pos.mpr (u_pos hz t)).le _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h0 := inv_pos.mpr (u_pos hz t)
    have h1 : √(z ^ 2 - 1) * sinh t ≤ u z t := by unfold u; nlinarith [sinh_lt_cosh t]
    have h2 : √(z ^ 2 - 1) * sinh t * (u z t)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (u_pos hz t)]; exact h1
    have h3 : (u z t)⁻¹ ^ (l + 1) ≤ (u z t)⁻¹ := by
      have := pow_le_of_le_one h0.le ((ui_le hz t).trans (r_facts hz).2.le) (Nat.succ_ne_zero l)
      simpa using this
    calc √(z ^ 2 - 1) * sinh t * (u z t)⁻¹ ^ (l + 2) = (√(z ^ 2 - 1) * sinh t * (u z t)⁻¹) * (u z t)⁻¹ ^ (l + 1) := by rw [pow_succ' _ (l + 1)]; ring
      _ ≤ 1 * (u z t)⁻¹ ^ (l + 1) := mul_le_mul_of_nonneg_right h2 (pow_nonneg h0.le _)
      _ ≤ (u z t)⁻¹ := by rw [one_mul]; exact h3

/-- 定理（重・主）：漸化式 (l+2)Q_{l+2} = (2l+3)zQ_{l+1} − (l+1)Q_l -/
theorem Q_rec (l : ℕ) : ((l : ℝ) + 2) * Q (l + 2) z = (2 * l + 3) * z * Q (l + 1) z - (l + 1) * Q l z := by
  have i0 := (pow_integrable hz l).const_mul (-((l + 1 : ℕ) : ℝ))
  have i1 := (pow_integrable hz (l + 1)).const_mul ((2 * ((l + 1 : ℕ) : ℝ) + 1) * z)
  have i2 := (pow_integrable hz (l + 2)).const_mul (((l + 1 : ℕ) : ℝ) + 1)
  have i01 : Integrable (fun t => -((l + 1 : ℕ) : ℝ) * (u z t)⁻¹ ^ (l + 1) + (2 * ((l + 1 : ℕ) : ℝ) + 1) * z * (u z t)⁻¹ ^ (l + 1 + 1))
    (volume.restrict (Ioi 0)) := i0.add i1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t ∈ Ici (0 : ℝ)) => parts_deriv hz (l + 1) t) (i01.sub i2) (parts_tendsto hz l)
  rw [integral_sub i01 i2, integral_add i0 i1, integral_mul_left, integral_mul_left, integral_mul_left, sinh_zero] at h
  unfold Q
  push_cast at h
  linarith

/-- 定理（中）：Q₁ = zQ₀ − 1 -/
theorem Q_one : Q 1 z = z * Q 0 z - 1 := by
  have hs := s_pos hz
  have i1 := (pow_integrable hz 0).const_mul z
  have i2 := pow_integrable hz 1
  have ht : Tendsto (fun t => √(z ^ 2 - 1) * sinh t * (u z t)⁻¹ ^ (0 + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => exp (-t)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have h2 := (((h1.pow 2).const_sub 1).const_mul (√(z ^ 2 - 1))).div
      (((h1.const_mul (2 * z)).add ((((h1.pow 2).const_add 1)).const_mul (√(z ^ 2 - 1))))) (by simpa using hs.ne')
    have e : √(z ^ 2 - 1) * (1 - 0 ^ 2) / (2 * z * 0 + √(z ^ 2 - 1) * (1 + 0 ^ 2)) = 1 := by field_simp
    rw [e] at h2
    refine h2.congr fun t => ?_
    have hu := (u_pos hz t).ne'
    have he := exp_pos t
    have k1 : u z t = (2 * z * exp (-t) + √(z ^ 2 - 1) * (1 + exp (-t) ^ 2)) * (exp t / 2) := by
      unfold u; rw [cosh_eq, exp_neg]; field_simp; ring
    have k2 : sinh t = (1 - exp (-t) ^ 2) * (exp t / 2) := by rw [sinh_eq, exp_neg]; field_simp; ring
    have k3 : 2 * z * exp (-t) + √(z ^ 2 - 1) * (1 + exp (-t) ^ 2) ≠ 0 := by
      have := exp_pos (-t); have : 0 < z := by linarith
      positivity
    rw [Pi.div_apply, k1, k2, zero_add, pow_one]
    field_simp
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t ∈ Ici (0 : ℝ)) => (parts_deriv hz 0 t).congr_deriv
    (show _ = z * (u z t)⁻¹ ^ (0 + 1) - (u z t)⁻¹ ^ (1 + 1) by push_cast; ring)) (i1.sub i2) ht
  rw [integral_sub i1 i2, integral_mul_left, sinh_zero] at h
  unfold Q
  linarith

/-! ### 和 -/

theorem decay (k : ℕ) : Tendsto (fun N : ℕ => (N : ℝ) ^ k * Q N z) atTop (𝓝 0) := by
  obtain ⟨r0, r1⟩ := r_facts hz
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := (z + √(z ^ 2 - 1))⁻¹) (by rw [abs_of_pos r0]; exact r1)).mul_const (Q 0 z)
  rw [zero_mul] at h
  refine squeeze_zero (fun N => mul_nonneg (by positivity) (Q_nonneg hz N)) (fun N => ?_) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Q_le hz N) (by positivity)

theorem decay1 (k : ℕ) : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ k * Q (N + 1) z) atTop (𝓝 0) := by
  have := (decay hz k).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun N => ?_
  simp

/-- 補題（中）：部分和 (z−1)Σ_{l≤N}(2l+1)Q_l = (N+1)(Q_{N+1} − Q_N) + 1 -/
theorem partial1 (N : ℕ) : (z - 1) * ∑ l ∈ Finset.range (N + 1), (2 * (l : ℝ) + 1) * Q l z = (N + 1) * (Q (N + 1) z - Q N z) + 1 := by
  induction N with
  | zero => simp [Q_one hz]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have := Q_rec hz N
    push_cast
    linear_combination -this

/-- 補題（重）：部分和 (z−1)²Σ_{l≤N}(2l+1)l(l+1)Q_l -/
theorem partial2 (N : ℕ) : (z - 1) ^ 2 * ∑ l ∈ Finset.range (N + 1), (2 * (l : ℝ) + 1) * (l * (l + 1)) * Q l z
    = 2 - (N + 1) * ((z - 1) * ((N + 1) * (N + 2)) + 2) * Q N z + (N + 1) * ((z - 1) * (N * (N + 1)) + 2) * Q (N + 1) z := by
  induction N with
  | zero => simp [Q_one hz]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have := Q_rec hz N
    push_cast
    linear_combination (-((z - 1) * ((N + 1) * (N + 2)) + 2)) * this

/-- 定理（重・主）：Σ(2l+1)Q_l = 1/(z−1) -/
theorem sum1 : HasSum (fun l : ℕ => (2 * (l : ℝ) + 1) * Q l z) (1 / (z - 1)) := by
  have h1 : z - 1 ≠ 0 := by linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg fun l => mul_nonneg (by positivity) (Q_nonneg hz l), ← tendsto_add_atTop_iff_nat 1]
  have a := decay hz 1
  have b := decay hz 0
  have c := decay1 hz 1
  have t := (((c.sub a).sub b).add_const 1).div_const (z - 1)
  rw [sub_zero, sub_zero, zero_add] at t
  refine t.congr fun N => ?_
  rw [div_eq_iff h1, mul_comm _ (z - 1), partial1 hz N]
  ring

/-- 定理（重・主）：Σ(2l+1)l(l+1)Q_l = 2/(z−1)² -/
theorem sum2 : HasSum (fun l : ℕ => (2 * (l : ℝ) + 1) * (l * (l + 1)) * Q l z) (2 / (z - 1) ^ 2) := by
  have h1 : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun l => mul_nonneg (by positivity) (Q_nonneg hz l), ← tendsto_add_atTop_iff_nat 1]
  have a3 := decay hz 3
  have a2 := decay hz 2
  have a1 := decay hz 1
  have a0 := decay hz 0
  have c3 := decay1 hz 3
  have c2 := decay1 hz 2
  have c1 := decay1 hz 1
  have ta := (((a3.add (a2.const_mul 4)).add (a1.const_mul 5)).add (a0.const_mul 2)).const_mul (z - 1)
  have ta2 := (a1.add a0).const_mul 2
  have tc := (c3.sub c2).const_mul (z - 1)
  have t := ((((ta.neg.sub ta2).add tc).add (c1.const_mul 2)).add_const 2).div_const ((z - 1) ^ 2)
  simp only [mul_zero, add_zero, sub_zero, neg_zero, zero_add] at t
  refine t.congr fun N => ?_
  rw [div_eq_iff h1, mul_comm _ ((z - 1) ^ 2), partial2 hz N]
  ring

end

/-! ### 場の方程式と近距離 -/

/-- Q_l′（定義）：(l+1)(Q_{l+1} − zQ_l)/(z²−1) -/
noncomputable def Qd (l : ℕ) (z : ℝ) : ℝ := (l + 1) * (Q (l + 1) z - z * Q l z) / (z ^ 2 - 1)

/-- 補題（重）：微分。(z²−1)Q_l′ = (l+1)(Q_{l+1} − zQ_l)、(z²−1)Q_{l+1}′ = (l+1)(zQ_{l+1} − Q_l) -/
theorem Q_deriv (l : ℕ) : ∀ z : ℝ, 1 < z → HasDerivAt (Q l) (Qd l z) z ∧
    HasDerivAt (Q (l + 1)) ((l + 1) * (z * Q (l + 1) z - Q l z) / (z ^ 2 - 1)) z := by
  have near : ∀ z : ℝ, 1 < z → ∀ᶠ y in 𝓝 z, 1 < y := fun z hz => lt_mem_nhds hz
  induction l with
  | zero =>
    intro z hz
    have hz2 : z ^ 2 - 1 ≠ 0 := by nlinarith
    have p1 : z - 1 ≠ 0 := by linarith
    have p2 : z + 1 ≠ 0 := by linarith
    have d0 : HasDerivAt (Q 0) (-1 / (z ^ 2 - 1)) z := by
      have d := ((((hasDerivAt_id z).add_const 1).div ((hasDerivAt_id z).sub_const 1) p1).log (div_ne_zero p2 p1)).const_mul (1 / 2)
      refine (d.congr_of_eventuallyEq (by filter_upwards [near z hz] with y hy using Q_zero hy)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    refine ⟨d0.congr_deriv ?_, ?_⟩
    · unfold Qd
      rw [zero_add, Q_one hz]; push_cast; ring
    · have d := ((hasDerivAt_id z).mul d0).sub_const 1
      refine (d.congr_of_eventuallyEq (by filter_upwards [near z hz] with y hy using Q_one hy)).congr_deriv ?_
      simp only [id_eq]
      rw [zero_add, Q_one hz]
      push_cast
      field_simp
      ring
  | succ l ih =>
    intro z hz
    have hz2 : z ^ 2 - 1 ≠ 0 := by nlinarith
    have hl : ((l : ℝ) + 2) ≠ 0 := by positivity
    obtain ⟨d0, d1⟩ := ih z hz
    have r : ∀ y : ℝ, 1 < y → Q (l + 1 + 1) y = ((2 * (l : ℝ) + 3) * (y * Q (l + 1) y) - ((l : ℝ) + 1) * Q l y) / ((l : ℝ) + 2) := fun y hy => by
      rw [eq_div_iff hl]
      linear_combination Q_rec hy l
    refine ⟨d1.congr_deriv ?_, ?_⟩
    · unfold Qd
      rw [r z hz]
      push_cast
      field_simp
      ring
    · have d := ((((hasDerivAt_id z).mul d1).const_mul (2 * (l : ℝ) + 3)).sub (d0.const_mul ((l : ℝ) + 1))).div_const ((l : ℝ) + 2)
      refine (d.congr_of_eventuallyEq (by filter_upwards [near z hz] with y hy using r y hy)).congr_deriv ?_
      simp only [id_eq]
      unfold Qd
      rw [r z hz]
      push_cast
      field_simp
      ring

/-- 定理（重・主）：場の方程式 ((z²−1)Q_l′)′ = l(l+1)Q_l（z = cosh σ では Q_l″ + coth σ Q_l′ = l(l+1)Q_l） -/
theorem Q_ode (l : ℕ) {z : ℝ} (hz : 1 < z) : HasDerivAt (fun y => (y ^ 2 - 1) * Qd l y) (l * (l + 1) * Q l z) z := by
  have hz2 : z ^ 2 - 1 ≠ 0 := by nlinarith
  obtain ⟨d0, d1⟩ := Q_deriv l z hz
  have d := (d1.sub ((hasDerivAt_id z).mul d0)).const_mul ((l : ℝ) + 1)
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hz] with y hy
    have hy2 : y ^ 2 - 1 ≠ 0 := by nlinarith
    unfold Qd
    simp only [Pi.sub_apply, id_eq]
    field_simp
  · simp only [id_eq]
    unfold Qd
    field_simp
    ring

/-- 定理（中・主）：近距離の形。Q_l = P(z)Q₀ − W(z)、P、W は多項式で P(1) = 1。だから z → 1 の対数は l によらず −½ln(z−1) で、
    2 点関数 (1/2π)Q_l は 2 次元の点源の解（−(1/2π)ln σ） -/
theorem Q_log (l : ℕ) : (∃ P W : Polynomial ℝ, P.eval 1 = 1 ∧ ∀ z : ℝ, 1 < z → Q l z = P.eval z * Q 0 z - W.eval z) ∧
    ∃ P W : Polynomial ℝ, P.eval 1 = 1 ∧ ∀ z : ℝ, 1 < z → Q (l + 1) z = P.eval z * Q 0 z - W.eval z := by
  induction l with
  | zero => exact ⟨⟨1, 0, by simp, fun z _ => by simp⟩, ⟨Polynomial.X, 1, by simp, fun z hz => by simp [Q_one hz]⟩⟩
  | succ l ih =>
    obtain ⟨⟨P, W, h1, h2⟩, ⟨P', W', h1', h2'⟩⟩ := ih
    refine ⟨⟨P', W', h1', h2'⟩, ⟨Polynomial.C (1 / ((l : ℝ) + 2)) * (Polynomial.C (2 * (l : ℝ) + 3) * Polynomial.X * P' - Polynomial.C ((l : ℝ) + 1) * P),
      Polynomial.C (1 / ((l : ℝ) + 2)) * (Polynomial.C (2 * (l : ℝ) + 3) * Polynomial.X * W' - Polynomial.C ((l : ℝ) + 1) * W), ?_, fun z hz => ?_⟩⟩
    · have hl : ((l : ℝ) + 2) ≠ 0 := by positivity
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, h1, h1']
      field_simp
      ring
    · have hl : ((l : ℝ) + 2) ≠ 0 := by positivity
      have r := Q_rec hz l
      rw [h2 z hz, h2' z hz] at r
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      have e : Q (l + 1 + 1) z = (((l : ℝ) + 2) * Q (l + 2) z) / ((l : ℝ) + 2) := by field_simp
      rw [e, r]
      field_simp
      ring

end CFT.NeckModes
