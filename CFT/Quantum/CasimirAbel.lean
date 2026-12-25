import Mathlib

/-!
# S³ の上の共形結合のスカラー場の零点エネルギー（V.7 の部品）

振動数 n = 1, 2, …、重複度 n² の零点エネルギー Σ n²·n/2 は発散する。時間方向に ε だけ離して（因子 e^{−εn}）
和を取り、同じ因子をつけた平坦な空間の値 ∫ x²·x/2·e^{−εx} dx を引くと、ε → 0 で 1/240 に収束する。
ゼータ関数の値を使わず、幾何級数だけで示す。
-/

open Real Filter Topology MeasureTheory Set

namespace CFT.CasimirAbel

/-- 補題（軽）：n³ を二項係数で書く -/
theorem cube_choose (n : ℕ) : (n : ℝ) ^ 3
    = 6 * ((n + 3).choose 3 : ℝ) - 12 * ((n + 2).choose 2 : ℝ) + 7 * ((n + 1).choose 1 : ℝ) - ((n + 0).choose 0 : ℝ) := by
  have h2 : (((n + 2).choose 2 : ℕ) : ℝ) = (n + 2) * (n + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have h3 : (((n + 3).choose 3 : ℕ) : ℝ) = (n + 3) * (n + 2) * (n + 1) / 6 := by
    have h := Nat.succ_mul_choose_eq (n + 2) 2
    have h' : ((n : ℝ) + 2 + 1) * ((n + 2).choose 2 : ℝ) = ((n + 3).choose 3 : ℝ) * (2 + 1) := by exact_mod_cast h
    rw [h2] at h'
    linarith
  rw [h2, h3, Nat.choose_one_right, Nat.choose_zero_right]
  push_cast
  ring

/-- 定理（中）：|r| < 1 で Σ n³ rⁿ = r(1 + 4r + r²)/(1 − r)⁴ -/
theorem hasSum_cube {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 3 * r ^ n) (r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hc : ∀ k : ℕ, HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * r ^ n) ((1 - r)⁻¹ ^ (k + 1)) := fun k => by
    have := hasSum_choose_mul_geometric_of_norm_lt_one' k hr
    rwa [Ring.inverse_eq_inv] at this
  have h := (((hc 3).mul_left 6).sub ((hc 2).mul_left 12)).add ((hc 1).mul_left 7) |>.sub (hc 0)
  have hne : 1 - r ≠ 0 := by linarith
  convert h using 1
  · funext n
    rw [cube_choose]; ring
  · field_simp
    ring

/-- 補題（中）：r = e^{−y} のとき、和は (2 + cosh y)/(2(cosh y − 1)²) -/
theorem sum_cosh {y : ℝ} (hy : 0 < y) :
    exp (-y) * (1 + 4 * exp (-y) + exp (-y) ^ 2) / (1 - exp (-y)) ^ 4 = (2 + cosh y) / (2 * (cosh y - 1) ^ 2) := by
  have hr : 0 < exp (-y) := exp_pos _
  have hr1 : exp (-y) < 1 := by rw [exp_lt_one_iff]; linarith
  have he : exp y = (exp (-y))⁻¹ := by rw [exp_neg, inv_inv]
  rw [cosh_eq, he]
  generalize exp (-y) = r at hr hr1
  have h1 : 1 - r ≠ 0 := by linarith
  have h2 : (r⁻¹ + r) / 2 - 1 = (1 - r) ^ 2 / (2 * r) := by field_simp; ring
  have h3 : 2 + (r⁻¹ + r) / 2 = (1 + 4 * r + r ^ 2) / (2 * r) := by field_simp; ring
  rw [h2, h3]
  field_simp
  ring

/-- 定理（中）：Σ n³ e^{−yn} = (2 + cosh y)/(2(cosh y − 1)²) -/
theorem tsum_cube {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, (n : ℝ) ^ 3 * exp (-(y * n)) = (2 + cosh y) / (2 * (cosh y - 1) ^ 2) := by
  have h := hasSum_cube (exp_pos (-y)).le (by rw [exp_lt_one_iff]; linarith)
  rw [sum_cosh hy] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← exp_nat_mul]
  congr 2
  ring

/-- 補題（中）：cosh の 8 次の剰余 -/
theorem cosh_rem {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) :
    |cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 720)| ≤ y ^ 8 := by
  have a1 : |y| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  have b1 := Real.exp_bound a1 (n := 8) (by norm_num)
  have b2 := Real.exp_bound (x := -y) (by rw [abs_neg]; exact a1) (n := 8) (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_pos h0] at b1 b2
  have hy8 : 0 ≤ y ^ 8 := by positivity
  have hC : y ^ 8 * (((8 : ℕ).succ : ℝ) * (((8 : ℕ).factorial : ℝ) * (8 : ℕ))⁻¹) ≤ y ^ 8 := by
    refine mul_le_of_le_one_right hy8 ?_
    norm_num [Nat.factorial]
  have c1 := abs_le.mp (b1.trans hC)
  have c2 := abs_le.mp (b2.trans hC)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at c1 c2
  norm_num at c1 c2
  rw [cosh_eq, abs_le]
  constructor <;> nlinarith [c1.1, c1.2, c2.1, c2.2]

/-- cosh y − 1 = (y²/2)(1 + y²/12 + v y⁴) となる v（定義） -/
noncomputable def v (y : ℝ) : ℝ := 2 * (cosh y - 1 - y ^ 2 / 2 - y ^ 4 / 24) / y ^ 6

/-- 補題（中）：v → 1/360 -/
theorem v_lim : Tendsto v (𝓝[>] 0) (𝓝 (1 / 360)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun y : ℝ => 2 * y ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun y : ℝ => 2 * y ^ 2) (𝓝 0) (𝓝 (2 * 0 ^ 2)) := (by fun_prop : Continuous fun y : ℝ => 2 * y ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
  have h0 := hy.1
  have hy6 : 0 < y ^ 6 := by positivity
  have e : v y - 1 / 360 = 2 * (cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 720)) / y ^ 6 := by
    unfold v; field_simp; ring
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hy6, div_le_iff₀ hy6, abs_mul, abs_two]
  have := cosh_rem h0 hy.2
  calc 2 * |cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 720)| ≤ 2 * y ^ 8 := by linarith
    _ = 2 * y ^ 2 * y ^ 6 := by ring

/-- 定理（中）：∫₀^∞ x³ e^{−yx} dx = 6/y⁴ -/
theorem integral_cube {y : ℝ} (hy : 0 < y) : ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(y * x)) = 6 / y ^ 4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := y) (by norm_num) hy
  have h4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h4] at h
  have e : ∀ x : ℝ, x ^ ((4 : ℝ) - 1) = x ^ 3 := fun x => by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e] at h
  rw [h, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- 定理（中）：和と積分の差の厳密な形 -/
theorem diff_exact {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, (n : ℝ) ^ 3 * exp (-(y * n)) - ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(y * x))
      = (1 / 24 - 12 * v y - 6 * v y ^ 2 * y ^ 4) / (1 + y ^ 2 / 12 + v y * y ^ 4) ^ 2 := by
  have hc : cosh y - 1 = y ^ 2 / 2 * (1 + y ^ 2 / 12 + v y * y ^ 4) := by
    unfold v; field_simp; ring
  have hp : 0 < cosh y - 1 := by linarith [Real.one_lt_cosh.mpr hy.ne']
  have hA : 1 + y ^ 2 / 12 + v y * y ^ 4 ≠ 0 := by
    intro h; rw [h, mul_zero] at hc; linarith
  rw [tsum_cube hy, integral_cube hy, show 2 + cosh y = 3 + (cosh y - 1) by ring, hc]
  have k : ∀ A : ℝ, A ≠ 0 → (3 + y ^ 2 / 2 * A) / (2 * (y ^ 2 / 2 * A) ^ 2) - 6 / y ^ 4
      = (6 + y ^ 2 * A - 6 * A ^ 2) / (y ^ 4 * A ^ 2) := fun A hA => by
    field_simp
    ring
  rw [k _ hA, div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 hy.ne') (pow_ne_zero 2 hA)) (pow_ne_zero 2 hA)]
  ring

/-- 定理（中・主）：Σ n³ e^{−yn} − ∫₀^∞ x³ e^{−yx} dx → 1/120（y → +0） -/
theorem diff_lim : Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℝ) ^ 3 * exp (-(y * n)) - ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(y * x)))
    (𝓝[>] 0) (𝓝 (1 / 120)) := by
  have hy : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := ((tendsto_const_nhds (x := (1 / 24 : ℝ))).sub (v_lim.const_mul 12)).sub
    (((v_lim.pow 2).const_mul 6).mul (hy.pow 4))
  have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).add ((hy.pow 2).div_const 12)).add (v_lim.mul (hy.pow 4))).pow 2
  have h := h1.div h2 (by norm_num)
  have e : (1 / 24 - 12 * (1 / 360) - 6 * (1 / 360) ^ 2 * 0 ^ 4) / (1 + 0 ^ 2 / 12 + 1 / 360 * 0 ^ 4) ^ 2 = (1 / 120 : ℝ) := by
    norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (diff_exact hy).symm

/-- 定理（中・主）：S³ の上の共形結合のスカラー場の零点エネルギー。重複度 n²、振動数 n、1 モードあたり n/2。
    平坦な空間の値を引いて ε → +0 とすると 1/240 -/
theorem casimir_scalar : Tendsto (fun ε : ℝ => ∑' n : ℕ, (n : ℝ) ^ 2 * (n / 2) * exp (-(ε * n))
    - ∫ x in Ioi (0 : ℝ), x ^ 2 * (x / 2) * exp (-(ε * x))) (𝓝[>] 0) (𝓝 (1 / 240)) := by
  have h := diff_lim.const_mul (1 / 2)
  rw [show (1 / 2 : ℝ) * (1 / 120) = 1 / 240 by norm_num] at h
  refine h.congr fun y => ?_
  rw [mul_sub, ← tsum_mul_left, ← integral_mul_left]
  congr 1
  · exact tsum_congr fun n => by ring
  · congr 1; funext x; ring

end CFT.CasimirAbel
