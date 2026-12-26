/-
  XI.1（1）：首の上の W のゆらぎの、時間とともに増えるモードの存在と増える速さの下限。

  首 Ω = ℓ/sin χ、W = 0 のまわりの線形の方程式 w_ηη = w_χχ + w/sin²χ で w = e^{λη}v(χ − π/2) とおくと
    v″ = (λ² − 1/cos²x)v（x = χ − π/2）。
  接合 χ = u_c、π − u_c で v = 0 とする。R = π/2 − u_c。
  * 比べる関数 g(u) = √u sin((π/4) log(u/u_c)) は g″ = −(1/4 + π²/16)g/u² をみたし、u_c < u < u_c e⁴ で正（`test_two`）。
  * λ² ≤ (3/4 − π²/16)/(u_c e⁴)² なら、v(0) = 1、v′(0) = 0 の解は [0, R] のどこかで 0 以下になる（`must_vanish`、sin u ≤ u を使う）。
  * λ² = 1/sin²u_c なら v は正のまま。だから途中の λ² で v(R) = 0 になる（`neck_mode`、狙い撃ち法）。
  Rayleigh 商の min–max は使わない。
-/
import CFT.Foundations.ShootingInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Pi.Bounds

set_option maxHeartbeats 1000000

namespace CFT.NeckGrowth

open Real Set CFT.LinearOde CFT.Shooting

/-- 係数 κ − 1/max(cos x, c)²（定義）。cos x ≥ c のところで κ − 1/cos²x -/
noncomputable def qN (c κ x : ℝ) : ℝ := κ - (max (cos x) c)⁻¹ ^ 2

theorem qN_cont {c : ℝ} (hc : 0 < c) (κ : ℝ) : Continuous (qN c κ) :=
  continuous_const.sub (((continuous_cos.max continuous_const).inv₀ fun x => (lt_max_of_lt_right hc).ne').pow 2)

/-- 計算（中）：比べる関数の 1 階・2 階の微分 -/
theorem test_two {u u1 : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => √u * sin (π / 4 * (log u - log u1)))
      ((sin (π / 4 * (log u - log u1)) / 2 + π / 4 * cos (π / 4 * (log u - log u1))) / √u) u ∧
    HasDerivAt (fun u => (sin (π / 4 * (log u - log u1)) / 2 + π / 4 * cos (π / 4 * (log u - log u1))) / √u)
      (-(1 / 4 + (π / 4) ^ 2) / u ^ 2 * (√u * sin (π / 4 * (log u - log u1)))) u := by
  have hL : HasDerivAt (fun u => π / 4 * (log u - log u1)) (π / 4 * u⁻¹) u :=
    ((hasDerivAt_log hu.ne').sub_const (log u1)).const_mul (π / 4)
  have hs := hasDerivAt_sqrt hu.ne'
  have hr0 : √u ≠ 0 := (sqrt_pos.2 hu).ne'
  have hr : u = √u ^ 2 := (sq_sqrt hu.le).symm
  constructor
  · refine (hs.mul hL.sin).congr_deriv ?_
    generalize sin (π / 4 * (log u - log u1)) = S
    generalize cos (π / 4 * (log u - log u1)) = C
    generalize √u = r at hr hr0 ⊢
    rw [hr]
    field_simp
    ring
  · refine (((hL.sin.div_const 2).add (hL.cos.const_mul (π / 4))).div hs hr0).congr_deriv ?_
    beta_reduce
    generalize sin (π / 4 * (log u - log u1)) = S
    generalize cos (π / 4 * (log u - log u1)) = C
    generalize √u = r at hr hr0 ⊢
    rw [hr]
    field_simp
    ring

/-- 定理（重）：λ² = κ が小さいと、解は [0, π/2 − u_c] のどこかで 0 以下になる -/
theorem must_vanish {uc κ : ℝ} (h0 : 0 < uc) (h1 : uc * exp 4 ≤ π / 2) (hκ : κ ≤ (3 / 4 - (π / 4) ^ 2) / (uc * exp 4) ^ 2)
    {v w : ℝ → ℝ} (hs : IsSol (qN (sin uc) κ) v w) : ∃ x ∈ Icc 0 (π / 2 - uc), v x ≤ 0 := by
  by_contra hn
  push_neg at hn
  have hpi := pi_pos
  have he : 1 ≤ exp 4 := one_le_exp (by norm_num)
  have hu1 : uc ≤ uc * exp 4 := le_mul_of_one_le_right h0.le he
  have hc0 : 0 ≤ 3 / 4 - (π / 4) ^ 2 := by nlinarith [pi_lt_d2]
  have hm := mono_Icc (a := uc) (b := uc * exp 4)
    (f := fun u => (sin (π / 4 * (log u - log uc)) / 2 + π / 4 * cos (π / 4 * (log u - log uc))) / √u * v (π / 2 - u)
      + √u * sin (π / 4 * (log u - log uc)) * w (π / 2 - u))
    (f' := fun u => √u * sin (π / 4 * (log u - log uc)) * v (π / 2 - u)
      * (-(1 / 4 + (π / 4) ^ 2) / u ^ 2 - qN (sin uc) κ (π / 2 - u)))
    (fun u hu => by
      have hup : 0 < u := h0.trans_le hu.1
      obtain ⟨g1, g2⟩ := test_two (u1 := uc) hup
      have hx : HasDerivAt (fun u : ℝ => π / 2 - u) (-1) u := (hasDerivAt_id' u).const_sub (π / 2)
      have dv : HasDerivAt (fun u : ℝ => v (π / 2 - u)) (w (π / 2 - u) * -1) u := (hs (π / 2 - u)).1.comp u hx
      have dw : HasDerivAt (fun u : ℝ => w (π / 2 - u)) (qN (sin uc) κ (π / 2 - u) * v (π / 2 - u) * -1) u :=
        (hs (π / 2 - u)).2.comp u hx
      refine ((g2.mul dv).add (g1.mul dw)).congr_deriv ?_
      ring)
    (fun u hu => by
      have hup : 0 < u := h0.trans_le hu.1
      have hu2 : u ≤ π / 2 := hu.2.trans h1
      have pv := hn (π / 2 - u) ⟨by linarith, by linarith [hu.1]⟩
      have l1 : log uc ≤ log u := log_le_log h0 hu.1
      have l2 : log u ≤ log uc + 4 := by
        have := log_le_log hup hu.2
        rwa [log_mul h0.ne' (exp_pos 4).ne', log_exp] at this
      have ps : 0 ≤ sin (π / 4 * (log u - log uc)) :=
        sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
      have su : 0 < sin u := sin_pos_of_pos_of_lt_pi hup (by linarith)
      have mx : max (cos (π / 2 - u)) (sin uc) = sin u := by
        rw [cos_pi_div_two_sub]
        exact max_eq_left (sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu2 hu.1)
      have i1 : u⁻¹ ^ 2 ≤ (sin u)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.2 hup.le) (inv_anti₀ su (sin_le hup.le)) 2
      have i2 : (3 / 4 - (π / 4) ^ 2) / (uc * exp 4) ^ 2 ≤ (3 / 4 - (π / 4) ^ 2) / u ^ 2 :=
        div_le_div_of_nonneg_left hc0 (by positivity) (pow_le_pow_left₀ hup.le hu.2 2)
      have key : 0 ≤ -(1 / 4 + (π / 4) ^ 2) / u ^ 2 - qN (sin uc) κ (π / 2 - u) := by
        unfold qN
        rw [mx]
        have e : -(1 / 4 + (π / 4) ^ 2) / u ^ 2 - ((3 / 4 - (π / 4) ^ 2) / u ^ 2 - u⁻¹ ^ 2) = 0 := by
          field_simp
          ring
        linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) ps) pv.le) key)
    (left_mem_Icc.2 hu1) (right_mem_Icc.2 hu1) hu1
  beta_reduce at hm
  have e1 : π / 4 * (log uc - log uc) = 0 := by rw [sub_self, mul_zero]
  have e2 : π / 4 * (log (uc * exp 4) - log uc) = π := by
    rw [log_mul h0.ne' (exp_pos 4).ne', log_exp]
    ring
  rw [e1, e2, sin_zero, cos_zero, sin_pi, cos_pi] at hm
  have p1 := hn (π / 2 - uc) ⟨by linarith, le_rfl⟩
  have p2 := hn (π / 2 - uc * exp 4) ⟨by linarith, by linarith⟩
  have q1 : 0 < (0 / 2 + π / 4 * 1) / √uc * v (π / 2 - uc) := by
    have := sqrt_pos.2 h0
    have : 0 < 0 / 2 + π / 4 * 1 := by linarith
    positivity
  have q2 : 0 < (π / 4) / √(uc * exp 4) * v (π / 2 - uc * exp 4) := by
    have := sqrt_pos.2 (mul_pos h0 (exp_pos 4))
    positivity
  have e3 : (0 / 2 + π / 4 * -1) / √(uc * exp 4) * v (π / 2 - uc * exp 4)
      = -((π / 4) / √(uc * exp 4) * v (π / 2 - uc * exp 4)) := by ring
  rw [e3, mul_zero, mul_zero, zero_mul, zero_mul] at hm
  linarith

/-- 補題（中）：初期値が 0 の解は 0 -/
theorem sol_zero {q v w : ℝ → ℝ} (hq : Continuous q) (hs : IsSol q v w) (v0 : v 0 = 0) (w0 : w 0 = 0) (x : ℝ) : v x = 0 := by
  obtain ⟨v2, w2, h2, a2, b2⟩ := second_order_global hq x 0 1
  have k := wronskian_const hs h2 x 0
  rw [a2, b2, v0, w0] at k
  linarith

/-- 補題（中）：係数が偶関数で v′(0) = 0 なら、解は偶関数 -/
theorem sol_even {q v w : ℝ → ℝ} (hq : Continuous q) (he : ∀ x, q (-x) = q x) (hs : IsSol q v w) (w0 : w 0 = 0) (x : ℝ) :
    v (-x) = v x := by
  have h : IsSol q (fun x => v (-x) - v x) (fun x => w (-x) * -1 - w x) := fun y => by
    have hn : HasDerivAt (fun y : ℝ => -y) (-1) y := hasDerivAt_neg' y
    have a1 : HasDerivAt (fun y : ℝ => v (-y)) (w (-y) * -1) y := (hs (-y)).1.comp y hn
    have a2 : HasDerivAt (fun y : ℝ => w (-y)) (q (-y) * v (-y) * -1) y := (hs (-y)).2.comp y hn
    refine ⟨a1.sub (hs y).1, ((a2.mul_const (-1)).sub (hs y).2).congr_deriv ?_⟩
    rw [he]
    ring
  have := sol_zero hq h (by simp) (by simp [w0]) x
  linarith

/-- 増えるモードの存在（定理・重）。λ² = κ は下限 (3/4 − π²/16)/(u_c e⁴)² と上限 1/sin²u_c の間にあり、v は接合の内側で正、接合で 0 -/
theorem neck_mode {uc : ℝ} (h0 : 0 < uc) (h1 : uc * exp 4 ≤ π / 2) :
    ∃ κ : ℝ, (3 / 4 - (π / 4) ^ 2) / (uc * exp 4) ^ 2 ≤ κ ∧ κ ≤ (sin uc)⁻¹ ^ 2 ∧ ∃ v w : ℝ → ℝ, IsSol (qN (sin uc) κ) v w ∧
      v 0 = 1 ∧ (∀ x, v (-x) = v x) ∧ (∀ x, |x| < π / 2 - uc → 0 < v x) ∧ v (π / 2 - uc) = 0 := by
  have hpi := pi_pos
  have he : 1 < exp 4 := one_lt_exp_iff.2 (by norm_num)
  have hu1 : uc < uc * exp 4 := lt_mul_of_one_lt_right h0 he
  have sc : 0 < sin uc := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hle : (3 / 4 - (π / 4) ^ 2) / (uc * exp 4) ^ 2 ≤ (sin uc)⁻¹ ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have : 1 ≤ (sin uc)⁻¹ * (uc * exp 4) := by
      rw [inv_mul_eq_div, one_le_div sc]
      exact (sin_le h0.le).trans hu1.le
    nlinarith [sq_nonneg (π / 4)]
  obtain ⟨κ, hκ, v, w, hs, v0, w0, hp, hz⟩ := shooting_interval (p := qN (sin uc)) (R := π / 2 - uc) (C := 1) hle (by linarith)
    zero_le_one (qN_cont sc)
    (fun k _ k' _ x _ => by
      unfold qN
      rw [sub_sub_sub_cancel_right, one_mul])
    (fun v w hs _ _ => must_vanish h0 h1 le_rfl hs)
    (fun v w hs v0 w0 x hx => stay_pos hs (b := 0) (fun y _ => by
      unfold qN
      have m := le_max_right (cos y) (sin uc)
      exact sub_nonneg.2 (pow_le_pow_left₀ (inv_nonneg.2 (sc.le.trans m)) (inv_anti₀ sc m) 2))
      (by rw [v0]; exact one_pos) w0.ge x hx.1)
  have ev := sol_even (qN_cont sc κ) (fun x => by unfold qN; rw [cos_neg]) hs w0
  refine ⟨κ, hκ.1, hκ.2, v, w, hs, v0, ev, fun x hx => ?_, hz⟩
  rcases le_total 0 x with h | h
  · exact hp x ⟨h, (le_abs_self x).trans_lt hx⟩
  · rw [← ev]
    exact hp (-x) ⟨by linarith, (neg_le_abs x).trans_lt hx⟩

end CFT.NeckGrowth

