/-
  波束の重なりの積分（VI.8-B の道具）。

  F(s) = exp(k(e^{−is} − 1) + i(δ + k − 1/2)s) の |s| ≤ π/2 での積分は、Gauss 関数 G(s) = exp(−ks²/2 + iδs) の全体の積分に近い
  （GaussOverlapInt.lean）。ここでは |s| ≤ π/2 での各点の比較 ‖F − G‖ ≤ e^{−ks²/5}(|s|/2 + 9k|s|³/8) を示す（`in_bound`、δ によらない）。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Real.Pi.Bounds

namespace CFT.Overlap

open Complex hiding abs_of_nonneg

/-- 重なりの関数（定義） -/
noncomputable def F (k δ s : ℝ) : ℂ := cexp (k * (cexp (-(s * I)) - 1) + (δ + k - 1 / 2) * s * I)
/-- Gauss 関数（定義） -/
noncomputable def G (k δ s : ℝ) : ℂ := cexp (-(k / 2) * s ^ 2 + δ * s * I)

/-- 補題（中）：|s| ≤ π/2 で s²/2 − s⁴/16 ≤ 1 − cos s -/
theorem cos_up {s : ℝ} (hs : |s| ≤ Real.pi / 2) : s ^ 2 / 2 - s ^ 4 / 16 ≤ 1 - Real.cos s := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → t ^ 2 / 2 - t ^ 4 / 16 ≤ 1 - Real.cos t := fun t h0 h1 => by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have hp := Real.pi_lt_d2
      have t2 : t / 2 ≤ 1 := by linarith
      have k := Real.sin_gt_sub_cube (by linarith : 0 < t / 2) t2
      have e : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_sq' (t / 2)
        have h3 := Real.cos_two_mul (t / 2)
        rw [mul_div_cancel₀ t (two_ne_zero)] at h3
        linarith
      have p : 0 ≤ t / 2 - (t / 2) ^ 3 / 4 := by nlinarith [sq_nonneg (t / 2)]
      have q := pow_le_pow_left₀ p k.le 2
      rw [e]
      nlinarith [sq_nonneg (t ^ 3)]
  have := key |s| (abs_nonneg s) hs
  rwa [Real.cos_abs, _root_.sq_abs, show |s| ^ 4 = s ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, _root_.sq_abs]] at this

/-- 補題（中）：|s| ≤ π/2 で |s − sin s| ≤ |s|³ -/
theorem sin_up {s : ℝ} (hs : |s| ≤ Real.pi / 2) : |s - Real.sin s| ≤ |s| ^ 3 := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → |t - Real.sin t| ≤ t ^ 3 := fun t h0 h1 => by
    have a := Real.sin_le h0
    rw [abs_of_nonneg (by linarith)]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · rcases le_total t 1 with h2 | h2
      · have := Real.sin_gt_sub_cube h h2
        have : 0 ≤ t ^ 3 := by positivity
        linarith
      · have b : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
        have : t ≤ t ^ 3 := by nlinarith [sq_nonneg t]
        linarith
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    have := key s h hs
    rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h] at hs
    have := key (-s) (by linarith) hs
    rw [Real.sin_neg] at this
    rw [abs_of_nonpos h, ← abs_neg]
    convert this using 2
    ring

theorem F_eq (k δ s : ℝ) : F k δ s = ((Real.exp (-(k * (1 - Real.cos s))) : ℝ) : ℂ) * cexp (((k * (s - Real.sin s) - s / 2 : ℝ) : ℂ) * I) * cexp ((δ * s : ℝ) * I) := by
  have e : cexp (-(s * I)) = Real.cos s - Real.sin s * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  unfold F
  rw [e, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem G_eq (k δ s : ℝ) : G k δ s = ((Real.exp (-(k / 2 * s ^ 2)) : ℝ) : ℂ) * cexp ((δ * s : ℝ) * I) := by
  unfold G
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem G_norm (k δ s : ℝ) : ‖G k δ s‖ = Real.exp (-(k / 2 * s ^ 2)) := by
  rw [G_eq, norm_mul, norm_real, Complex.norm_eq_abs (cexp _), abs_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem F_norm (k δ s : ℝ) : ‖F k δ s‖ = Real.exp (-(k * (1 - Real.cos s))) := by
  rw [F_eq, norm_mul, norm_mul, norm_real, Complex.norm_eq_abs (cexp _), Complex.norm_eq_abs (cexp _), abs_exp_ofReal_mul_I, abs_exp_ofReal_mul_I,
    mul_one, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- 補題（中）：|e^{iθ} − 1| ≤ |θ| -/
theorem ph_le (θ : ℝ) : ‖cexp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have h : ‖cexp ((θ : ℂ) * I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Complex.norm_eq_abs, Complex.sq_abs, normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re, sub_im, add_im, mul_im, zero_add, one_im, sub_zero]
    rw [_root_.sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.one_sub_sq_div_two_le_cos (x := θ)]
  exact le_of_sq_le_sq h (abs_nonneg _)

/-- 定理（中・主）：|s| ≤ π/2 での比較 -/
theorem in_bound {k : ℝ} (hk : 0 < k) (δ : ℝ) {s : ℝ} (hs : |s| ≤ Real.pi / 2) :
    ‖F k δ s - G k δ s‖ ≤ Real.exp (-(k / 5 * s ^ 2)) * (|s| / 2 + 9 / 8 * k * |s| ^ 3) := by
  have hp := Real.pi_lt_d2
  have s0 := abs_nonneg s
  have s2 : s ^ 2 = |s| ^ 2 := (_root_.sq_abs s).symm
  have s4 : s ^ 4 = |s| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, _root_.sq_abs]
  have c1 := cos_up hs
  have c2 := Real.one_sub_sq_div_two_le_cos (x := s)
  set A := k * (1 - Real.cos s) with hA
  set A0 := k / 2 * s ^ 2 with hA0
  set θ := k * (s - Real.sin s) - s / 2 with hθ
  have a1 : k / 5 * s ^ 2 ≤ A := by
    have : s ^ 2 / 5 ≤ 1 - Real.cos s := by
      refine le_trans ?_ c1
      have : s ^ 2 ≤ 3 := by rw [s2]; nlinarith
      nlinarith [sq_nonneg s]
    rw [hA]; nlinarith
  have a2 : A ≤ A0 := by rw [hA, hA0]; nlinarith
  have a3 : A0 - A ≤ k * |s| ^ 3 / 8 := by
    have h1 : A0 - A ≤ k * (s ^ 4 / 16) := by rw [hA, hA0]; nlinarith
    have h2 : s ^ 4 ≤ 2 * |s| ^ 3 := by
      rw [s4]
      have : 0 ≤ |s| ^ 3 := by positivity
      nlinarith
    nlinarith
  have t1 : |θ| ≤ k * |s| ^ 3 + |s| / 2 := by
    rw [hθ]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hk, abs_div, _root_.abs_two]
    have := mul_le_mul_of_nonneg_left (sin_up hs) hk.le
    linarith
  have e : F k δ s - G k δ s = (((Real.exp (-A) : ℝ) : ℂ) * (cexp ((θ : ℂ) * I) - 1) + ((Real.exp (-A) - Real.exp (-A0) : ℝ) : ℂ)) * cexp ((δ * s : ℝ) * I) := by
    rw [F_eq, G_eq, ← hA, ← hA0, ← hθ, ofReal_sub (Real.exp (-A))]
    ring
  have u1 : Real.exp (-A0) ≤ Real.exp (-A) := Real.exp_le_exp.2 (by linarith)
  have u2 : Real.exp (-A) - Real.exp (-A0) ≤ Real.exp (-A) * (A0 - A) := by
    have h1 := Real.add_one_le_exp (-(A0 - A))
    have h2 : Real.exp (-A0) = Real.exp (-A) * Real.exp (-(A0 - A)) := by rw [← Real.exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-A)).le
    rw [h2]
    linarith
  have u3 : Real.exp (-A) ≤ Real.exp (-(k / 5 * s ^ 2)) := Real.exp_le_exp.2 (by linarith)
  rw [e, norm_mul, Complex.norm_eq_abs (cexp ((δ * s : ℝ) * I)), abs_exp_ofReal_mul_I, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith)]
  have v1 := mul_le_mul_of_nonneg_left (ph_le θ) (Real.exp_pos (-A)).le
  have v2 : Real.exp (-A) * (|θ| + (A0 - A)) ≤ Real.exp (-(k / 5 * s ^ 2)) * (|s| / 2 + 9 / 8 * k * |s| ^ 3) :=
    mul_le_mul u3 (by linarith) (by linarith [abs_nonneg θ]) (Real.exp_pos _).le
  linarith

end CFT.Overlap
