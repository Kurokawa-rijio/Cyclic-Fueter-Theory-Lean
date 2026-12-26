/-
  X.10-C（5）：丸い球面のまわりでの、二次と三次の係数。

  トレースのない対数の変形 φ = (ε/k, …, −ε/(10 − k), …)（a = e^{ε/k}、b = e^{−ε/(10−k)}、S⁹ ⊂ ℝ¹⁰）について、e(ε) = F(t(ε))/F(1)、t = e^{−2λε}、
  λ = 1/k + 1/(10 − k)。λε² = tr φ²、(1/k² − 1/(10−k)²)ε³ = tr φ³。
    e(0) = 1、e′(0) = 0、e″(0)ε²/2! = (77/540) tr φ²、e‴(0)ε³/3! = −(11/540) tr φ³
  数値の 0.14259、−0.02037 は 77/540、−11/540 である（`cubic_coeff`）。
-/
import CFT.Unification.EllipsoidMonotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace CFT.SphereVar

open Finset MeasureTheory Filter Topology

set_option maxHeartbeats 1000000

/-- 点 x での値 a、1 階の微分 b、2 階の微分 c（定義、実際の微分） -/
def J2 (f : ℝ → ℝ) (x a b c : ℝ) : Prop := ∃ g : ℝ → ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) ∧ f x = a ∧ g x = b ∧ HasDerivAt g c x

theorem J2.const (k x : ℝ) : J2 (fun _ => k) x k 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun y => hasDerivAt_const y k, rfl, rfl, hasDerivAt_const x 0⟩

theorem J2.id (x : ℝ) : J2 (fun t => t) x x 1 0 :=
  ⟨fun _ => 1, Eventually.of_forall fun y => hasDerivAt_id' y, rfl, rfl, hasDerivAt_const x 1⟩

theorem J2.add {f g : ℝ → ℝ} {x a b c a' b' c' : ℝ} (h : J2 f x a b c) (k : J2 g x a' b' c') :
    J2 (fun t => f t + g t) x (a + a') (b + b') (c + c') := by
  obtain ⟨f1, h1, h2, h3, h4⟩ := h
  obtain ⟨g1, k1, k2, k3, k4⟩ := k
  refine ⟨fun t => f1 t + g1 t, ?_, by beta_reduce; rw [h2, k2], by beta_reduce; rw [h3, k3], h4.add k4⟩
  filter_upwards [h1, k1] with y a b using a.add b

theorem J2.mul {f g : ℝ → ℝ} {x a b c a' b' c' : ℝ} (h : J2 f x a b c) (k : J2 g x a' b' c') :
    J2 (fun t => f t * g t) x (a * a') (b * a' + a * b') (c * a' + 2 * (b * b') + a * c') := by
  obtain ⟨f1, h1, h2, h3, h4⟩ := h
  obtain ⟨g1, k1, k2, k3, k4⟩ := k
  refine ⟨fun t => f1 t * g t + f t * g1 t, ?_, by beta_reduce; rw [h2, k2], by beta_reduce; rw [h2, h3, k2, k3], ?_⟩
  · filter_upwards [h1, k1] with y a b using a.mul b
  · refine ((h4.mul k1.self_of_nhds).add (h1.self_of_nhds.mul k4)).congr_deriv ?_
    rw [h2, h3, k2, k3]
    ring

theorem J2.inv {f : ℝ → ℝ} {x a b c : ℝ} (h : J2 f x a b c) (ha : a ≠ 0) :
    J2 (fun t => (f t)⁻¹) x a⁻¹ (-b / a ^ 2) (2 * b ^ 2 / a ^ 3 - c / a ^ 2) := by
  obtain ⟨f1, h1, h2, h3, h4⟩ := h
  have h0 : f x ≠ 0 := by rw [h2]; exact ha
  have hd := h1.self_of_nhds
  refine ⟨fun t => -f1 t / f t ^ 2, ?_, by beta_reduce; rw [h2], by beta_reduce; rw [h2, h3], ?_⟩
  · filter_upwards [h1, hd.continuousAt.eventually_ne h0] with y a b using a.inv b
  · refine ((h4.neg).div (hd.pow 2) (pow_ne_zero 2 h0)).congr_deriv ?_
    rw [h2, h3]
    push_cast
    field_simp
    ring

theorem J2.comp {f h : ℝ → ℝ} {x c p q a2 b2 c2 : ℝ} (k : J2 h x p q c)
    (hh : J2 f p a2 b2 c2) : J2 (fun t => f (h t)) x a2 (b2 * q) (c2 * q ^ 2 + b2 * c) := by
  obtain ⟨h1, k1, k2, k3, k4⟩ := k
  obtain ⟨f1, l1, l2, l3, l4⟩ := hh
  have hd := k1.self_of_nhds
  have ct : Tendsto h (𝓝 x) (𝓝 p) := by rw [← k2]; exact hd.continuousAt
  subst k2
  refine ⟨fun t => f1 (h t) * h1 t, ?_, l2, by beta_reduce; rw [l3, k3], ?_⟩
  · filter_upwards [k1, ct.eventually l1] with y a b using b.comp y a
  · refine ((l4.comp x hd).mul k4).congr_deriv ?_
    show c2 * h1 x * h1 x + f1 (h x) * c = _
    rw [l3, k3]
    ring

theorem J2.congr {f : ℝ → ℝ} {x a b c a' b' c' : ℝ} (h : J2 f x a b c) (h1 : a = a') (h2 : b = b') (h3 : c = c') : J2 f x a' b' c' := by
  subst h1 h2 h3
  exact h

variable {N : ℕ} {c : Fin N → ℝ}

/-- 補題（中）：J(j, s) の t = 1 での値と微分 -/
theorem J2_JJ (hc : ∀ i, c i = 0 ∨ c i = 1) (j : ℕ) (s : ℝ) :
    J2 (JJ c j s) 1 (sint fun x => qq c x ^ j) (s * sint fun x => qq c x ^ (j + 1)) (s * ((s - 1) * sint fun x => qq c x ^ (j + 2))) := by
  have e : ∀ i r, JJ c i r 1 = sint fun x => qq c x ^ i := fun i r => sint_congr fun x _ => by
    rw [sub_self, zero_mul, add_zero, Real.one_rpow, mul_one]
  refine ⟨fun t => s * JJ c (j + 1) (s - 1) t, ?_, e j s, by beta_reduce; rw [e], ?_⟩
  · filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with t ht using JJ_deriv hc j s ht
  · have h := (JJ_deriv hc (j + 1) (s - 1) one_pos).const_mul s
    rwa [e] at h

/-- 平均の差 Δ(t) = Q₃/W₃ − Q₁/W₁（定義） -/
noncomputable def DD (c : Fin N → ℝ) (κ n t : ℝ) : ℝ := W3 c κ n t 1 * (W3 c κ n t 0)⁻¹ + -1 * (W1 c κ n t 1 * (W1 c κ n t 0)⁻¹)

/-- 計算（重）：N = 10、n = 9、k = 1, …, 9 での Δ の値と微分 -/
theorem DD_jet {c : Fin 10 → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) {k : ℕ} (hk : 1 ≤ k) (hk9 : k ≤ 9) (hκ : ∑ i, c i = k) :
    ∃ b d : ℝ, J2 (DD c k 9) 1 0 b d ∧ 7 * b * (-2 * (1 / (k : ℝ) + 1 / (10 - k))) = 2 * (77 / 540) ∧
      7 * (1 / (k : ℝ) + 1 / (10 - k)) * ((d + b) * (4 * (1 / (k : ℝ) + 1 / (10 - k)) ^ 2))
        = 6 * -(11 / 540) * (1 / (k : ℝ) ^ 2 - 1 / (10 - k) ^ 2) := by
  have hm : 0 < sint fun x : V 10 => qq c x ^ 0 := by
    have := vol_pos (N := 10) (by norm_num)
    unfold vol at this
    simpa only [pow_zero] using this
  have m1 := moment_step hc 0
  have m2 := moment_step hc 1
  have m3 := moment_step hc 2
  rw [hκ] at m1 m2 m3
  have two : J2 (fun t : ℝ => t ^ 2) 1 1 2 2 := by
    have h := (J2.id 1).mul (J2.id 1)
    have e : (fun t : ℝ => t ^ 2) = fun t => t * t := funext fun t => pow_two t
    rw [e]
    exact h.congr (by norm_num) (by norm_num) (by norm_num)
  have three : J2 (fun t : ℝ => t ^ 3) 1 1 3 6 := by
    have h := two.mul (J2.id 1)
    have e : (fun t : ℝ => t ^ 3) = fun t => t ^ 2 * t := funext fun t => pow_succ t 2
    rw [e]
    exact h.congr (by norm_num) (by norm_num) (by norm_num)
  have K : ∀ r : ℝ, J2 (fun _ => r) 1 r 0 0 := fun r => J2.const r 1
  have h1 : J2 (eE1 k 9) 1 _ _ _ := ((K ((k : ℝ) - 1)).mul (J2.id 1)).add (K (9 - (k : ℝ)))
  have h2 : J2 (eE2 k 9) 1 _ _ _ := (((K (((k : ℝ) - 1) * (k - 2) / 2)).mul two).add
    ((K (((k : ℝ) - 1) * (9 - k))).mul (J2.id 1))).add (K ((9 - (k : ℝ)) * (9 - k - 1) / 2))
  have h3 : J2 (eE3 k 9) 1 _ _ _ := ((((K (((k : ℝ) - 1) * (k - 2) * (k - 3) / 6)).mul three).add
    ((K (((k : ℝ) - 1) * (k - 2) / 2 * (9 - k))).mul two)).add
    (((K ((k : ℝ) - 1)).mul (J2.id 1)).mul (K ((9 - (k : ℝ)) * (9 - k - 1) / 2)))).add (K ((9 - (k : ℝ)) * (9 - k - 1) * (9 - k - 2) / 6))
  have w1 : ∀ j, J2 (fun t => W1 c k 9 t j) 1 _ _ _ := fun j =>
    (h1.mul (J2_JJ hc j (-(1 / 2)))).add ((J2.id 1).mul (J2_JJ hc j (-(3 / 2))))
  have w3 : ∀ j, J2 (fun t => W3 c k 9 t j) 1 _ _ _ := fun j =>
    (h3.mul (J2_JJ hc j (-(3 / 2)))).add ((h2.mul (J2.id 1)).mul (J2_JJ hc j (-(5 / 2))))
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, mul_zero, add_zero, Nat.reduceAdd] at m1 m2 m3
  have g10 := w1 0
  have g11 := w1 1
  have g30 := w3 0
  have g31 := w3 1
  simp only [zero_add, Nat.reduceAdd] at g10 g11 g30 g31
  generalize sint (fun x : V 10 => qq c x ^ 0) = m at *
  have x1 : sint (fun x : V 10 => qq c x ^ 1) = k / 10 * m := by linarith
  have x2 : sint (fun x : V 10 => qq c x ^ 2) = (k + 2) / 12 * (k / 10 * m) := by rw [← x1]; linarith
  have x3 : sint (fun x : V 10 => qq c x ^ 3) = (k + 4) / 14 * ((k + 2) / 12 * (k / 10 * m)) := by rw [← x2]; linarith
  rw [x3, x2, x1] at g11 g31
  rw [x2, x1] at g10 g30
  have hm0 := hm.ne'
  have a10 : J2 (fun t => W1 c k 9 t 0) 1 (9 * m) _ _ := g10.congr (by ring) rfl rfl
  have a30 : J2 (fun t => W3 c k 9 t 0) 1 (84 * m) _ _ := g30.congr (by ring) rfl rfl
  have k0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have k1 : (10 : ℝ) - k ≠ 0 := by
    have : (k : ℝ) ≤ 9 := by exact_mod_cast hk9
    linarith
  have hD := (g31.mul (a30.inv (by positivity))).add ((K (-1)).mul (g11.mul (a10.inv (by positivity))))
  refine ⟨_, _, hD.congr ?_ rfl rfl, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-- 定理（重）：二次と三次の係数。e(ε) = F(e^{−2λε})/F(1) の、実際の 1〜3 階の微分 -/
theorem cubic_coeff {c : Fin 10 → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) {k : ℕ} (hk : 1 ≤ k) (hk9 : k ≤ 9) (hκ : ∑ i, c i = k) :
    ∃ g : ℝ → ℝ, (∀ ε, HasDerivAt (fun ε : ℝ => FF c k 9 (Real.exp (-2 * (1 / (k : ℝ) + 1 / (10 - k)) * ε)) / FF c k 9 1) (g ε) ε) ∧
      J2 g 0 0 (2 * (77 / 540) * (1 / (k : ℝ) + 1 / (10 - k))) (6 * -(11 / 540) * (1 / (k : ℝ) ^ 2 - 1 / (10 - k) ^ 2)) := by
  set lam := 1 / (k : ℝ) + 1 / (10 - k) with hlam
  have hS : ∀ {t : ℝ}, 0 < t → SS c k 9 t ≠ 0 ∧ 0 < JJ c 0 (1 / 2) t := fun {t} ht => by
    obtain ⟨p1, p2, -⟩ := eE_pos (n := 9) hk hk9 (by norm_num) ht
    have a := J0_pos hc ht (by norm_num) (-(1 / 2))
    have b := J0_pos hc ht (by norm_num) (-(3 / 2))
    simp only [Nat.cast_ofNat] at p1 p2
    refine ⟨?_, J0_pos hc ht (by norm_num) _⟩
    unfold SS
    have := mul_pos p2 a
    have := mul_nonneg (mul_nonneg p1 ht.le) b.le
    linarith
  have F1 : FF c k 9 1 ≠ 0 := by
    obtain ⟨a, b⟩ := hS one_pos
    unfold FF
    rw [Real.one_rpow, one_mul]
    exact mul_ne_zero a (Real.rpow_pos_of_pos b _).ne'
  have dt : ∀ ε, HasDerivAt (fun ε : ℝ => Real.exp (-2 * lam * ε)) (-2 * lam * Real.exp (-2 * lam * ε)) ε := fun ε =>
    (((hasDerivAt_id' ε).const_mul (-2 * lam)).exp).congr_deriv (by ring)
  have he : ∀ ε, HasDerivAt (fun ε : ℝ => FF c k 9 (Real.exp (-2 * lam * ε)) / FF c k 9 1)
      ((7 * lam * DD c k 9 (Real.exp (-2 * lam * ε))) * (FF c k 9 (Real.exp (-2 * lam * ε)) / FF c k 9 1)) ε := fun ε => by
    have ht := Real.exp_pos (-2 * lam * ε)
    obtain ⟨a, b⟩ := hS ht
    have h := ((F_deriv hc ht (by norm_num) hκ (by norm_num) a b).comp ε (dt ε)).div_const (FF c k 9 1)
    refine h.congr_deriv ?_
    unfold DD
    generalize Real.exp (-2 * lam * ε) = t at *
    have := ht.ne'
    simp only [div_eq_mul_inv]
    have ti : t⁻¹ * t = 1 := inv_mul_cancel₀ this
    rw [mul_inv]
    linear_combination (FF c k 9 t * 7 * lam * (W3 c k 9 t 1 * (W3 c k 9 t 0)⁻¹ - W1 c k 9 t 1 * (W1 c k 9 t 0)⁻¹) * (FF c k 9 1)⁻¹) * ti
  obtain ⟨b, d, hD, e1, e2⟩ := DD_jet hc hk hk9 hκ
  have hE : J2 (fun ε : ℝ => Real.exp (-2 * lam * ε)) 0 1 (-2 * lam) ((-2 * lam) ^ 2) :=
    ⟨fun ε => -2 * lam * Real.exp (-2 * lam * ε), Eventually.of_forall dt, by simp, by simp,
      ((dt 0).const_mul (-2 * lam)).congr_deriv (by rw [mul_zero, Real.exp_zero]; ring)⟩
  have hG := (J2.const (7 * lam) 0).mul (hE.comp hD)
  have hG1 := hG
  obtain ⟨g1, k1, k2', k3, k4⟩ := hG1
  have k2 : 7 * lam * DD c k 9 (Real.exp (-2 * lam * 0)) = 7 * lam * 0 := k2'
  have e0 : FF c k 9 (Real.exp (-2 * lam * 0)) / FF c k 9 1 = 1 := by
    rw [mul_zero, Real.exp_zero, div_self F1]
  have hF : J2 (fun ε : ℝ => FF c k 9 (Real.exp (-2 * lam * ε)) / FF c k 9 1) 0 1 0 (g1 0) := by
    refine ⟨_, Eventually.of_forall he, e0, ?_, ?_⟩
    · beta_reduce
      rw [k2]
      ring
    · refine (k1.self_of_nhds.mul (he 0)).congr_deriv ?_
      beta_reduce
      rw [e0]
      have : 7 * lam * DD c k 9 (Real.exp (-2 * lam * 0)) = 0 := by rw [k2]; ring
      rw [this]
      ring
  refine ⟨_, he, (hG.mul hF).congr (by ring) ?_ ?_⟩
  · linear_combination lam * e1
  · linear_combination e2

end CFT.SphereVar

