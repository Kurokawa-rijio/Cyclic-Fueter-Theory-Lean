/-
  VI.6 の段 2：作用素 P = ∫_ℝ B V(u) B du、B = T(1) − T(2)。

  * `decay`：‖T(t)(1 − T(s))x‖ ≤ (s/t)‖x‖（s, t > 0）。A = T(s) について a_j = ⟨A^j(1 − A)x, x⟩、b_j = ⟨A^j(1 − A)²x, x⟩ = a_j − a_{j+1} とおき、
    どちらも 0 以上で単調減少であることと望遠鏡和だけを使う（スペクトル定理は使わない）。
  * `sandwich`：‖B V(u) B x‖ ≤ e^{−|u|}‖x‖。だから P は Bochner 積分として収束し（`P_int`）、有界で対称（`P_symm`）。
  標準の表現 (V(u)ψ)(k) = e^{u/2}ψ(e^u k) では P = |φ⟩⟨φ|、φ(k) = (e^{−k} − e^{−2k})/√k（この文は型にはない注）。
-/
import CFT.Quantum.AffineSemigroupFrullani
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.InnerProductSpace.Adjoint

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

theorem T_mul_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) : R.T s (R.T t x) = R.T (s + t) x := by
  rw [R.T_add s t hs ht]
  rfl

theorem decay_nat {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (x : H) : ((n : ℝ) + 1) * ‖R.T (n * s) (x - R.T s x)‖ ≤ ‖x‖ := by
  set w := x - R.T s x
  set c : ℕ → ℝ := fun j => ‖R.T (j * s / 2) x‖ ^ 2
  set b : ℕ → ℝ := fun j => ‖R.T (j * s / 2) w‖ ^ 2
  have js : ∀ j : ℕ, 0 ≤ (j : ℝ) * s := fun j => mul_nonneg (Nat.cast_nonneg j) hs
  have hlf : ∀ j : ℕ, 0 ≤ (j : ℝ) * s / 2 := fun j => by linarith [js j]
  have st : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * s = j * s + s := fun j => by
    push_cast
    ring
  have step : ∀ i j : ℕ, i ≤ j → (i : ℝ) * s / 2 ≤ j * s / 2 := fun i j ij => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr ij) hs
    linarith
  have cm : ∀ i j : ℕ, i ≤ j → c j ≤ c i := fun i j ij => pow_le_pow_left₀ (norm_nonneg _) (norm_anti R x (hlf i) (step i j ij)) 2
  have bm : ∀ i j : ℕ, i ≤ j → b j ≤ b i := fun i j ij => pow_le_pow_left₀ (norm_nonneg _) (norm_anti R w (hlf i) (step i j ij)) 2
  -- b_j = a_j − a_{j+1}、a_j = c_j − c_{j+1}
  have key : ∀ j : ℕ, b j = (c j - c (j + 1)) - (c (j + 1) - c (j + 2)) := fun j => by
    have f : ∀ i : ℕ, ((c i : ℝ) : ℂ) = inner (R.T (i * s) x) x := fun i => (form_eq R (js i) x).symm
    have g : ((b j : ℝ) : ℂ) = inner (R.T (j * s) w) w := (form_eq R (js j) w).symm
    have e1 : R.T (j * s) (R.T s x) = R.T ((j + 1 : ℕ) * s) x := by rw [T_mul_apply R (js j) hs, st]
    have e2 : (inner (R.T (j * s) x) (R.T s x) : ℂ) = inner (R.T ((j + 1 : ℕ) * s) x) x := by
      rw [← R.T_symm s hs, T_mul_apply R hs (js j), st, add_comm]
    have e3 : (inner (R.T ((j + 1 : ℕ) * s) x) (R.T s x) : ℂ) = inner (R.T ((j + 2 : ℕ) * s) x) x := by
      rw [← R.T_symm s hs, T_mul_apply R hs (js (j + 1)), show ((j + 2 : ℕ) : ℝ) * s = s + ((j + 1 : ℕ) : ℝ) * s by push_cast; ring]
    have t : ((b j : ℝ) : ℂ) = (((c j - c (j + 1)) - (c (j + 1) - c (j + 2)) : ℝ) : ℂ) := by
      rw [g]
      push_cast
      rw [f j, f (j + 1), f (j + 2)]
      show inner (R.T (j * s) (x - R.T s x)) (x - R.T s x) = _
      rw [map_sub, e1, inner_sub_left, inner_sub_right, inner_sub_right, e2, e3]
    exact Complex.ofReal_injective t
  have an : ∀ j, 0 ≤ c j - c (j + 1) := fun j => sub_nonneg.mpr (cm j (j + 1) (Nat.le_succ j))
  have bn : ∀ j, 0 ≤ b j := fun j => sq_nonneg _
  have am : ∀ i j : ℕ, i ≤ j → c j - c (j + 1) ≤ c i - c (i + 1) := fun i j ij => by
    induction ij with
    | refl => exact le_rfl
    | @step m _ ih => linarith [key m, bn m]
  have s1 : ((n : ℝ) + 1) * (c n - c (n + 1)) ≤ ‖x‖ ^ 2 := by
    have h := Finset.sum_range_sub' c (n + 1)
    have l : ∑ _i ∈ Finset.range (n + 1), (c n - c (n + 1)) ≤ ∑ i ∈ Finset.range (n + 1), (c i - c (i + 1)) :=
      Finset.sum_le_sum fun i hi => am i n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    rw [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at l
    push_cast at l
    have c0 : c 0 = ‖x‖ ^ 2 := by
      show ‖R.T (((0 : ℕ) : ℝ) * s / 2) x‖ ^ 2 = ‖x‖ ^ 2
      rw [Nat.cast_zero, zero_mul, zero_div, R.T_zero]
      rfl
    have : 0 ≤ c (n + 1) := sq_nonneg _
    linarith
  have s2 : ((n : ℝ) + 1) * b (n + n) ≤ c n - c (n + 1) := by
    have h := Finset.sum_range_sub' (fun i => c (n + i) - c (n + i + 1)) (n + 1)
    have l : ∑ _i ∈ Finset.range (n + 1), b (n + n)
        ≤ ∑ i ∈ Finset.range (n + 1), ((c (n + i) - c (n + i + 1)) - (c (n + (i + 1)) - c (n + (i + 1) + 1))) :=
      Finset.sum_le_sum fun i hi => (bm (n + i) (n + n) (by have := Finset.mem_range.mp hi; omega)).trans (key (n + i)).le
    rw [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at l
    push_cast at l
    have := an (n + (n + 1))
    simp only [add_zero] at l
    linarith
  have e : b (n + n) = ‖R.T (n * s) w‖ ^ 2 := by
    show ‖R.T (((n + n : ℕ) : ℝ) * s / 2) w‖ ^ 2 = _
    rw [show ((n + n : ℕ) : ℝ) * s / 2 = n * s by push_cast; ring]
  have n1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [e] at s2
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg x) |>.2
  calc (((n : ℝ) + 1) * ‖R.T (n * s) w‖) ^ 2 = ((n : ℝ) + 1) * (((n : ℝ) + 1) * ‖R.T (n * s) w‖ ^ 2) := by ring
    _ ≤ ((n : ℝ) + 1) * (c n - c (n + 1)) := mul_le_mul_of_nonneg_left s2 n1
    _ ≤ ‖x‖ ^ 2 := s1

/-- 種類：定理。‖T(t)(1 − T(s))x‖ ≤ (s/t)‖x‖ -/
theorem decay {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : H) : ‖R.T t (x - R.T s x)‖ ≤ s / t * ‖x‖ := by
  set n := ⌊t / s⌋₊
  have a : (n : ℝ) * s ≤ t := by
    rw [← le_div_iff₀ hs]
    exact Nat.floor_le (div_pos ht hs).le
  have b : t < ((n : ℝ) + 1) * s := by
    rw [← div_lt_iff₀ hs]
    exact Nat.lt_floor_add_one _
  have c := decay_nat R hs.le n x
  have d := norm_anti R (x - R.T s x) (mul_nonneg (Nat.cast_nonneg n) hs.le) a
  have n1 : 0 < (n : ℝ) + 1 := by positivity
  have p := norm_nonneg (R.T t (x - R.T s x))
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  calc ‖R.T t (x - R.T s x)‖ * t ≤ ‖R.T t (x - R.T s x)‖ * (((n : ℝ) + 1) * s) := mul_le_mul_of_nonneg_left b.le p
    _ = s * (((n : ℝ) + 1) * ‖R.T t (x - R.T s x)‖) := by ring
    _ ≤ s * (((n : ℝ) + 1) * ‖R.T (n * s) (x - R.T s x)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d n1.le) hs.le
    _ ≤ s * ‖x‖ := mul_le_mul_of_nonneg_left c hs.le

/-! ### B と P -/

/-- B_r = T(r) − T(2r)（定義） -/
noncomputable def B (r : ℝ) : H →L[ℂ] H := R.T r - R.T (2 * r)

theorem B_apply {r : ℝ} (hr : 0 ≤ r) (x : H) : B R r x = R.T r (x - R.T r x) := by
  show R.T r x - R.T (2 * r) x = _
  rw [map_sub, T_mul_apply R hr hr, two_mul]

theorem T_comm_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) : R.T s (R.T t x) = R.T t (R.T s x) := by
  rw [T_mul_apply R hs ht, T_mul_apply R ht hs, add_comm]

theorem B_symm {r : ℝ} (hr : 0 ≤ r) (x y : H) : (inner (B R r x) y : ℂ) = inner x (B R r y) := by
  show inner (R.T r x - R.T (2 * r) x) y = inner x (R.T r y - R.T (2 * r) y)
  rw [inner_sub_left, inner_sub_right, R.T_symm r hr, R.T_symm (2 * r) (by linarith)]

theorem V_B (u : ℝ) {r : ℝ} (hr : 0 ≤ r) (x : H) : R.V u (B R r x) = B R (rexp u * r) (R.V u x) := by
  have c : ∀ t, 0 ≤ t → R.V u (R.T t x) = R.T (rexp u * t) (R.V u x) := fun t ht => by
    have := congrArg (fun A : H →L[ℂ] H => A x) (R.comm u t ht)
    exact this
  show R.V u (R.T r x - R.T (2 * r) x) = R.T (rexp u * r) (R.V u x) - R.T (2 * (rexp u * r)) (R.V u x)
  rw [map_sub, c r hr, c (2 * r) (by linarith), show rexp u * (2 * r) = 2 * (rexp u * r) by ring]

/-- ‖B_a B_b x‖ ≤ (b/a)‖x‖ -/
theorem BB_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : H) : ‖B R a (B R b x)‖ ≤ b / a * ‖x‖ := by
  have h1 : ‖B R a (B R b x)‖ ≤ ‖R.T a (B R b x)‖ := by
    rw [B_apply R ha.le]
    have p : R.T a (B R b x - R.T a (B R b x)) = R.T a (B R b x) - R.T a (R.T a (B R b x)) := map_sub _ _ _
    -- (1 − T(a)) は縮小：‖y − T(a)y‖ ≤ ‖y‖
    rw [p]
    set y := R.T a (B R b x)
    have f := form_eq R ha.le y
    have q : ‖y - R.T a y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have n := @norm_sub_sq ℂ H _ _ _ y (R.T a y)
      have r : RCLike.re (inner y (R.T a y) : ℂ) = ‖R.T (a / 2) y‖ ^ 2 := by
        rw [← R.T_symm a ha.le, f]
        exact Complex.ofReal_re _
      have m := norm_anti R y (by linarith : 0 ≤ a / 2) (by linarith : a / 2 ≤ a)
      have m2 := pow_le_pow_left₀ (norm_nonneg _) m 2
      rw [n, r]
      linarith [sq_nonneg ‖R.T (a / 2) y‖]
    exact abs_le_of_sq_le_sq' q (norm_nonneg y) |>.2
  refine h1.trans ?_
  rw [B_apply R hb.le, T_comm_apply R ha.le hb.le]
  exact (R.T_le b hb.le _).trans (decay R hb ha x)

theorem B_comm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : H) : B R a (B R b x) = B R b (B R a x) := by
  have c := @T_comm_apply H _ _ R
  show R.T a (R.T b x - R.T (2 * b) x) - R.T (2 * a) (R.T b x - R.T (2 * b) x)
    = R.T b (R.T a x - R.T (2 * a) x) - R.T (2 * b) (R.T a x - R.T (2 * a) x)
  rw [map_sub, map_sub, map_sub, map_sub, c ha hb, c ha (by linarith : 0 ≤ 2 * b), c (by linarith : 0 ≤ 2 * a) hb,
    c (by linarith : 0 ≤ 2 * a) (by linarith : 0 ≤ 2 * b)]
  abel

/-- 種類：定理。‖B V(u) B x‖ ≤ e^{−|u|}‖x‖ -/
theorem sandwich (u : ℝ) (x : H) : ‖B R 1 (R.V u (B R 1 x))‖ ≤ rexp (-|u|) * ‖x‖ := by
  rw [V_B R u zero_le_one, mul_one]
  have e := Real.exp_pos u
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, B_comm R zero_le_one e.le]
    refine (BB_le R e one_pos _).trans_eq ?_
    rw [R.V_norm, Real.exp_neg, one_div]
  · rw [abs_of_nonpos h, neg_neg]
    refine (BB_le R one_pos e _).trans_eq ?_
    rw [R.V_norm, div_one]

theorem exp_abs_int : Integrable fun u : ℝ => rexp (-|u|) := by
  have h : IntegrableOn (fun u : ℝ => rexp (-u)) (Ioi 0) := by
    by_contra n
    have k := integral_exp_neg_Ioi_zero
    rw [integral_undef n] at k
    exact zero_ne_one k
  have h1 : IntegrableOn (fun u : ℝ => rexp (-|u|)) (Ioi 0) :=
    h.congr_fun (fun u hu => by
      have hu' : (0 : ℝ) < u := hu
      show rexp (-u) = rexp (-|u|)
      rw [abs_of_pos hu']) measurableSet_Ioi
  have h2 : IntegrableOn (fun u : ℝ => rexp (-|u|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun (fun u hu => by
      have hu' : u ≤ 0 := hu
      show rexp u = rexp (-|u|)
      rw [abs_of_nonpos hu', neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

theorem sandwich_cont (x : H) : Continuous fun u => B R 1 (R.V u (B R 1 x)) := (B R 1).continuous.comp (R.V_cont _)

theorem P_int (x : H) : Integrable fun u => B R 1 (R.V u (B R 1 x)) :=
  (exp_abs_int.mul_const ‖x‖).mono' (sandwich_cont R x).aestronglyMeasurable (Eventually.of_forall fun u => sandwich R u x)

variable [CompleteSpace H]

/-- P = ∫ B V(u) B du（定義） -/
noncomputable def P : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ u, B R 1 (R.V u (B R 1 x))
      map_add' := fun x y => by
        simp only [map_add]
        exact integral_add (P_int R x) (P_int R y)
      map_smul' := fun c x => by
        have e : ∀ u, B R 1 (R.V u (B R 1 (c • x))) = c • B R 1 (R.V u (B R 1 x)) := fun u => by
          rw [_root_.map_smul, _root_.map_smul, _root_.map_smul]
        simp only [e, RingHom.id_apply]
        exact integral_smul c _ } (∫ u : ℝ, rexp (-|u|)) fun x => by
    rw [← integral_mul_right]
    exact norm_integral_le_of_norm_le (exp_abs_int.mul_const ‖x‖) (Eventually.of_forall fun u => sandwich R u x)

theorem P_apply (x : H) : P R x = ∫ u, B R 1 (R.V u (B R 1 x)) := rfl

theorem V_adj (u : ℝ) (x y : H) : (inner (R.V u x) y : ℂ) = inner x (R.V (-u) y) := by
  have iso : ∀ a b : H, (inner (R.V u a) (R.V u b) : ℂ) = inner a b := fun a b =>
    (LinearIsometry.mk (R.V u : H →ₗ[ℂ] H) (R.V_norm u)).inner_map_map a b
  have e : R.V u (R.V (-u) y) = y := by
    have := congrArg (fun A : H →L[ℂ] H => A y) (R.V_add u (-u))
    rw [add_neg_cancel, R.V_zero] at this
    exact this.symm
  rw [← iso x (R.V (-u) y), e]

theorem P_inner (x y : H) : (inner x (P R y) : ℂ) = ∫ u, (inner x (B R 1 (R.V u (B R 1 y))) : ℂ) :=
  (integral_inner (P_int R y) x).symm

/-- 種類：定理。P は対称 -/
theorem P_symm (x y : H) : (inner (P R x) y : ℂ) = inner x (P R y) := by
  have a : (inner (P R x) y : ℂ) = ∫ u, (inner (B R 1 (R.V u (B R 1 x))) y : ℂ) := by
    rw [← inner_conj_symm, P_inner, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun u => inner_conj_symm _ _)
  rw [a, P_inner, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show inner (B R 1 (R.V (-u) (B R 1 x))) y = inner x (B R 1 (R.V u (B R 1 y)))
  rw [B_symm R zero_le_one, V_adj, neg_neg, B_symm R zero_le_one]

end CFT.PhysInner
