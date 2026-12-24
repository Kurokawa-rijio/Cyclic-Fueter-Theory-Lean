/-
  線形の常微分方程式 y′ = A(t)y の、実数全体での解の存在（Volterra の級数）と、
  2 階の方程式 v″ = q v の、x → ∞ で減衰する解の存在。

  * `linear_global`：A が連続なら、どの初期値についても ℝ 全体の解がある。
  * `second_order_global`：q が連続なら v″ = q v の解が、どの初期条件についても ℝ 全体にある。
  * `recessive_solution`：[a, ∞) で q ≥ 1 なら、[a, ∞) で 0 < u(x) ≤ 1/cosh(x − a)、u′ ≤ 0 の、0 でない解がある。
    x 方向の減衰する状態（放物柱関数）と、閉じ込めのポテンシャルの Green 関数の両方に使う。
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

set_option maxHeartbeats 2000000

open Set Filter Topology MeasureTheory

namespace CFT.LinearOde -- 再+

section Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Volterra の級数の項（定義）：y₀ は定数、y_{n+1}(t) = ∫₀ᵗ A(s)y_n(s)ds -/
noncomputable def vt (A : ℝ → E →L[ℝ] E) (y0 : E) : ℕ → ℝ → E
  | 0 => fun _ => y0
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, A s (vt A y0 n s)

theorem vt_cont {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (y0 : E) (n : ℕ) : Continuous (vt A y0 n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_iff_continuousAt.2 fun t =>
      ((hA.clm_apply ih).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem vt_deriv {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (y0 : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (vt A y0 (n + 1)) (A t (vt A y0 n t)) t :=
  ((hA.clm_apply (vt_cont hA y0 n)).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- 評価（中）：|t| ≤ R で ‖A‖ ≤ K なら ‖y_n(t)‖ ≤ ‖y₀‖(K|t|)ⁿ/n! -/
theorem vt_bound {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (y0 : E) {R K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t, |t| ≤ R → ‖A t‖ ≤ K) (n : ℕ) : ∀ t, |t| ≤ R → ‖vt A y0 n t‖ ≤ ‖y0‖ * (K * |t|) ^ n / n.factorial := by
  induction n with
  | zero =>
    intro t _
    simp [vt]
  | succ n ih =>
    intro t ht
    have h1 : ‖vt A y0 (n + 1) t‖ ≤ ∫ s in Ι (0 : ℝ) t, ‖A s (vt A y0 n s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm_Ioc
    have h2 : ∫ s in Ι (0 : ℝ) t, ‖A s (vt A y0 n s)‖
        ≤ ∫ s in Ι (0 : ℝ) t, (‖y0‖ * K ^ (n + 1) / n.factorial) * |s - 0| ^ n := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_uIoc fun s hs => ?_
      · exact ((hA.clm_apply (vt_cont hA y0 n)).norm.integrableOn_uIcc).mono_set uIoc_subset_uIcc
      · exact (Continuous.integrableOn_uIcc (by fun_prop)).mono_set uIoc_subset_uIcc
      · have hs' : |s| ≤ |t| := by
          rcases le_total 0 t with h | h
          · rw [uIoc_of_le h] at hs
            rw [abs_of_pos hs.1, abs_of_nonneg h]
            exact hs.2
          · rw [uIoc_of_ge h] at hs
            rw [abs_of_nonpos hs.2, abs_of_nonpos h]
            linarith [hs.1]
        have hsR := hs'.trans ht
        rw [sub_zero]
        calc ‖A s (vt A y0 n s)‖ ≤ ‖A s‖ * ‖vt A y0 n s‖ := (A s).le_opNorm _
          _ ≤ K * (‖y0‖ * (K * |s|) ^ n / n.factorial) :=
              mul_le_mul (hK s hsR) (ih s hsR) (norm_nonneg _) hK0
          _ = _ := by rw [mul_pow, pow_succ]; ring
    refine (h1.trans h2).trans (le_of_eq ?_)
    rw [integral_mul_left, integral_pow_abs_sub_uIoc, sub_zero, Nat.factorial_succ]
    push_cast
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_pow]
    field_simp
    ring

/-- 線形の方程式の大域の解（定理・重） -/
theorem linear_global {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (y0 : E) :
    ∃ y : ℝ → E, y 0 = y0 ∧ ∀ t, HasDerivAt y (A t (y t)) t := by
  have hb : ∀ R : ℝ, ∃ K, 0 ≤ K ∧ ∀ t, |t| ≤ R → ‖A t‖ ≤ K := by
    intro R
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hA.continuousOn
    exact ⟨|K|, abs_nonneg K, fun t ht => (hK t (abs_le.1 ht)).trans (le_abs_self K)⟩
  have hz : ∀ n, vt A y0 (n + 1) 0 = 0 := fun n => intervalIntegral.integral_same
  have hsum : ∀ t, Summable fun n => vt A y0 n t := by
    intro t
    obtain ⟨K, hK0, hK⟩ := hb |t|
    refine Summable.of_norm_bounded (fun n => ‖y0‖ * ((K * |t|) ^ n / n.factorial))
      ((Real.summable_pow_div_factorial _).mul_left _) fun n => ?_
    beta_reduce
    rw [← mul_div_assoc]
    exact vt_bound hA y0 hK0 hK n t le_rfl
  refine ⟨fun t => ∑' n, vt A y0 n t, ?_, fun t => ?_⟩
  · show ∑' n, vt A y0 n 0 = y0
    rw [tsum_eq_single 0 fun n hn => ?_]
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hz m
  · obtain ⟨K, hK0, hK⟩ := hb (|t| + 1)
    have ho : IsOpen (Ioo (-(|t| + 1)) (|t| + 1)) := isOpen_Ioo
    have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have h0 : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) := ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
    have hd := hasDerivAt_tsum_of_isPreconnected (g := fun n t => vt A y0 (n + 1) t)
      (g' := fun n t => A t (vt A y0 n t)) (u := fun n => K * ‖y0‖ * ((K * (|t| + 1)) ^ n / n.factorial))
      ((Real.summable_pow_div_factorial _).mul_left _) ho isPreconnected_Ioo
      (fun n s _ => vt_deriv hA y0 n s) (fun n s hs => ?_) h0
      ((summable_nat_add_iff 1).2 (hsum 0)) ht
    · have e1 : (fun t => ∑' n, vt A y0 n t) = fun t => y0 + ∑' n, vt A y0 (n + 1) t :=
        funext fun s => tsum_eq_zero_add (hsum s)
      rw [e1]
      refine (hd.const_add y0).congr_deriv ?_
      show ∑' n, A t (vt A y0 n t) = A t (y0 + ∑' n, vt A y0 (n + 1) t)
      rw [← congrFun e1 t]
      exact ((A t).map_tsum (hsum t)).symm
    · have hs' : |s| ≤ |t| + 1 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
      calc ‖A s (vt A y0 n s)‖ ≤ ‖A s‖ * ‖vt A y0 n s‖ := (A s).le_opNorm _
        _ ≤ K * (‖y0‖ * (K * |s|) ^ n / n.factorial) :=
            mul_le_mul (hK s hs') (vt_bound hA y0 hK0 hK n s hs') (norm_nonneg _) hK0
        _ ≤ K * (‖y0‖ * (K * (|t| + 1)) ^ n / n.factorial) := by gcongr
        _ = _ := by ring

end Volterra

/-- 2 階の方程式 v″ = q v の解の組 (v, v′)（定義） -/
def IsSol (q v w : ℝ → ℝ) : Prop := ∀ x, HasDerivAt v (w x) x ∧ HasDerivAt w (q x * v x) x

/-- 2 階の方程式の大域の解（定理・中）。仮定：q は連続 -/
theorem second_order_global {q : ℝ → ℝ} (hq : Continuous q) (a c d : ℝ) :
    ∃ v w : ℝ → ℝ, IsSol q v w ∧ v a = c ∧ w a = d := by
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0 + q (t + a) • (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hA : Continuous A := continuous_const.add ((hq.comp (continuous_id.add continuous_const)).smul continuous_const)
  have eA : ∀ t p, A t p = (p.2, q (t + a) * p.1) := fun t p => by
    refine Prod.ext ?_ ?_
    · show p.2 + q (t + a) * 0 = p.2
      ring
    · show 0 + q (t + a) * p.1 = q (t + a) * p.1
      ring
  obtain ⟨y, y0, hy⟩ := linear_global hA (c, d)
  refine ⟨fun x => (y (x - a)).1, fun x => (y (x - a)).2, fun x => ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x => y (x - a)) (A (x - a) (y (x - a))) x := by
      have h := (hy (x - a)).scomp x ((hasDerivAt_id' x).sub_const a)
      rw [one_smul] at h
      exact h
    rw [eA] at h1
    have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h1
    have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h1
    refine ⟨h2, h3.congr_deriv ?_⟩
    show q (x - a + a) * (y (x - a)).1 = q x * (y (x - a)).1
    rw [sub_add_cancel]
  · show (y (a - a)).1 = c
    rw [sub_self, y0]
  · show (y (a - a)).2 = d
    rw [sub_self, y0]

/-- 補題（軽）：[b, ∞) で微分が 0 以上なら単調 -/
theorem mono_Ici {f f' : ℝ → ℝ} {b : ℝ} (hf : ∀ x, b ≤ x → HasDerivAt f (f' x) x) (h : ∀ x, b ≤ x → 0 ≤ f' x) :
    MonotoneOn f (Ici b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici b) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Ici] at hx
    exact (hf x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    rw [(hf x (le_of_lt hx)).deriv]
    exact h x (le_of_lt hx)

/-- 増大（定理・重）：[b, ∞) で q ≥ 1、v(b) > 0、v′(b) ≥ 0 なら v(x) ≥ v(b)cosh(x − b)、v′(x) ≥ 0 -/
theorem growth {q v w : ℝ → ℝ} (hs : IsSol q v w) {b : ℝ} (hq : ∀ x, b ≤ x → 1 ≤ q x) (hv : 0 < v b) (hw : 0 ≤ w b) :
    ∀ x, b ≤ x → v b * Real.cosh (x - b) ≤ v x ∧ 0 ≤ w x := by
  have h1 : ∀ x, b ≤ x → 0 ≤ v x * w x := by
    have hm := mono_Ici (f := fun x => v x * w x) (f' := fun x => w x * w x + v x * (q x * v x)) (b := b)
      (fun x _ => (hs x).1.mul (hs x).2) fun x hx => by
        beta_reduce
        nlinarith [mul_self_nonneg (w x), mul_nonneg (zero_le_one.trans (hq x hx)) (mul_self_nonneg (v x))]
    intro x hx
    exact (mul_nonneg hv.le hw).trans (hm left_mem_Ici hx hx)
  have h2 : ∀ x, b ≤ x → v b * v b ≤ v x * v x := by
    have hm := mono_Ici (f := fun x => v x * v x) (f' := fun x => w x * v x + v x * w x) (b := b)
      (fun x _ => (hs x).1.mul (hs x).1) fun x hx => by
        beta_reduce
        nlinarith [h1 x hx]
    exact fun x hx => hm left_mem_Ici hx hx
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hs x).1.continuousAt
  have h3 : ∀ x, b ≤ x → 0 < v x := by
    intro x hx
    by_contra hn
    push_neg at hn
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx cv.continuousOn ⟨hn, hv.le⟩
    have h := h2 y hy.1
    rw [hy0, mul_zero] at h
    exact absurd h (not_le.2 (mul_pos hv hv))
  have h4 : ∀ x, b ≤ x → 0 ≤ w x := fun x hx => nonneg_of_mul_nonneg_right (h1 x hx) (h3 x hx)
  have dc : ∀ x, HasDerivAt (fun x => Real.cosh (x - b)) (Real.sinh (x - b)) x := fun x => by
    simpa using ((hasDerivAt_id' x).sub_const b).cosh
  have dsn : ∀ x, HasDerivAt (fun x => Real.sinh (x - b)) (Real.cosh (x - b)) x := fun x => by
    simpa using ((hasDerivAt_id' x).sub_const b).sinh
  have h5 : ∀ x, b ≤ x → 0 ≤ w x * Real.cosh (x - b) - v x * Real.sinh (x - b) := by
    have hm := mono_Ici (f := fun x => w x * Real.cosh (x - b) - v x * Real.sinh (x - b))
      (f' := fun x => (q x * v x * Real.cosh (x - b) + w x * Real.sinh (x - b))
        - (w x * Real.sinh (x - b) + v x * Real.cosh (x - b))) (b := b)
      (fun x _ => ((hs x).2.mul (dc x)).sub ((hs x).1.mul (dsn x))) fun x hx => by
        have := mul_nonneg (mul_nonneg (sub_nonneg.2 (hq x hx)) (h3 x hx).le) (Real.cosh_pos (x - b)).le
        beta_reduce
        nlinarith
    intro x hx
    have h := hm left_mem_Ici hx hx
    simp only [sub_self, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero] at h
    exact hw.trans h
  have h6 := mono_Ici (f := fun x => v x / Real.cosh (x - b))
    (f' := fun x => (w x * Real.cosh (x - b) - v x * Real.sinh (x - b)) / Real.cosh (x - b) ^ 2) (b := b)
    (fun x _ => (hs x).1.div (dc x) (Real.cosh_pos _).ne') fun x hx => div_nonneg (h5 x hx) (sq_nonneg _)
  intro x hx
  refine ⟨?_, h4 x hx⟩
  have h := h6 left_mem_Ici hx hx
  simp only [sub_self, Real.cosh_zero, div_one] at h
  exact (le_div_iff₀ (Real.cosh_pos _)).1 h

/-- Wronski の行列式は一定（計算・中） -/
theorem wronskian_const {q v w v2 w2 : ℝ → ℝ} (h1 : IsSol q v w) (h2 : IsSol q v2 w2) (x y : ℝ) :
    v x * w2 x - w x * v2 x = v y * w2 y - w y * v2 y := by
  refine is_const_of_deriv_eq_zero (f := fun x => v x * w2 x - w x * v2 x)
    (fun x => (((h1 x).1.mul (h2 x).2).sub ((h1 x).2.mul (h2 x).1)).differentiableAt) (fun x => ?_) x y
  rw [(((h1 x).1.mul (h2 x).2).sub ((h1 x).2.mul (h2 x).1)).deriv]
  ring

/-- 減衰する解（定理・重）：q が連続で [a, ∞) で q ≥ 1 なら、v″ = q v の解 u で、
    [a, ∞) の上で 0 < u(x) ≤ 1/cosh(x − a)、u′(x) ≤ 0 のものがある -/
theorem recessive_solution {q : ℝ → ℝ} (hq : Continuous q) {a : ℝ} (h1 : ∀ x, a ≤ x → 1 ≤ q x) :
    ∃ u u' : ℝ → ℝ, IsSol q u u' ∧ ∀ x, a ≤ x → 0 < u x ∧ u x ≤ 1 / Real.cosh (x - a) ∧ u' x ≤ 0 := by
  obtain ⟨v, w, hv, va, wa⟩ := second_order_global hq a 1 0
  obtain ⟨v2, w2, hv2, v2a, w2a⟩ := second_order_global hq a 0 1
  have W : ∀ x, v x * w2 x - w x * v2 x = 1 := fun x => by
    rw [wronskian_const hv hv2 x a, va, wa, w2a, v2a]
    norm_num
  have g := growth hv h1 (by rw [va]; exact one_pos) (by rw [wa])
  have vp : ∀ x, a ≤ x → 0 < v x := fun x hx => by
    have h := (g x hx).1
    rw [va, one_mul] at h
    exact (Real.cosh_pos _).trans_le h
  have dr : ∀ x, a ≤ x → HasDerivAt (fun x => v2 x / v x) (1 / v x ^ 2) x := fun x hx => by
    refine ((hv2 x).1.div (hv x).1 (vp x hx).ne').congr_deriv ?_
    congr 1
    linear_combination W x
  -- r(s) − r(x) ≤ 1/v(x)²
  have key : ∀ x, a ≤ x → ∀ s, x ≤ s → v2 s / v s - v2 x / v x ≤ 1 / v x ^ 2 := by
    intro x hx s hxs
    have gx := growth hv (fun y hy => h1 y (hx.trans hy)) (vp x hx) (g x hx).2
    have dT : ∀ s, HasDerivAt (fun s => Real.sinh (s - x) / Real.cosh (s - x)) (1 / Real.cosh (s - x) ^ 2) s := fun s => by
      have d1 : HasDerivAt (fun x_1 => Real.sinh (x_1 - x)) (Real.cosh (s - x)) s := by
        simpa using ((hasDerivAt_id' s).sub_const x).sinh
      have d2 : HasDerivAt (fun x_1 => Real.cosh (x_1 - x)) (Real.sinh (s - x)) s := by
        simpa using ((hasDerivAt_id' s).sub_const x).cosh
      refine (d1.div d2 (Real.cosh_pos _).ne').congr_deriv ?_
      congr 1
      linear_combination Real.cosh_sq_sub_sinh_sq (s - x)
    have hm := mono_Ici (f := fun s => 1 / v x ^ 2 * (Real.sinh (s - x) / Real.cosh (s - x)) - v2 s / v s)
      (f' := fun s => 1 / v x ^ 2 * (1 / Real.cosh (s - x) ^ 2) - 1 / v s ^ 2) (b := x)
      (fun s hs => ((dT s).const_mul _).sub (dr s (hx.trans hs))) fun s hs => by
        have h := (gx s hs).1
        have hp : 0 < v x * Real.cosh (s - x) := mul_pos (vp x hx) (Real.cosh_pos _)
        have h' : (v x * Real.cosh (s - x)) ^ 2 ≤ v s ^ 2 := pow_le_pow_left hp.le h 2
        have h'' := one_div_le_one_div_of_le (pow_pos hp 2) h'
        have e : 1 / v x ^ 2 * (1 / Real.cosh (s - x) ^ 2) = 1 / (v x * Real.cosh (s - x)) ^ 2 := by
          rw [div_mul_div_comm, one_mul, mul_pow]
        rw [sub_nonneg, e]
        exact h''
    have h := hm left_mem_Ici hxs hxs
    simp only [sub_self, Real.sinh_zero, zero_div, mul_zero, zero_sub] at h
    have ht : Real.sinh (s - x) / Real.cosh (s - x) ≤ 1 := by
      rw [div_le_one (Real.cosh_pos _)]
      exact (Real.sinh_lt_cosh _).le
    have h3 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 1 / v x ^ 2)
    linarith
  have rm : StrictMonoOn (fun x => v2 x / v x) (Ici a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici a) (fun x hx => (dr x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(dr x (le_of_lt hx)).deriv]
    exact one_div_pos.2 (pow_pos (vp x (le_of_lt hx)) 2)
  have ub : ∀ x, a ≤ x → ∀ y ∈ (fun x => v2 x / v x) '' Ici a, y ≤ v2 x / v x + 1 / v x ^ 2 := by
    rintro x hx y ⟨s, hs, rfl⟩
    have hp : 0 < 1 / v x ^ 2 := one_div_pos.2 (pow_pos (vp x hx) 2)
    rcases le_total x s with h | h
    · linarith [key x hx s h]
    · have h2 : v2 s / v s ≤ v2 x / v x := rm.monotoneOn hs hx h
      show v2 s / v s ≤ _
      linarith
  have ne : ((fun x => v2 x / v x) '' Ici a).Nonempty := ⟨_, a, left_mem_Ici, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = sSup ((fun x => v2 x / v x) '' Ici a) := ⟨_, rfl⟩
  have J1 : ∀ x, a ≤ x → J ≤ v2 x / v x + 1 / v x ^ 2 := fun x hx => by
    rw [hJ]
    exact csSup_le ne (ub x hx)
  have J2 : ∀ x, a ≤ x → v2 x / v x < J := fun x hx => by
    have h1 : v2 x / v x < v2 (x + 1) / v (x + 1) :=
      rm hx (show a ≤ x + 1 by linarith) (by linarith)
    have h2 : v2 (x + 1) / v (x + 1) ≤ J := by
      rw [hJ]
      exact le_csSup ⟨_, ub a le_rfl⟩ ⟨x + 1, show a ≤ x + 1 by linarith, rfl⟩
    exact h1.trans_le h2
  have su : IsSol q (fun x => J * v x - v2 x) fun x => J * w x - w2 x := fun x =>
    ⟨((hv x).1.const_mul J).sub (hv2 x).1, (((hv x).2.const_mul J).sub (hv2 x).2).congr_deriv (by ring)⟩
  have ue : ∀ x, a ≤ x → J * v x - v2 x = v x * (J - v2 x / v x) := fun x hx => by
    have := (vp x hx).ne'
    field_simp
  have up : ∀ x, a ≤ x → 0 < J * v x - v2 x := fun x hx => by
    rw [ue x hx]
    exact mul_pos (vp x hx) (sub_pos.2 (J2 x hx))
  have ul : ∀ x, a ≤ x → J * v x - v2 x ≤ 1 / Real.cosh (x - a) := fun x hx => by
    have h1 : J * v x - v2 x ≤ 1 / v x := by
      rw [ue x hx]
      have h2 := mul_le_mul_of_nonneg_left (show J - v2 x / v x ≤ 1 / v x ^ 2 by linarith [J1 x hx]) (vp x hx).le
      refine h2.trans (le_of_eq ?_)
      have := (vp x hx).ne'
      field_simp
      ring
    have h3 := (g x hx).1
    rw [va, one_mul] at h3
    exact h1.trans (one_div_le_one_div_of_le (Real.cosh_pos _) h3)
  refine ⟨_, _, su, fun x hx => ⟨up x hx, ul x hx, ?_⟩⟩
  by_contra hn
  push_neg at hn
  obtain ⟨m, hm⟩ : ∃ m, m = J * w x - w2 x := ⟨_, rfl⟩
  have hn' : 0 < m := by
    rw [hm]
    exact hn
  have m1 := mono_Ici (f := fun y => J * w y - w2 y) (f' := fun y => q y * (J * v y - v2 y)) (b := x)
    (fun y _ => (su y).2) fun y hy => mul_nonneg (zero_le_one.trans (h1 y (hx.trans hy))) (up y (hx.trans hy)).le
  have m2 := mono_Ici (f := fun y => (J * v y - v2 y) - m * y) (f' := fun y => (J * w y - w2 y) - m * 1) (b := x)
    (fun y _ => (su y).1.sub ((hasDerivAt_id' y).const_mul m)) fun y hy => by
      have h : J * w x - w2 x ≤ J * w y - w2 y := m1 left_mem_Ici hy hy
      beta_reduce
      rw [mul_one, hm]
      linarith
  have hy : x ≤ x + 1 / m := by linarith [one_div_pos.2 hn']
  have h4 : J * v x - v2 x - m * x ≤ J * v (x + 1 / m) - v2 (x + 1 / m) - m * (x + 1 / m) := m2 left_mem_Ici hy hy
  have h5 : m * (x + 1 / m) = m * x + 1 := by
    rw [mul_add, mul_one_div_cancel hn'.ne']
  have h6 := ul (x + 1 / m) (hx.trans hy)
  have h7 : 1 / Real.cosh (x + 1 / m - a) ≤ 1 := by
    rw [div_le_one (Real.cosh_pos _)]
    exact Real.one_le_cosh _
  linarith [up x hx]

end CFT.LinearOde
