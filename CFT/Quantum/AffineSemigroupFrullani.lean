/-
  VI.6 の段 1：物理的内積の要請 (P1)(P2) を半群で書いた定義と、作用素の Frullani の積分。

  k̂ = K̂ − K₀ > 0 を半群 T(t) = e^{−t k̂}（t ≥ 0）で、D̂ を伸縮の 1 径数ユニタリ群 V(u)（標準の表現では ψ(k) ↦ e^{u/2}ψ(e^u k)）で表す。
  * (P1) T(t) は自己共役、V(u) はユニタリ、どちらも強連続。交換関係は V(u)T(t) = T(e^u t)V(u)。
  * (P2) T(t) は縮小で、T(0) = 1、t → ∞ で T(t) → 0（強収束）。T(t) = T(t/2)² なので T(t) ≥ 0 は自動。
  要請を T(t)、V(u) で書くことを定義にする。この要請から k̂、D̂ の自己共役性が出る（`AffineGenerators`）。逆向き（Stone の定理）は `StoneHeadline`。
  交換関係は積分した形で要請する。無限小の形 [D̂, k̂] = iħk̂ だけからは、一般には出ない（反例は `InfinitesimalCounterexample`）。
  * `frullani`：0 で連続、単調減少で 0 に近づく g について ∫_ℝ (g(ae^u) − g(be^u)) du = log(b/a) g(0)。
  * `op_frullani`：∫_ℝ ⟨(T(ae^u) − T(be^u))y, x⟩ du = log(b/a) ⟨y, x⟩（a, b > 0、絶対収束）。
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-- 物理的内積の要請 (P1)(P2)（定義） -/
structure Rep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : ℝ → H →L[ℂ] H
  V : ℝ → H →L[ℂ] H
  T_zero : T 0 = 1
  T_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s * T t
  T_symm : ∀ t, 0 ≤ t → ∀ x y : H, inner (T t x) y = (inner x (T t y) : ℂ)
  T_le : ∀ t, 0 ≤ t → ∀ x : H, ‖T t x‖ ≤ ‖x‖
  T_cont : ∀ x : H, ContinuousOn (fun t => T t x) (Ici 0)
  T_lim : ∀ x : H, Tendsto (fun t => T t x) atTop (𝓝 0)
  V_zero : V 0 = 1
  V_add : ∀ u v, V (u + v) = V u * V v
  V_norm : ∀ u, ∀ x : H, ‖V u x‖ = ‖x‖
  V_cont : ∀ x : H, Continuous fun u => V u x
  comm : ∀ u t, 0 ≤ t → V u * T t = T (rexp u * t) * V u

/-! ### 実関数の Frullani の積分 -/

theorem window {h : ℝ → ℝ} (hc : Continuous h) (ha : Antitone h) {p q : ℝ} (pq : p ≤ q) (c : ℝ) :
    (q - p) * h (c + q) ≤ (∫ u in (c + p)..(c + q), h u) ∧ (∫ u in (c + p)..(c + q), h u) ≤ (q - p) * h (c + p) := by
  have le : c + p ≤ c + q := by linarith
  have i := hc.intervalIntegrable (μ := volume) (c + p) (c + q)
  constructor
  · have m := intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := h (c + q))) i fun u hu => ha hu.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at m
    linarith [show (c + q - (c + p)) * h (c + q) = (q - p) * h (c + q) by ring]
  · have m := intervalIntegral.integral_mono_on le i (intervalIntegrable_const (c := h (c + p))) fun u hu => ha hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at m
    linarith [show (c + q - (c + p)) * h (c + p) = (q - p) * h (c + p) by ring]

theorem window_lim {h : ℝ → ℝ} (hc : Continuous h) (ha : Antitone h) {p q L : ℝ} (pq : p ≤ q) {F : Filter ℝ}
    (l : ∀ r : ℝ, Tendsto (fun c => h (c + r)) F (𝓝 L)) :
    Tendsto (fun c => ∫ u in (c + p)..(c + q), h u) F (𝓝 ((q - p) * L)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ((l q).const_mul (q - p)) ((l p).const_mul (q - p))
    (fun c => (window hc ha pq c).1) fun c => (window hc ha pq c).2

/-- 種類：定理（Frullani の積分、単調な場合） -/
theorem frullani {g : ℝ → ℝ} (gc : ContinuousOn g (Ici 0)) (ga : AntitoneOn g (Ici 0)) (gl : Tendsto g atTop (𝓝 0))
    {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    Integrable (fun u => g (a * rexp u) - g (b * rexp u)) ∧ ∫ u, (g (a * rexp u) - g (b * rexp u)) = Real.log (b / a) * g 0 := by
  have hb : 0 < b := ha.trans_le ab
  set h : ℝ → ℝ := fun u => g (rexp u)
  have hc : Continuous h := gc.comp_continuous Real.continuous_exp fun u => (Real.exp_pos u).le
  have hm : Antitone h := fun u v uv => ga (Real.exp_pos u).le (Real.exp_pos v).le (Real.exp_le_exp.mpr uv)
  have e : ∀ {c : ℝ}, 0 < c → ∀ u, g (c * rexp u) = h (u + Real.log c) := fun {c} hc u => by
    show _ = g (rexp (u + Real.log c))
    rw [Real.exp_add, Real.exp_log hc, mul_comm]
  have lt : ∀ r : ℝ, Tendsto (fun c => h (c + r)) atTop (𝓝 0) := fun r =>
    gl.comp (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop r tendsto_id))
  have g0 : Tendsto g (𝓝[≥] 0) (𝓝 (g 0)) := gc 0 left_mem_Ici
  have lb : ∀ r : ℝ, Tendsto (fun c => h (c + r)) atBot (𝓝 (g 0)) := fun r => by
    refine g0.comp (tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atBot r tendsto_id),
      Eventually.of_forall fun c => (Real.exp_pos _).le⟩)
  have lab : Real.log a ≤ Real.log b := Real.log_le_log ha ab
  set f : ℝ → ℝ := fun u => g (a * rexp u) - g (b * rexp u)
  have fe : ∀ u, f u = h (u + Real.log a) - h (u + Real.log b) := fun u => by
    show g (a * rexp u) - g (b * rexp u) = _
    rw [e ha, e hb]
  have fn : ∀ u, 0 ≤ f u := fun u => by
    rw [fe]
    exact sub_nonneg.mpr (hm (by linarith))
  have fc : Continuous f := by
    rw [show f = fun u => h (u + Real.log a) - h (u + Real.log b) from funext fe]
    exact (hc.comp (continuous_id.add continuous_const)).sub (hc.comp (continuous_id.add continuous_const))
  have val : ∀ R : ℝ, ∫ u in (-R)..R, f u
      = (∫ u in (-R + Real.log a)..(-R + Real.log b), h u) - ∫ u in (R + Real.log a)..(R + Real.log b), h u := fun R => by
    have i : ∀ p q : ℝ, IntervalIntegrable h volume p q := fun p q => hc.intervalIntegrable p q
    have ii : ∀ c : ℝ, IntervalIntegrable (fun u => h (u + c)) volume (-R) R := fun c =>
      (hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    simp only [fe]
    rw [intervalIntegral.integral_sub (ii (Real.log a)) (ii (Real.log b)), intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_comp_add_right]
    have x := intervalIntegral.integral_add_adjacent_intervals (i (-R + Real.log a) (-R + Real.log b)) (i (-R + Real.log b) (R + Real.log b))
    have y := intervalIntegral.integral_add_adjacent_intervals (i (-R + Real.log a) (R + Real.log a)) (i (R + Real.log a) (R + Real.log b))
    linarith
  have L : Tendsto (fun R : ℝ => ∫ u in (-R)..R, f u) atTop (𝓝 (Real.log (b / a) * g 0)) := by
    have t1 := (window_lim hc hm lab lb).comp tendsto_neg_atTop_atBot
    have t2 := window_lim hc hm lab lt
    have t := t1.sub t2
    rw [mul_zero, sub_zero, ← Real.log_div hb.ne' ha.ne'] at t
    exact t.congr fun R => (val R).symm
  have fi : ∀ R : ℝ, IntegrableOn f (Ioc (-R) R) := fun R => (fc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have int : Integrable f := by
    refine integrable_of_intervalIntegral_norm_tendsto (Real.log (b / a) * g 0) fi tendsto_neg_atTop_atBot tendsto_id ?_
    refine L.congr fun R => intervalIntegral.integral_congr fun u _ => ?_
    exact (Real.norm_of_nonneg (fn u)).symm
  exact ⟨int, tendsto_nhds_unique (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id) L⟩

/-! ### 作用素の Frullani の積分 -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : Rep H)

/-- ⟨T(t)x, x⟩ = ‖T(t/2)x‖² -/
theorem form_eq {t : ℝ} (ht : 0 ≤ t) (x : H) : (inner (R.T t x) x : ℂ) = ((‖R.T (t / 2) x‖ ^ 2 : ℝ) : ℂ) := by
  have h : 0 ≤ t / 2 := by linarith
  have e : R.T t = R.T (t / 2) * R.T (t / 2) := by
    rw [← R.T_add _ _ h h, add_halves]
  rw [e, ContinuousLinearMap.mul_apply, R.T_symm _ h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem norm_anti (x : H) {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) : ‖R.T t x‖ ≤ ‖R.T s x‖ := by
  have e : R.T t = R.T (t - s) * R.T s := by
    rw [← R.T_add _ _ (by linarith) hs, sub_add_cancel]
  rw [e, ContinuousLinearMap.mul_apply]
  exact R.T_le _ (by linarith) _

theorem diag_frullani (x : H) {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    Integrable (fun u => (inner ((R.T (a * rexp u) - R.T (b * rexp u)) x) x : ℂ)) ∧
      ∫ u, (inner ((R.T (a * rexp u) - R.T (b * rexp u)) x) x : ℂ) = Real.log (b / a) * inner x x := by
  have hb : 0 < b := ha.trans_le ab
  set g : ℝ → ℝ := fun t => ‖R.T (t / 2) x‖ ^ 2
  have half : ∀ t ∈ Ici (0 : ℝ), t / 2 ∈ Ici (0 : ℝ) := fun t ht => by
    have ht' : 0 ≤ t := ht
    show 0 ≤ t / 2
    linarith
  have gc : ContinuousOn g (Ici 0) := (((R.T_cont x).comp (continuous_id.div_const 2).continuousOn half).norm).pow 2
  have ga : AntitoneOn g (Ici 0) := fun s hs t _ st =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_anti R x (half s hs) (by linarith)) 2
  have gl : Tendsto g atTop (𝓝 0) := by
    have := (((R.T_lim x).comp (tendsto_id.atTop_div_const two_pos)).norm).pow 2
    simpa using this
  obtain ⟨i, v⟩ := frullani gc ga gl ha ab
  have e : (fun u => (inner ((R.T (a * rexp u) - R.T (b * rexp u)) x) x : ℂ))
      = fun u => ((g (a * rexp u) - g (b * rexp u) : ℝ) : ℂ) := funext fun u => by
    have p : 0 ≤ rexp u := (Real.exp_pos u).le
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, form_eq R (mul_nonneg ha.le p), form_eq R (mul_nonneg hb.le p)]
    exact (Complex.ofReal_sub _ _).symm
  rw [e]
  refine ⟨i.ofReal, ?_⟩
  have g0 : ((g 0 : ℝ) : ℂ) = inner x x := by
    show ((‖R.T (0 / 2) x‖ ^ 2 : ℝ) : ℂ) = _
    rw [zero_div, R.T_zero, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have w : ∫ u, ((g (a * rexp u) - g (b * rexp u) : ℝ) : ℂ) = ((∫ u, (g (a * rexp u) - g (b * rexp u)) : ℝ) : ℂ) := integral_ofReal
  rw [w, v, Complex.ofReal_mul, g0]

theorem pol_frullani (x y : H) {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    Integrable (fun u => (inner ((R.T (a * rexp u) - R.T (b * rexp u)) y) x : ℂ)) ∧
      ∫ u, (inner ((R.T (a * rexp u) - R.T (b * rexp u)) y) x : ℂ) = Real.log (b / a) * inner y x := by
  have p : ∀ A : H →L[ℂ] H, (inner (A y) x : ℂ) = (inner (A (x + y)) (x + y) - inner (A (x - y)) (x - y)
      + Complex.I * inner (A (x + Complex.I • y)) (x + Complex.I • y) - Complex.I * inner (A (x - Complex.I • y)) (x - Complex.I • y)) / 4 :=
    fun A => inner_map_polarization (A : H →ₗ[ℂ] H) x y
  set F : H → ℝ → ℂ := fun z u => inner ((R.T (a * rexp u) - R.T (b * rexp u)) z) z
  have d : ∀ z, Integrable (F z) ∧ ∫ u, F z u = Real.log (b / a) * inner z z := fun z => diag_frullani R z ha ab
  obtain ⟨i1, v1⟩ := d (x + y)
  obtain ⟨i2, v2⟩ := d (x - y)
  obtain ⟨i3, v3⟩ := d (x + Complex.I • y)
  obtain ⟨i4, v4⟩ := d (x - Complex.I • y)
  have i3' : Integrable (fun u => Complex.I * F (x + Complex.I • y) u) := i3.const_mul _
  have i4' : Integrable (fun u => Complex.I * F (x - Complex.I • y) u) := i4.const_mul _
  have i12 : Integrable (fun u => F (x + y) u - F (x - y) u) := i1.sub i2
  have i123 : Integrable (fun u => F (x + y) u - F (x - y) u + Complex.I * F (x + Complex.I • y) u) := i12.add i3'
  have i : Integrable (fun u => (F (x + y) u - F (x - y) u + Complex.I * F (x + Complex.I • y) u - Complex.I * F (x - Complex.I • y) u) / 4) :=
    (i123.sub i4').div_const 4
  have e : (fun u => (inner ((R.T (a * rexp u) - R.T (b * rexp u)) y) x : ℂ)) = fun u =>
      (F (x + y) u - F (x - y) u + Complex.I * F (x + Complex.I • y) u - Complex.I * F (x - Complex.I • y) u) / 4 :=
    funext fun u => p (R.T (a * rexp u) - R.T (b * rexp u))
  rw [e]
  refine ⟨i, ?_⟩
  rw [integral_div, integral_sub i123 i4', integral_add i12 i3', integral_sub i1 i2, integral_mul_left, integral_mul_left, v1, v2, v3, v4]
  have q := p 1
  simp only [ContinuousLinearMap.one_apply] at q
  rw [q]
  ring

/-- 種類：定理。∫_ℝ ⟨(T(ae^u) − T(be^u))y, x⟩ du = log(b/a) ⟨y, x⟩（a, b > 0） -/
theorem op_frullani (x y : H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun u => (inner ((R.T (a * rexp u) - R.T (b * rexp u)) y) x : ℂ)) ∧
      ∫ u, (inner ((R.T (a * rexp u) - R.T (b * rexp u)) y) x : ℂ) = Real.log (b / a) * inner y x := by
  rcases le_total a b with ab | ab
  · exact pol_frullani R x y ha ab
  · obtain ⟨i, v⟩ := pol_frullani R x y hb ab
    have e : (fun u => (inner ((R.T (a * rexp u) - R.T (b * rexp u)) y) x : ℂ))
        = fun u => -(inner ((R.T (b * rexp u) - R.T (a * rexp u)) y) x : ℂ) := funext fun u => by
      rw [← inner_neg_left, ← ContinuousLinearMap.neg_apply, neg_sub]
    rw [e]
    refine ⟨i.neg, ?_⟩
    rw [integral_neg, v]
    rw [show Real.log (b / a) = -Real.log (a / b) by rw [← Real.log_inv, inv_div]]
    push_cast
    ring

end CFT.PhysInner
