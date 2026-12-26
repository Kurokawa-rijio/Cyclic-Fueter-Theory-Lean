/-
  X.11-W（1）：帽子の上のゲージ場のモード φ_n(χ) = sin²χ·C_n^{(2)}(cos χ) と、その完全性。

  * C_n^{(2)}（Gegenbauer の多項式）は漸化式 (n + 2)G_{n+2} = 2(n + 3)xG_{n+1} − (n + 4)G_n で定義する。
  * 2 sin χ φ_n = cos χ sin Nχ − N sin χ cos Nχ、N = n + 2（`phi_trig`）。
  * sin²χ φ_n″ = (2 − N² sin²χ)φ_n（`phi_ode`）。
  * 完全性：[0, π] で連続な f がすべての φ_n と直交すれば f = 0（`phi_complete`）。G_n の張る空間が多項式の全体であること（x を掛けて閉じる）と、
    多項式による一様近似だけを使う。
-/
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option maxHeartbeats 1000000

namespace CFT.CapGeg

open Real Set Polynomial MeasureTheory intervalIntegral

/-- Gegenbauer の多項式 C_n^{(2)}（定義） -/
noncomputable def G : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 4 * X
  | n + 2 => C (2 * ((n : ℝ) + 3) / (n + 2)) * (X * G (n + 1)) - C (((n : ℝ) + 4) / (n + 2)) * G n

/-- モード φ_n = sin²χ·C_n^{(2)}(cos χ)（定義） -/
noncomputable def phi (n : ℕ) (χ : ℝ) : ℝ := sin χ ^ 2 * (G n).eval (cos χ)

/-- 計算（中）：三角関数による表示 -/
theorem phi_trig (n : ℕ) (χ : ℝ) :
    2 * sin χ * phi n χ = cos χ * sin (((n : ℝ) + 2) * χ) - ((n : ℝ) + 2) * sin χ * cos (((n : ℝ) + 2) * χ) := by
  have sc := sin_sq_add_cos_sq χ
  induction n using Nat.twoStepInduction with
  | zero =>
    have e : (((0 : ℕ) : ℝ) + 2) * χ = 2 * χ := by push_cast; ring
    unfold phi
    rw [e, sin_two_mul, cos_two_mul]
    simp only [G, eval_one]
    push_cast
    linear_combination 2 * sin χ * sc
  | one =>
    have e : (((1 : ℕ) : ℝ) + 2) * χ = 3 * χ := by push_cast; ring
    unfold phi
    rw [e, sin_three_mul, cos_three_mul]
    simp only [G, eval_mul, eval_C, eval_X]
    push_cast
    linear_combination 12 * sin χ * cos χ * sc
  | more n h1 h2 =>
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have e1 : ((n : ℝ) + 2) * χ = ((n : ℝ) + 3) * χ - χ := by ring
    have e2 : (((n + 1 : ℕ) : ℝ) + 2) * χ = ((n : ℝ) + 3) * χ := by push_cast; ring
    have e3 : (((n + 2 : ℕ) : ℝ) + 2) * χ = ((n : ℝ) + 3) * χ + χ := by push_cast; ring
    rw [e1, sin_sub, cos_sub] at h1
    rw [e2] at h2
    rw [e3, sin_add, cos_add]
    have h3 : phi (n + 2) χ = 2 * ((n : ℝ) + 3) / (n + 2) * (cos χ * phi (n + 1) χ) - ((n : ℝ) + 4) / (n + 2) * phi n χ := by
      unfold phi
      simp only [G, eval_sub, eval_mul, eval_C, eval_X]
      ring
    have h4 : ((n : ℝ) + 2) * phi (n + 2) χ = 2 * ((n : ℝ) + 3) * (cos χ * phi (n + 1) χ) - ((n : ℝ) + 4) * phi n χ := by
      rw [h3]
      field_simp
    refine mul_left_cancel₀ hn ?_
    push_cast at h2 ⊢
    linear_combination 2 * sin χ * h4 + 2 * ((n : ℝ) + 3) * cos χ * h2 - ((n : ℝ) + 4) * h1

/-- φ_n の 1 階の導関数（定義） -/
noncomputable def phi1 (n : ℕ) (χ : ℝ) : ℝ :=
  2 * sin χ * cos χ * (G n).eval (cos χ) - sin χ ^ 3 * (derivative (G n)).eval (cos χ)

/-- φ_n の 2 階の導関数（定義） -/
noncomputable def phi2 (n : ℕ) (χ : ℝ) : ℝ :=
  2 * (cos χ ^ 2 - sin χ ^ 2) * (G n).eval (cos χ) - 5 * sin χ ^ 2 * cos χ * (derivative (G n)).eval (cos χ)
    + sin χ ^ 4 * (derivative (derivative (G n))).eval (cos χ)

/-- 計算（中）：実際の微分 -/
theorem phi_deriv (n : ℕ) (χ : ℝ) : HasDerivAt (phi n) (phi1 n χ) χ ∧ HasDerivAt (phi1 n) (phi2 n χ) χ := by
  have hP : ∀ p : ℝ[X], HasDerivAt (fun t => p.eval (cos t)) ((derivative p).eval (cos χ) * -sin χ) χ := fun p =>
    (p.hasDerivAt (cos χ)).comp χ (hasDerivAt_cos χ)
  constructor
  · refine (((hasDerivAt_sin χ).pow 2).mul (hP (G n))).congr_deriv ?_
    unfold phi1
    push_cast
    ring
  · refine ((((hasDerivAt_sin χ).const_mul 2).mul (hasDerivAt_cos χ)).mul (hP (G n)) |>.sub
      (((hasDerivAt_sin χ).pow 3).mul (hP (derivative (G n))))).congr_deriv ?_
    unfold phi2
    push_cast
    ring

/-- 連続性（補題・軽） -/
theorem phi_cont (n : ℕ) : Continuous (phi n) ∧ Continuous (phi1 n) ∧ Continuous (phi2 n) := by
  have hP : ∀ p : ℝ[X], Continuous fun t : ℝ => p.eval (cos t) := fun p => p.continuous.comp continuous_cos
  have h0 := hP (G n)
  have h1 := hP (derivative (G n))
  have h2 := hP (derivative (derivative (G n)))
  refine ⟨?_, ?_, ?_⟩
  · unfold phi
    fun_prop
  · unfold phi1
    fun_prop
  · unfold phi2
    fun_prop

/-- 定理（重）：モードの方程式 φ_n″ = 2G_n(cos χ) − N²φ_n、N = n + 2（0 < χ < π では φ_n″ = (2/sin²χ − N²)φ_n） -/
theorem phi_ode (n : ℕ) {χ : ℝ} (h : χ ∈ Ioo 0 π) : phi2 n χ = 2 * (G n).eval (cos χ) - ((n : ℝ) + 2) ^ 2 * phi n χ := by
  have hs := (sin_pos_of_mem_Ioo h).ne'
  have sc := sin_sq_add_cos_sq χ
  set N : ℝ := (n : ℝ) + 2 with hN
  have dl : ∀ t, HasDerivAt (fun t => N * t) (N * 1) t := fun t => (hasDerivAt_id' t).const_mul N
  -- 表示の両辺を微分する
  have e0 : (fun t => 2 * sin t * phi n t) = fun t => cos t * sin (N * t) - N * sin t * cos (N * t) := funext fun t => phi_trig n t
  have L1 : ∀ t, HasDerivAt (fun t => 2 * sin t * phi n t) (2 * cos t * phi n t + 2 * sin t * phi1 n t) t := fun t =>
    ((hasDerivAt_sin t).const_mul 2).mul (phi_deriv n t).1
  have R1 : ∀ t, HasDerivAt (fun t => cos t * sin (N * t) - N * sin t * cos (N * t)) ((N ^ 2 - 1) * sin t * sin (N * t)) t := fun t =>
    (((hasDerivAt_cos t).mul (dl t).sin).sub (((hasDerivAt_sin t).const_mul N).mul (dl t).cos)).congr_deriv (by ring)
  have e1 : (fun t => 2 * cos t * phi n t + 2 * sin t * phi1 n t) = fun t => (N ^ 2 - 1) * sin t * sin (N * t) := funext fun t => by
    have h1 := L1 t
    rw [e0] at h1
    exact h1.unique (R1 t)
  have L2 : HasDerivAt (fun t => 2 * cos t * phi n t + 2 * sin t * phi1 n t)
      (2 * -sin χ * phi n χ + 2 * cos χ * phi1 n χ + (2 * cos χ * phi1 n χ + 2 * sin χ * phi2 n χ)) χ :=
    (((hasDerivAt_cos χ).const_mul 2).mul (phi_deriv n χ).1).add (((hasDerivAt_sin χ).const_mul 2).mul (phi_deriv n χ).2)
  have R2 : HasDerivAt (fun t => (N ^ 2 - 1) * sin t * sin (N * t))
      ((N ^ 2 - 1) * cos χ * sin (N * χ) + (N ^ 2 - 1) * sin χ * (cos (N * χ) * (N * 1))) χ :=
    ((hasDerivAt_sin χ).const_mul (N ^ 2 - 1)).mul (dl χ).sin
  rw [e1] at L2
  have k2 := L2.unique R2
  have k1 := congrFun e1 χ
  have k0 := phi_trig n χ
  rw [← hN] at k0
  beta_reduce at k1
  have hG : phi n χ = sin χ ^ 2 * (G n).eval (cos χ) := rfl
  refine mul_left_cancel₀ (pow_ne_zero 3 hs) ?_
  linear_combination (1 / 2) * sin χ ^ 2 * k2 - cos χ * sin χ * k1 + (1 / 2) * (N ^ 2 - 1) * sin χ ^ 2 * k0
    + 2 * sin χ * hG + 2 * sin χ * phi n χ * sc

/-- 補題（中）：G_n の張る空間は多項式の全体 -/
theorem span_G : Submodule.span ℝ (range G) = ⊤ := by
  set S := Submodule.span ℝ (range G)
  have hG : ∀ n, G n ∈ S := fun n => Submodule.subset_span ⟨n, rfl⟩
  have hX : ∀ n, X * G n ∈ S := by
    intro n
    cases n with
    | zero =>
      have e : X * G 0 = (1 / 4 : ℝ) • G 1 := by
        simp only [G, smul_eq_C_mul, mul_one, ← mul_assoc, ← C_mul]
        norm_num
      rw [e]
      exact S.smul_mem _ (hG 1)
    | succ n =>
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
      have e : X * G (n + 1) = (((n : ℝ) + 2) / (2 * (n + 3))) • (G (n + 2) + (((n : ℝ) + 4) / (n + 2)) • G n) := by
        have h : G (n + 2) = C (2 * ((n : ℝ) + 3) / (n + 2)) * (X * G (n + 1)) - C (((n : ℝ) + 4) / (n + 2)) * G n := by rw [G]
        rw [h, smul_eq_C_mul, smul_eq_C_mul, sub_add_cancel, ← mul_assoc, ← C_mul]
        have k : ((n : ℝ) + 2) / (2 * (n + 3)) * (2 * ((n : ℝ) + 3) / (n + 2)) = 1 := by field_simp
        rw [k, C_1, one_mul]
      rw [e]
      exact S.smul_mem _ (S.add_mem (hG _) (S.smul_mem _ (hG _)))
  have hmul : ∀ p ∈ S, X * p ∈ S := by
    intro p hp
    have hle : S ≤ S.comap (LinearMap.mulLeft ℝ (X : ℝ[X])) := Submodule.span_le.2 (by
      rintro _ ⟨n, rfl⟩
      exact hX n)
    exact hle hp
  have hpow : ∀ n : ℕ, (X : ℝ[X]) ^ n ∈ S := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact hG 0
    | succ n ih =>
      rw [pow_succ']
      exact hmul _ ih
  refine eq_top_iff.2 fun p _ => ?_
  rw [p.as_sum_range_C_mul_X_pow]
  refine S.sum_mem fun i _ => ?_
  rw [← smul_eq_C_mul]
  exact S.smul_mem _ (hpow i)

/-- 完全性（定理・重）：[0, π] で連続な f がすべての φ_n と直交すれば、[0, π] で f = 0 -/
theorem phi_complete {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π)) (h : ∀ n, ∫ χ in (0 : ℝ)..π, f χ * phi n χ = 0) :
    ∀ χ ∈ Icc 0 π, f χ = 0 := by
  have hpi := pi_pos
  have hu : uIcc (0 : ℝ) π = Icc 0 π := uIcc_of_le hpi.le
  have cs : ContinuousOn (fun χ => f χ * sin χ ^ 2) (Icc 0 π) := hf.mul (continuous_sin.pow 2).continuousOn
  have ip : ∀ p : ℝ[X], IntervalIntegrable (fun χ => f χ * sin χ ^ 2 * p.eval (cos χ)) volume 0 π := fun p =>
    (cs.mul (p.continuous.comp continuous_cos).continuousOn).intervalIntegrable_of_Icc hpi.le
  -- すべての多項式と直交
  have horth : ∀ p : ℝ[X], ∫ χ in (0 : ℝ)..π, f χ * sin χ ^ 2 * p.eval (cos χ) = 0 := by
    let L : ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun p => ∫ χ in (0 : ℝ)..π, f χ * sin χ ^ 2 * p.eval (cos χ)
        map_add' := fun p q => by
          rw [← integral_add (ip p) (ip q)]
          refine integral_congr fun χ _ => ?_
          simp only [eval_add]
          ring
        map_smul' := fun c p => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr fun χ _ => ?_
          simp only [eval_smul, smul_eq_mul]
          ring }
    have hk : (⊤ : Submodule ℝ ℝ[X]) ≤ LinearMap.ker L := by
      rw [← span_G]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨n, rfl⟩
      have e : ∫ χ in (0 : ℝ)..π, f χ * sin χ ^ 2 * (G n).eval (cos χ) = ∫ χ in (0 : ℝ)..π, f χ * phi n χ :=
        integral_congr fun χ _ => by
          show f χ * sin χ ^ 2 * (G n).eval (cos χ) = f χ * (sin χ ^ 2 * (G n).eval (cos χ))
          ring
      exact e.trans (h n)
    exact fun p => hk Submodule.mem_top
  -- ∫ f² sin² = 0
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hpi.le⟩)
  have csq : ContinuousOn (fun χ => f χ ^ 2 * sin χ ^ 2) (Icc 0 π) := (hf.pow 2).mul (continuous_sin.pow 2).continuousOn
  have small : ∀ ε : ℝ, 0 < ε → ∫ χ in (0 : ℝ)..π, f χ ^ 2 * sin χ ^ 2 ≤ ε * (M * π) := by
    intro ε hε
    have hH : ContinuousOn (fun x => f (arccos x)) (Icc (-1) 1) :=
      hf.comp continuous_arccos.continuousOn fun x _ => ⟨arccos_nonneg x, arccos_le_pi x⟩
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hH ε hε
    have e : ∫ χ in (0 : ℝ)..π, f χ ^ 2 * sin χ ^ 2
        = ∫ χ in (0 : ℝ)..π, (f χ ^ 2 * sin χ ^ 2 - f χ * sin χ ^ 2 * p.eval (cos χ)) := by
      rw [integral_sub (csq.intervalIntegrable_of_Icc hpi.le) (ip p), horth p, sub_zero]
    rw [e]
    have b : ∀ χ ∈ Icc (0 : ℝ) π, f χ ^ 2 * sin χ ^ 2 - f χ * sin χ ^ 2 * p.eval (cos χ) ≤ ε * M := fun χ hχ => by
      have h1 := hp (cos χ) ⟨neg_one_le_cos χ, cos_le_one χ⟩
      rw [arccos_cos hχ.1 hχ.2] at h1
      have h2 := hM χ hχ
      rw [Real.norm_eq_abs] at h2
      have h3 : f χ ^ 2 * sin χ ^ 2 - f χ * sin χ ^ 2 * p.eval (cos χ) = sin χ ^ 2 * (f χ * (f χ - p.eval (cos χ))) := by ring
      have h4 : f χ * (f χ - p.eval (cos χ)) ≤ M * ε := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sub_comm (f χ)]
        exact mul_le_mul h2 h1.le (abs_nonneg _) hM0
      have h5 : sin χ ^ 2 ≤ 1 := sin_sq_le_one χ
      rw [h3]
      nlinarith [sq_nonneg (sin χ), mul_nonneg hM0 hε.le]
    have hi := integral_mono_on (μ := volume) hpi.le ((csq.sub ((cs.mul (p.continuous.comp continuous_cos).continuousOn))).intervalIntegrable_of_Icc hpi.le)
      ((continuous_const (y := ε * M)).intervalIntegrable 0 π) b
    refine hi.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hz : ∫ χ in (0 : ℝ)..π, f χ ^ 2 * sin χ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 := small (δ / (M * π + 1)) (by positivity)
    have h2 : δ / (M * π + 1) * (M * π) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hM0 hpi.le]
    linarith
  have hin : ∀ χ ∈ Ioo 0 π, f χ = 0 := by
    intro χ hχ
    by_contra hne
    have hs := sin_pos_of_mem_Ioo hχ
    have := integral_pos hpi csq (fun x _ => by positivity) ⟨χ, Ioo_subset_Icc_self hχ, by positivity⟩
    linarith
  intro χ hχ
  have hcl : closure (Ioo 0 π) = Icc 0 π := closure_Ioo hpi.ne
  have : EqOn f 0 (Icc 0 π) := by
    rw [← hcl]
    exact (show EqOn f 0 (Ioo 0 π) from fun x hx => hin x hx).of_subset_closure (by rw [← hcl] at hf; exact hf) continuousOn_const
      subset_closure le_rfl
  exact this hχ

end CFT.CapGeg

