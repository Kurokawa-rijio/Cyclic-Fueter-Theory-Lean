/-
  X.11-W（2）：帽子の上の Yang–Mills の試験場（磁気的な実の W、背景の計量は固定）の見出し。

  W = cos χ + εw を Yang–Mills の方程式 W_ηη − W_χχ = W(1 − W²)/sin²χ に入れた ε の 1 次の式は
    w_ηη − w_χχ = (1 − 3cos²χ)w/sin²χ。
  極まで C² 級の解 w（ℝ² の上の C² 級の関数として延びるもの）について、
  * 各モードの係数 g_n(η) = ∫₀^π w φ_n dχ は g_n″ = −(n² + 4n + 1)g_n をみたし、すべて有界に振動する（`coeff_osc`）。
  * φ_n は完全なので、係数がすべて 0 の時刻では w = 0：モードはこれで全部。
  * n = 0（振動数 1）の解は、三つの共形 Killing ベクトルが W = cos χ に作用した δW と一致する。
-/
import CFT.Quantum.CapGegenbauer
import CFT.Quantum.NeckKillingFields
import CFT.Quantum.NumericCertificationAssembly
import CFT.Foundations.VariationalFundamentalLemma

set_option maxHeartbeats 1000000

namespace CFT.CapGeg

open Real Set MeasureTheory intervalIntegral Filter Topology CFT.DAlembert

/-- 線形化した試験場の方程式の、極まで C² 級の解（定義） -/
structure IsTest (w : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 w
  eqn : ∀ η χ : ℝ, 0 < χ → χ < π → pEE w (η, χ) - pCC w (η, χ) = (1 - 3 * cos χ ^ 2) * w (η, χ) / sin χ ^ 2

/-- 補題（中）：C² 級の関数の偏微分 -/
theorem partials {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    (Continuous (pE w) ∧ Continuous (pC w) ∧ Continuous (pEE w) ∧ Continuous (pCC w)) ∧
    (∀ η χ : ℝ, HasDerivAt (fun s => w (s, χ)) (pE w (η, χ)) η ∧ HasDerivAt (fun s => pE w (s, χ)) (pEE w (η, χ)) η ∧
      HasDerivAt (fun s => w (η, s)) (pC w (η, χ)) χ ∧ HasDerivAt (fun s => pC w (η, s)) (pCC w (η, χ)) χ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  have c1 : Continuous (fderiv ℝ w) := h1.continuous
  have c2 : Continuous (fderiv ℝ (fderiv ℝ w)) := h1.continuous_fderiv le_rfl
  have d1 : ∀ p, HasFDerivAt w (fderiv ℝ w p) p := fun p => (hw.differentiable (by norm_num) p).hasFDerivAt
  have d2 : ∀ p, HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) p) p := fun p => (h1.differentiable le_rfl p).hasFDerivAt
  have lE : ∀ η χ : ℝ, HasDerivAt (fun s : ℝ => ((s, χ) : ℝ × ℝ)) (1, 0) η := fun η χ => (hasDerivAt_id' η).prod (hasDerivAt_const η χ)
  have lC : ∀ η χ : ℝ, HasDerivAt (fun s : ℝ => ((η, s) : ℝ × ℝ)) (0, 1) χ := fun η χ => (hasDerivAt_const χ η).prod (hasDerivAt_id' χ)
  have two : ∀ (γ : ℝ → ℝ × ℝ) (v a : ℝ × ℝ) (t : ℝ), HasDerivAt γ v t →
      HasDerivAt (fun s => fderiv ℝ w (γ s) a) (fderiv ℝ (fderiv ℝ w) (γ t) v a) t := fun γ v a t h => by
    refine (((d2 (γ t)).comp_hasDerivAt t h).clm_apply (hasDerivAt_const t a)).congr_deriv ?_
    rw [map_zero, add_zero]
  exact ⟨⟨c1.clm_apply continuous_const, c1.clm_apply continuous_const,
    (c2.clm_apply continuous_const).clm_apply continuous_const, (c2.clm_apply continuous_const).clm_apply continuous_const⟩,
    fun η χ => ⟨(d1 (η, χ)).comp_hasDerivAt η (lE η χ), two (fun s => (s, χ)) (1, 0) (1, 0) η (lE η χ),
      (d1 (η, χ)).comp_hasDerivAt χ (lC η χ), two (fun s => (η, s)) (0, 1) (0, 1) χ (lC η χ)⟩⟩

/-- 補題（中）：極まで C² 級の解は極で 0 -/
theorem test_poles {w : ℝ × ℝ → ℝ} (h : IsTest w) (η : ℝ) : w (η, 0) = 0 ∧ w (η, π) = 0 := by
  obtain ⟨⟨-, -, cE, cC⟩, -⟩ := partials h.smooth
  have hl : Continuous fun χ : ℝ => ((η, χ) : ℝ × ℝ) := continuous_const.prod_mk continuous_id
  have c : Continuous fun χ => sin χ ^ 2 * (pEE w (η, χ) - pCC w (η, χ)) - (1 - 3 * cos χ ^ 2) * w (η, χ) :=
    ((continuous_sin.pow 2).mul ((cE.comp hl).sub (cC.comp hl))).sub
      ((continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).mul (h.smooth.continuous.comp hl))
  have z : EqOn (fun χ => sin χ ^ 2 * (pEE w (η, χ) - pCC w (η, χ)) - (1 - 3 * cos χ ^ 2) * w (η, χ)) 0 (Ioo 0 π) := fun χ hχ => by
    have hs := (sin_pos_of_mem_Ioo hχ).ne'
    show sin χ ^ 2 * (pEE w (η, χ) - pCC w (η, χ)) - (1 - 3 * cos χ ^ 2) * w (η, χ) = 0
    rw [h.eqn η χ hχ.1 hχ.2]
    field_simp
  have z' := z.closure c continuous_const
  rw [closure_Ioo pi_pos.ne] at z'
  have k0 := z' (left_mem_Icc.2 pi_pos.le)
  have k1 := z' (right_mem_Icc.2 pi_pos.le)
  simp only [sin_zero, cos_zero, sin_pi, cos_pi, Pi.zero_apply] at k0 k1
  constructor <;> linarith

/-- モードの係数（定義） -/
noncomputable def coeff (w : ℝ × ℝ → ℝ) (n : ℕ) (η : ℝ) : ℝ := ∫ χ in (0 : ℝ)..π, w (η, χ) * phi n χ

/-- 定理（重）：係数は g″ = −(n² + 4n + 1)g をみたす -/
theorem coeff_ode {w : ℝ × ℝ → ℝ} (h : IsTest w) (n : ℕ) (η : ℝ) :
    HasDerivAt (coeff w n) (coeff (pE w) n η) η ∧ HasDerivAt (coeff (pE w) n) (-(((n : ℝ) ^ 2 + 4 * n + 1) * coeff w n η)) η := by
  obtain ⟨⟨c1, cC, cEE, cCC⟩, d⟩ := partials h.smooth
  obtain ⟨p0, p1, p2⟩ := phi_cont n
  have hl : ∀ t : ℝ, Continuous fun χ : ℝ => ((t, χ) : ℝ × ℝ) := fun t => continuous_const.prod_mk continuous_id
  -- 積分の下での微分
  have under : ∀ {u v : ℝ × ℝ → ℝ}, Continuous u → Continuous v → (∀ t χ, HasDerivAt (fun s => u (s, χ)) (v (t, χ)) t) →
      HasDerivAt (coeff u n) (coeff v n η) η := by
    intro u v cu cv hd
    have k := CFT.Variational.hasDerivAt_integral_of_continuous_deriv (F := fun ε χ => u (η + ε, χ) * phi n χ)
      (G := fun ε χ => v (η + ε, χ) * phi n χ) pi_pos.le (fun ε => (cu.comp (hl _)).mul p0)
      ((cv.comp ((continuous_const.add continuous_fst).prod_mk continuous_snd)).mul (p0.comp continuous_snd))
      (fun ε χ => ((hd (η + ε) χ).comp_const_add η ε).mul_const _)
    have e : (fun ε => ∫ χ in (0 : ℝ)..π, u (η + ε, χ) * phi n χ) = fun ε => coeff u n (η + ε) := rfl
    have e2 : (∫ χ in (0 : ℝ)..π, v (η + 0, χ) * phi n χ) = coeff v n η := by rw [add_zero]; rfl
    beta_reduce at k
    rw [e2] at k
    have k' := HasDerivAt.comp_sub_const (f := fun ε => coeff u n (η + ε)) η η (by rw [sub_self]; exact k)
    refine k'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    show coeff u n s = coeff u n (η + (s - η))
    congr 1
    ring
  refine ⟨under h.smooth.continuous c1 fun t χ => (d t χ).1, ?_⟩
  refine (under c1 cEE fun t χ => (d t χ).2.1).congr_deriv ?_
  -- 部分積分
  obtain ⟨w0, w1⟩ := test_poles h η
  have f0 : phi n 0 = 0 := by unfold phi; rw [sin_zero]; ring
  have f1 : phi n π = 0 := by unfold phi; rw [sin_pi]; ring
  have hB : ∫ χ in (0 : ℝ)..π, (pCC w (η, χ) * phi n χ - w (η, χ) * phi2 n χ) = 0 := by
    have hd : ∀ χ ∈ uIcc (0 : ℝ) π, HasDerivAt (fun s => pC w (η, s) * phi n s - w (η, s) * phi1 n s)
        (pCC w (η, χ) * phi n χ - w (η, χ) * phi2 n χ) χ := fun χ _ =>
      (((d η χ).2.2.2.mul (phi_deriv n χ).1).sub ((d η χ).2.2.1.mul (phi_deriv n χ).2)).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hd ((((cCC.comp (hl η)).mul p0).sub ((h.smooth.continuous.comp (hl η)).mul p2)).intervalIntegrable _ _),
      f0, f1, w0, w1]
    ring
  have hi1 : IntervalIntegrable (fun χ => pCC w (η, χ) * phi n χ - w (η, χ) * phi2 n χ) volume 0 π :=
    (((cCC.comp (hl η)).mul p0).sub ((h.smooth.continuous.comp (hl η)).mul p2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun χ => -((n : ℝ) ^ 2 + 4 * n + 1) * (w (η, χ) * phi n χ)) volume 0 π :=
    (continuous_const.mul ((h.smooth.continuous.comp (hl η)).mul p0)).intervalIntegrable _ _
  have hc : coeff (pEE w) n η = ∫ χ in (0 : ℝ)..π, ((pCC w (η, χ) * phi n χ - w (η, χ) * phi2 n χ)
      + -((n : ℝ) ^ 2 + 4 * n + 1) * (w (η, χ) * phi n χ)) := by
    unfold coeff
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ π := by
      have e : {a : ℝ | ¬a ≠ π} = {π} := by
        ext a
        simp
      rw [ae_iff, e]
      exact measure_singleton π
    filter_upwards [hne] with χ hχ hm
    rw [uIoc_of_le pi_pos.le] at hm
    have hI : χ ∈ Ioo 0 π := ⟨hm.1, lt_of_le_of_ne hm.2 hχ⟩
    have hs := (sin_pos_of_mem_Ioo hI).ne'
    have e1 := h.eqn η χ hI.1 hI.2
    have e2 := phi_ode n hI
    have sc := sin_sq_add_cos_sq χ
    have e3 : phi n χ = sin χ ^ 2 * (G n).eval (cos χ) := rfl
    have e4 : (1 - 3 * cos χ ^ 2) * w (η, χ) / sin χ ^ 2 * phi n χ = (1 - 3 * cos χ ^ 2) * w (η, χ) * (G n).eval (cos χ) := by
      rw [e3]
      field_simp
      ring
    linear_combination phi n χ * e1 + e4 + w (η, χ) * e2 + 3 * w (η, χ) * (-(G n).eval (cos χ)) * sc + 3 * w (η, χ) * (-1) * e3
  rw [hc, integral_add hi1 hi2, hB, zero_add, integral_const_mul]
  unfold coeff
  ring

/-- 見出し X.11-W（定理・重）。帽子（|cos η| の倍率は Yang–Mills の方程式に入らない）の上の磁気的な実の W の試験場。
    (1) w の方程式は、W = cos χ + εw を Yang–Mills の方程式に入れた ε = 0 での微分（線形化）である。
    (2) 極まで C² 級の解 w の係数 g_n = ∫₀^π w φ_n dχ、φ_n = sin²χ·C_n^{(2)}(cos χ) は、g_n = g_n(0)cos ω_nη + (g_n′(0)/ω_n)sin ω_nη、
        ω_n² = n² + 4n + 1 = (n + 2)² − 3 ≥ 1。だから |g_n(η)| ≤ |g_n(0)| + |g_n′(0)|：不安定なモードはない。
    (3) ある時刻ですべての係数が 0 なら、その時刻に w = 0（モードの完全性）。
    (4) φ_n の方程式 φ_n″ = (2/sin²χ − (n + 2)²)φ_n。帽子の上のポテンシャル (3cos²χ − 1)/sin²χ は真空 W = 1 のまわりの 2/sin²χ より 3 小さい。
    (5) n = 0：三つの共形 Killing ベクトルの線形結合 aξ₀ + bξ₁ + cξ₂ の帽子への作用 δW は (−b cos η + c sin η)φ₀(χ) -/
theorem x11w_headline :
    (∀ (w : ℝ × ℝ → ℝ) (η χ : ℝ), 0 < χ → χ < π →
      HasDerivAt (fun ε : ℝ => (ε * pEE w (η, χ) - (-cos χ + ε * pCC w (η, χ)))
        - (cos χ + ε * w (η, χ)) * (1 - (cos χ + ε * w (η, χ)) ^ 2) / sin χ ^ 2)
        (pEE w (η, χ) - pCC w (η, χ) - (1 - 3 * cos χ ^ 2) * w (η, χ) / sin χ ^ 2) 0 ∧
      (0 - -cos χ) - cos χ * (1 - cos χ ^ 2) / sin χ ^ 2 = 0) ∧
    (∀ w : ℝ × ℝ → ℝ, IsTest w → ∀ n : ℕ,
      ((n : ℝ) ^ 2 + 4 * n + 1 = ((n : ℝ) + 2) ^ 2 - 3 ∧ 1 ≤ (n : ℝ) ^ 2 + 4 * n + 1) ∧
      ∀ η, coeff w n η = coeff w n 0 * cos (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η)
          + coeff (pE w) n 0 / sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * sin (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η) ∧
        |coeff w n η| ≤ |coeff w n 0| + |coeff (pE w) n 0|) ∧
    (∀ w : ℝ × ℝ → ℝ, IsTest w → ∀ η, (∀ n, coeff w n η = 0) → ∀ χ ∈ Icc 0 π, w (η, χ) = 0) ∧
    (∀ (n : ℕ), ∀ χ ∈ Ioo 0 π, phi2 n χ = (2 / sin χ ^ 2 - ((n : ℝ) + 2) ^ 2) * phi n χ ∧
      (3 * cos χ ^ 2 - 1) / sin χ ^ 2 = 2 / sin χ ^ 2 - 3) ∧
    ∀ a b c η χ : ℝ, CFT.NeckInvariant.deltaW (CFT.NeckIsometry.spanA a b c η χ) (CFT.NeckIsometry.spanB b c η χ) 0 (-sin χ)
      = (-b * cos η + c * sin η) * phi 0 χ := by
  refine ⟨fun w η χ h0 h1 => ?_, fun w h n => ?_, fun w h η hz => ?_, fun n χ hχ => ?_, fun a b c η χ => ?_⟩
  · have hs := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
    have sc := sin_sq_add_cos_sq χ
    constructor
    · have i := hasDerivAt_id' (0 : ℝ)
      have A := i.mul_const (pEE w (η, χ))
      have B := (i.mul_const (pCC w (η, χ))).const_add (-cos χ)
      have D := (i.mul_const (w (η, χ))).const_add (cos χ)
      refine ((A.sub B).sub ((D.mul ((D.pow 2).const_sub 1)).div_const (sin χ ^ 2))).congr_deriv ?_
      push_cast
      ring
    · have e : 1 - cos χ ^ 2 = sin χ ^ 2 := by linarith
      rw [e, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs)]
      ring
  · have hk : 1 ≤ (n : ℝ) ^ 2 + 4 * n + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hsol := CFT.NumericCertification.osc_solution_of_pos (κ := (n : ℝ) ^ 2 + 4 * n + 1) (by linarith)
      (fun x => (coeff_ode h n x).1) (fun x => (coeff_ode h n x).2)
    refine ⟨⟨by ring, hk⟩, fun η => ⟨hsol η, ?_⟩⟩
    rw [hsol η]
    have hr : 1 ≤ sqrt ((n : ℝ) ^ 2 + 4 * n + 1) := one_le_sqrt.2 hk
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < sqrt ((n : ℝ) ^ 2 + 4 * n + 1))]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (div_le_self (abs_nonneg _) hr)
  · have hl : Continuous fun χ : ℝ => ((η, χ) : ℝ × ℝ) := continuous_const.prod_mk continuous_id
    exact phi_complete (h.smooth.continuous.comp hl).continuousOn hz
  · have hs := (sin_pos_of_mem_Ioo hχ).ne'
    have sc := sin_sq_add_cos_sq χ
    constructor
    · rw [phi_ode n hχ]
      have e3 : phi n χ = sin χ ^ 2 * (G n).eval (cos χ) := rfl
      rw [e3]
      field_simp
      ring
    · rw [div_sub' _ _ _ (pow_ne_zero 2 hs)]
      congr 1
      linear_combination (-3) * sc * (-1)
  · unfold CFT.NeckInvariant.deltaW CFT.NeckIsometry.spanB phi
    simp only [G, Polynomial.eval_one]
    ring

end CFT.CapGeg
