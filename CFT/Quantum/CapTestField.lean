/-
  X.11-W（2）：帽子の上の Yang–Mills の試験場（磁気的な実の W、背景の計量は固定）の見出し。

  W = cos χ + εw を Yang–Mills の方程式 W_ηη − W_χχ = W(1 − W²)/sin²χ に入れた ε の 1 次の式は
    w_ηη − w_χχ = (1 − 3cos²χ)w/sin²χ。
  帽子の時間の範囲 |η| < π/2 での、極まで C² 級の解 w（(−π/2, π/2) × ℝ の上の C² 級の関数として延びるもの）について、
  * 各モードの係数 g_n(η) = ∫₀^π w φ_n dχ は g_n″ = −(n² + 4n + 1)g_n をみたし、すべて有界に振動する（`coeff_ode`・`coeff_sol`）。
  * φ_n は完全なので、係数がすべて 0 の時刻では w = 0：モードはこれで全部。
  * T(η)φ_n(χ)、T″ = −(n² + 4n + 1)T は実際に解である（`mode_test`）。
  * 三つの共形 Killing ベクトルが W = cos χ に作用した δW は、n = 0（振動数 1）の解になる。
-/
import CFT.Quantum.CapGegenbauer
import CFT.Quantum.NeckKillingFields
import CFT.Quantum.StaticConformalFlat
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import CFT.Quantum.NumericCertificationAssembly
import CFT.Foundations.VariationalFundamentalLemma

set_option maxHeartbeats 1000000

namespace CFT.CapGeg

open Real Set MeasureTheory intervalIntegral Filter Topology CFT.DAlembert

/-- 線形化した試験場の方程式の、帽子の時間の範囲 |η| < π/2 での、極まで C² 級の解（定義） -/
structure IsTest (w : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 w (Ioo (-(π / 2)) (π / 2) ×ˢ univ)
  eqn : ∀ η ∈ Ioo (-(π / 2)) (π / 2), ∀ χ : ℝ, 0 < χ → χ < π →
    pEE w (η, χ) - pCC w (η, χ) = (1 - 3 * cos χ ^ 2) * w (η, χ) / sin χ ^ 2

/-- 時刻 η で方程式をみたす、全体で C² 級の関数（定義、証明の道具） -/
structure IsTestAt (w : ℝ × ℝ → ℝ) (η : ℝ) : Prop where
  smooth : ContDiff ℝ 2 w
  eqn : ∀ χ : ℝ, 0 < χ → χ < π → pEE w (η, χ) - pCC w (η, χ) = (1 - 3 * cos χ ^ 2) * w (η, χ) / sin χ ^ 2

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
theorem test_poles {w : ℝ × ℝ → ℝ} {η : ℝ} (h : IsTestAt w η) : w (η, 0) = 0 ∧ w (η, π) = 0 := by
  obtain ⟨⟨-, -, cE, cC⟩, -⟩ := partials h.smooth
  have hl : Continuous fun χ : ℝ => ((η, χ) : ℝ × ℝ) := continuous_const.prod_mk continuous_id
  have c : Continuous fun χ => sin χ ^ 2 * (pEE w (η, χ) - pCC w (η, χ)) - (1 - 3 * cos χ ^ 2) * w (η, χ) :=
    ((continuous_sin.pow 2).mul ((cE.comp hl).sub (cC.comp hl))).sub
      ((continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).mul (h.smooth.continuous.comp hl))
  have z : EqOn (fun χ => sin χ ^ 2 * (pEE w (η, χ) - pCC w (η, χ)) - (1 - 3 * cos χ ^ 2) * w (η, χ)) 0 (Ioo 0 π) := fun χ hχ => by
    have hs := (sin_pos_of_mem_Ioo hχ).ne'
    show sin χ ^ 2 * (pEE w (η, χ) - pCC w (η, χ)) - (1 - 3 * cos χ ^ 2) * w (η, χ) = 0
    rw [h.eqn χ hχ.1 hχ.2]
    field_simp
  have z' := z.closure c continuous_const
  rw [closure_Ioo pi_pos.ne] at z'
  have k0 := z' (left_mem_Icc.2 pi_pos.le)
  have k1 := z' (right_mem_Icc.2 pi_pos.le)
  simp only [sin_zero, cos_zero, sin_pi, cos_pi, Pi.zero_apply] at k0 k1
  constructor <;> linarith

/-- モードの係数（定義） -/
noncomputable def coeff (w : ℝ × ℝ → ℝ) (n : ℕ) (η : ℝ) : ℝ := ∫ χ in (0 : ℝ)..π, w (η, χ) * phi n χ

/-- 定理（重）：係数の方程式、全体で C² 級の関数の場合 -/
theorem coeff_ode_at {w : ℝ × ℝ → ℝ} {η : ℝ} (h : IsTestAt w η) (n : ℕ) :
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
  obtain ⟨w0, w1⟩ := test_poles h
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
    have e1 := h.eqn χ hI.1 hI.2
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

/-- 補題（重）：時刻 η の近くで等しい、全体で C² 級の関数がある -/
theorem localize {w : ℝ × ℝ → ℝ} (h : IsTest w) {η : ℝ} (hη : η ∈ Ioo (-(π / 2)) (π / 2)) :
    ∃ w' : ℝ × ℝ → ℝ, IsTestAt w' η ∧ ∀ᶠ s in 𝓝 η, ∀ χ, w =ᶠ[𝓝 (s, χ)] w' := by
  have hd : |η| < π / 2 := abs_lt.2 hη
  set R := (π / 2 - |η|) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  let b : ContDiffBump η := ⟨R / 2, R, half_pos hR0, half_lt_self hR0⟩
  have hb1 : ∀ s, 0 ≤ b s := fun s => b.nonneg
  have hb2 : ∀ s, b s ≤ 1 := fun s => b.le_one
  have hψ : ∀ s, η + (s - η) * b s ∈ Ioo (-(π / 2)) (π / 2) := fun s => by
    have k : |(s - η) * b s| ≤ R := by
      rcases le_total R (dist s η) with k | k
      · rw [b.zero_of_le_dist k, mul_zero, abs_zero]
        exact hR0.le
      · rw [abs_mul, abs_of_nonneg (hb1 s)]
        rw [Real.dist_eq] at k
        exact (mul_le_of_le_one_right (abs_nonneg _) (hb2 s)).trans k
    refine abs_lt.1 ((abs_add _ _).trans_lt ?_)
    rw [hR] at k
    linarith
  have hloc : ∀ s ∈ Metric.ball η (R / 2), η + (s - η) * b s = s := fun s hs => by
    rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
    ring
  have hev : ∀ s ∈ Metric.ball η (R / 2), ∀ χ, w =ᶠ[𝓝 (s, χ)] fun q => w (η + (q.1 - η) * b q.1, q.2) := fun s hs χ => by
    have : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, χ), q.1 ∈ Metric.ball η (R / 2) :=
      continuous_fst.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hs)
    filter_upwards [this] with q hq
    rw [hloc q.1 hq]
  refine ⟨fun q => w (η + (q.1 - η) * b q.1, q.2), ⟨?_, fun χ h0 h1 => ?_⟩, ?_⟩
  · have hf : ContDiff ℝ 2 fun q : ℝ × ℝ => ((η + (q.1 - η) * b q.1, q.2) : ℝ × ℝ) :=
      (contDiff_const.add ((contDiff_fst.sub contDiff_const).mul (b.contDiff.comp contDiff_fst))).prod contDiff_snd
    exact h.smooth.comp_contDiff hf fun q => ⟨hψ q.1, mem_univ _⟩
  · have e := hev η (Metric.mem_ball_self (half_pos hR0)) χ
    have k := h.eqn η hη χ h0 h1
    unfold pEE pCC at k ⊢
    rw [← e.fderiv.fderiv_eq, ← e.eq_of_nhds]
    exact k
  · filter_upwards [Metric.ball_mem_nhds η (half_pos hR0)] with s hs χ using hev s hs χ

/-- 定理（重）：係数は g″ = −(n² + 4n + 1)g をみたす -/
theorem coeff_ode {w : ℝ × ℝ → ℝ} (h : IsTest w) (n : ℕ) {η : ℝ} (hη : η ∈ Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (coeff w n) (coeff (pE w) n η) η ∧ HasDerivAt (coeff (pE w) n) (-(((n : ℝ) ^ 2 + 4 * n + 1) * coeff w n η)) η := by
  obtain ⟨w', h', he⟩ := localize h hη
  obtain ⟨k1, k2⟩ := coeff_ode_at h' n
  have e0 : coeff w n =ᶠ[𝓝 η] coeff w' n := by
    filter_upwards [he] with s hs
    exact integral_congr fun χ _ => by
      show w (s, χ) * phi n χ = w' (s, χ) * phi n χ
      rw [(hs χ).eq_of_nhds]
  have e1 : coeff (pE w) n =ᶠ[𝓝 η] coeff (pE w') n := by
    filter_upwards [he] with s hs
    exact integral_congr fun χ _ => by
      show pE w (s, χ) * phi n χ = pE w' (s, χ) * phi n χ
      unfold pE
      rw [(hs χ).fderiv_eq]
  refine ⟨?_, ?_⟩
  · rw [e1.eq_of_nhds]
    exact k1.congr_of_eventuallyEq e0
  · rw [e0.eq_of_nhds]
    exact k2.congr_of_eventuallyEq e1

/-- 定理（中）：係数の解 -/
theorem coeff_sol {w : ℝ × ℝ → ℝ} (h : IsTest w) (n : ℕ) {η : ℝ} (hη : η ∈ Ioo (-(π / 2)) (π / 2)) :
    coeff w n η = coeff w n 0 * cos (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η)
      + coeff (pE w) n 0 / sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * sin (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η) := by
  have hk : 0 < (n : ℝ) ^ 2 + 4 * n + 1 := by positivity
  have h2 : sqrt ((n : ℝ) ^ 2 + 4 * n + 1) ^ 2 = (n : ℝ) ^ 2 + 4 * n + 1 := sq_sqrt hk.le
  have h0 : sqrt ((n : ℝ) ^ 2 + 4 * n + 1) ≠ 0 := (sqrt_pos.2 hk).ne'
  have ode := fun (t : ℝ) (ht : t ∈ Ioo (-(π / 2)) (π / 2)) => coeff_ode h n ht
  rw [← h2] at ode
  generalize sqrt ((n : ℝ) ^ 2 + 4 * n + 1) = o at *
  have m0 : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => o * t) o t := fun t => ((hasDerivAt_id' t).const_mul o).congr_deriv (mul_one o)
  have P := CFT.ConformalEinstein.const_Ioo (f := fun t => coeff w n t * cos (o * t) - coeff (pE w) n t / o * sin (o * t))
    (fun t ht => by
      obtain ⟨a, b⟩ := ode t ht
      refine ((a.mul (dl t).cos).sub ((b.div_const o).mul (dl t).sin)).congr_deriv ?_
      field_simp
      ring) hη m0
  have Q := CFT.ConformalEinstein.const_Ioo (f := fun t => coeff w n t * sin (o * t) + coeff (pE w) n t / o * cos (o * t))
    (fun t ht => by
      obtain ⟨a, b⟩ := ode t ht
      refine ((a.mul (dl t).sin).add ((b.div_const o).mul (dl t).cos)).congr_deriv ?_
      field_simp
      ring) hη m0
  beta_reduce at P Q
  rw [mul_zero, cos_zero, sin_zero] at P Q
  have sc := sin_sq_add_cos_sq (o * η)
  linear_combination cos (o * η) * P + sin (o * η) * Q - coeff w n η * sc

/-- 定理（重）：T(η)φ_n(χ)、T″ = −(n² + 4n + 1)T は解 -/
theorem mode_test (n : ℕ) {T T1 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt T (T1 t) t)
    (h2 : ∀ t, HasDerivAt T1 (-(((n : ℝ) ^ 2 + 4 * n + 1) * T t)) t) : IsTest fun q => T q.1 * phi n q.2 := by
  have c2 : ∀ {f f1 f2 : ℝ → ℝ}, (∀ x, HasDerivAt f (f1 x) x) → (∀ x, HasDerivAt f1 (f2 x) x) → Continuous f2 → ContDiff ℝ 2 f := by
    intro f f1 f2 a b c
    have e0 : deriv f = f1 := funext fun x => (a x).deriv
    have e1 : deriv f1 = f2 := funext fun x => (b x).deriv
    have k1 : ContDiff ℝ 1 f1 := contDiff_one_iff_deriv.2 ⟨fun x => (b x).differentiableAt, by rw [e1]; exact c⟩
    have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f₂ := f)).2 ⟨fun x => (a x).differentiableAt, by simp, by rw [e0]; exact k1⟩
    rwa [one_add_one_eq_two] at this
  have cT : Continuous T := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have sT : ContDiff ℝ 2 T := c2 h1 h2 (continuous_const.mul cT).neg
  have sP : ContDiff ℝ 2 (phi n) := c2 (fun x => (phi_deriv n x).1) (fun x => (phi_deriv n x).2) (phi_cont n).2.2
  have sw : ContDiff ℝ 2 fun q : ℝ × ℝ => T q.1 * phi n q.2 := (sT.comp contDiff_fst).mul (sP.comp contDiff_snd)
  refine ⟨sw.contDiffOn, fun η _ χ h0 hπ => ?_⟩
  obtain ⟨-, d⟩ := partials sw
  have a1 : ∀ s, pE (fun q : ℝ × ℝ => T q.1 * phi n q.2) (s, χ) = T1 s * phi n χ := fun s =>
    (d s χ).1.unique ((h1 s).mul_const (phi n χ))
  have a2 : pEE (fun q : ℝ × ℝ => T q.1 * phi n q.2) (η, χ) = -(((n : ℝ) ^ 2 + 4 * n + 1) * T η) * phi n χ := by
    have k := (d η χ).2.1
    simp only [a1] at k
    exact k.unique ((h2 η).mul_const (phi n χ))
  have b1 : ∀ s, pC (fun q : ℝ × ℝ => T q.1 * phi n q.2) (η, s) = T η * phi1 n s := fun s =>
    (d η s).2.2.1.unique ((phi_deriv n s).1.const_mul (T η))
  have b2 : pCC (fun q : ℝ × ℝ => T q.1 * phi n q.2) (η, χ) = T η * phi2 n χ := by
    have k := (d η χ).2.2.2
    simp only [b1] at k
    exact k.unique ((phi_deriv n χ).2.const_mul (T η))
  have hs := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have sc := sin_sq_add_cos_sq χ
  rw [a2, b2, phi_ode n ⟨h0, hπ⟩]
  have e3 : phi n χ = sin χ ^ 2 * (G n).eval (cos χ) := rfl
  show _ = (1 - 3 * cos χ ^ 2) * (T η * phi n χ) / sin χ ^ 2
  rw [e3, eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (3 * T η * sin χ ^ 2 * (G n).eval (cos χ)) * sc

/-- 見出し X.11-W（定理・重）。帽子（|η| < π/2。倍率 cos η は Yang–Mills の方程式に入らない）の上の磁気的な実の W の試験場、背景の計量は固定。
    (1) w の方程式は、W = cos χ + εw を Yang–Mills の方程式に入れた ε = 0 での微分（線形化）である。
    (2) 極まで C² 級の解 w の係数 g_n = ∫₀^π w φ_n dχ、φ_n = sin²χ·C_n^{(2)}(cos χ) は、g_n = g_n(0)cos ω_nη + (g_n′(0)/ω_n)sin ω_nη、
        ω_n² = n² + 4n + 1 = (n + 2)² − 3 ≥ 1。だから |g_n(η)| ≤ |g_n(0)| + |g_n′(0)|：不安定なモードはない。
    (3) ある時刻ですべての係数が 0 なら、その時刻に w = 0（モードの完全性）。
    (4) φ_n の方程式 φ_n″ = (2/sin²χ − (n + 2)²)φ_n。帽子の上のポテンシャル (3cos²χ − 1)/sin²χ は真空 W = 1 のまわりの 2/sin²χ より 3 小さい。
    (5) n = 0：三つの共形 Killing ベクトルの線形結合 aξ₀ + bξ₁ + cξ₂ の帽子への作用 δW は (−b cos η + c sin η)φ₀(χ) で、解である
    (6) どの n と δ についても cos(ω_nη + δ)φ_n(χ) は解 -/
theorem x11w_headline :
    (∀ (w : ℝ × ℝ → ℝ) (η χ : ℝ), 0 < χ → χ < π →
      HasDerivAt (fun ε : ℝ => (ε * pEE w (η, χ) - (-cos χ + ε * pCC w (η, χ)))
        - (cos χ + ε * w (η, χ)) * (1 - (cos χ + ε * w (η, χ)) ^ 2) / sin χ ^ 2)
        (pEE w (η, χ) - pCC w (η, χ) - (1 - 3 * cos χ ^ 2) * w (η, χ) / sin χ ^ 2) 0 ∧
      (0 - -cos χ) - cos χ * (1 - cos χ ^ 2) / sin χ ^ 2 = 0) ∧
    (∀ w : ℝ × ℝ → ℝ, IsTest w → ∀ n : ℕ,
      ((n : ℝ) ^ 2 + 4 * n + 1 = ((n : ℝ) + 2) ^ 2 - 3 ∧ 1 ≤ (n : ℝ) ^ 2 + 4 * n + 1) ∧
      ∀ η ∈ Ioo (-(π / 2)) (π / 2), coeff w n η = coeff w n 0 * cos (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η)
          + coeff (pE w) n 0 / sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * sin (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * η) ∧
        |coeff w n η| ≤ |coeff w n 0| + |coeff (pE w) n 0|) ∧
    (∀ w : ℝ × ℝ → ℝ, IsTest w → ∀ η ∈ Ioo (-(π / 2)) (π / 2), (∀ n, coeff w n η = 0) → ∀ χ ∈ Icc 0 π, w (η, χ) = 0) ∧
    (∀ (n : ℕ), ∀ χ ∈ Ioo 0 π, phi2 n χ = (2 / sin χ ^ 2 - ((n : ℝ) + 2) ^ 2) * phi n χ ∧
      (3 * cos χ ^ 2 - 1) / sin χ ^ 2 = 2 / sin χ ^ 2 - 3) ∧
    (∀ a b c : ℝ, (∀ η χ : ℝ, CFT.NeckInvariant.deltaW (CFT.NeckIsometry.spanA a b c η χ) (CFT.NeckIsometry.spanB b c η χ) 0 (-sin χ)
      = (-b * cos η + c * sin η) * phi 0 χ) ∧ IsTest fun q => (-b * cos q.1 + c * sin q.1) * phi 0 q.2) ∧
    ∀ (n : ℕ) (δ : ℝ), IsTest fun q => cos (sqrt ((n : ℝ) ^ 2 + 4 * n + 1) * q.1 + δ) * phi n q.2 := by
  refine ⟨fun w η χ h0 h1 => ?_, fun w h n => ?_, fun w h η hη hz => ?_, fun n χ hχ => ?_, fun a b c => ⟨fun η χ => ?_, ?_⟩, fun n δ => ?_⟩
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
    refine ⟨⟨by ring, hk⟩, fun η hη => ⟨coeff_sol h n hη, ?_⟩⟩
    rw [coeff_sol h n hη]
    have hr : 1 ≤ sqrt ((n : ℝ) ^ 2 + 4 * n + 1) := one_le_sqrt.2 hk
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < sqrt ((n : ℝ) ^ 2 + 4 * n + 1))]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (div_le_self (abs_nonneg _) hr)
  · have hl : Continuous fun χ : ℝ => ((η, χ) : ℝ × ℝ) := continuous_const.prod_mk continuous_id
    exact phi_complete (h.smooth.continuousOn.comp_continuous hl fun χ => ⟨hη, mem_univ _⟩).continuousOn hz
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
  · refine mode_test 0 (T := fun t => -b * cos t + c * sin t) (T1 := fun t => b * sin t + c * cos t) (fun t => ?_) fun t => ?_
    · exact (((hasDerivAt_cos t).const_mul (-b)).add ((hasDerivAt_sin t).const_mul c)).congr_deriv (by ring)
    · refine (((hasDerivAt_sin t).const_mul b).add ((hasDerivAt_cos t).const_mul c)).congr_deriv ?_
      push_cast
      ring
  · have h2 : sqrt ((n : ℝ) ^ 2 + 4 * n + 1) ^ 2 = (n : ℝ) ^ 2 + 4 * n + 1 := sq_sqrt (by positivity)
    set o := sqrt ((n : ℝ) ^ 2 + 4 * n + 1)
    have dl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => o * t + δ) o t := fun t =>
      (((hasDerivAt_id' t).const_mul o).add_const δ).congr_deriv (mul_one o)
    refine mode_test n (T := fun t => cos (o * t + δ)) (T1 := fun t => -sin (o * t + δ) * o) (fun t => (dl t).cos) fun t => ?_
    refine ((dl t).sin.neg.mul_const o).congr_deriv ?_
    rw [← h2]
    ring

end CFT.CapGeg
