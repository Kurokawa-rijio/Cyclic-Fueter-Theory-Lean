/-
  XV.13 の部品（C1）：首の上の W の、時間とともに変わる Gauss 状態。

  各実モード q（cos kx、sin kx の係数）の Schrödinger 方程式
    iħ∂_ηΨ = (−(ħ²/2)∂_q² + ½Ω²(η)q²)Ψ、 Ω² = k² − sech²η
  を考える（Ω² は負にもなり、そこでは反転した振動子）。w″ = −Ω²w をみたし Im(w̄w′) > 0 の複素数の解 w があれば、
    Ψ = N(η) exp(i(w′/w)q²/(2ħ))、 N = exp(−½∫w′/w)
  が解で（`gauss_solves`）、ħ > 0 なら ∫|Ψ|²dq は有限で、η によらない（`norm_conserved`）。
  首では、k > 0 で過去の真空に合う w = conj f_k がとれる。k = 0 でも w はとれるが、自然な真空ではなく一つの選び方である（`neck_gauss`）。
  q は φ = √2ℓW のモードの係数にあたる。
  範囲：モードを一つずつ扱う。W の揺れの 2 次まで（重力の揺れは止める）。
-/
import CFT.Quantum.NeckBogoliubov
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxHeartbeats 1000000

namespace CFT.NeckG -- 再

open ComplexConjugate CFT.NeckS CFT.NeckB

/-- Gauss 状態（定義） -/
noncomputable def Psi (hb : ℝ) (w w1 : ℝ → ℂ) (η q : ℝ) : ℂ :=
  Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s) * Complex.exp (Complex.I * (w1 η / w η) * (q : ℂ) ^ 2 / (2 * hb))

theorem gauss_solves {hb : ℝ} (hh : hb ≠ 0) {Ω2 : ℝ → ℝ} {w w1 : ℝ → ℂ} (h0 : ∀ η, w η ≠ 0)
    (h1 : ∀ η, HasDerivAt w (w1 η) η) (h2 : ∀ η, HasDerivAt w1 (-(Ω2 η : ℂ) * w η) η) (η q : ℝ) :
    ∃ Pη Pq Pqq : ℂ, HasDerivAt (fun s => Psi hb w w1 s q) Pη η ∧ (∀ x, HasDerivAt (fun x => Psi hb w w1 η x)
        (Complex.I * (w1 η / w η) * x / hb * Psi hb w w1 η x) x) ∧
      Pq = Complex.I * (w1 η / w η) * q / hb * Psi hb w w1 η q ∧
      HasDerivAt (fun x : ℝ => Complex.I * (w1 η / w η) * x / hb * Psi hb w w1 η x) Pqq q ∧
      Complex.I * hb * Pη = -(hb ^ 2 / 2) * Pqq + (Ω2 η : ℂ) * q ^ 2 / 2 * Psi hb w w1 η q := by
  have hhc : (hb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun s => (h1 s).continuousAt
  have cw1 : Continuous w1 := continuous_iff_continuousAt.mpr fun s => (h2 s).continuousAt
  have cr : Continuous fun s => w1 s / w s := cw1.div cw h0
  have dI : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, w1 s / w s) (w1 η / w η) η :=
    intervalIntegral.integral_hasDerivAt_right (cr.intervalIntegrable _ _) cr.stronglyMeasurable.stronglyMeasurableAtFilter
      cr.continuousAt
  have dr : HasDerivAt (fun y => w1 y / w y) ((-(Ω2 η : ℂ) * w η * w η - w1 η * w1 η) / w η ^ 2) η :=
    HasDerivAt.div (h2 η) (h1 η) (h0 η)
  have dN : HasDerivAt (fun t => Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..t, w1 s / w s))
      (Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s) * (-(1 / 2) * (w1 η / w η))) η :=
    HasDerivAt.cexp (dI.const_mul (-(1 / 2) : ℂ))
  have dE := (((dr.const_mul Complex.I).mul_const ((q : ℂ) ^ 2)).div_const (2 * (hb : ℂ))).cexp
  have dq : ∀ x, HasDerivAt (fun x => Psi hb w w1 η x) (Complex.I * (w1 η / w η) * x / hb * Psi hb w w1 η x) x := fun x => by
    have hx2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * x) x := by
      have h := (or_d x).mul (or_d x)
      have e : (fun x : ℝ => (x : ℂ) ^ 2) = fun x : ℝ => (x : ℂ) * (x : ℂ) := funext fun x => sq _
      rw [e]
      refine h.congr_deriv ?_
      ring
    have := (((hx2.const_mul (Complex.I * (w1 η / w η))).div_const (2 * (hb : ℂ))).cexp).const_mul
      (Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s))
    refine this.congr_deriv ?_
    unfold Psi
    field_simp
    ring
  have dl : HasDerivAt (fun x : ℝ => Complex.I * (w1 η / w η) * x / hb) (Complex.I * (w1 η / w η) / hb) q := by
    refine (((or_d q).const_mul (Complex.I * (w1 η / w η))).div_const (hb : ℂ)).congr_deriv ?_
    rw [mul_one]
  refine ⟨_, _, _, dN.mul dE, dq, rfl, dl.mul (dq q), ?_⟩
  have hw := h0 η
  have hI := Complex.I_sq
  unfold Psi
  generalize Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s) = N
  generalize Complex.exp (Complex.I * (w1 η / w η) * (q : ℂ) ^ 2 / (2 * hb)) = G
  have e1 : (-(Ω2 η : ℂ) * w η * w η - w1 η * w1 η) / w η ^ 2 = -(Ω2 η : ℂ) - (w1 η / w η) ^ 2 := by
    field_simp
    ring
  rw [e1]
  generalize w1 η / w η = r
  have ht : (hb : ℂ) * (hb : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hhc
  linear_combination (((-(Ω2 η : ℂ) - r ^ 2) * q ^ 2 / 2 * ((hb : ℂ) * (hb : ℂ)⁻¹)
      + r ^ 2 * q ^ 2 / 2 * ((hb : ℂ) * (hb : ℂ)⁻¹) ^ 2) * N * G) * hI
    + ((Complex.I * r * hb / 2 + (Ω2 η : ℂ) * q ^ 2 / 2 - r ^ 2 * q ^ 2 / 2 * ((hb : ℂ) * (hb : ℂ)⁻¹)) * N * G) * ht

/-- |Ψ|² = |N|² exp(−Im(w′/w)q²/ħ) -/
theorem gauss_width {hb : ℝ} (w w1 : ℝ → ℂ) (η q : ℝ) : ‖Psi hb w w1 η q‖ ^ 2
    = ‖Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s)‖ ^ 2 * Real.exp (-((w1 η / w η).im * q ^ 2 / hb)) := by
  unfold Psi
  rw [norm_mul, mul_pow]
  congr 1
  rw [Complex.norm_eq_abs, Complex.abs_exp, ← Real.exp_nat_mul]
  congr 1
  have : Complex.I * (w1 η / w η) * (q : ℂ) ^ 2 / (2 * hb) = ((q ^ 2 / (2 * hb) : ℝ) : ℂ) * (Complex.I * (w1 η / w η)) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]
  push_cast
  ring

/-- Im(w̄w′) は一定で、正なら w は 0 にならず、Im(w′/w) > 0 -/
theorem width_pos {Ω2 : ℝ → ℝ} {w w1 : ℝ → ℂ} (h1 : ∀ η, HasDerivAt w (w1 η) η)
    (h2 : ∀ η, HasDerivAt w1 (-(Ω2 η : ℂ) * w η) η) (hp : 0 < (conj (w 0) * w1 0).im) (η : ℝ) :
    w η ≠ 0 ∧ 0 < (w1 η / w η).im := by
  have c1 : ∀ x, HasDerivAt (fun s => conj (w s)) (conj (w1 x)) x := fun x => conj_d (h1 x)
  have c2 : ∀ x, HasDerivAt (fun s => conj (w1 s)) (-(Ω2 x : ℂ) * conj (w x)) x := fun x => by
    have := conj_d (h2 x)
    rwa [map_mul, map_neg, Complex.conj_ofReal] at this
  have hW := wron (V := fun x => -(Ω2 x : ℂ)) c1 c2 h1 h2 η 0
  have im2 : ∀ a b : ℂ, (conj a * b - conj b * a).im = 2 * (conj a * b).im := fun a b => by
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hc := congrArg Complex.im hW
  rw [im2, im2] at hc
  have hpos : 0 < (conj (w η) * w1 η).im := by linarith
  have hne : w η ≠ 0 := fun h => by rw [h, map_zero, zero_mul, Complex.zero_im] at hpos; exact lt_irrefl _ hpos
  refine ⟨hne, ?_⟩
  have hn : 0 < Complex.normSq (w η) := Complex.normSq_pos.mpr hne
  have : (w1 η / w η).im = (conj (w η) * w1 η).im / Complex.normSq (w η) := by
    rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  rw [this]
  positivity

/-- XV.13 の部品（C1）：首では、すべての k ≥ 0 について Gauss 状態を与える w がある。
    k > 0 では w = conj f_k で、過去（η → −∞）の真空 e^{ikη} に合う -/
theorem neck_gauss {k : ℝ} (hk : 0 ≤ k) : ∃ w w1 : ℝ → ℂ, (∀ η, HasDerivAt w (w1 η) η) ∧
    (∀ η, HasDerivAt w1 (-((k ^ 2 - 1 / Real.cosh η ^ 2 : ℝ) : ℂ) * w η) η) ∧ (∀ η, w η ≠ 0 ∧ 0 < (w1 η / w η).im) ∧
    (0 < k → Filter.Tendsto (fun η => w η - Complex.exp (Complex.I * k * η)) Filter.atBot (nhds 0)) := by
  have hV : ∀ η, Vn k η = -((k ^ 2 - 1 / Real.cosh η ^ 2 : ℝ) : ℂ) := fun η => by unfold Vn; push_cast; ring
  rcases hk.lt_or_eq with hk0 | rfl
  · have h2 : ∀ η, HasDerivAt (fun s => conj (g (-(Complex.I * k)) s))
        (-((k ^ 2 - 1 / Real.cosh η ^ 2 : ℝ) : ℂ) * conj (f (-(Complex.I * k)) η)) η := fun η => by
      rw [← hV]; exact gcd' k η
    refine ⟨fun s => conj (f (-(Complex.I * k)) s), fun s => conj (g (-(Complex.I * k)) s), fcd k, h2,
      width_pos (Ω2 := fun η => k ^ 2 - 1 / Real.cosh η ^ 2) (fcd k) h2 ?_, fun _ => ?_⟩
    · have hW := congrArg Complex.im (wron_value k)
      have e : (-(2 * Complex.I * k) : ℂ).im = -(2 * k) := by simp
      rw [e] at hW
      beta_reduce
      rw [f_zero, g_zero, Complex.conj_conj]
      simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hW ⊢
      linarith
    · have hc := (Complex.continuous_conj.tendsto 0).comp (f_bot k)
      rw [map_zero] at hc
      refine hc.congr fun η => ?_
      simp only [Function.comp, map_sub]
      rw [← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
  · have r0 : -(Complex.I * ((0 : ℝ) : ℂ)) = 0 := by simp
    have p1 : ∀ x, HasDerivAt (f 0) (g 0 x) x := fun x => by have := fd 0 x; rwa [r0] at this
    have p2 : ∀ x, HasDerivAt (g 0) (Vn 0 x * f 0 x) x := fun x => by have := gd 0 x; rwa [r0] at this
    have n1 : ∀ x, HasDerivAt (fun s => f 0 (-s)) (-g 0 (-x)) x := fun x => by
      have := (p1 (-x)).scomp x (hasDerivAt_neg x)
      simpa [Function.comp_def] using this
    have n2 : ∀ x, HasDerivAt (fun s => -g 0 (-s)) (Vn 0 x * f 0 (-x)) x := fun x => by
      have := ((p2 (-x)).scomp x (hasDerivAt_neg x)).neg
      rw [Vn_even] at this
      simpa [Function.comp_def] using this
    have cA : conj (A 0) = A 0 := by
      have hc : ∀ n, conj (tc 0 n) = tc 0 n := fun n => by
        induction n with
        | zero => simp [tc]
        | succ n ih => rw [tc, map_mul, ih]; simp
      unfold A F0 S
      rw [Complex.conj_tsum]
      exact tsum_congr fun n => by rw [map_mul, hc, map_pow, Complex.conj_ofReal]
    have cB : conj (B 0) = B 0 := by
      rw [B_up le_rfl]
      have hc : ∀ n, conj (tc (0 + 1) n) = tc (0 + 1) n := fun n => by
        induction n with
        | zero => simp [tc]
        | succ n ih => rw [tc, map_mul, ih]; simp
      have cA1 : conj (A (0 + 1)) = A (0 + 1) := by
        unfold A F0 S
        rw [Complex.conj_tsum]
        exact tsum_congr fun n => by rw [map_mul, hc, map_pow, Complex.conj_ofReal]
      rw [map_mul, cA1]
      simp [qk]
    have hAB : A 0 * B 0 ≠ 0 := by
      rw [center_product (κ := 0) le_rfl]
      have hr : ∀ s : ℂ, 0 < s.re → Complex.Gamma s ≠ 0 := fun s => Complex.Gamma_ne_zero_of_re_pos
      refine div_ne_zero (pow_ne_zero 2 (hr _ (by simp))) (mul_ne_zero (hr _ (by simp)) (hr _ (by simp)))
    obtain ⟨a, ha⟩ : ∃ a : ℝ, A 0 = a := ⟨(A 0).re, (Complex.conj_eq_iff_re.mp cA).symm⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, B 0 = b := ⟨(B 0).re, (Complex.conj_eq_iff_re.mp cB).symm⟩
    have hab : a * b ≠ 0 := by
      rw [ha, hb] at hAB
      exact_mod_cast hAB
    -- w = f(−η) + s·i·f(η)、s は a b の符号
    obtain ⟨s, hs⟩ : ∃ s : ℝ, 0 < s * (a * b) := ⟨a * b, mul_self_pos.mpr hab⟩
    have m1 : ∀ x, HasDerivAt (fun x => f 0 (-x) + (Complex.I * s) * f 0 x) (-g 0 (-x) + (Complex.I * s) * g 0 x) x :=
      fun x => (n1 x).add ((p1 x).const_mul _)
    have m2 : ∀ x, HasDerivAt (fun x => -g 0 (-x) + (Complex.I * s) * g 0 x)
        (-(((0 : ℝ) ^ 2 - 1 / Real.cosh x ^ 2 : ℝ) : ℂ) * (f 0 (-x) + (Complex.I * s) * f 0 x)) x := fun x => by
      refine ((n2 x).add ((p2 x).const_mul (Complex.I * s))).congr_deriv ?_
      rw [← hV]; ring
    refine ⟨_, _, m1, m2, width_pos (Ω2 := fun η => (0 : ℝ) ^ 2 - 1 / Real.cosh η ^ 2) m1 m2 ?_, fun h => absurd h (lt_irrefl _)⟩
    beta_reduce
    rw [neg_zero, f_zero, g_zero, ha, hb]
    have : (conj ((a : ℂ) + Complex.I * s * a) * (-(b : ℂ) + Complex.I * s * b)).im = 2 * (s * (a * b)) := by
      simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_im, Complex.add_im, Complex.add_re,
        Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [this]
    linarith

/-- N²w は一定 -/
theorem N_sq {w w1 : ℝ → ℂ} (h0 : ∀ η, w η ≠ 0) (h1 : ∀ η, HasDerivAt w (w1 η) η) (cw1 : Continuous w1) (η : ℝ) :
    Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s) ^ 2 * w η = w 0 := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun s => (h1 s).continuousAt
  have cr : Continuous fun s => w1 s / w s := cw1.div cw h0
  have e : ∀ x, Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..x, w1 s / w s) ^ 2 = Complex.exp (-(∫ s in (0 : ℝ)..x, w1 s / w s)) :=
    fun x => by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have d : ∀ x, HasDerivAt (fun x => Complex.exp (-(∫ s in (0 : ℝ)..x, w1 s / w s)) * w x) 0 x := fun x => by
    have dI : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, w1 s / w s) (w1 x / w x) x :=
      intervalIntegral.integral_hasDerivAt_right (cr.intervalIntegrable _ _)
        cr.stronglyMeasurable.stronglyMeasurableAtFilter cr.continuousAt
    refine ((HasDerivAt.cexp dI.neg).mul (h1 x)).congr_deriv ?_
    have := div_mul_cancel₀ (w1 x) (h0 x)
    linear_combination (-Complex.exp (-(∫ s in (0 : ℝ)..x, w1 s / w s))) * this
  have := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) η 0
  beta_reduce at this
  rw [e, this]
  simp

/-- XV.13 の部品（C1）：∫|Ψ|²dq は有限で、時間によらない -/
theorem norm_conserved {hb : ℝ} (hh : 0 < hb) {Ω2 : ℝ → ℝ} {w w1 : ℝ → ℂ} (h1 : ∀ η, HasDerivAt w (w1 η) η)
    (h2 : ∀ η, HasDerivAt w1 (-(Ω2 η : ℂ) * w η) η) (hp : 0 < (conj (w 0) * w1 0).im) (η : ℝ) :
    MeasureTheory.Integrable (fun q => ‖Psi hb w w1 η q‖ ^ 2) ∧
    ∫ q, ‖Psi hb w w1 η q‖ ^ 2 = √(Real.pi * hb / (conj (w 0) * w1 0).im) * ‖w 0‖ := by
  have hw := width_pos h1 h2 hp
  have cw1 : Continuous w1 := continuous_iff_continuousAt.mpr fun s => (h2 s).continuousAt
  have hN := N_sq (fun x => (hw x).1) h1 cw1 η
  have hN' := congrArg norm hN
  rw [norm_mul, norm_pow] at hN'
  have hne := (hw η).1
  have hn : 0 < ‖w η‖ := norm_pos_iff.mpr hne
  -- Im(w̄w′) は一定
  have c1 : ∀ x, HasDerivAt (fun s => conj (w s)) (conj (w1 x)) x := fun x => conj_d (h1 x)
  have c2 : ∀ x, HasDerivAt (fun s => conj (w1 s)) (-(Ω2 x : ℂ) * conj (w x)) x := fun x => by
    have := conj_d (h2 x)
    rwa [map_mul, map_neg, Complex.conj_ofReal] at this
  have hW := congrArg Complex.im (wron (V := fun x => -(Ω2 x : ℂ)) c1 c2 h1 h2 η 0)
  have im2 : ∀ a b : ℂ, (conj a * b - conj b * a).im = 2 * (conj a * b).im := fun a b => by
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [im2, im2] at hW
  obtain ⟨c, hc⟩ : ∃ c, c = (conj (w 0) * w1 0).im := ⟨_, rfl⟩
  rw [← hc] at hp hW ⊢
  have hr : (w1 η / w η).im = c / ‖w η‖ ^ 2 := by
    have h3 : (conj (w η) * w1 η).im = c := by linarith
    have h4 : w1 η / w η = (conj (w η) * w1 η) / ((‖w η‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have : conj (w η) ≠ 0 := (map_ne_zero _).mpr hne
      field_simp
      ring
    rw [h4, Complex.div_ofReal_im, h3]
  have hb0 : 0 < c / ‖w η‖ ^ 2 / hb := by positivity
  have e : (fun q => ‖Psi hb w w1 η q‖ ^ 2) = fun q =>
      ‖Complex.exp (-(1 / 2) * ∫ s in (0 : ℝ)..η, w1 s / w s)‖ ^ 2 * Real.exp (-(c / ‖w η‖ ^ 2 / hb) * q ^ 2) := funext fun q => by
    rw [gauss_width, hr]
    congr 2
    ring
  rw [e]
  refine ⟨(integrable_exp_neg_mul_sq hb0).const_mul _, ?_⟩
  rw [MeasureTheory.integral_mul_left, integral_gaussian]
  have h5 : Real.pi / (c / ‖w η‖ ^ 2 / hb) = Real.pi * hb / c * ‖w η‖ ^ 2 := by
    field_simp
    ring
  rw [h5, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le, ← hN']
  ring

end CFT.NeckG
