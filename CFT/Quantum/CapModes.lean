/-
  XV.13 の部品（C1）：帽子の上の W の揺れの固有関数、完全性、Gauss 状態。

  帽子（半球、W = cos χ）を円柱 (τ, χ)、0 < χ < π に写すと、W の方程式は W_ττ + W″ = (W³ − W)/sin²χ（虚時間）で、
  W = cos χ のまわりの小さな揺れ e^{∓ωτ}u(χ) は −u″ + ((3cos²χ − 1)/sin²χ) u = ω²u をみたす。次を示す。
  * m ≥ 1 について、mode m は固有関数で、ω² = (m+1)² − 3 ≥ 1（`mode_eigen`、`omega_ge`）。実の W・計量固定の範囲では不安定なモードはない
    （W の範囲をこえた一様な Yang–Mills の方向には ω² = −2 がある）。m = 1 は、重力も動かすとゲージの方向にあたる。
  * これで全部である：すべての mode m と直交する連続関数は (0, π) の上で 0（`mode_complete`）。
  * 有限個のモードの Gauss 関数は、ω の大きさによらず消滅演算子で 0 になり、エネルギー ½ħΣω の固有状態で、
    増える向きの指数を含まない（`gauss_state`）。
  範囲：W の揺れの 2 次まで（重力の揺れは止める。帽子では W′ ≠ 0 なので、重力との結合を落とした近似である）。
  `gauss_state` は一般の振動子の結果で、場からモードの係数への移しかえは示していない。モードを無限個に増やしたときの真空のエネルギーは発散し、引き算が要る。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option maxHeartbeats 1000000

namespace CFT.CapM -- 再+++

open Real Filter Topology

/-! ### 背景と、一次の係数 -/

/-- W = cos χ は方程式 W″ = (W³ − W)/sin²χ をみたし、右辺の W についての微分は (3cos²χ − 1)/sin²χ -/
theorem cap_background {χ : ℝ} (h : sin χ ≠ 0) :
    HasDerivAt (fun x => -sin x) ((cos χ ^ 3 - cos χ) / sin χ ^ 2) χ ∧
    HasDerivAt (fun W => (W ^ 3 - W) / sin χ ^ 2) ((3 * cos χ ^ 2 - 1) / sin χ ^ 2) (cos χ) := by
  constructor
  · refine (hasDerivAt_sin χ).neg.congr_deriv ?_
    have := sin_sq_add_cos_sq χ
    rw [eq_div_iff (pow_ne_zero 2 h)]
    linear_combination (-cos χ) * this
  · have h3 : HasDerivAt (fun W : ℝ => W ^ 3) (3 * cos χ ^ 2) (cos χ) := by simpa using hasDerivAt_pow 3 (cos χ)
    exact (h3.sub (hasDerivAt_id' (cos χ))).div_const _

/-! ### 固有関数 -/

/-- 固有関数の形（定義）：u_n = n cos nχ − cot χ sin nχ -/
noncomputable def un (n χ : ℝ) : ℝ := n * cos (n * χ) - cos χ / sin χ * sin (n * χ)
noncomputable def un1 (n χ : ℝ) : ℝ := -n ^ 2 * sin (n * χ) + sin (n * χ) / sin χ ^ 2 - n * (cos χ / sin χ * cos (n * χ))

theorem sn_d (n χ : ℝ) : HasDerivAt (fun x => sin (n * x)) (n * cos (n * χ)) χ := by
  refine (((hasDerivAt_id' χ).const_mul n).sin).congr_deriv ?_; ring
theorem cn_d (n χ : ℝ) : HasDerivAt (fun x => cos (n * x)) (-(n * sin (n * χ))) χ := by
  refine (((hasDerivAt_id' χ).const_mul n).cos).congr_deriv ?_; ring
theorem cot_d {χ : ℝ} (h : sin χ ≠ 0) : HasDerivAt (fun x => cos x / sin x) (-1 / sin χ ^ 2) χ := by
  refine ((hasDerivAt_cos χ).div (hasDerivAt_sin χ) h).congr_deriv ?_
  have := sin_sq_add_cos_sq χ
  congr 1
  linear_combination -this

theorem un_d (n : ℝ) {χ : ℝ} (h : sin χ ≠ 0) : HasDerivAt (un n) (un1 n χ) χ := by
  refine (((cn_d n χ).const_mul n).sub ((cot_d h).mul (sn_d n χ))).congr_deriv ?_
  unfold un1; ring

theorem un1_d (n : ℝ) {χ : ℝ} (h : sin χ ≠ 0) : HasDerivAt (un1 n) ((2 / sin χ ^ 2 - n ^ 2) * un n χ) χ := by
  have hs : HasDerivAt (fun x => sin x ^ 2) (2 * sin χ * cos χ) χ := by simpa using (hasDerivAt_sin χ).pow 2
  refine ((((sn_d n χ).const_mul (-n ^ 2)).add ((sn_d n χ).div hs (pow_ne_zero 2 h))).sub
    (((cot_d h).mul (cn_d n χ)).const_mul n)).congr_deriv ?_
  unfold un
  field_simp
  ring

/-- cos χ についての多項式（定義）。(m+1)y_{m+2} = 2(m+2)x y_{m+1} − (m+3)y_m -/
noncomputable def yp : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => -2
  | m + 2 => fun x => (2 * ((m : ℝ) + 2) * (x * yp (m + 1) x) - ((m : ℝ) + 3) * yp m x) / ((m : ℝ) + 1)

theorem yp_rec (m : ℕ) (x : ℝ) :
    x * yp (m + 1) x = (((m : ℝ) + 1) * yp (m + 2) x + ((m : ℝ) + 3) * yp m x) / (2 * ((m : ℝ) + 2)) := by
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [yp]
  field_simp

theorem yp_cont : ∀ m, Continuous (yp m)
  | 0 => by unfold yp; exact continuous_const
  | 1 => by unfold yp; exact continuous_const
  | m + 2 => by
    have h1 := yp_cont (m + 1)
    have h0 := yp_cont m
    unfold yp
    fun_prop

/-- 帽子のモード（定義）：sin²χ·y_m(cos χ)。両端 χ = 0, π で 0 になり、全体で連続 -/
noncomputable def mode (m : ℕ) (χ : ℝ) : ℝ := sin χ ^ 2 * yp m (cos χ)

theorem mode_eq {χ : ℝ} (h : sin χ ≠ 0) : ∀ m : ℕ, mode m χ = un ((m : ℝ) + 1) χ
  | 0 => by
    unfold mode un yp
    simp only [Nat.cast_zero, zero_add, one_mul, mul_zero]
    field_simp
  | 1 => by
    unfold mode un yp
    have e : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [e, cos_two_mul, sin_two_mul]
    have := sin_sq_add_cos_sq χ
    field_simp
    linear_combination (-2 * sin χ) * this
  | m + 2 => by
    have h1 := mode_eq h (m + 1)
    have h0 := mode_eq h m
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have sc := sin_sq_add_cos_sq χ
    have e : mode (m + 2) χ = (2 * ((m : ℝ) + 2) * (cos χ * mode (m + 1) χ) - ((m : ℝ) + 3) * mode m χ) / ((m : ℝ) + 1) := by
      unfold mode
      rw [yp]
      ring
    rw [e, h1, h0]
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) + 2 := ⟨_, rfl⟩
    have a1 : (((m + 1 : ℕ) : ℝ) + 1) = n := by rw [hn]; push_cast; ring
    have a2 : (((m + 2 : ℕ) : ℝ) + 1) = n + 1 := by rw [hn]; push_cast; ring
    have a0 : (m : ℝ) + 1 = n - 1 := by rw [hn]; ring
    have a3 : (m : ℝ) + 3 = n + 1 := by rw [hn]; ring
    rw [a1, a2, a0, a3, ← hn]
    rw [a0] at hm
    unfold un
    rw [show (n + 1) * χ = n * χ + χ by ring, show (n - 1) * χ = n * χ - χ by ring, cos_add, cos_sub, sin_add, sin_sub]
    field_simp
    linear_combination (2 * n * sin χ * cos (n * χ) * cos χ * 0) * sc

theorem sin_ne {χ : ℝ} (h : χ ∈ Set.Ioo 0 π) : sin χ ≠ 0 := (sin_pos_of_mem_Ioo h).ne'

/-- 固有値（定義） -/
noncomputable def om2 (m : ℕ) : ℝ := ((m : ℝ) + 1) ^ 2 - 3

theorem omega_ge {m : ℕ} (hm : 1 ≤ m) : 1 ≤ om2 m := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold om2; nlinarith

/-- 固有値の方程式：−u″ + ((3cos²χ − 1)/sin²χ)u = ω²u -/
theorem mode_eigen (m : ℕ) {χ : ℝ} (h : χ ∈ Set.Ioo 0 π) :
    HasDerivAt (mode m) (un1 ((m : ℝ) + 1) χ) χ ∧
    HasDerivAt (un1 ((m : ℝ) + 1)) (((3 * cos χ ^ 2 - 1) / sin χ ^ 2 - om2 m) * mode m χ) χ := by
  have hs := sin_ne h
  constructor
  · refine (un_d _ hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
    exact mode_eq (sin_ne hy) m
  · refine (un1_d _ hs).congr_deriv ?_
    rw [mode_eq hs]
    congr 1
    have := sin_sq_add_cos_sq χ
    unfold om2
    field_simp
    linear_combination (-3) * this

theorem mode_ends (m : ℕ) : mode m 0 = 0 ∧ mode m π = 0 := by
  unfold mode; simp

theorem mode_ne {m : ℕ} (hm : 1 ≤ m) : ∃ χ ∈ Set.Ioo 0 π, mode m χ ≠ 0 := by
  by_contra hc
  push_neg at hc
  have hall : ∀ χ ∈ Set.Ioo 0 π, un1 ((m : ℝ) + 1) χ = 0 := fun χ h => by
    have h1 := (mode_eigen m h).1
    have h2 : HasDerivAt (mode m) 0 χ := by
      refine (hasDerivAt_const χ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
      exact hc y hy
    exact h1.unique h2
  have hp : π / 2 ∈ Set.Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hs : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
  have e1 := hall _ hp
  have e2 := hc _ hp
  rw [mode_eq hs] at e2
  unfold un un1 at *
  rw [cos_pi_div_two, sin_pi_div_two] at e1 e2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have c0 : cos (((m : ℝ) + 1) * (π / 2)) = 0 := by
    have : ((m : ℝ) + 1) * cos (((m : ℝ) + 1) * (π / 2)) = 0 := by linear_combination e2
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  have s0 : sin (((m : ℝ) + 1) * (π / 2)) = 0 := by
    have : (1 - ((m : ℝ) + 1) ^ 2) * sin (((m : ℝ) + 1) * (π / 2)) = 0 := by linear_combination e1
    exact (mul_eq_zero.mp this).resolve_left (by nlinarith)
  have := sin_sq_add_cos_sq (((m : ℝ) + 1) * (π / 2))
  rw [c0, s0] at this
  norm_num at this

/-! ### 完全性 -/

theorem int_c {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ → ℝ} (hh : Continuous h) :
    IntervalIntegrable (fun χ => g χ * (sin χ ^ 2 * h (cos χ))) MeasureTheory.volume 0 π :=
  (hg.mul ((continuous_sin.pow 2).mul (hh.comp continuous_cos))).intervalIntegrable _ _

theorem orth_pow {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ m, 1 ≤ m → ∫ χ in (0 : ℝ)..π, g χ * mode m χ = 0) :
    ∀ (i m : ℕ), ∫ χ in (0 : ℝ)..π, g χ * (sin χ ^ 2 * (cos χ ^ i * yp m (cos χ))) = 0 := by
  have cn : ∀ i m, Continuous fun x : ℝ => x ^ i * yp m x := fun i m => (continuous_pow i).mul (yp_cont m)
  intro i
  induction i with
  | zero =>
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [yp]
    · have := h m hm
      simpa [mode] using this
  | succ i ih =>
    intro m
    rcases m with _ | m
    · simp [yp]
    · have e : ∀ χ, g χ * (sin χ ^ 2 * (cos χ ^ (i + 1) * yp (m + 1) (cos χ)))
          = ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2)) * (g χ * (sin χ ^ 2 * (cos χ ^ i * yp (m + 2) (cos χ))))
            + ((m : ℝ) + 3) / (2 * ((m : ℝ) + 2)) * (g χ * (sin χ ^ 2 * (cos χ ^ i * yp m (cos χ)))) := fun χ => by
        have := yp_rec m (cos χ)
        linear_combination (g χ * sin χ ^ 2 * cos χ ^ i) * this
      simp_rw [e]
      rw [intervalIntegral.integral_add ((int_c hg (cn i (m + 2))).const_mul _) ((int_c hg (cn i m)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih, ih]
      ring

theorem orth_poly {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ m, 1 ≤ m → ∫ χ in (0 : ℝ)..π, g χ * mode m χ = 0)
    (p : Polynomial ℝ) : ∫ χ in (0 : ℝ)..π, g χ * (sin χ ^ 2 * p.eval (cos χ)) = 0 := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq =>
    have e : ∀ χ, g χ * (sin χ ^ 2 * (p + q).eval (cos χ))
        = g χ * (sin χ ^ 2 * p.eval (cos χ)) + g χ * (sin χ ^ 2 * q.eval (cos χ)) := fun χ => by
      rw [Polynomial.eval_add]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (int_c hg p.continuous) (int_c hg q.continuous), hp, hq, add_zero]
  | h_monomial i c =>
    have e : ∀ χ, g χ * (sin χ ^ 2 * (Polynomial.monomial i c).eval (cos χ))
        = -(c / 2) * (g χ * (sin χ ^ 2 * (cos χ ^ i * yp 1 (cos χ)))) := fun χ => by
      rw [Polynomial.eval_monomial]
      unfold yp
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, orth_pow hg h, mul_zero]

/-- XV.13 の部品（C1）：帽子のモードは完全である -/
theorem mode_complete {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ m, 1 ≤ m → ∫ χ in (0 : ℝ)..π, g χ * mode m χ = 0) :
    ∀ χ ∈ Set.Ioo 0 π, g χ = 0 := by
  intro χ0 h0
  by_contra hne
  have hF : Continuous fun χ => g χ * (sin χ ^ 2 * g χ) := hg.mul ((continuous_sin.pow 2).mul hg)
  have pos : 0 < ∫ χ in (0 : ℝ)..π, g χ * (sin χ ^ 2 * g χ) := by
    refine intervalIntegral.integral_pos pi_pos hF.continuousOn (fun x _ => ?_) ⟨χ0, ⟨h0.1.le, h0.2.le⟩, ?_⟩
    · have : g x * (sin x ^ 2 * g x) = (g x * sin x) ^ 2 := by ring
      rw [this]; positivity
    · have e : g χ0 * (sin χ0 ^ 2 * g χ0) = (g χ0 * sin χ0) ^ 2 := by ring
      have := mul_ne_zero hne (sin_ne h0)
      rw [e]; positivity
  have hM : 0 ≤ ∫ χ in (0 : ℝ)..π, |g χ| := intervalIntegral.integral_nonneg pi_pos.le fun _ _ => abs_nonneg _
  obtain ⟨M, hMd⟩ : ∃ M, M = ∫ χ in (0 : ℝ)..π, |g χ| := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ χ in (0 : ℝ)..π, g χ * (sin χ ^ 2 * g χ) := ⟨_, rfl⟩
  rw [← hI] at pos
  rw [← hMd] at hM
  have hε : 0 < I / (2 * (M + 1)) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (arccos x))
    (hg.comp continuous_arccos).continuousOn _ hε
  have hz := orth_poly hg h p
  have cp : Continuous fun χ => g χ * (sin χ ^ 2 * p.eval (cos χ)) :=
    hg.mul ((continuous_sin.pow 2).mul (p.continuous.comp continuous_cos))
  have e1 : I = ∫ χ in (0 : ℝ)..π, (g χ * (sin χ ^ 2 * g χ) - g χ * (sin χ ^ 2 * p.eval (cos χ))) := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (cp.intervalIntegrable _ _), hz, sub_zero, hI]
  have e2 : I ≤ ∫ χ in (0 : ℝ)..π, I / (2 * (M + 1)) * |g χ| := by
    rw [e1]
    refine intervalIntegral.integral_mono_on pi_pos.le ((hF.sub cp).intervalIntegrable _ _)
      ((continuous_const.mul hg.abs).intervalIntegrable _ _) fun χ hχ => ?_
    have h1 := hp (cos χ) ⟨neg_one_le_cos χ, cos_le_one χ⟩
    rw [arccos_cos hχ.1 hχ.2] at h1
    have h2 : sin χ ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq χ, sq_nonneg (cos χ)]
    rw [← e1]
    calc g χ * (sin χ ^ 2 * g χ) - g χ * (sin χ ^ 2 * p.eval (cos χ))
        = sin χ ^ 2 * (g χ * (g χ - p.eval (cos χ))) := by ring
      _ ≤ |sin χ ^ 2 * (g χ * (g χ - p.eval (cos χ)))| := le_abs_self _
      _ = sin χ ^ 2 * (|g χ| * |p.eval (cos χ) - g χ|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm (g χ)]
      _ ≤ 1 * (|g χ| * (I / (2 * (M + 1)))) := by
          refine mul_le_mul h2 (mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)) (by positivity) zero_le_one
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, ← hMd] at e2
  have e3 : I / (2 * (M + 1)) * M < I := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Gauss 状態 -/

/-- Gauss 関数（定義） -/
noncomputable def G {N : ℕ} (hb : ℝ) (ω q : Fin N → ℝ) : ℝ := exp (-(∑ i, ω i * q i ^ 2) / (2 * hb))

theorem G_d {N : ℕ} {hb : ℝ} (hh : 0 < hb) (ω q : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    HasDerivAt (fun s => G hb ω (Function.update q i s)) (-(ω i * s / hb) * G hb ω (Function.update q i s)) s := by
  have e : ∀ s, ∑ j, ω j * (Function.update q i s) j ^ 2 = ω i * s ^ 2 + ∑ j ∈ Finset.univ.erase i, ω j * q j ^ 2 := fun s => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e' : (fun s => G hb ω (Function.update q i s))
      = fun s => exp (-(ω i * s ^ 2 + ∑ j ∈ Finset.univ.erase i, ω j * q j ^ 2) / (2 * hb)) := funext fun s => by
    unfold G; rw [e]
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  rw [e', show G hb ω (Function.update q i s) = exp (-(ω i * s ^ 2 + ∑ j ∈ Finset.univ.erase i, ω j * q j ^ 2) / (2 * hb)) from
    congrFun e' s]
  refine ((((h2.const_mul (ω i)).add_const _).neg.div_const (2 * hb)).exp).congr_deriv ?_
  field_simp
  ring

/-- XV.13 の部品（C1）：帽子の Gauss 状態。各モードで (ħ∂_i + ω_i q_i)G = 0、
    全体で Σ(−(ħ²/2)∂_i² + ½ω_i²q_i²)G = ½ħΣω_i·G、ω_i = √((m_i+1)² − 3) > 0 -/
theorem gauss_state {N : ℕ} {hb : ℝ} (hh : 0 < hb) (m : Fin N → ℕ) (hm : ∀ i, 1 ≤ m i) (q : Fin N → ℝ) :
    let ω : Fin N → ℝ := fun i => √(om2 (m i))
    (∀ i, 0 < ω i ∧ ω i ^ 2 = om2 (m i)) ∧
    (∀ i, hb * deriv (fun s => G hb ω (Function.update q i s)) (q i) + ω i * q i * G hb ω q = 0) ∧
    ∑ i, (-(hb ^ 2 / 2) * deriv (deriv fun s => G hb ω (Function.update q i s)) (q i) + om2 (m i) * q i ^ 2 / 2 * G hb ω q)
      = hb / 2 * (∑ i, ω i) * G hb ω q := by
  intro ω
  have hω : ∀ i, 0 < ω i ∧ ω i ^ 2 = om2 (m i) := fun i =>
    ⟨sqrt_pos.mpr (lt_of_lt_of_le one_pos (omega_ge (hm i))), sq_sqrt (le_trans zero_le_one (omega_ge (hm i)))⟩
  have d1 : ∀ i, deriv (fun s => G hb ω (Function.update q i s)) = fun s => -(ω i * s / hb) * G hb ω (Function.update q i s) :=
    fun i => funext fun s => (G_d hh ω q i s).deriv
  refine ⟨hω, fun i => ?_, ?_⟩
  · rw [d1]
    beta_reduce
    rw [Function.update_eq_self]
    field_simp
    ring
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have d2 : HasDerivAt (fun s => -(ω i * s / hb) * G hb ω (Function.update q i s))
        (-(ω i / hb) * G hb ω q + -(ω i * q i / hb) * (-(ω i * q i / hb) * G hb ω q)) (q i) := by
      have h1 : HasDerivAt (fun s : ℝ => -(ω i * s / hb)) (-(ω i / hb)) (q i) := by
        refine ((((hasDerivAt_id' (q i)).const_mul (ω i)).div_const hb).neg).congr_deriv ?_
        rw [mul_one]
      have := h1.mul (G_d hh ω q i (q i))
      rwa [Function.update_eq_self] at this
    rw [d1, d2.deriv, ← (hω i).2]
    field_simp
    ring

end CFT.CapM
