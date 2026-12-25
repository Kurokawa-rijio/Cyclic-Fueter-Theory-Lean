/-
  IX.29 の段 5：状態密度と分配関数。

  * 規格化：(1/L)∫_{−L}^∞ ψ_s² dx → |Γ(2is)|²/2（`box_norm`）。
  * 長さ L の箱では s の間隔は π/L なので、規格化した状態の和は ∫ ds (L/π) ψ_s²/∫ψ_s²。L → ∞ での ψ_s² の係数
    μ(s) = 1/(π · |Γ(2is)|²/2) = 4s sinh(2πs)/π² を状態密度と定義する（`mu`、`mu_eq`）。
  * x → +∞ で ψ_s/ψ_0 → 1（`ratio_lim`）。だから熱核の対角成分 ∫ μ(s) e^{−βs²/(2C)} ψ_s(x)² ds を ψ_0(x)² で割ったものは
    x → +∞ で Z(β) = ∫ μ(s) e^{−βs²/(2C)} ds に収束する（`heat_limit`）。
  * E = s²/(2C) で書くと Z(β) = ∫₀^∞ ρ(E) e^{−βE} dE、ρ(E) = (4C/π²) sinh(2π√(2CE))（`partition`）。
  含まないもの：固有関数の完全性（熱核がスペクトル定理の e^{−βH} の核であること）、箱の間隔 π/L の導出、経路積分との同値。
-/
import CFT.Quantum.SchwarzianAmplitude
import CFT.Quantum.SchwarzianLaplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace CFT.SchwEigen

open MeasureTheory Set Real Filter Topology

/-! ### x → +∞ -/

theorem KI_pos {z : ℝ} (hz : 0 < z) (k : ℕ) : 0 < KI k 0 z := by
  have e : ∀ t, ker k 0 z t = cosh t ^ k * rexp (-z * cosh t) := fun t => by
    unfold ker
    rw [zero_mul, Real.cos_zero, mul_one]
  unfold KI
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => by
    show 0 ≤ ker k 0 z t
    rw [e]
    have := Real.cosh_pos t
    positivity) (ker_int hz k 0)]
  have s : Function.support (ker k 0 z) = univ := eq_univ_of_forall fun t => by
    rw [Function.mem_support, e]
    have := Real.cosh_pos t
    positivity
  rw [s, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem KI_abs_le {z : ℝ} (hz : 0 < z) (ν : ℝ) : |KI 0 ν z| ≤ KI 0 0 z := by
  suffices h : ∀ t, ‖ker 0 ν z t‖ ≤ ker 0 0 z t by
    have k : ‖∫ t in Ioi (0 : ℝ), ker 0 ν z t‖ ≤ ∫ t in Ioi (0 : ℝ), ker 0 0 z t :=
      norm_integral_le_of_norm_le (ker_int hz 0 0) (Eventually.of_forall h)
    exact k
  intro t
  unfold ker
  rw [zero_mul, Real.cos_zero, pow_zero, one_mul, mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

theorem half_sq_le (t : ℝ) : t ^ 2 / 2 ≤ cosh t - 1 := by
  have a := Real.self_le_sinh_iff.mpr (abs_nonneg (t / 2) |>.trans_eq' rfl)
  have b : t ^ 2 / 4 ≤ sinh (t / 2) ^ 2 := by
    have c : |t / 2| ≤ |sinh (t / 2)| := by
      rw [Real.abs_sinh]
      exact a
    have := sq_le_sq' (by linarith [abs_nonneg (t / 2), abs_nonneg (sinh (t / 2))]) c
    rw [sq_abs, sq_abs] at this
    linarith [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
  have d : cosh t = 2 * sinh (t / 2) ^ 2 + 1 := by
    have h := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, Real.cosh_sq] at h
    linarith
  linarith

/-- K₀(0, z) − K₀(ν, z) ≤ ν²(K₁(0, z) − K₀(0, z)) -/
theorem KI_gap {z : ℝ} (hz : 0 < z) (ν : ℝ) : KI 0 0 z - KI 0 ν z ≤ ν ^ 2 * (KI 1 0 z - KI 0 0 z) := by
  have i0 := ker_int hz 0 0
  have i1 := ker_int hz 1 0
  have i := ker_int hz 0 ν
  unfold KI
  rw [← integral_sub i0 i, ← integral_sub i1 i0, ← integral_mul_left]
  refine setIntegral_mono (i0.sub i) ((i1.sub i0).const_mul _) fun t => ?_
  unfold ker
  simp only [zero_mul, Real.cos_zero, pow_zero, one_mul, mul_one, pow_one]
  have c := Real.one_sub_sq_div_two_le_cos (x := ν * t)
  have h := half_sq_le t
  have p := Real.exp_pos (-z * cosh t)
  have w : 1 - cos (ν * t) ≤ ν ^ 2 * (cosh t - 1) := by nlinarith [sq_nonneg ν]
  nlinarith [mul_le_mul_of_nonneg_left w p.le]

/-- z ≥ 1 で K₁(0, z) − K₀(0, z) ≤ K₀(0, z)/z -/
theorem K1_gap {z : ℝ} (hz : 1 ≤ z) : KI 1 0 z - KI 0 0 z ≤ KI 0 0 z / z := by
  have z0 : 0 < z := by linarith
  have b := bessel z0 0
  have i0 := ker_int z0 0 0
  have i1 := ker_int z0 1 0
  have i2 := ker_int z0 2 0
  have h : 2 * (KI 1 0 z - KI 0 0 z) ≤ KI 2 0 z - KI 0 0 z := by
    unfold KI
    rw [← integral_sub i1 i0, ← integral_sub i2 i0, ← integral_mul_left]
    refine setIntegral_mono ((i1.sub i0).const_mul _) (i2.sub i0) fun t => ?_
    unfold ker
    simp only [zero_mul, Real.cos_zero, pow_zero, one_mul, mul_one, pow_one]
    have p := Real.exp_pos (-z * cosh t)
    nlinarith [mul_nonneg p.le (sq_nonneg (cosh t - 1))]
  have k : KI 2 0 z - KI 0 0 z = KI 1 0 z / z := by
    rw [eq_div_iff z0.ne']
    refine mul_left_cancel₀ z0.ne' ?_
    linear_combination b
  rw [k, le_div_iff₀ z0] at h
  have k0 := KI_pos z0 0
  have k1 := KI_pos z0 1
  rw [le_div_iff₀ z0]
  nlinarith

/-- 種類：定理。x → +∞ で ψ_s/ψ_0 → 1 -/
theorem ratio_lim (s : ℝ) : Tendsto (fun x => psi s x / psi 0 x) atTop (𝓝 1) := by
  have zt : Tendsto (fun x : ℝ => 2 * rexp (x / 2)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).const_mul_atTop two_pos
  have g : Tendsto (fun x : ℝ => 1 - (2 * s) ^ 2 / (2 * rexp (x / 2))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop zt)
  rw [sub_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_ ?_
  · filter_upwards [zt.eventually_ge_atTop 1] with x hx
    have z0 : 0 < 2 * rexp (x / 2) := by positivity
    have k0 := KI_pos z0 0
    unfold psi
    rw [mul_zero, le_div_iff₀ k0]
    have a := KI_gap z0 (2 * s)
    have b := mul_le_mul_of_nonneg_left (K1_gap hx) (sq_nonneg (2 * s))
    have c : (1 - (2 * s) ^ 2 / (2 * rexp (x / 2))) * KI 0 0 (2 * rexp (x / 2))
        = KI 0 0 (2 * rexp (x / 2)) - (2 * s) ^ 2 * (KI 0 0 (2 * rexp (x / 2)) / (2 * rexp (x / 2))) := by ring
    rw [c]
    linarith
  · refine Eventually.of_forall fun x => ?_
    have z0 : 0 < 2 * rexp (x / 2) := by positivity
    unfold psi
    rw [mul_zero, div_le_one (KI_pos z0 0)]
    exact (le_abs_self _).trans (KI_abs_le z0 _)

/-! ### x → −∞ の側の規格化 -/

/-- x → −∞ で 0 に近づく連続関数の平均は 0 に近づく -/
theorem mean_zero {g : ℝ → ℝ} (gc : Continuous g) (h : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun L : ℝ => (∫ x in (-L)..0, g x) / L) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp h (ε / 2) (by linarith))
  set M := max 1 (-N)
  have M1 : 1 ≤ M := le_max_left _ _
  have MN : -M ≤ N := by linarith [le_max_right 1 (-N)]
  set K := |∫ x in (-M)..0, g x|
  refine ⟨M + 2 * K / ε + 1, fun L hL => ?_⟩
  have kp : 0 ≤ 2 * K / ε := by positivity
  have LM : M ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have gi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => gc.intervalIntegrable a b
  have s := intervalIntegral.integral_add_adjacent_intervals (gi (-L) (-M)) (gi (-M) 0)
  have b1 : ‖∫ x in (-L)..(-M), g x‖ ≤ ε / 2 * |-M - -L| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le (by linarith)] at hx
    have := hN x (by linarith [hx.2])
    rw [Real.dist_eq, sub_zero] at this
    rw [Real.norm_eq_abs]
    exact this.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -M - -L)] at b1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos L0, div_lt_iff₀ L0, ← s]
  have t := abs_add (∫ x in (-L)..(-M), g x) (∫ x in (-M)..0, g x)
  have q : K < ε / 2 * L := by
    have : 2 * K / ε < L := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  have r : ε / 2 * (-M - -L) ≤ ε / 2 * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc _ ≤ ε / 2 * (-M - -L) + K := t.trans (add_le_add b1 le_rfl)
    _ < ε * L := by linarith

theorem psi_cont (s : ℝ) : Continuous (psi s) :=
  continuous_iff_continuousAt.mpr fun x => (psi_deriv s x).continuousAt

/-- 平面波の実部（定義）：Re(A e^{−isx}) -/
noncomputable def wave (A : ℂ) (s x : ℝ) : ℝ := (A * Complex.exp ((-(s * x) : ℝ) * Complex.I)).re

theorem wave_form (A : ℂ) (s x : ℝ) : wave A s x = A.re * cos (s * x) + A.im * sin (s * x) := by
  unfold wave
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- 平面波の 2 乗の平均は |A|²/2 -/
theorem wave_mean (A : ℂ) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun L : ℝ => (∫ x in (-L)..0, wave A s x ^ 2) / L) atTop (𝓝 (Complex.normSq A / 2)) := by
  set P : ℝ → ℝ := fun x => ((A.re ^ 2 - A.im ^ 2) * (sin (s * x) * cos (s * x)) + 2 * (A.re * A.im) * sin (s * x) ^ 2) / (2 * s)
  have d : ∀ x, HasDerivAt (fun x => Complex.normSq A / 2 * x + P x) (wave A s x ^ 2) x := fun x => by
    have l : HasDerivAt (fun x => s * x) s x := by simpa using (hasDerivAt_id x).const_mul s
    have h := ((hasDerivAt_id x).const_mul (Complex.normSq A / 2)).add
      ((((l.sin.mul l.cos).const_mul (A.re ^ 2 - A.im ^ 2)).add ((l.sin.pow 2).const_mul (2 * (A.re * A.im)))).div_const (2 * s))
    refine h.congr_deriv ?_
    rw [wave_form, Complex.normSq_apply]
    push_cast
    field_simp
    linear_combination (-2 * (A.re * A.re + A.im * A.im) * s) * Real.sin_sq_add_cos_sq (s * x)
  have wc : Continuous fun x => wave A s x ^ 2 := by
    simp only [wave_form]
    fun_prop
  have v : ∀ L : ℝ, ∫ x in (-L)..0, wave A s x ^ 2 = Complex.normSq A / 2 * L - P (-L) := fun L => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (wc.intervalIntegrable _ _)]
    have p0 : P 0 = 0 := by simp [P]
    rw [p0]
    ring
  have pb : ∀ x, |P x| ≤ (|A.re ^ 2 - A.im ^ 2| + |2 * (A.re * A.im)|) / |2 * s| := fun x => by
    show |((A.re ^ 2 - A.im ^ 2) * (sin (s * x) * cos (s * x)) + 2 * (A.re * A.im) * sin (s * x) ^ 2) / (2 * s)| ≤ _
    rw [abs_div]
    refine div_le_div_of_nonneg_right ((abs_add _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
    · rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    · rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  have z : Tendsto (fun L : ℝ => P (-L) / L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun L : ℝ => (|A.re ^ 2 - A.im ^ 2| + |2 * (A.re * A.im)|) / |2 * s| / id L) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (pb _) hL.le
  have f := (tendsto_const_nhds (x := Complex.normSq A / 2)).sub z
  rw [sub_zero] at f
  refine f.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [v, sub_div, mul_div_cancel_right₀ _ hL.ne']

theorem psi_sq_int (s : ℝ) : IntegrableOn (fun x => psi s x ^ 2) (Ioi 0) := by
  obtain ⟨M, M0, hM⟩ := psi_decay
  refine (exp_int.const_mul (M ^ 2)).mono' ((psi_cont s).pow 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have x0 : 0 < x := hx
  have h := hM s x x0.le
  rw [Real.norm_eq_abs, abs_pow]
  have e := Real.add_one_le_exp (x / 2)
  have k : M * rexp (-(2 * rexp (x / 2))) ≤ M * rexp (-(x / 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) M0.le
  calc |psi s x| ^ 2 ≤ (M * rexp (-(x / 2))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h.trans k) 2
    _ = M ^ 2 * rexp (-x) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- 種類：定理（規格化）。(1/L)∫_{−L}^∞ ψ_s² dx → |Γ(2is)|²/2 -/
theorem box_norm {s : ℝ} (hs : s ≠ 0) : Tendsto (fun L : ℝ => (∫ x in Ioi (-L), psi s x ^ 2) / L) atTop
    (𝓝 (Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I)) / 2)) := by
  set A := Complex.Gamma ((2 * s : ℝ) * Complex.I)
  have wc : Continuous (wave A s) := by
    rw [show wave A s = fun x => A.re * cos (s * x) + A.im * sin (s * x) from funext (wave_form A s)]
    fun_prop
  have r : Tendsto (fun x => psi s x - wave A s x) atBot (𝓝 0) := psi_asymptotic hs
  have wb : ∀ x, |wave A s x| ≤ |A.re| + |A.im| := fun x => by
    rw [wave_form]
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have g : Tendsto (fun x => psi s x ^ 2 - wave A s x ^ 2) atBot (𝓝 0) := by
    have b : Tendsto (fun x => |psi s x - wave A s x| * (|psi s x - wave A s x| + 2 * (|A.re| + |A.im|))) atBot (𝓝 0) := by
      have a := r.abs
      rw [abs_zero] at a
      simpa using a.mul (a.add_const (2 * (|A.re| + |A.im|)))
    refine squeeze_zero_norm (fun x => ?_) b
    rw [show psi s x ^ 2 - wave A s x ^ 2 = (psi s x - wave A s x) * ((psi s x - wave A s x) + 2 * wave A s x) by ring,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((abs_add _ _).trans (add_le_add le_rfl ?_)) (abs_nonneg _)
    rw [abs_mul, abs_two]
    linarith [wb x]
  have m := mean_zero (((psi_cont s).pow 2).sub (wc.pow 2)) g
  have c : Tendsto (fun L : ℝ => (∫ x in Ioi (0 : ℝ), psi s x ^ 2) / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have f := (m.add (wave_mean A hs)).add c
  rw [zero_add, add_zero] at f
  refine f.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have i1 : IntervalIntegrable (fun x => psi s x ^ 2) volume (-L) 0 := ((psi_cont s).pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => wave A s x ^ 2) volume (-L) 0 := (wc.pow 2).intervalIntegrable _ _
  have u : ∫ x in Ioi (-L), psi s x ^ 2 = (∫ x in (-L)..0, psi s x ^ 2) + ∫ x in Ioi (0 : ℝ), psi s x ^ 2 := by
    have le : -L ≤ 0 := by linarith
    rw [intervalIntegral.integral_of_le le, ← Ioc_union_Ioi_eq_Ioi le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi ((intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp i1) (psi_sq_int s)]
  have w : ∫ x in (-L)..0, (psi s x ^ 2 - wave A s x ^ 2) = (∫ x in (-L)..0, psi s x ^ 2) - ∫ x in (-L)..0, wave A s x ^ 2 :=
    intervalIntegral.integral_sub i1 i2
  show (∫ x in (-L)..0, (psi s x ^ 2 - wave A s x ^ 2)) / L + _ + _ = _
  rw [w, u]
  ring

/-! ### 状態密度と分配関数 -/

/-- 状態密度（s についての、定義。x → +∞ で ψ_s/ψ_0 → 1 と規格化した ψ_s のスペクトル測度にあたる（完全性は示していない）。規格化を変えると変わる）：箱の間隔 π/L と規格化の極限 |Γ(2is)|²/2 から μ(s) = 1/(π|Γ(2is)|²/2) -/
noncomputable def mu (s : ℝ) : ℝ := 1 / (π * (Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I)) / 2))

/-- 種類：定理。μ(s) = 4s sinh(2πs)/π²（s ≠ 0） -/
theorem mu_eq {s : ℝ} (hs : s ≠ 0) : mu s = 4 * s * sinh (2 * π * s) / π ^ 2 := by
  have h := amplitude_inv hs
  have p := Real.pi_ne_zero
  have e : mu s = 2 / π * (1 / Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I))) := by
    unfold mu
    generalize Complex.normSq (Complex.Gamma ((2 * s : ℝ) * Complex.I)) = N
    rw [show π * (N / 2) = π / 2 * N by ring, one_div, mul_inv, inv_div, one_div]
  rw [e, h]
  field_simp
  ring

/-- エネルギーについての状態密度（定義）：ρ(E) = (4C/π²) sinh(2π√(2CE)) -/
noncomputable def rho (C E : ℝ) : ℝ := 4 * C / π ^ 2 * sinh (2 * π * √(2 * C * E))

/-- 種類：定理。E = s²/(2C)、dE = (s/C)ds で μ(s)ds = ρ(E)dE -/
theorem mu_rho {C s : ℝ} (hC : 0 < C) (hs : 0 < s) : mu s = rho C (s ^ 2 / (2 * C)) * (s / C) := by
  unfold rho
  rw [mu_eq hs.ne', show 2 * C * (s ^ 2 / (2 * C)) = s ^ 2 by field_simp, Real.sqrt_sq hs.le]
  field_simp
  ring

/-- 分配関数（定義） -/
noncomputable def Zs (C β : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), mu s * rexp (-β * (s ^ 2 / (2 * C)))

/-- 種類：定理。Z(β) = ∫₀^∞ ρ(E) e^{−βE} dE = (4C/π²)(π√(2C)/β)√(π/β) e^{2π²C/β}、被積分関数は可積分 -/
theorem partition {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    Zs C β = ∫ E in Ioi (0 : ℝ), rho C E * rexp (-β * E) ∧
      Zs C β = 4 * C / π ^ 2 * (π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β)) ∧
      IntegrableOn (fun s => mu s * rexp (-β * (s ^ 2 / (2 * C)))) (Ioi 0) := by
  obtain ⟨-, v⟩ := CFT.SchwLaplace.density_laplace hC hβ
  have c2 : 0 < 1 / (2 * C) := by positivity
  have r : ∫ E in Ioi (0 : ℝ), rho C E * rexp (-β * E)
      = 4 * C / π ^ 2 * (π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β)) := by
    rw [← v, ← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun E => ?_)
    show rho C E * rexp (-β * E) = _
    unfold rho
    ring
  have z : Zs C β = ∫ E in Ioi (0 : ℝ), rho C E * rexp (-β * E) := by
    have a := integral_comp_rpow_Ioi_of_pos (g := fun y => 1 / (2 * C) * (rho C (1 / (2 * C) * y) * rexp (-β * (1 / (2 * C) * y))))
      (p := 2) two_pos
    have b := integral_comp_mul_left_Ioi (fun E => rho C E * rexp (-β * E)) 0 c2
    rw [mul_zero, smul_eq_mul] at b
    rw [integral_mul_left, b, ← mul_assoc, mul_inv_cancel₀ c2.ne', one_mul] at a
    rw [← a]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have s0 : (0 : ℝ) < s := hs
    have e1 : s ^ (2 : ℝ) = s ^ 2 := Real.rpow_two s
    have e2 : s ^ ((2 : ℝ) - 1) = s := by norm_num
    show mu s * rexp (-β * (s ^ 2 / (2 * C)))
      = (2 * s ^ ((2 : ℝ) - 1)) • (1 / (2 * C) * (rho C (1 / (2 * C) * s ^ (2 : ℝ)) * rexp (-β * (1 / (2 * C) * s ^ (2 : ℝ)))))
    rw [e1, e2, mu_rho hC s0, smul_eq_mul, show 1 / (2 * C) * s ^ 2 = s ^ 2 / (2 * C) by ring]
    field_simp
    ring
  refine ⟨z, z.trans r, ?_⟩
  by_contra n
  have u : Zs C β = 0 := integral_undef n
  have p : 0 < 4 * C / π ^ 2 * (π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β)) := by
    have := Real.pi_pos
    have := Real.sqrt_pos.mpr (by linarith : 0 < 2 * C)
    have := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
    positivity
  exact p.ne' ((z.trans r).symm.trans u)

theorem mu_nonneg {s : ℝ} : 0 ≤ mu s := by
  unfold mu
  have := Real.pi_pos
  have := Complex.normSq_nonneg (Complex.Gamma ((2 * s : ℝ) * Complex.I))
  positivity

theorem psi_meas (x : ℝ) : Measurable fun s => psi s x := by
  have u : StronglyMeasurable (Function.uncurry fun s t : ℝ => ker 0 (2 * s) (2 * rexp (x / 2)) t) := by
    refine Continuous.stronglyMeasurable ?_
    unfold ker Function.uncurry
    fun_prop
  exact (u.integral_prod_right (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- 種類：定理（熱核の極限）。x → +∞ で (1/ψ_0(x)²)∫ μ(s) e^{−βs²/(2C)} ψ_s(x)² ds → Z(β) -/
theorem heat_limit {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    Tendsto (fun x => (∫ s in Ioi (0 : ℝ), mu s * rexp (-β * (s ^ 2 / (2 * C))) * psi s x ^ 2) / psi 0 x ^ 2) atTop (𝓝 (Zs C β)) := by
  obtain ⟨-, -, hi⟩ := partition hC hβ
  have p0 : ∀ x, 0 < psi 0 x := fun x => by
    unfold psi
    rw [mul_zero]
    exact KI_pos (by positivity) 0
  have q : ∀ s x, |psi s x / psi 0 x| ≤ 1 := fun s x => by
    rw [abs_div, abs_of_pos (p0 x), div_le_one (p0 x)]
    have := KI_abs_le (by positivity : 0 < 2 * rexp (x / 2)) (2 * s)
    unfold psi
    rwa [mul_zero]
  have h : Tendsto (fun x => ∫ s in Ioi (0 : ℝ), mu s * rexp (-β * (s ^ 2 / (2 * C))) * (psi s x / psi 0 x) ^ 2) atTop (𝓝 (Zs C β)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => mu s * rexp (-β * (s ^ 2 / (2 * C))))
      (Eventually.of_forall fun x => hi.aestronglyMeasurable.mul (((psi_meas x).div_const _).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun x => Eventually.of_forall fun s => ?_) hi (Eventually.of_forall fun s => ?_)
    · have w : 0 ≤ mu s * rexp (-β * (s ^ 2 / (2 * C))) := mul_nonneg mu_nonneg (Real.exp_pos _).le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg w, abs_pow]
      exact mul_le_of_le_one_right w (pow_le_one₀ (abs_nonneg _) (q s x))
    · have := ((ratio_lim s).pow 2).const_mul (mu s * rexp (-β * (s ^ 2 / (2 * C))))
      rwa [one_pow, mul_one] at this
  refine h.congr fun x => ?_
  rw [div_eq_mul_inv, ← integral_mul_right]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  show mu s * rexp (-β * (s ^ 2 / (2 * C))) * (psi s x / psi 0 x) ^ 2 = mu s * rexp (-β * (s ^ 2 / (2 * C))) * psi s x ^ 2 * (psi 0 x ^ 2)⁻¹
  rw [div_pow, div_eq_mul_inv]
  ring

end CFT.SchwEigen
