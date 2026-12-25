/-
  IX.29 の段 2：Schwarzian の力学を、1 次元の粒子 H = p²/(2C) + π e^φ に書き直す（古典）。

  f′ = e^φ とおくと Sch(f) = φ″ − φ′²/2（`sch_exp`）。
  * −C Sch(f) = (C/2)φ′² − (Cφ′)′：ラグランジアンは全微分を除いて (C/2)φ′²（`lagrangian`）。
  * (φ″ e^{−φ})′ = e^{−φ} Sch(f)′。だから運動方程式 Sch(f)′ = 0 ⇔ Cφ″ = −π e^φ となる定数 π がある（`eom_iff`）。
    π は拘束 f′ = e^φ の乗数で、f の並進の保存量にあたる。
  * このとき H = p²/(2C) + π e^φ（p = Cφ′）は −C Sch(f) に等しい（`energy`）。
  * π > 0 なら x = φ + log(2Cπ) で H = (p² + e^x)/(2C)（`shift`）。
  t は実時間（Euclid 時間では −C Sch の符号が変わる）。−C∫Sch(f) の変分がこの運動方程式を与えることは、ここでは示していない。
  時刻全体で定義された 3 階まで微分できる実関数についての主張。f′ > 0 の f は φ = log f′ でこの形になる。
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.SchwClassical

open Real

/-- Schwarz 微分（定義） -/
noncomputable def sch (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv (deriv f)) t / deriv f t - 3 / 2 * (deriv (deriv f) t / deriv f t) ^ 2

variable {f φ φ1 φ2 φ3 : ℝ → ℝ}

/-- f′ = e^φ のとき Sch(f) = φ″ − φ′²/2 -/
theorem sch_exp (hf : ∀ t, HasDerivAt f (rexp (φ t)) t) (h0 : ∀ t, HasDerivAt φ (φ1 t) t) (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (t : ℝ) :
    sch f t = φ2 t - φ1 t ^ 2 / 2 := by
  have d1 : deriv f = fun t => rexp (φ t) := funext fun t => (hf t).deriv
  have d2 : deriv (fun t => rexp (φ t)) = fun t => rexp (φ t) * φ1 t := funext fun t => (h0 t).exp.deriv
  have d3 : deriv (fun t => rexp (φ t) * φ1 t) t = rexp (φ t) * φ1 t * φ1 t + rexp (φ t) * φ2 t := ((h0 t).exp.mul (h1 t)).deriv
  have e : rexp (φ t) ≠ 0 := (Real.exp_pos _).ne'
  unfold sch
  rw [d1, d2, d3]
  field_simp
  ring

/-- 種類：定理。−C Sch(f) = (C/2)φ′² − (Cφ′)′ -/
theorem lagrangian (C : ℝ) (hf : ∀ t, HasDerivAt f (rexp (φ t)) t) (h0 : ∀ t, HasDerivAt φ (φ1 t) t)
    (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (t : ℝ) :
    -C * sch f t = C / 2 * φ1 t ^ 2 - deriv (fun s => C * φ1 s) t := by
  rw [sch_exp hf h0 h1, ((h1 t).const_mul C).deriv]
  ring

/-- 種類：定理。運動方程式 Sch(f)′ = 0 ⇔ Cφ″ = −π e^φ となる定数 π がある -/
theorem eom_iff {C : ℝ} (hC : C ≠ 0) (hf : ∀ t, HasDerivAt f (rexp (φ t)) t) (h0 : ∀ t, HasDerivAt φ (φ1 t) t)
    (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (h2 : ∀ t, HasDerivAt φ2 (φ3 t) t) :
    (∀ t, deriv (sch f) t = 0) ↔ ∃ P : ℝ, ∀ t, C * φ2 t = -P * rexp (φ t) := by
  have s : sch f = fun t => φ2 t - φ1 t ^ 2 / 2 := funext (sch_exp hf h0 h1)
  have ds : ∀ t, deriv (sch f) t = φ3 t - φ1 t * φ2 t := fun t => by
    rw [s, ((h2 t).sub (((h1 t).pow 2).div_const 2)).deriv]
    norm_num
    ring
  have q : ∀ t, HasDerivAt (fun t => φ2 t * rexp (-φ t)) (rexp (-φ t) * (φ3 t - φ1 t * φ2 t)) t := fun t => by
    refine ((h2 t).mul (h0 t).neg.exp).congr_deriv ?_
    ring
  have ee : ∀ t, rexp (-φ t) * rexp (φ t) = 1 := fun t => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  constructor
  · intro z
    have c := is_const_of_deriv_eq_zero (fun t => (q t).differentiableAt) fun t => by
      rw [(q t).deriv, ← ds, z, mul_zero]
    refine ⟨-C * (φ2 0 * rexp (-φ 0)), fun t => ?_⟩
    have k := c t 0
    simp only at k
    linear_combination C * rexp (φ t) * k - C * φ2 t * ee t
  · rintro ⟨P, hP⟩ t
    have g : (fun t => φ2 t * rexp (-φ t)) = fun _ => -P / C := funext fun t => by
      rw [eq_div_iff hC]
      linear_combination rexp (-φ t) * hP t - P * ee t
    have z := (q t).deriv
    rw [g, deriv_const] at z
    rw [ds]
    exact (mul_eq_zero.mp z.symm).resolve_left (Real.exp_pos _).ne'

/-- ハミルトニアン（定義）：H = p²/(2C) + P e^φ -/
noncomputable def ham (C P p x : ℝ) : ℝ := p ^ 2 / (2 * C) + P * rexp x

/-- 種類：定理。運動方程式のもとで、p = Cφ′ として H = −C Sch(f) -/
theorem energy {C P : ℝ} (hC : C ≠ 0) (hf : ∀ t, HasDerivAt f (rexp (φ t)) t) (h0 : ∀ t, HasDerivAt φ (φ1 t) t)
    (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hP : ∀ t, C * φ2 t = -P * rexp (φ t)) (t : ℝ) :
    ham C P (C * φ1 t) (φ t) = -C * sch f t := by
  have k : (C * φ1 t) ^ 2 / (2 * C) = C / 2 * φ1 t ^ 2 := by
    field_simp
    ring
  unfold ham
  rw [sch_exp hf h0 h1, k]
  linear_combination hP t

/-- 種類：定理。Hamilton の方程式：φ′ = ∂H/∂p、p′ = −∂H/∂φ（p = Cφ′）⇔ Cφ″ = −P e^φ -/
theorem hamilton {C P : ℝ} (hC : C ≠ 0) (h0 : ∀ t, HasDerivAt φ (φ1 t) t) (h1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (t : ℝ) :
    deriv φ t = deriv (fun p => ham C P p (φ t)) (C * φ1 t) ∧
      (deriv (fun s => C * φ1 s) t = -deriv (fun x => ham C P (C * φ1 t) x) (φ t) ↔ C * φ2 t = -P * rexp (φ t)) := by
  constructor
  · have d : HasDerivAt (fun p => ham C P p (φ t)) (φ1 t) (C * φ1 t) := by
      refine ((((hasDerivAt_id (C * φ1 t)).pow 2).div_const (2 * C)).add_const (P * rexp (φ t))).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      field_simp
      ring
    rw [d.deriv, (h0 t).deriv]
  · have d : HasDerivAt (fun x => ham C P (C * φ1 t) x) (P * rexp (φ t)) (φ t) :=
      ((Real.hasDerivAt_exp (φ t)).const_mul P).const_add ((C * φ1 t) ^ 2 / (2 * C))
    rw [d.deriv, ((h1 t).const_mul C).deriv, neg_mul]

/-- 種類：定理。P > 0 なら x = φ + log(2CP) で H = (p² + e^x)/(2C) -/
theorem shift {C P : ℝ} (hC : 0 < C) (hP : 0 < P) (p y : ℝ) :
    ham C P p y = (p ^ 2 + rexp (y + Real.log (2 * C * P))) / (2 * C) := by
  unfold ham
  rw [Real.exp_add, Real.exp_log (by positivity)]
  field_simp
  ring

/-- 例（仮定が両立すること）：φ = −2 log cosh t、f = tanh t は C = 1、P = 2 の解（φ″ = −2e^φ、f′ = e^φ） -/
theorem example_sech : (∀ t, HasDerivAt (fun t => -2 * Real.log (cosh t)) (-2 * (sinh t / cosh t)) t) ∧
    (∀ t, HasDerivAt (fun t => -2 * (sinh t / cosh t)) (-2 * rexp (-2 * Real.log (cosh t))) t) ∧
    ∀ t, HasDerivAt (fun t => sinh t / cosh t) (rexp (-2 * Real.log (cosh t))) t := by
  have c0 : ∀ t, cosh t ≠ 0 := fun t => (Real.cosh_pos t).ne'
  have k : ∀ t, rexp (-2 * Real.log (cosh t)) = 1 / cosh t ^ 2 := fun t => by
    rw [show -2 * Real.log (cosh t) = -(Real.log (cosh t) + Real.log (cosh t)) by ring, Real.exp_neg, Real.exp_add,
      Real.exp_log (Real.cosh_pos t), one_div, pow_two]
  have h : ∀ t, HasDerivAt (fun t => sinh t / cosh t) (rexp (-2 * Real.log (cosh t))) t := fun t => by
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (c0 t)).congr_deriv ?_
    rw [k, div_left_inj' (pow_ne_zero 2 (c0 t))]
    linear_combination Real.cosh_sq t
  exact ⟨fun t => ((Real.hasDerivAt_cosh t).log (c0 t)).const_mul (-2), fun t => (h t).const_mul (-2), h⟩

end CFT.SchwClassical
