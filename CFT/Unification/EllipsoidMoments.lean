/-
  X.10-C（3）：球面の上の、q = Σ_{i ∈ s} ω_i²（軸の組 s の成分の 2 乗の和）と w = 1 + (t − 1)q の積分。

  c_i ∈ {0, 1} を s の指示関数、κ = Σ c_i（軸の本数）、N を全体の次元とする。
  * 部分積分（`sint_field`）：∫ (Σ c_i ω_i ∂_i y + κ y − q Dy(ω)ω − N q y) = 0
  * y = w^s とすると ∫ (2 s t q w^{s−1} + (κ − (2s + N)q)w^s) = 0（`ibp_w`）
  * y = q^j とすると (N + 2j)∫q^{j+1} = (κ + 2j)∫q^j（`moment_step`）
  * d/dt ∫ q^j w^s = s∫ q^{j+1}w^{s−1}（`JJ_deriv`、積分記号の下の微分）
-/
import CFT.Unification.SphereDivergence
import CFT.Unification.SphereYamabe
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace CFT.SphereVar

open Finset MeasureTheory Metric Filter Topology

set_option maxHeartbeats 1000000

variable {N : ℕ}

/-- q = Σ c_i x_i²（定義） -/
noncomputable def qq (c : Fin N → ℝ) (x : V N) : ℝ := ∑ i, c i * (x i * x i)

/-- 補題（中）：q の微分 -/
theorem qq_deriv (c : Fin N → ℝ) (x : V N) :
    ∃ L : V N →L[ℝ] ℝ, HasFDerivAt (qq c) L x ∧ ∀ v, L v = 2 * ∑ i, c i * (x i * v i) := by
  have h : HasFDerivAt (fun x : V N => ∑ i, c i * (x i * x i))
      (∑ i, c i • (x i • (EuclideanSpace.proj i : V N →L[ℝ] ℝ) + x i • (EuclideanSpace.proj i : V N →L[ℝ] ℝ))) x :=
    HasFDerivAt.sum fun i _ => ((hasFDerivAt_coord i x).mul (hasFDerivAt_coord i x)).const_mul (c i)
  refine ⟨_, h, fun v => ?_⟩
  rw [ContinuousLinearMap.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, proj_val, smul_eq_mul]
  ring

theorem qq_smooth (c : Fin N → ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (qq c) :=
  ContDiff.sum fun i _ => contDiff_const.mul ((smooth_coord i).mul (smooth_coord i))

theorem qq_nonneg {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) (x : V N) : 0 ≤ qq c x :=
  sum_nonneg fun i _ => by
    rcases hc i with h | h <;> rw [h]
    · rw [zero_mul]
    · rw [one_mul]
      exact mul_self_nonneg _

theorem qq_le {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) (x : V N) : qq c x ≤ ‖x‖ ^ 2 := by
  rw [← sum_sq]
  refine sum_le_sum fun i _ => ?_
  rcases hc i with h | h <;> rw [h]
  · rw [zero_mul]
    exact mul_self_nonneg _
  · rw [one_mul]

theorem CS.cmul {F : V N → ℝ} (h : CS F) (a : ℝ) : CS fun x => a * F x := continuous_const.mul h

theorem CS.plus {F G : V N → ℝ} (h : CS F) (k : CS G) : CS fun x => F x + G x := Continuous.add h k

/-- 定理（重）：部分積分 -/
theorem sint_field (c : Fin N → ℝ) {y : V N → ℝ} (hy : ContDiff ℝ 1 y) :
    sint (fun x => ∑ i, c i * (x i * fderiv ℝ y x (e i)) + (∑ i, c i) * y x - qq c x * fderiv ℝ y x x - N * (qq c x * y x)) = 0 := by
  have hg : ∀ b, ContDiff ℝ 1 fun x : V N => c b * (x b * y x) := fun b => contDiff_const.mul ((smooth_coord b).mul hy)
  rw [← sint_div hg]
  refine sint_congr fun x _ => ?_
  have hD : ∀ b v, fderiv ℝ (fun x : V N => c b * (x b * y x)) x v = c b * (x b * fderiv ℝ y x v + y x * v b) := fun b v => by
    have h := ((hasFDerivAt_coord b x).mul ((hy.differentiable le_rfl) x).hasFDerivAt).const_mul (c b)
    rw [h.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, proj_val, smul_eq_mul]
  have e1 : ∀ b, (fderiv ℝ (fun x : V N => c b * (x b * y x)) x (e b) - ((N : ℝ) - 1) * (x b * (c b * (x b * y x)))
      - x b * fderiv ℝ (fun x : V N => c b * (x b * y x)) x x)
      = c b * (x b * fderiv ℝ y x (e b)) + c b * y x - c b * (x b * x b) * fderiv ℝ y x x
        - (N * y x) * (c b * (x b * x b)) := fun b => by
    rw [hD, hD, e_apply, if_pos rfl]
    ring
  simp only [e1]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
  unfold qq
  ring

/-- w の、全空間で正の拡張（定義）：|x|² + (t − 1)q + (1 − |x|²)² -/
noncomputable def uu (c : Fin N → ℝ) (t : ℝ) (x : V N) : ℝ :=
  qq (fun _ => 1) x + (t - 1) * qq c x + (1 - qq (fun _ => 1) x) ^ 2

theorem qq_one (x : V N) : qq (fun _ => 1) x = ‖x‖ ^ 2 := by
  unfold qq
  simp only [one_mul]
  exact sum_sq x

theorem uu_pos {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) {t : ℝ} (ht : 0 < t) (x : V N) : 0 < uu c t x := by
  unfold uu
  rw [qq_one]
  have h1 := qq_nonneg hc x
  have h2 := qq_le hc x
  have h3 : 0 ≤ ‖x‖ ^ 2 := by positivity
  rcases le_total 1 t with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) h1, sq_nonneg (1 - ‖x‖ ^ 2), sq_nonneg (‖x‖ ^ 2)]
  · have h4 : t * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + (t - 1) * qq c x := by nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h)]
    rcases eq_or_lt_of_le h3 with h5 | h5
    · rw [← h5] at h4 ⊢
      linarith
    · have := mul_pos ht h5
      nlinarith [sq_nonneg (1 - ‖x‖ ^ 2)]

theorem uu_sph {c : Fin N → ℝ} {t : ℝ} {x : V N} (hx : ‖x‖ = 1) : uu c t x = 1 + (t - 1) * qq c x := by
  unfold uu
  rw [qq_one, hx]
  ring

theorem w_pos {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) {t : ℝ} (ht : 0 < t) {x : V N} (hx : ‖x‖ = 1) :
    0 < 1 + (t - 1) * qq c x := by
  rw [← uu_sph hx]
  exact uu_pos hc ht x

/-- 補題（中）：球面の点での拡張の微分 -/
theorem uu_fderiv (c : Fin N → ℝ) (t : ℝ) {x : V N} (hx : ‖x‖ = 1) (v : V N) :
    fderiv ℝ (uu c t) x v = 2 * ∑ i, x i * v i + (t - 1) * (2 * ∑ i, c i * (x i * v i)) := by
  obtain ⟨L1, h1, e1⟩ := qq_deriv (fun _ : Fin N => (1 : ℝ)) x
  obtain ⟨L2, h2, e2⟩ := qq_deriv c x
  have h : HasFDerivAt (uu c t) (L1 + (t - 1) • L2 + (2 * (1 - qq (fun _ => 1) x)) • (0 - L1)) x := by
    have h3a : HasFDerivAt (fun x : V N => 1 - qq (fun _ => 1) x) (0 - L1) x := (hasFDerivAt_const (1 : ℝ) x).sub h1
    have h3b := (hasDerivAt_pow 2 (1 - qq (fun _ => 1) x)).comp_hasFDerivAt x h3a
    have h3 : HasFDerivAt (fun x : V N => (1 - qq (fun _ => 1) x) ^ 2)
        ((((2 : ℕ) : ℝ) * (1 - qq (fun _ => 1) x) ^ (2 - 1)) • (0 - L1)) x := h3b
    refine ((h1.add (h2.const_mul (t - 1))).add h3).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sub_apply]
    norm_num
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, e1, e2]
  rw [qq_one, hx]
  simp only [one_mul]
  ring

/-- 定理（重）：w^s についての部分積分 -/
theorem ibp_w {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    sint (fun x : V N => 2 * s * t * (qq c x * (1 + (t - 1) * qq c x) ^ (s - 1))
      + ((∑ i, c i) - (2 * s + N) * qq c x) * (1 + (t - 1) * qq c x) ^ s) = 0 := by
  have hu : ContDiff ℝ 1 (uu c t) :=
    ((qq_smooth _).add (contDiff_const.mul (qq_smooth _))).add ((contDiff_const.sub (qq_smooth _)).pow 2)
  have hy : ContDiff ℝ 1 fun x => uu c t x ^ s := hu.rpow_const_of_ne fun x => (uu_pos hc ht x).ne'
  rw [← sint_field c hy]
  refine sint_congr fun x hx => ?_
  have hp := w_pos hc ht hx
  have hD : ∀ v, fderiv ℝ (fun x => uu c t x ^ s) x v = s * (1 + (t - 1) * qq c x) ^ (s - 1) * fderiv ℝ (uu c t) x v := fun v => by
    have h := ((hu.differentiable le_rfl) x).hasFDerivAt.rpow_const (p := s) (Or.inl (uu_pos hc ht x).ne')
    rw [h.fderiv, uu_sph hx]
    rfl
  have cc : ∀ i, c i * c i = c i := fun i => by rcases hc i with h | h <;> rw [h] <;> norm_num
  have f1 : ∀ i, fderiv ℝ (uu c t) x (e i) = 2 * x i + (t - 1) * (2 * (c i * x i)) := fun i => by
    rw [uu_fderiv c t hx]
    simp only [e_apply, mul_ite, mul_one, mul_zero]
    simp only [sum_ite_eq', mem_univ, if_true]
  have f2 : fderiv ℝ (uu c t) x x = 2 * (1 + (t - 1) * qq c x) := by
    rw [uu_fderiv c t hx, sum_sq, hx]
    unfold qq
    ring
  have f3 : ∑ i, c i * (x i * fderiv ℝ (fun x => uu c t x ^ s) x (e i))
      = s * (1 + (t - 1) * qq c x) ^ (s - 1) * (2 * t) * qq c x := by
    conv_rhs => unfold qq
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hD, f1]
    show _ = s * (1 + (t - 1) * qq c x) ^ (s - 1) * (2 * t) * (c i * (x i * x i))
    linear_combination (2 * s * (1 + (t - 1) * qq c x) ^ (s - 1) * (t - 1) * (x i * x i)) * cc i
  rw [f3, hD, f2, uu_sph hx]
  have e1 : (1 + (t - 1) * qq c x) ^ s = (1 + (t - 1) * qq c x) ^ (s - 1) * (1 + (t - 1) * qq c x) := by
    rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
  rw [e1]
  ring

/-- 定理（中）：q のモーメントの漸化式 -/
theorem moment_step {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) (j : ℕ) :
    ((N : ℝ) + 2 * j) * sint (fun x => qq c x ^ (j + 1)) = ((∑ i, c i) + 2 * j) * sint (fun x => qq c x ^ j) := by
  have hy : ContDiff ℝ 1 fun x : V N => qq c x ^ j := (qq_smooth c).pow j
  have h := sint_field c hy
  have c1 : ∀ m : ℕ, CS fun x : V N => qq c x ^ m := fun m => CS.of ((qq_smooth (m := 1) c).continuous.pow m)
  have cc : ∀ i, c i * c i = c i := fun i => by rcases hc i with h | h <;> rw [h] <;> norm_num
  have e : sint (fun x : V N => ((∑ i, c i) + 2 * j) * qq c x ^ j - ((N : ℝ) + 2 * j) * qq c x ^ (j + 1)) = 0 := by
    rw [← h]
    refine sint_congr fun x _ => ?_
    obtain ⟨L, h1, h2⟩ := qq_deriv c x
    have hD : ∀ v, fderiv ℝ (fun x : V N => qq c x ^ j) x v = (j : ℝ) * qq c x ^ (j - 1) * (2 * ∑ i, c i * (x i * v i)) := fun v => by
      have hh := (hasDerivAt_pow j (qq c x)).comp_hasFDerivAt x h1
      have hh' : HasFDerivAt (fun x : V N => qq c x ^ j) (((j : ℝ) * qq c x ^ (j - 1)) • L) x := hh
      rw [hh'.fderiv, ContinuousLinearMap.smul_apply, h2, smul_eq_mul]
    have f3 : ∑ i, c i * (x i * fderiv ℝ (fun x : V N => qq c x ^ j) x (e i)) = (j : ℝ) * qq c x ^ (j - 1) * 2 * qq c x := by
      conv_rhs => rw [show qq c x = ∑ i, c i * (x i * x i) from rfl, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hD]
      simp only [e_apply, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq' univ i, if_pos (mem_univ i)]
      show _ = (j : ℝ) * qq c x ^ (j - 1) * 2 * (c i * (x i * x i))
      linear_combination (2 * (j : ℝ) * qq c x ^ (j - 1) * (x i * x i)) * cc i
    have hj : (j : ℝ) * qq c x ^ (j - 1) * qq c x = j * qq c x ^ j := by
      rcases j with _ | j
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [f3, hD]
    show _ = (j : ℝ) * qq c x ^ (j - 1) * 2 * qq c x + (∑ i, c i) * qq c x ^ j
      - qq c x * ((j : ℝ) * qq c x ^ (j - 1) * (2 * qq c x)) - N * (qq c x * qq c x ^ j)
    rw [pow_succ]
    linear_combination (-2 + 2 * qq c x) * hj
  rw [sint_sub ((c1 j).cmul _) ((c1 (j + 1)).cmul _), sint_cmul, sint_cmul] at e
  linarith

/-- J(j, s; t) = ∫ q^j w^s（定義） -/
noncomputable def JJ (c : Fin N → ℝ) (j : ℕ) (s t : ℝ) : ℝ := sint fun x => qq c x ^ j * (1 + (t - 1) * qq c x) ^ s

theorem JJ_cs {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) {t : ℝ} (ht : 0 < t) (j : ℕ) (s : ℝ) :
    CS fun x : V N => qq c x ^ j * (1 + (t - 1) * qq c x) ^ s := by
  have hq : Continuous fun ω : Sph N => qq c (ω : V N) := (qq_smooth (m := 1) c).continuous.comp continuous_subtype_val
  exact (hq.pow j).mul ((continuous_const.add (continuous_const.mul hq)).rpow_const fun ω => Or.inl (w_pos hc ht (norm_sph ω)).ne')

/-- 定理（重）：t についての微分 -/
theorem JJ_deriv {c : Fin N → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) (j : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (JJ c j s) (s * JJ c (j + 1) (s - 1) t) t := by
  have hb : ∀ r ∈ ball t t, 0 < r := fun r hr => by
    rw [Real.ball_eq_Ioo] at hr
    linarith [hr.1]
  have hq : Continuous fun ω : Sph N => qq c (ω : V N) := (qq_smooth (m := 1) c).continuous.comp continuous_subtype_val
  have h := hasDerivAt_param (sig N) (t₀ := t) (δ := t) ht
    (F := fun r (ω : Sph N) => qq c ω ^ j * (1 + (r - 1) * qq c ω) ^ s)
    (F' := fun r (ω : Sph N) => s * (qq c ω ^ (j + 1) * (1 + (r - 1) * qq c ω) ^ (s - 1)))
    (fun r hr => JJ_cs hc (hb r hr) j s)
    (by
      have hq2 : Continuous fun p : ℝ × Sph N => qq c (p.2 : V N) := hq.comp continuous_snd
      refine continuousOn_const.mul ((hq2.pow (j + 1)).continuousOn.mul (ContinuousOn.rpow_const
        (continuous_const.add ((continuous_fst.sub continuous_const).mul hq2)).continuousOn fun p hp => Or.inl ?_))
      have h1 : p.1 ∈ closedBall t (t / 2) := hp.1
      rw [Real.closedBall_eq_Icc] at h1
      exact (w_pos hc (show 0 < p.1 by linarith [h1.1]) (norm_sph p.2)).ne')
    (fun r hr ω => by
      have hw := w_pos hc (hb r hr) (norm_sph ω)
      have h1 : HasDerivAt (fun r : ℝ => 1 + (r - 1) * qq c (ω : V N)) (1 * qq c (ω : V N)) r :=
        (((hasDerivAt_id' r).sub_const 1).mul_const _).const_add 1
      refine ((h1.rpow_const (p := s) (Or.inl hw.ne')).const_mul (qq c (ω : V N) ^ j)).congr_deriv ?_
      beta_reduce
      rw [pow_succ]
      ring)
  refine h.congr_deriv ?_
  exact sint_cmul s fun x => qq c x ^ (j + 1) * (1 + (t - 1) * qq c x) ^ (s - 1)

end CFT.SphereVar

