/-
  波束の重なりの積分の値（VI.8-B の道具）。

  （1）‖∫_{|s|≤π/2}F − ∫_ℝG‖ ≤ 400/k（`rho_bound`、δ によらない）
  （2）∫G = √(2π/k)·e^{−δ²/2k}（`gauss_val`）。正の数
  （3）重み w_i ≥ 0、1/2 ≤ Σw_i ≤ 1、Σw_iδ_i² ≤ Dk なら、Re Σw_i∫F ≥ √(2π/k)·e^{−D}/2 − 400/k（`kappa_lower`）
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import CFT.Foundations.GaussOverlap

namespace CFT.Overlap

open MeasureTheory Set

/-- |s| ≤ π/2 の区間（定義） -/
def J : Set ℝ := Ioc (-(Real.pi / 2)) (Real.pi / 2)

theorem F_cont (k δ : ℝ) : Continuous (F k δ) := by unfold F; fun_prop
theorem G_cont (k δ : ℝ) : Continuous (G k δ) := by unfold G; fun_prop

/-- 補題（軽）：|s|e^{−as²} ≤ a^{−1/2}e^{−as²/2} -/
theorem lin_exp {a : ℝ} (ha : 0 < a) (s : ℝ) : |s| * Real.exp (-a * s ^ 2) ≤ 1 / √a * Real.exp (-(a / 2) * s ^ 2) := by
  have h0 : 0 < √a := Real.sqrt_pos.2 ha
  have h1 := Real.add_one_le_exp (a / 2 * s ^ 2)
  have h2 : √a * |s| ≤ Real.exp (a / 2 * s ^ 2) := by
    have e : a * s ^ 2 = (√a * |s|) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
    nlinarith [sq_nonneg (√a * |s| - 1)]
  have h3 : Real.exp (-(a / 2) * s ^ 2) = Real.exp (a / 2 * s ^ 2) * Real.exp (-a * s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a * s ^ 2)).le
  rw [h3, one_div, ← div_eq_inv_mul, le_div_iff₀ h0]
  linarith

/-- 定理（中・主）：各点の比較 -/
theorem pt_bound {k : ℝ} (hk : 0 < k) (δ s : ℝ) : ‖J.indicator (F k δ) s - G k δ s‖ ≤ 13 * (|s| * Real.exp (-(k / 10) * s ^ 2)) := by
  have s0 := abs_nonneg s
  by_cases hs : s ∈ J
  · rw [indicator_of_mem hs]
    have h1 : |s| ≤ Real.pi / 2 := abs_le.2 ⟨hs.1.le, hs.2⟩
    refine (in_bound hk δ h1).trans ?_
    have e : Real.exp (-(k / 5 * s ^ 2)) = Real.exp (-(k / 10) * s ^ 2) * Real.exp (-(k / 10) * s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    set E := Real.exp (-(k / 10) * s ^ 2) with hE
    have E0 : 0 < E := Real.exp_pos _
    have E1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s])
    have E2 : k / 10 * s ^ 2 * E ≤ 1 := by
      have h := Real.add_one_le_exp (k / 10 * s ^ 2)
      have h' : Real.exp (k / 10 * s ^ 2) * E = 1 := by rw [hE, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith
    have s3 : |s| ^ 3 = |s| * s ^ 2 := by rw [← sq_abs s]; ring
    rw [e, s3]
    have a1 : E * E * (|s| / 2) ≤ |s| * E := by nlinarith [mul_nonneg s0 E0.le]
    have a2 : E * E * (9 / 8 * k * (|s| * s ^ 2)) ≤ 45 / 4 * (|s| * E) := by
      have := mul_le_mul_of_nonneg_left E2 (mul_nonneg s0 E0.le)
      nlinarith
    have : 0 ≤ |s| * E := mul_nonneg s0 E0.le
    linarith
  · rw [indicator_of_not_mem hs, zero_sub, norm_neg, G_norm]
    have h1 : 1 ≤ |s| := by
      by_contra h
      have h2 := abs_lt.1 (not_le.1 h)
      have hp := Real.two_le_pi
      exact hs ⟨by linarith, by linarith⟩
    have h2 : Real.exp (-(k / 2 * s ^ 2)) ≤ Real.exp (-(k / 10) * s ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(k / 10) * s ^ 2)).le
    have : 0 ≤ |s| * Real.exp (-(k / 10) * s ^ 2) := by positivity
    linarith

theorem G_int {k : ℝ} (hk : 0 < k) (δ : ℝ) : Integrable (G k δ) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq (by linarith : 0 < k / 2)) (G_cont k δ).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [G_norm, neg_mul]

/-- 定理（中・主）：積分の比較 -/
theorem rho_bound {k : ℝ} (hk : 0 < k) (δ : ℝ) : ‖(∫ s in J, F k δ s) - ∫ s, G k δ s‖ ≤ 400 / k := by
  have hJ : MeasurableSet J := measurableSet_Ioc
  have iF : Integrable (J.indicator (F k δ)) := (integrable_indicator_iff hJ).2 ((F_cont k δ).integrableOn_Ioc)
  have ha : 0 < k / 10 := by positivity
  have ha' : 0 < k / 10 / 2 := by positivity
  have iB : Integrable fun s : ℝ => 13 * (1 / √(k / 10) * Real.exp (-(k / 10 / 2) * s ^ 2)) := ((integrable_exp_neg_mul_sq ha').const_mul _).const_mul _
  rw [← integral_indicator hJ, ← integral_sub iF (G_int hk δ)]
  refine (norm_integral_le_of_norm_le iB (Filter.Eventually.of_forall fun s => (pt_bound hk δ s).trans ?_)).trans ?_
  · exact mul_le_mul_of_nonneg_left (lin_exp ha s) (by norm_num)
  · rw [integral_mul_left, integral_mul_left, integral_gaussian]
    have e : 1 / √(k / 10) * √(Real.pi / (k / 10 / 2)) = √(200 * Real.pi) / k := by
      rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), eq_div_iff hk.ne', ← Real.sqrt_sq hk.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hk.le]
      congr 1
      field_simp
      ring
    have h1 : √(200 * Real.pi) ≤ 30 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_le_four]
    rw [e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- 定理（中・主）：Gauss 関数の積分の値 -/
theorem gauss_val {k : ℝ} (hk : 0 < k) (δ : ℝ) : ∫ s, G k δ s = ((√(2 * Real.pi / k) * Real.exp (-(δ ^ 2 / (2 * k))) : ℝ) : ℂ) := by
  have hb : 0 < ((k / 2 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb (δ : ℂ)
  have e : ∀ s : ℝ, G k δ s = Complex.exp (Complex.I * δ * s) * Complex.exp (-((k / 2 : ℝ) : ℂ) * s ^ 2) := fun s => by
    unfold G
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), h]
  have p : (0 : ℝ) ≤ Real.pi / (k / 2) := by positivity
  have e1 : ((Real.pi : ℂ) / ((k / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * Real.pi / k) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  rw [e1, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp
  ring

/-- 定理（重・主）：重みつきの和の実部は √(2π/k)·e^{−D}/2 − 400/k 以上 -/
theorem kappa_lower {ι : Type*} {k D : ℝ} (hk : 0 < k) (S : Finset ι) {w δ : ι → ℝ} (w0 : ∀ i ∈ S, 0 ≤ w i) (w1 : 1 / 2 ≤ ∑ i ∈ S, w i)
    (w2 : ∑ i ∈ S, w i ≤ 1) (hD0 : 0 ≤ D) (hD : ∑ i ∈ S, w i * δ i ^ 2 ≤ D * k) :
    √(2 * Real.pi / k) * (Real.exp (-D) / 2) - 400 / k ≤ (∑ i ∈ S, (w i : ℂ) * ∫ s in J, F k (δ i) s).re := by
  have h1 : ∀ i ∈ S, w i * (√(2 * Real.pi / k) * (Real.exp (-D) * (1 + D - δ i ^ 2 / (2 * k))) - 400 / k) ≤ ((w i : ℂ) * ∫ s in J, F k (δ i) s).re := fun i hi => by
    rw [Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (w0 i hi)
    have r := rho_bound hk (δ i)
    rw [gauss_val hk] at r
    have r2 := (Complex.abs_re_le_abs _).trans r
    rw [Complex.sub_re, Complex.ofReal_re] at r2
    have r3 := (abs_le.1 r2).1
    have t := Real.add_one_le_exp (D - δ i ^ 2 / (2 * k))
    have t2 : Real.exp (-(δ i ^ 2 / (2 * k))) = Real.exp (-D) * Real.exp (D - δ i ^ 2 / (2 * k)) := by rw [← Real.exp_add]; congr 1; ring
    have t3 : Real.exp (-D) * (1 + D - δ i ^ 2 / (2 * k)) ≤ Real.exp (-(δ i ^ 2 / (2 * k))) := by
      rw [t2]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have t4 := mul_le_mul_of_nonneg_left t3 (Real.sqrt_nonneg (2 * Real.pi / k))
    linarith
  rw [Complex.re_sum]
  refine le_trans ?_ (Finset.sum_le_sum h1)
  set q := √(2 * Real.pi / k)
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have e : ∑ i ∈ S, w i * (q * (Real.exp (-D) * (1 + D - δ i ^ 2 / (2 * k))) - 400 / k)
      = q * Real.exp (-D) * ((1 + D) * ∑ i ∈ S, w i) - q * Real.exp (-D) * ((∑ i ∈ S, w i * δ i ^ 2) / (2 * k)) - 400 / k * ∑ i ∈ S, w i := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have b1 : (∑ i ∈ S, w i * δ i ^ 2) / (2 * k) ≤ D / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have b2 : (1 + D) * (1 / 2) ≤ (1 + D) * ∑ i ∈ S, w i := mul_le_mul_of_nonneg_left w1 (by linarith)
  have b3 : 0 ≤ q * Real.exp (-D) := mul_nonneg q0 (Real.exp_pos _).le
  have b4 := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ 400 / k)
  have b5 := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) / 2 ≤ (1 + D) * (∑ i ∈ S, w i) - (∑ i ∈ S, w i * δ i ^ 2) / (2 * k)) b3
  linarith

end CFT.Overlap

