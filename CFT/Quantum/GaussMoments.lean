/-
  はじめの波束の大きさとモーメント（VI.8-B の道具）。

  |u₀|² = (πε)^{−1/2}e^{−y²/ε}、∫|u₀|² = 1、∫y^{2k}|u₀|² ≤ 2(2ε)^k k!。
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import CFT.Quantum.GaussPacket

namespace CFT.ModEnergy

open MeasureTheory

variable {ε : ℝ} (c P : ℝ)

/-- |u₀|²（定義） -/
noncomputable def gR (ε c P f : ℝ) : ℝ := ga ε c P f ^ 2 + gb ε c P f ^ 2

theorem gN_sq (hε : 0 < ε) : gN ε ^ 2 = 1 / √(Real.pi * ε) := by
  unfold gN
  rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem gR_eq (hε : 0 < ε) (f : ℝ) : gR ε c P f = 1 / √(Real.pi * ε) * Real.exp (-(1 / ε) * (f - c) ^ 2) := by
  have e : gE ε (f - c) ^ 2 = Real.exp (-(1 / ε) * (f - c) ^ 2) := by
    unfold gE
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  rw [← gN_sq hε, ← e]
  unfold gR ga gb
  have := Real.sin_sq_add_cos_sq (P * (f - c) / ε)
  linear_combination gN ε ^ 2 * gE ε (f - c) ^ 2 * this

/-- 補題（中）：y^{2k}e^{−y²/ε} ≤ (2ε)^k k! e^{−y²/2ε} -/
theorem mom_le (hε : 0 < ε) (k : ℕ) (y : ℝ) :
    (y ^ 2) ^ k * Real.exp (-(1 / ε) * y ^ 2) ≤ (2 * ε) ^ k * k.factorial * Real.exp (-(1 / (2 * ε)) * y ^ 2) := by
  set t := y ^ 2 / (2 * ε) with ht
  have t0 : 0 ≤ t := by positivity
  have e1 : y ^ 2 = 2 * ε * t := by rw [ht]; field_simp
  have e2 : Real.exp (-(1 / ε) * y ^ 2) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; rw [e1]; field_simp; ring
  have e3 : Real.exp (-(1 / (2 * ε)) * y ^ 2) = Real.exp (-t) := by congr 1; rw [e1]; field_simp; ring
  have h := Real.pow_div_factorial_le_exp t t0 k
  rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos)] at h
  have e4 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e2, e3, e1, mul_pow]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.exp (-t) * Real.exp (-t))) (by positivity : 0 ≤ (2 * ε) ^ k)
  calc (2 * ε) ^ k * t ^ k * (Real.exp (-t) * Real.exp (-t)) = (2 * ε) ^ k * (t ^ k * (Real.exp (-t) * Real.exp (-t))) := by ring
    _ ≤ _ := this
    _ = (2 * ε) ^ k * k.factorial * Real.exp (-t) * (Real.exp t * Real.exp (-t)) := by ring
    _ = _ := by rw [e4, mul_one]

theorem gau_int {b : ℝ} (hb : 0 < b) : Integrable fun f => Real.exp (-b * (f - c) ^ 2) := (integrable_exp_neg_mul_sq hb).comp_sub_right c
theorem gau_val (b : ℝ) : ∫ f, Real.exp (-b * (f - c) ^ 2) = √(Real.pi / b) := by
  rw [integral_sub_right_eq_self (fun f => Real.exp (-b * f ^ 2)) c, integral_gaussian]

/-- 定理（中）：∫|u₀|² = 1 -/
theorem gR_one (hε : 0 < ε) : ∫ f, gR ε c P f = 1 := by
  simp only [gR_eq c P hε]
  rw [integral_mul_left, gau_val]
  have e : Real.pi / (1 / ε) = Real.pi * ε := by field_simp
  rw [e]
  have : 0 < √(Real.pi * ε) := by positivity
  field_simp

/-- 定理（中・主）：∫y^{2k}|u₀|² ≤ 2(2ε)^k k! -/
theorem mom (hε : 0 < ε) (k : ℕ) : (Integrable fun f => ((f - c) ^ 2) ^ k * gR ε c P f) ∧
    ∫ f, ((f - c) ^ 2) ^ k * gR ε c P f ≤ 2 * ((2 * ε) ^ k * k.factorial) := by
  have hb : 0 < 1 / (2 * ε) := by positivity
  have i1 := (gau_int c hb).const_mul (1 / √(Real.pi * ε) * ((2 * ε) ^ k * k.factorial))
  have le : ∀ f, ((f - c) ^ 2) ^ k * gR ε c P f ≤ 1 / √(Real.pi * ε) * ((2 * ε) ^ k * k.factorial) * Real.exp (-(1 / (2 * ε)) * (f - c) ^ 2) := fun f => by
    rw [gR_eq c P hε]
    have := mul_le_mul_of_nonneg_left (mom_le hε k (f - c)) (by positivity : 0 ≤ 1 / √(Real.pi * ε))
    linarith
  have nn : ∀ f, 0 ≤ ((f - c) ^ 2) ^ k * gR ε c P f := fun f => by unfold gR; positivity
  have ct : Continuous fun f => ((f - c) ^ 2) ^ k * gR ε c P f := by
    obtain ⟨h1, h2⟩ := g_cont (ε := ε) c P
    unfold gR
    fun_prop
  have i0 : Integrable fun f => ((f - c) ^ 2) ^ k * gR ε c P f :=
    Integrable.mono' i1 ct.aestronglyMeasurable (Filter.Eventually.of_forall fun f => by rw [Real.norm_eq_abs, abs_of_nonneg (nn f)]; exact le f)
  refine ⟨i0, (integral_mono i0 i1 le).trans ?_⟩
  rw [integral_mul_left, gau_val]
  have e : √(Real.pi / (1 / (2 * ε))) = √2 * √(Real.pi * ε) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp; ring
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : 0 < √(Real.pi * ε) := by positivity
  have e2 : 1 / √(Real.pi * ε) * ((2 * ε) ^ k * k.factorial) * √(Real.pi / (1 / (2 * ε))) = √2 * ((2 * ε) ^ k * k.factorial) := by
    rw [e]; field_simp; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

end CFT.ModEnergy
