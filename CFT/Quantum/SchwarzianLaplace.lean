/-
  IX.29 の段 1：状態密度 sinh(2π√(2CE)) の Laplace 変換を、鞍点近似を使わずに厳密に計算する。

  E = x² とおいて Gauss 積分にする（`sinh_laplace`）：
    ∫₀^∞ sinh(k√E) e^{−βE} dE = (k/(2β)) √(π/β) e^{k²/(4β)}。
  k = 2π√(2C) で、右辺は (π√(2C)/β) √(π/β) e^{2π²C/β}（`density_laplace`）。
  ここでは密度の形 sinh を与えて積分を計算する。密度の形そのものの導出は含まない。
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace CFT.SchwLaplace

open MeasureTheory Set Real

/-- 平方完成 -/
theorem square_form {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    rexp (a * x - b * x ^ 2) = rexp (a ^ 2 / (4 * b)) * rexp (-b * (x - a / (2 * b)) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

theorem gauss_integrable {b : ℝ} (hb : 0 < b) (a : ℝ) : Integrable fun x : ℝ => rexp (a * x - b * x ^ 2) := by
  simp only [square_form hb a]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (a / (2 * b))).const_mul _

theorem gauss_integral {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ x : ℝ, rexp (a * x - b * x ^ 2) = rexp (a ^ 2 / (4 * b)) * √(π / b) := by
  simp only [square_form hb a]
  rw [integral_mul_left, integral_sub_right_eq_self (fun x : ℝ => rexp (-b * x ^ 2)), integral_gaussian]

theorem odd_gauss (b : ℝ) : ∫ x : ℝ, x * rexp (-b * x ^ 2) = 0 := by
  have h' : -∫ x : ℝ, x * rexp (-b * x ^ 2) = ∫ x : ℝ, x * rexp (-b * x ^ 2) := by
    rw [← integral_neg]
    refine Eq.trans ?_ (integral_neg_eq_self (fun x : ℝ => x * rexp (-b * x ^ 2)) volume)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show -(x * rexp (-b * x ^ 2)) = -x * rexp (-b * (-x) ^ 2)
    rw [neg_sq, neg_mul]
  linarith

theorem moment_form {b : ℝ} (hb : 0 < b) (a x : ℝ) : x * rexp (a * x - b * x ^ 2)
    = rexp (a ^ 2 / (4 * b)) * ((x - a / (2 * b)) * rexp (-b * (x - a / (2 * b)) ^ 2))
      + a / (2 * b) * rexp (a * x - b * x ^ 2) := by
  rw [square_form hb a]
  ring

theorem moment_integrable {b : ℝ} (hb : 0 < b) (a : ℝ) : Integrable fun x : ℝ => x * rexp (a * x - b * x ^ 2) := by
  simp only [moment_form hb a]
  exact (((integrable_mul_exp_neg_mul_sq hb).comp_sub_right (a / (2 * b))).const_mul _).add ((gauss_integrable hb a).const_mul _)

/-- Gauss 積分の 1 次のモーメント -/
theorem moment_integral {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ x : ℝ, x * rexp (a * x - b * x ^ 2) = a / (2 * b) * (rexp (a ^ 2 / (4 * b)) * √(π / b)) := by
  simp only [moment_form hb a]
  rw [integral_add (((integrable_mul_exp_neg_mul_sq hb).comp_sub_right (a / (2 * b))).const_mul _)
    ((gauss_integrable hb a).const_mul _), integral_mul_left, integral_mul_left,
    integral_sub_right_eq_self (fun x : ℝ => x * rexp (-b * x ^ 2)), odd_gauss, gauss_integral hb, mul_zero, zero_add]

/-- 全直線の積分を半直線に折り返す -/
theorem fold {F : ℝ → ℝ} (hF : Integrable F) : ∫ x : ℝ, F x = ∫ x in Ioi (0 : ℝ), (F x + F (-x)) := by
  have h1 : IntegrableOn (fun x => F (-x)) (Ioi 0) := hF.comp_neg.integrableOn
  rw [integral_add hF.integrableOn h1, integral_comp_neg_Ioi, neg_zero, ← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hF,
    compl_Iic, add_comm]

/-- 種類：定理（厳密な Laplace 変換）。∫₀^∞ sinh(k√E) e^{−βE} dE = (k/(2β)) √(π/β) e^{k²/(4β)} -/
theorem sinh_laplace {β : ℝ} (hβ : 0 < β) (k : ℝ) :
    ∫ E in Ioi (0 : ℝ), sinh (k * √E) * rexp (-β * E) = k / (2 * β) * (rexp (k ^ 2 / (4 * β)) * √(π / β)) := by
  rw [← moment_integral hβ k, fold (moment_integrable hβ k),
    ← integral_comp_rpow_Ioi_of_pos (g := fun E => sinh (k * √E) * rexp (-β * E)) (p := 2) two_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have x0 : (0 : ℝ) < x := hx
  have e1 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
  have e2 : x ^ ((2 : ℝ) - 1) = x := by norm_num
  show (2 * x ^ ((2 : ℝ) - 1)) • (sinh (k * √(x ^ (2 : ℝ))) * rexp (-β * x ^ (2 : ℝ))) = _
  rw [e1, e2, Real.sqrt_sq x0.le, smul_eq_mul, Real.sinh_eq]
  have a1 : rexp (k * x - β * x ^ 2) = rexp (k * x) * rexp (-β * x ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  have a2 : rexp (k * -x - β * (-x) ^ 2) = rexp (-(k * x)) * rexp (-β * x ^ 2) := by
    rw [← Real.exp_add]
    ring_nf
  show _ = x * rexp (k * x - β * x ^ 2) + -x * rexp (k * -x - β * (-x) ^ 2)
  rw [a1, a2]
  ring

/-- 種類：定理。Schwarzian の密度 sinh(2π√(2CE)) の Laplace 変換は、すべての β > 0 で可積分で、
    (π√(2C)/β) √(π/β) e^{2π²C/β} に等しい -/
theorem density_laplace {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    IntegrableOn (fun E => sinh (2 * π * √(2 * C * E)) * rexp (-β * E)) (Ioi 0) ∧
      ∫ E in Ioi (0 : ℝ), sinh (2 * π * √(2 * C * E)) * rexp (-β * E)
        = π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β) := by
  have c2 : (0 : ℝ) < 2 * C := by linarith
  have v : ∫ E in Ioi (0 : ℝ), sinh (2 * π * √(2 * C * E)) * rexp (-β * E)
      = π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β) := by
    have h := sinh_laplace hβ (2 * π * √(2 * C))
    have e : (2 * π * √(2 * C)) ^ 2 / (4 * β) = 2 * π ^ 2 * C / β := by
      rw [mul_pow, Real.sq_sqrt c2.le]
      field_simp
      ring
    have e' : 2 * π * √(2 * C) / (2 * β) = π * √(2 * C) / β := by
      field_simp
      ring
    rw [e, e'] at h
    simp only [Real.sqrt_mul c2.le, ← mul_assoc] at h ⊢
    rw [h]
    ring
  refine ⟨?_, v⟩
  by_contra n
  have z := v.symm.trans (integral_undef n)
  have p : 0 < π * √(2 * C) / β * √(π / β) * rexp (2 * π ^ 2 * C / β) := by
    have := Real.pi_pos
    have := Real.sqrt_pos.mpr c2
    have := Real.sqrt_pos.mpr (div_pos Real.pi_pos hβ)
    positivity
  exact p.ne' z

end CFT.SchwLaplace
