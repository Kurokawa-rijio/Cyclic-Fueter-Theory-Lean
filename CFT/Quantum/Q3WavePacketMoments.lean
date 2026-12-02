/-
Q3:水素原子 ― 第31段(波束上の期待値としての古典対応・第1段:
1次元ガウス波束の一次モーメント)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」の最初の一段。
位置表示の 1 次元ガウス波束

  ψ(x) = (2πσ²)^(-1/4) · exp(−(x−x₀)²/(4σ²)) · exp(i p₀ x / ħ)

について、(i) 密度 |ψ|² はガウス密度 (2πσ²)^(-1/2)·exp(−(x−x₀)²/(2σ²))、
(ii) 規格化 ∫|ψ|² = 1、(iii) ⟨x⟩ = ∫ x|ψ|² = x₀、
(iv) ψ'(x) = (−(x−x₀)/(2σ²) + i p₀/ħ)·ψ(x)、
(v) ⟨p⟩ = ∫ conj(ψ)·(−iħψ') = p₀ を示す。
すなわち波束は古典の相空間点 (x₀, p₀) にピークする。
QG8 の波束の仕組み (qg8Psi・qg8_density_first_moment) を位置表示に移したもの。

sympy による照合(2026-11-29): 密度の形、規格化 1、一次モーメント x₀、
ψ'/ψ の形、⟨p⟩ の被積分関数の恒等式、∫(x−x₀)|ψ|² = 0
(/tmp/q3_31_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): 二次モーメント ⟨(x−x₀)²⟩ = σ²・
⟨p²⟩ = p₀² + ħ²/(4σ²)、3 次元への拡張、⟨L⟩・⟨A'⟩ の評価、
作用素ノルムでの一様な極限。
-/
import CFT.Quantum.QG8Expectation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Group.Integral

open Real

namespace CFT.Q3

/-- Q3 の 1 次元ガウス波束: 位置表示、古典の相空間点 (x₀, p₀) にピーク -/
noncomputable def q3Psi (σ x₀ p₀ hbar : ℝ) (x : ℝ) : ℂ :=
  ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
    ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (x : ℂ))

/-- 密度 |ψ|² はガウス密度 -/
theorem q3_psi_density (σ x₀ p₀ hbar : ℝ) (hσ : σ ≠ 0) (x : ℝ) :
    Complex.normSq (q3Psi σ x₀ p₀ hbar x)
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)) := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hexp : Complex.normSq
      (Complex.exp (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (x : ℂ))) = 1 := by
    rw [Complex.normSq_eq_abs]
    have harg : Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (x : ℂ)
        = (((p₀ / hbar * x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.abs_exp_ofReal_mul_I, one_pow]
  simp only [q3Psi, Complex.normSq_mul, Complex.normSq_ofReal, hexp, mul_one]
  rw [← Real.rpow_add hpos]
  congr 1
  · norm_num
  · rw [← Real.exp_add]
    congr 1
    have hσ2 : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- 波束は規格化されている: ∫ |ψ|² = 1 -/
theorem q3_psi_normalized (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, Complex.normSq (q3Psi σ x₀ p₀ hbar x) = 1 := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hfun : (fun x : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)) := by
    funext x
    exact q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x
  rw [hfun]
  have hmul : (∫ x : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)))
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        ∫ x : ℝ, Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)) := by
    simpa only [smul_eq_mul] using
      MeasureTheory.integral_smul ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ))
        (fun x : ℝ => Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)))
  have hshift : ∫ x : ℝ, Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2))
      = Real.sqrt (2 * Real.pi * σ ^ 2) := by
    have h1 : (fun x : ℝ => Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)))
        = fun x => Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) := by
      funext x
      congr 1
      ring
    rw [h1]
    have hshift0 : ∫ x : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)
        = ∫ x : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun x : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) x₀
    rw [hshift0, integral_gaussian]
    congr 1
    have hσ2 : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hmul, hshift, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  norm_num

/-- 位置の期待値 ⟨x⟩ = x₀ -/
theorem q3_psi_expectation_x (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) = x₀ := by
  have hfun : (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => x * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2))) := by
    funext x
    rw [q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x]
  rw [hfun]
  exact CFT.QG8.qg8_density_first_moment σ x₀ hσ

/-- 波束の微分: ψ'(x) = (−(x−x₀)/(2σ²) + i p₀/ħ)·ψ(x) -/
theorem q3_psi_hasDerivAt (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (q3Psi σ x₀ p₀ hbar)
      (((( -(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) *
        q3Psi σ x₀ p₀ hbar x) x := by
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have h1 : HasDerivAt (fun x : ℝ => x - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
  have h2 : HasDerivAt (fun x : ℝ => (x - x₀) ^ 2) (2 * (x - x₀)) x := by
    have h := h1.pow (n := 2)
    simpa using h
  have h3 : HasDerivAt (fun x : ℝ => -(x - x₀) ^ 2 / (4 * σ ^ 2))
      (-(x - x₀) / (2 * σ ^ 2)) x := by
    have h := (h2.neg).div_const (4 * σ ^ 2)
    apply h.congr_deriv
    have hσ2 : (4:ℝ) * σ ^ 2 ≠ 0 := by positivity
    have hσ2' : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hG0 : HasDerivAt (fun x : ℝ => Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)))
      (Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) * (-(x - x₀) / (2 * σ ^ 2))) x :=
    h3.exp
  have hG : HasDerivAt (fun x : ℝ => ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ))
      (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)) x := by
    have h := hG0.ofReal_comp
    apply h.congr_deriv
    push_cast
    ring
  have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
    (hasDerivAt_id (↑x : ℂ)).comp_ofReal
  have hmul : HasDerivAt (fun y : ℝ => Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (y : ℂ))
      (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * 1) x := hof.const_mul _
  have hE : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (y : ℂ)))
      (Complex.exp (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (x : ℂ)) *
        (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * 1)) x := hmul.cexp
  have hAc : HasDerivAt (fun _ : ℝ => (((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) : ℂ))
      0 x := hasDerivAt_const x _
  have hAG : HasDerivAt (fun y : ℝ => ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
        ((Real.exp (-(y - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ))
      (0 * ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) +
        ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
          (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) *
            ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ))) x :=
    hAc.mul hG
  have hFull : HasDerivAt (fun y : ℝ => q3Psi σ x₀ p₀ hbar y)
      ((0 * ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) +
          ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
            (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) *
              ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (x : ℂ)) +
        (((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
          ((Real.exp (-(x - x₀) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * (x : ℂ)) *
            (Complex.I * ((p₀ / hbar : ℝ) : ℂ) * 1))) x :=
    hAG.mul hE
  apply hFull.congr_deriv
  simp only [q3Psi]
  ring

/-- 運動量の期待値 ⟨p⟩ = p₀ -/
theorem q3_psi_expectation_p (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x) = (p₀ : ℂ) := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  set D : ℝ → ℝ := fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
    Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)) with hD
  have hDfun : D = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
      Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) := by
    funext x
    simp only [hD]
    congr 1
    ring
  have hIntD : MeasureTheory.Integrable D := by
    rw [hDfun]
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right x₀).const_mul _
  have hIntX : MeasureTheory.Integrable (fun x => (x - x₀) * D x) := by
    have hg : MeasureTheory.Integrable (fun y : ℝ => y *
        ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2))) := by
      have hfun3 : (fun y : ℝ => y * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
            Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)))
          = fun y => (y * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) *
            (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) := by
        funext y
        ring
      rw [hfun3]
      exact (integrable_mul_exp_neg_mul_sq hb).mul_const _
    have hfun4 : (fun x => (x - x₀) * D x)
        = fun x => (fun y : ℝ => y * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
            Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2))) (x - x₀) := by
      funext x
      simp only [hDfun]
    rw [hfun4]
    exact hg.comp_sub_right x₀
  have hnorm : ∫ x : ℝ, D x = 1 := by
    have hfun : (fun x => D x) = fun x => Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      simp only [hD, q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x]
    rw [hfun]
    exact q3_psi_normalized σ x₀ p₀ hbar hσ
  have hzero : ∫ x : ℝ, (x - x₀) * D x = 0 := by
    have hfun : (fun x => (x - x₀) * D x)
        = fun x => (x - x₀) * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
            Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)) := by
      funext x
      simp only [hDfun]
    rw [hfun]
    have hshift : (∫ x : ℝ, (x - x₀) * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)))
        = ∫ y : ℝ, y * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
            Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun y => y * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2))) x₀
    rw [hshift]
    have hfun2 : (fun y : ℝ => y * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
            Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)))
        = fun y => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
            (y * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) := by
      funext y
      ring
    rw [hfun2]
    have hsmul : (∫ y : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          (y * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)))
        = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          ∫ y : ℝ, y * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul
        ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ))
        (fun y => y * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2))
    rw [hsmul, CFT.QG8.qg8_gaussian_first_moment_odd _ hb, mul_zero]
  have hpoint : ∀ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x)
      = ((p₀ * D x : ℝ) : ℂ) +
        Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ) := by
    intro x
    have hderiv : deriv (q3Psi σ x₀ p₀ hbar) x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) *
          q3Psi σ x₀ p₀ hbar x :=
      (q3_psi_hasDerivAt σ x₀ p₀ hbar hσ x).deriv
    have hph : ((p₀ / hbar : ℝ) : ℂ) * (hbar : ℂ) = (p₀ : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hh]
    have hscalar : -Complex.I * (hbar : ℂ) *
          (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ))
        = (p₀ : ℂ) + Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) : ℝ) : ℂ) := by
      have e1 : -Complex.I * (hbar : ℂ) * ((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ)
          = Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) : ℝ) : ℂ) := by
        push_cast
        ring
      have e2 : -Complex.I * (hbar : ℂ) * (Complex.I * ((p₀ / hbar : ℝ) : ℂ)) = (p₀ : ℂ) := by
        have hrw : -Complex.I * (hbar : ℂ) * (Complex.I * ((p₀ / hbar : ℝ) : ℂ))
            = (-Complex.I * Complex.I) * ((hbar : ℂ) * ((p₀ / hbar : ℝ) : ℂ)) := by ring
        rw [hrw]
        have hII : -Complex.I * Complex.I = 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        rw [hII, one_mul, mul_comm, hph]
      rw [mul_add, e1, e2, add_comm]
    have hconj : starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) * q3Psi σ x₀ p₀ hbar x
        = ((D x : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x]
    rw [hderiv]
    calc starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
          (-Complex.I * (hbar : ℂ) * (((( -(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) +
            Complex.I * ((p₀ / hbar : ℝ) : ℂ)) * q3Psi σ x₀ p₀ hbar x))
        = (-Complex.I * (hbar : ℂ) * (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) +
            Complex.I * ((p₀ / hbar : ℝ) : ℂ))) *
          (starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) * q3Psi σ x₀ p₀ hbar x) := by ring
      _ = ((p₀ : ℂ) + Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) : ℝ) : ℂ)) *
          ((D x : ℝ) : ℂ) := by rw [hscalar, hconj]
      _ = ((p₀ * D x : ℝ) : ℂ) +
          Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ) := by
        push_cast
        ring
  have hInt1 : MeasureTheory.Integrable (fun x : ℝ => (p₀ * D x : ℝ)) :=
    hIntD.const_mul p₀
  have hInt2 : MeasureTheory.Integrable
      (fun x : ℝ => (hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ)) := by
    have hfun3 : (fun x : ℝ => hbar / (2 * σ ^ 2) * (x - x₀) * D x)
        = fun x => (hbar / (2 * σ ^ 2)) * ((x - x₀) * D x) := by
      funext x
      ring
    rw [hfun3]
    exact hIntX.const_mul _
  have hInt1C : MeasureTheory.Integrable (fun x : ℝ => ((p₀ * D x : ℝ) : ℂ)) :=
    hInt1.ofReal
  have hInt2C : MeasureTheory.Integrable (fun x : ℝ =>
      Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ)) :=
    (hInt2.ofReal).const_mul Complex.I
  have hsplit : (∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x))
      = (∫ x : ℝ, ((p₀ * D x : ℝ) : ℂ)) +
        (∫ x : ℝ, Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ)) := by
    have hfun : (fun x => starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
          (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x))
        = fun x => ((p₀ * D x : ℝ) : ℂ) +
          Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ) := by
      funext x
      exact hpoint x
    rw [hfun]
    exact MeasureTheory.integral_add hInt1C hInt2C
  rw [hsplit]
  have hfirst : (∫ x : ℝ, ((p₀ * D x : ℝ) : ℂ)) = (p₀ : ℂ) := by
    have h1 : (∫ x : ℝ, ((p₀ * D x : ℝ) : ℂ))
        = ((∫ x : ℝ, p₀ * D x : ℝ) : ℂ) := integral_ofReal
    rw [h1]
    have hsmul : (∫ x : ℝ, p₀ * D x) = p₀ * ∫ x : ℝ, D x := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul p₀ D
    rw [hsmul, hnorm, mul_one]
  have hsecond : (∫ x : ℝ, Complex.I *
      ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ)) = 0 := by
    have hsmul : (∫ x : ℝ, Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ))
        = Complex.I * (∫ x : ℝ, ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ)) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul Complex.I
        (fun x => ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ))
    rw [hsmul]
    have h2 : (∫ x : ℝ, ((hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ))
        = ((∫ x : ℝ, hbar / (2 * σ ^ 2) * (x - x₀) * D x : ℝ) : ℂ) :=
      integral_ofReal
    rw [h2]
    have hreal : (∫ x : ℝ, hbar / (2 * σ ^ 2) * (x - x₀) * D x) = 0 := by
      have hfun3 : (fun x : ℝ => hbar / (2 * σ ^ 2) * (x - x₀) * D x)
          = fun x => (hbar / (2 * σ ^ 2)) * ((x - x₀) * D x) := by
        funext x
        ring
      rw [hfun3]
      have hsmul2 : (∫ x : ℝ, (hbar / (2 * σ ^ 2)) * ((x - x₀) * D x))
          = (hbar / (2 * σ ^ 2)) * ∫ x : ℝ, (x - x₀) * D x := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (hbar / (2 * σ ^ 2)) (fun x => (x - x₀) * D x)
      rw [hsmul2, hzero, mul_zero]
    rw [hreal]
    simp
  rw [hfirst, hsecond, add_zero]

/-- 波束の一次モーメント: 波束は古典の相空間点 (x₀, p₀) にピークする -/
theorem q3_wavepacket_classical_first_moments (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ)
    (hh : hbar ≠ 0) :
    (∫ x : ℝ, x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) = x₀) ∧
    (∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x) = (p₀ : ℂ)) :=
  ⟨q3_psi_expectation_x σ x₀ p₀ hbar hσ, q3_psi_expectation_p σ x₀ p₀ hbar hσ hh⟩

end CFT.Q3
