/-
Q3:水素原子 ― 第32段(波束上の期待値としての古典対応・第2段:
1次元ガウス波束の二次モーメントと不確定性関係の飽和)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」の第2段。
位置表示の 1 次元ガウス波束

  ψ(x) = (2πσ²)^(-1/4) · exp(−(x−x₀)²/(4σ²)) · exp(i p₀ x / ħ)

について、(i) ⟨(x−x₀)²⟩ = σ²、(ii) ⟨p²⟩ = p₀² + ħ²/(4σ²)、
(iii) Δx·Δp = |ħ|/2 (Heisenberg の不確定性関係の飽和) を示す。
二次モーメントの核はガウス積分の二次モーメント
∫ x²·exp(−b x²) dx = (1/(2b))·√(π/b) (全直線での部分積分による)。
⟨p²⟩ の核は ψ''/ψ = g² + g' (g = ψ'/ψ) と
−ħ²(g²+g') = p₀² + ħ²/(2σ²) − ħ²(x−x₀)²/(4σ⁴) + iħp₀(x−x₀)/σ²。
虚部の係数は iħp₀(x−x₀)/σ² である (i p₀(x−x₀)/σ² ではない) ことに注意。
sympy による照合(2026-11-29): 規格化 1、一次モーメント 0、二次モーメント σ²、
−ħ²(g²+g') の展開、⟨p²⟩ = p₀² + ħ²/(4σ²) (/tmp/q3_32_sympy.py)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): 3 次元への拡張、⟨L⟩・⟨A'⟩ の評価、
作用素ノルムでの一様な極限。
-/
import CFT.Quantum.Q3WavePacketMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Real

namespace CFT.Q3

/-- (a + i c)² の実部・虚部 -/
theorem q3_complex_sq_ofReal_add_I_mul {a c : ℝ} :
    ((a : ℂ) + Complex.I * (c : ℂ)) ^ 2
      = ((a ^ 2 - c ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * c : ℝ) : ℂ) := by
  rw [add_sq]
  have hIc : (Complex.I * (c : ℂ)) ^ 2 = -(((c ^ 2 : ℝ) : ℂ)) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [hIc]
  have hcross : 2 * (a : ℂ) * (Complex.I * (c : ℂ))
      = Complex.I * ((2 * a * c : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcross]
  push_cast
  ring

/-- ガウス積分の二次モーメント: ∫ x²·exp(−b x²) dx = (1/(2b))·√(π/b) -/
theorem q3_gaussian_second_moment {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)
      = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hb' : b ≠ 0 := ne_of_gt hb
  -- v(x) = -(1/(2b)) * exp(-b x^2), v'(x) = x * exp(-b x^2)
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -(1 / (2 * b)) * Real.exp (-b * y ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    intro x
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).pow (n := 2)
    have harg : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x :=
      hpow.const_mul (-b)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := harg.exp
    have hmul := hexp.const_mul (-(1 / (2 * b)))
    apply hmul.congr_deriv
    field_simp
    ring
  have huv' : MeasureTheory.Integrable
      ((fun x : ℝ => x) * (fun x : ℝ => x * Real.exp (-b * x ^ 2))) := by
    have hfun : (fun x : ℝ => x) * (fun x : ℝ => x * Real.exp (-b * x ^ 2))
        = fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-b * x ^ 2) := by
      funext x
      simp only [Pi.mul_apply, Real.rpow_two]
      ring
    rw [hfun]
    exact integrable_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < 2 by norm_num)
  have hu'v : MeasureTheory.Integrable
      ((fun _ : ℝ => (1 : ℝ)) * (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2))) := by
    have hfun : (fun _ : ℝ => (1 : ℝ)) * (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2))
        = fun x : ℝ => (-(1 / (2 * b))) * Real.exp (-b * x ^ 2) := by
      funext x
      simp only [Pi.mul_apply, one_mul]
    rw [hfun]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have huv : MeasureTheory.Integrable
      ((fun x : ℝ => x) * (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2))) := by
    have hfun : (fun x : ℝ => x) * (fun x : ℝ => -(1 / (2 * b)) * Real.exp (-b * x ^ 2))
        = fun x : ℝ => (-(1 / (2 * b))) * (x * Real.exp (-b * x ^ 2)) := by
      funext x
      simp only [Pi.mul_apply]
      ring
    rw [hfun]
    exact (integrable_mul_exp_neg_mul_sq hb).const_mul _
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (v := fun y : ℝ => -(1 / (2 * b)) * Real.exp (-b * y ^ 2))
    (u' := fun _ : ℝ => (1 : ℝ)) (v' := fun x : ℝ => x * Real.exp (-b * x ^ 2))
    (fun x => hasDerivAt_id x) hv huv' hu'v huv
  have hLHS : (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2))
      = ∫ x : ℝ, x * (x * Real.exp (-b * x ^ 2)) := by
    congr 1
    funext x
    ring
  rw [hLHS, hibp]
  have hRHS : (∫ x : ℝ, (1 : ℝ) * (-(1 / (2 * b)) * Real.exp (-b * x ^ 2)))
      = (-(1 / (2 * b))) * Real.sqrt (Real.pi / b) := by
    have hfun : (fun x : ℝ => (1 : ℝ) * (-(1 / (2 * b)) * Real.exp (-b * x ^ 2)))
        = fun x : ℝ => (-(1 / (2 * b))) * Real.exp (-b * x ^ 2) := by
      funext x
      rw [one_mul]
    rw [hfun]
    have hsmul : (∫ x : ℝ, (-(1 / (2 * b))) * Real.exp (-b * x ^ 2))
        = (-(1 / (2 * b))) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-(1 / (2 * b)))
        (fun x : ℝ => Real.exp (-b * x ^ 2))
    rw [hsmul, integral_gaussian]
  rw [hRHS]
  ring

/-- 密度の可積分性 -/
theorem q3_density_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun x : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hfun : (fun x : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) := by
    funext x
    have harg : -(x - x₀) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2 := by ring
    rw [q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x, harg]
  rw [hfun]
  exact ((integrable_exp_neg_mul_sq hb).comp_sub_right x₀).const_mul _

/-- (x−x₀)·密度の可積分性 -/
theorem q3_density_mul_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable
      (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hfun : (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          ((x - x₀) * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)) := by
    funext x
    have harg : -(x - x₀) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2 := by ring
    rw [q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x, harg]
    ring
  rw [hfun]
  exact ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right x₀).const_mul _

/-- (x−x₀)²·密度の可積分性 -/
theorem q3_density_sq_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable
      (fun x : ℝ => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hg : MeasureTheory.Integrable
      (fun y : ℝ => y ^ (2:ℝ) * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) :=
    integrable_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < 2 by norm_num)
  have hfun : (fun x : ℝ => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          ((x - x₀) ^ (2:ℝ) * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)) := by
    funext x
    have harg : -(x - x₀) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2 := by ring
    rw [q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x, harg, Real.rpow_two]
    ring
  rw [hfun]
  exact (hg.comp_sub_right x₀).const_mul _

/-- 密度の一次モーメント (中心化): ∫ (x−x₀)·|ψ|² = 0 -/
theorem q3_density_first_moment_zero (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) = 0 := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hfun : (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (x - x₀) * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)) := by
    funext x
    have harg : -(x - x₀) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2 := by ring
    rw [q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x, harg]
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

/-- 位置の二次モーメント ⟨(x−x₀)²⟩ = σ² -/
theorem q3_density_second_moment (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) = σ ^ 2 := by
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hfun : (fun x : ℝ => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          ((x - x₀) ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)) := by
    funext x
    have harg : -(x - x₀) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2 := by ring
    rw [q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x, harg]
    ring
  rw [hfun]
  have hsmul : (∫ x : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        ((x - x₀) ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2)))
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        ∫ x : ℝ, (x - x₀) ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul
      ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ))
      (fun x : ℝ => (x - x₀) ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2))
  rw [hsmul]
  have hshift : (∫ x : ℝ, (x - x₀) ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * (x - x₀) ^ 2))
      = ∫ y : ℝ, y ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ => y ^ 2 * Real.exp (-(1 / (2 * σ ^ 2)) * y ^ 2)) x₀
  rw [hshift, q3_gaussian_second_moment hb]
  have h1 : (1 : ℝ) / (2 * (1 / (2 * σ ^ 2))) = σ ^ 2 := by
    field_simp
  have h2 : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by
    field_simp
    ring
  rw [h1, h2]
  calc (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) * (σ ^ 2 * Real.sqrt (2 * Real.pi * σ ^ 2))
      = σ ^ 2 * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * σ ^ 2)) := by
        ring
    _ = σ ^ 2 := by
        have h3 : (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * σ ^ 2) = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
          norm_num
        rw [h3, mul_one]

/-- ψ'/ψ の因子 g(x) = −(x−x₀)/(2σ²) + i p₀/ħ -/
noncomputable def q3PsiG (σ x₀ p₀ hbar : ℝ) (x : ℝ) : ℂ :=
  (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ))

/-- g の微分: g'(x) = −1/(2σ²) -/
theorem q3PsiG_hasDerivAt (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (q3PsiG σ x₀ p₀ hbar) (((-1 / (2 * σ ^ 2) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(y - x₀) / (2 * σ ^ 2)) (-1 / (2 * σ ^ 2)) x :=
    ((hasDerivAt_id x).sub_const x₀).neg.div_const (2 * σ ^ 2)
  have h1C : HasDerivAt (fun y : ℝ => ((-(y - x₀) / (2 * σ ^ 2) : ℝ) : ℂ))
      (((-1 / (2 * σ ^ 2) : ℝ) : ℂ)) x :=
    h1.ofReal_comp
  have h2 : HasDerivAt (fun _ : ℝ => Complex.I * ((p₀ / hbar : ℝ) : ℂ)) 0 x :=
    hasDerivAt_const x _
  have hsum := h1C.add h2
  simp only [add_zero] at hsum
  exact hsum

/-- 波束の二階微分: ψ''(x) = (g'(x) + g(x)²)·ψ(x) -/
theorem q3_psi_second_deriv (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (x : ℝ) :
    deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x
      = ((((-1 / (2 * σ ^ 2) : ℝ) : ℂ) + q3PsiG σ x₀ p₀ hbar x ^ 2) *
          q3Psi σ x₀ p₀ hbar x) := by
  have hψ : ∀ y : ℝ, HasDerivAt (q3Psi σ x₀ p₀ hbar)
      (q3PsiG σ x₀ p₀ hbar y * q3Psi σ x₀ p₀ hbar y) y := by
    intro y
    exact q3_psi_hasDerivAt σ x₀ p₀ hbar hσ y
  have hderiv_fun : deriv (q3Psi σ x₀ p₀ hbar)
      = fun y => q3PsiG σ x₀ p₀ hbar y * q3Psi σ x₀ p₀ hbar y := by
    funext y
    exact (hψ y).deriv
  have hg : HasDerivAt (q3PsiG σ x₀ p₀ hbar) (((-1 / (2 * σ ^ 2) : ℝ) : ℂ)) x :=
    q3PsiG_hasDerivAt σ x₀ p₀ hbar hσ x
  have hprod : HasDerivAt (fun y => q3PsiG σ x₀ p₀ hbar y * q3Psi σ x₀ p₀ hbar y)
      ((((-1 / (2 * σ ^ 2) : ℝ) : ℂ)) * q3Psi σ x₀ p₀ hbar x +
        q3PsiG σ x₀ p₀ hbar x * (q3PsiG σ x₀ p₀ hbar x * q3Psi σ x₀ p₀ hbar x)) x :=
    hg.mul (hψ x)
  rw [hderiv_fun, hprod.deriv]
  ring

/-- 運動量の二乗の期待値 ⟨p²⟩ = p₀² + ħ²/(4σ²) -/
theorem q3_psi_expectation_p_sq (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x)
      = ((p₀ ^ 2 + hbar ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ) := by
  set D : ℝ → ℝ := fun x => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
    Real.exp (-(x - x₀) ^ 2 / (2 * σ ^ 2)) with hD
  have hDnorm : ∀ x : ℝ, D x = Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
    intro x
    simp only [hD]
    exact (q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x).symm
  have hIntD : MeasureTheory.Integrable D := by
    have hfun : D = fun x => Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      exact hDnorm x
    rw [hfun]
    exact q3_density_integrable σ x₀ p₀ hbar hσ
  have hIntX : MeasureTheory.Integrable (fun x => (x - x₀) * D x) := by
    have hfun : (fun x => (x - x₀) * D x)
        = fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      rw [hDnorm x]
    rw [hfun]
    exact q3_density_mul_integrable σ x₀ p₀ hbar hσ
  have hIntX2 : MeasureTheory.Integrable (fun x => (x - x₀) ^ 2 * D x) := by
    have hfun : (fun x => (x - x₀) ^ 2 * D x)
        = fun x => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      rw [hDnorm x]
    rw [hfun]
    exact q3_density_sq_integrable σ x₀ p₀ hbar hσ
  have hnorm : ∫ x : ℝ, D x = 1 := by
    have hfun : (fun x => D x) = fun x => Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      exact hDnorm x
    rw [hfun]
    exact q3_psi_normalized σ x₀ p₀ hbar hσ
  have hzero : ∫ x : ℝ, (x - x₀) * D x = 0 := by
    have hfun : (fun x => (x - x₀) * D x)
        = fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      rw [hDnorm x]
    rw [hfun]
    exact q3_density_first_moment_zero σ x₀ p₀ hbar hσ
  have hsecond : ∫ x : ℝ, (x - x₀) ^ 2 * D x = σ ^ 2 := by
    have hfun : (fun x => (x - x₀) ^ 2 * D x)
        = fun x => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      rw [hDnorm x]
    rw [hfun]
    exact q3_density_second_moment σ x₀ p₀ hbar hσ
  -- −ħ²(g'(x) + g(x)²) の実部・虚部
  have hkey : ∀ x : ℝ, -(hbar : ℂ) ^ 2 *
        ((((-1 / (2 * σ ^ 2) : ℝ) : ℂ) + q3PsiG σ x₀ p₀ hbar x ^ 2))
      = ((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4) : ℝ) : ℂ)
        + Complex.I * ((hbar * p₀ * (x - x₀) / σ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hσ' : σ ≠ 0 := ne_of_gt hσ
    have hC : hbar ^ 2 * (p₀ / hbar) ^ 2 = p₀ ^ 2 := by
      field_simp
    have hRe : -(hbar ^ 2) * ((-1 / (2 * σ ^ 2)) +
          ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2))
        = p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4) := by
      have h1 : -(hbar ^ 2) * ((-1 / (2 * σ ^ 2)) +
            ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2))
          = hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)
            + hbar ^ 2 * (p₀ / hbar) ^ 2 := by
        field_simp
        ring
      rw [h1, hC]
      ring
    have hIm : -(hbar ^ 2) * (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar))
        = hbar * p₀ * (x - x₀) / σ ^ 2 := by
      field_simp
      ring
    have hsq := q3_complex_sq_ofReal_add_I_mul
      (a := -(x - x₀) / (2 * σ ^ 2)) (c := p₀ / hbar)
    have hsplit : ∀ R S : ℝ, -(hbar : ℂ) ^ 2 *
          ((((-1 / (2 * σ ^ 2) : ℝ) : ℂ) + ((R : ℂ) + Complex.I * (S : ℂ))))
        = ((-(hbar ^ 2) * ((-1 / (2 * σ ^ 2)) + R) : ℝ) : ℂ)
          + Complex.I * ((-(hbar ^ 2) * S : ℝ) : ℂ) := by
      intro R S
      push_cast
      ring
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG, hsq, hsplit, hRe, hIm]
  have hpoint : ∀ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x)
      = (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ) +
        Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ) := by
    intro x
    rw [q3_psi_second_deriv σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) * q3Psi σ x₀ p₀ hbar x
        = ((D x : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, q3_psi_density σ x₀ p₀ hbar (ne_of_gt hσ) x]
    calc starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
          (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ ^ 2) : ℝ) : ℂ) + q3PsiG σ x₀ p₀ hbar x ^ 2) *
            q3Psi σ x₀ p₀ hbar x))
        = (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ ^ 2) : ℝ) : ℂ) + q3PsiG σ x₀ p₀ hbar x ^ 2))) *
          (starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) * q3Psi σ x₀ p₀ hbar x) := by ring
      _ = (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4) : ℝ) : ℂ)
          + Complex.I * ((hbar * p₀ * (x - x₀) / σ ^ 2 : ℝ) : ℂ)) * ((D x : ℝ) : ℂ) := by
        rw [hkey x, hconj]
      _ = (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ) +
          Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ) := by
        push_cast
        ring
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => ((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ)) := by
    have hfun : (fun x : ℝ => (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x)
        = fun x => (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2)) * D x
          - (hbar ^ 2 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * D x) := by
      funext x
      ring
    rw [hfun]
    exact (hIntD.const_mul _).sub (hIntX2.const_mul _)
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => ((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ)) := by
    have hfun : (fun x : ℝ => (hbar * p₀ * (x - x₀) / σ ^ 2) * D x)
        = fun x => (hbar * p₀ / σ ^ 2) * ((x - x₀) * D x) := by
      funext x
      ring
    rw [hfun]
    exact hIntX.const_mul _
  have hIntAC : MeasureTheory.Integrable (fun x : ℝ =>
      (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ)) :=
    hIntA.ofReal
  have hIntBC : MeasureTheory.Integrable (fun x : ℝ =>
      Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ)) :=
    (hIntB.ofReal).const_mul Complex.I
  have hsplit : (∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x))
      = (∫ x : ℝ, (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ)) +
        (∫ x : ℝ, Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ)) := by
    have hfun : (fun x => starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
          (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x))
        = fun x => (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ) +
          Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ) := by
      funext x
      exact hpoint x
    rw [hfun]
    exact MeasureTheory.integral_add hIntAC hIntBC
  rw [hsplit]
  have hfirst : (∫ x : ℝ, (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ))
      = ((p₀ ^ 2 + hbar ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ) := by
    have h1 : (∫ x : ℝ, (((p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ))
        = ((∫ x : ℝ, (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x : ℝ) : ℂ) :=
      integral_ofReal
    rw [h1]
    have hreal : (∫ x : ℝ, (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x)
        = p₀ ^ 2 + hbar ^ 2 / (4 * σ ^ 2) := by
      have hfun : (fun x : ℝ => (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2) - hbar ^ 2 * (x - x₀) ^ 2 / (4 * σ ^ 4)) * D x)
          = fun x => (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2)) * D x
            - (hbar ^ 2 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * D x) := by
        funext x
        ring
      rw [hfun, MeasureTheory.integral_sub (hIntD.const_mul _) (hIntX2.const_mul _)]
      have hsmul1 : (∫ x : ℝ, (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2)) * D x)
          = (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2)) * ∫ x : ℝ, D x := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (p₀ ^ 2 + hbar ^ 2 / (2 * σ ^ 2)) D
      have hsmul2 : (∫ x : ℝ, (hbar ^ 2 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * D x))
          = (hbar ^ 2 / (4 * σ ^ 4)) * ∫ x : ℝ, (x - x₀) ^ 2 * D x := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (hbar ^ 2 / (4 * σ ^ 4)) (fun x => (x - x₀) ^ 2 * D x)
      rw [hsmul1, hsmul2, hnorm, hsecond, mul_one]
      have hσ' : σ ≠ 0 := ne_of_gt hσ
      have e : (hbar ^ 2 / (4 * σ ^ 4)) * σ ^ 2 = hbar ^ 2 / (4 * σ ^ 2) := by
        field_simp
        ring
      rw [e]
      field_simp
      ring
    rw [hreal]
  have hsecond' : (∫ x : ℝ, Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ)) = 0 := by
    have hsmul : (∫ x : ℝ, Complex.I * (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ))
        = Complex.I * (∫ x : ℝ, (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ)) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul Complex.I
        (fun x => (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ))
    rw [hsmul]
    have h2 : (∫ x : ℝ, (((hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ))
        = ((∫ x : ℝ, (hbar * p₀ * (x - x₀) / σ ^ 2) * D x : ℝ) : ℂ) :=
      integral_ofReal
    rw [h2]
    have hreal : (∫ x : ℝ, (hbar * p₀ * (x - x₀) / σ ^ 2) * D x) = 0 := by
      have hfun : (fun x : ℝ => (hbar * p₀ * (x - x₀) / σ ^ 2) * D x)
          = fun x => (hbar * p₀ / σ ^ 2) * ((x - x₀) * D x) := by
        funext x
        ring
      rw [hfun]
      have hsmul2 : (∫ x : ℝ, (hbar * p₀ / σ ^ 2) * ((x - x₀) * D x))
          = (hbar * p₀ / σ ^ 2) * ∫ x : ℝ, (x - x₀) * D x := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (hbar * p₀ / σ ^ 2) (fun x => (x - x₀) * D x)
      rw [hsmul2, hzero, mul_zero]
    rw [hreal]
    simp
  rw [hfirst, hsecond', add_zero]

/-- 波束の二次モーメント: 波束は古典の相空間点 (x₀, p₀) にピークし、分散は σ² と ħ²/(4σ²) -/
theorem q3_wavepacket_classical_second_moments (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ)
    (hh : hbar ≠ 0) :
    (∫ x : ℝ, (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) = σ ^ 2) ∧
    (∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x)
      = ((p₀ ^ 2 + hbar ^ 2 / (4 * σ ^ 2) : ℝ) : ℂ)) :=
  ⟨q3_density_second_moment σ x₀ p₀ hbar hσ,
    q3_psi_expectation_p_sq σ x₀ p₀ hbar hσ hh⟩

/-- 不確定性関係の飽和: Δx·Δp = |ħ|/2 -/
theorem q3_wavepacket_uncertainty_saturated (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ)
    (hh : hbar ≠ 0) :
    Real.sqrt (∫ x : ℝ, (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) *
      Real.sqrt ((∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi σ x₀ p₀ hbar) y) x)).re - p₀ ^ 2)
      = |hbar| / 2 := by
  rw [q3_density_second_moment σ x₀ p₀ hbar hσ,
    q3_psi_expectation_p_sq σ x₀ p₀ hbar hσ hh]
  simp only [Complex.ofReal_re]
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have h1 : Real.sqrt (σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have e : (|hbar| / (2 * σ)) ^ 2 = hbar ^ 2 / (4 * σ ^ 2) := by
    rw [div_pow, sq_abs]
    congr 1
    ring
  have h2 : Real.sqrt (p₀ ^ 2 + hbar ^ 2 / (4 * σ ^ 2) - p₀ ^ 2) = |hbar| / (2 * σ) := by
    have e0 : p₀ ^ 2 + hbar ^ 2 / (4 * σ ^ 2) - p₀ ^ 2 = hbar ^ 2 / (4 * σ ^ 2) := by ring
    rw [e0, ← e, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ |hbar| / (2 * σ))]
  rw [h1, h2]
  field_simp
  ring

end CFT.Q3
