/-
  QG8 古典極限・第3段 (2026-11-22 夜間): 波束の構成 (QG8-5a)

  命題帳 QG8: 波束の ⟨a²(θ)⟩ が a = ℓ√ε cos η をなぞる (条件4)。
  第1段で ⟨Ĥ_YM⟩ = ε なら ⟨a²(θ)⟩ = (ℓ√ε cos η)² を結び、
  第2段で ε は古典 YM エネルギー π² + (1 − f²)² そのものと確定した。
  この段は波束そのものの構成: YM エネルギー変数 E の上のガウス波束

    Ψ(η, E) = (2πσ²)^(-1/4) · exp(−(E−ε)²/(4σ²)) · exp(−i ℓ²Eη/ħ)

  について、(i) QG5 のシュレディンガー方程式 iħ ∂_η Ψ = ℓ²E Ψ を満たすこと
  (Ĥ_YM は E の表示では E 倍)、(ii) 密度 |Ψ|² が E = ε でピークすること、
  (iii) 規格化 ∫ |Ψ|² dE = 1 を示す。波束が YM エネルギー ε にピークする
  ことの期待値 ⟨Ĥ_YM⟩ = ε の評価は次の段 (QG8-4b) に回す。
  sympy による照合: シュレディンガー方程式の差 0、規格化積分 1、
  密度のピーク比 exp(−(E−ε)²/(2σ²))、期待値 ε。
-/
import CFT.Quantum.QG8YMEnergy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Group.Integral

open Real

namespace CFT.QG8

/-- QG8 の波束: YM エネルギー変数 E の上のガウス波束 (σ > 0 は幅、ε はピーク) -/
noncomputable def qg8Psi (σ ε l h : ℝ) (η E : ℝ) : ℂ :=
  ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
    ((Real.exp (-(E - ε) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) *
    Complex.exp ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ))

/-- 波束の η 微分: 位相因子 exp(−iℓ²Eη/ħ) の微分 -/
theorem qg8_psi_hasDerivAt_eta (σ ε l h : ℝ) (η E : ℝ) :
    HasDerivAt (fun η => qg8Psi σ ε l h η E)
      ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * qg8Psi σ ε l h η E) η := by
  have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 η :=
    (hasDerivAt_id (↑η : ℂ)).comp_ofReal
  have hmul : HasDerivAt
      (fun y : ℝ => (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (y : ℂ))
      ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * 1) η := hof.const_mul _
  have hexp : HasDerivAt
      (fun y : ℝ => Complex.exp ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (y : ℂ)))
      (Complex.exp ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ)) *
        ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * 1)) η := hmul.cexp
  have hAG : HasDerivAt (fun _ : ℝ => ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
        ((Real.exp (-(E - ε) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ))
      (0 * ((Real.exp (-(E - ε) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) +
        ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) * 0) η :=
    (hasDerivAt_const η _).mul (hasDerivAt_const η _)
  have hA : HasDerivAt (fun y : ℝ => qg8Psi σ ε l h y E)
      ((0 * ((Real.exp (-(E - ε) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ) +
          ((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) * 0) *
        Complex.exp ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ)) +
        (((2 * Real.pi * σ ^ 2) ^ (-1 / 4 : ℝ) : ℝ) *
          ((Real.exp (-(E - ε) ^ 2 / (4 * σ ^ 2)) : ℝ) : ℂ)) *
          (Complex.exp ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ)) *
            ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * 1))) η :=
    hAG.mul hexp
  apply hA.congr_deriv
  simp only [qg8Psi]
  ring

/-- 波束は QG5 のシュレディンガー方程式 iħ ∂_η Ψ = ℓ²E Ψ を満たす -/
theorem qg8_psi_schrodinger (σ ε l h : ℝ) (hh : h ≠ 0) (η E : ℝ) :
    Complex.I * (h : ℂ) * deriv (fun η => qg8Psi σ ε l h η E) η
      = ((l ^ 2 * E : ℝ) : ℂ) * qg8Psi σ ε l h η E := by
  rw [(qg8_psi_hasDerivAt_eta σ ε l h η E).deriv]
  have hmul : ((l ^ 2 * E / h : ℝ) : ℂ) * (h : ℂ) = ((l ^ 2 * E : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hh]
  have hcoef : Complex.I * (h : ℂ) *
        (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) = ((l ^ 2 * E : ℝ) : ℂ) := by
    calc Complex.I * (h : ℂ) * (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ))
        = (Complex.I * -Complex.I) * (((l ^ 2 * E / h : ℝ) : ℂ) * (h : ℂ)) := by ring
      _ = 1 * ((l ^ 2 * E : ℝ) : ℂ) := by
          rw [hmul]
          congr 1
          rw [mul_neg, Complex.I_mul_I, neg_neg]
      _ = ((l ^ 2 * E : ℝ) : ℂ) := one_mul _
  calc Complex.I * (h : ℂ) *
          ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * qg8Psi σ ε l h η E)
      = (Complex.I * (h : ℂ) * (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ))) *
          qg8Psi σ ε l h η E := by ring
    _ = ((l ^ 2 * E : ℝ) : ℂ) * qg8Psi σ ε l h η E := by rw [hcoef]

/-- 波束の密度 |Ψ|² = (2πσ²)^(-1/2) · exp(−(E−ε)²/(2σ²)) -/
theorem qg8_psi_normSq (σ ε l h : ℝ) (hσ : σ ≠ 0) (η E : ℝ) :
    Complex.normSq (qg8Psi σ ε l h η E)
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)) := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hexp : Complex.normSq
      (Complex.exp ((-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ))) = 1 := by
    rw [Complex.normSq_eq_abs]
    have harg : (-Complex.I * ((l ^ 2 * E / h : ℝ) : ℂ)) * (η : ℂ)
        = (((-(l ^ 2 * E / h * η)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.abs_exp_ofReal_mul_I, one_pow]
  simp only [qg8Psi, Complex.normSq_mul, Complex.normSq_ofReal, hexp, mul_one]
  rw [← Real.rpow_add hpos]
  congr 1
  · norm_num
  · rw [← Real.exp_add]
    congr 1
    have hσ2 : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- 密度は E = ε でピーク (最大) -/
theorem qg8_psi_density_le_at_peak (σ ε l h : ℝ) (hσ : 0 < σ) (η E : ℝ) :
    Complex.normSq (qg8Psi σ ε l h η E) ≤ Complex.normSq (qg8Psi σ ε l h η ε) := by
  rw [qg8_psi_normSq σ ε l h (ne_of_gt hσ) η E,
    qg8_psi_normSq σ ε l h (ne_of_gt hσ) η ε]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, neg_zero, Real.exp_zero, zero_div]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  rw [Real.exp_le_one_iff]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact neg_nonpos.mpr (sq_nonneg _)

/-- 密度のピーク値: |Ψ(η, ε)|² = (2πσ²)^(-1/2) -/
theorem qg8_psi_density_at_peak (σ ε l h : ℝ) (hσ : 0 < σ) (η : ℝ) :
    Complex.normSq (qg8Psi σ ε l h η ε) = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [qg8_psi_normSq σ ε l h (ne_of_gt hσ) η ε]
  simp

/-- 波束は規格化されている: ∫ |Ψ|² dE = 1 -/
theorem qg8_psi_normalized (σ ε l h : ℝ) (hσ : 0 < σ) (η : ℝ) :
    ∫ E : ℝ, Complex.normSq (qg8Psi σ ε l h η E) = 1 := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hfun : (fun E : ℝ => Complex.normSq (qg8Psi σ ε l h η E))
      = fun E => (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)) := by
    funext E
    exact qg8_psi_normSq σ ε l h (ne_of_gt hσ) η E
  rw [hfun]
  have hmul : (∫ E : ℝ, (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)))
      = (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        ∫ E : ℝ, Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)) := by
    simpa only [smul_eq_mul] using
      MeasureTheory.integral_smul ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ))
        (fun E : ℝ => Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)))
  have hshift : ∫ E : ℝ, Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))
      = Real.sqrt (2 * Real.pi * σ ^ 2) := by
    have h1 : (fun E : ℝ => Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2)))
        = fun E => Real.exp (-(1 / (2 * σ ^ 2)) * (E - ε) ^ 2) := by
      funext E
      congr 1
      ring
    rw [h1]
    have hshift0 : ∫ E : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * (E - ε) ^ 2)
        = ∫ E : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * E ^ 2) :=
      MeasureTheory.integral_sub_right_eq_self
        (fun x : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) ε
    rw [hshift0, integral_gaussian]
    congr 1
    have hσ2 : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hmul, hshift, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]

end CFT.QG8
