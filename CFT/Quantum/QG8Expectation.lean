/-
  QG8 古典極限・第4段 (2026-11-22 夜間): 期待値 ⟨Ĥ_YM⟩ = ε (QG8-4b) と古典極限の完成 (QG8-5b)

  命題帳 QG8: 波束の ⟨a²(θ)⟩ が a = ℓ√ε cos η をなぞる (条件4)。
  第1段で ⟨Ĥ_YM⟩ = ε なら ⟨a²(θ)⟩ = (ℓ√ε cos η)² を結び、
  第2段で ε は古典 YM エネルギー π² + (1 − f²)² そのものと確定し、
  第3段でガウス波束 Ψ(η, E) を構成した (シュレディンガー方程式・ピーク・規格化)。
  この段は波束の期待値 ⟨Ĥ_YM⟩ = ∫ E·|Ψ|² dE = ε を評価し、
  第1段の橋と組み合わせて ⟨a²(θ)⟩ = (ℓ√ε cos η)² を完成させる。
  核心はガウス一次モーメント: 奇関数部分 ∫ x·exp(−b x²) dx = 0
  (Ioi/Iic 分割と x ↦ −x の対称性) と、偶関数部分のガウス積分。
  これで QG8 は閉じる (一様な場合の条件4)。
  sympy による照合: 規格化積分 1、一次モーメント ε、奇関数部分 0、
  ガウス積分 √(2π)σ。
-/
import CFT.Quantum.QG8WavePacket
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral

open Real

namespace CFT.QG8

/-- 奇関数のガウス一次モーメントは 0: ∫ x·exp(−b x²) dx = 0 (b > 0) -/
theorem qg8_gaussian_first_moment_odd (b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hf : MeasureTheory.Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) :=
    integrable_mul_exp_neg_mul_sq hb
  have hodd : ∀ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2)
      = -(x * Real.exp (-b * x ^ 2)) := by
    intro x
    rw [neg_sq]
    ring
  have h1 : (∫ x in Set.Ioi (0 : ℝ), (-x) * Real.exp (-b * (-x) ^ 2))
      = ∫ x in Set.Iic (0 : ℝ), x * Real.exp (-b * x ^ 2) := by
    have h := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ => x * Real.exp (-b * x ^ 2))
    simpa using h
  have h2 : (∫ x in Set.Ioi (0 : ℝ), (-x) * Real.exp (-b * (-x) ^ 2))
      = -(∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2)) := by
    rw [← MeasureTheory.integral_neg]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    exact hodd x
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2))
      = -(∫ x in Set.Iic (0 : ℝ), x * Real.exp (-b * x ^ 2)) := by
    rw [← h1, h2, neg_neg]
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-b * x ^ 2))
      + (∫ x in Set.Iic (0 : ℝ), x * Real.exp (-b * x ^ 2))
      = ∫ x : ℝ, x * Real.exp (-b * x ^ 2) := by
    have h := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi hf
    rwa [Set.compl_Ioi] at h
  rw [← hsplit, hIoi, neg_add_cancel]

/-- ガウス密度の一次モーメント: ∫ E·(2πσ²)^(-1/2)·exp(−(E−ε)²/(2σ²)) dE = ε -/
theorem qg8_density_first_moment (σ ε : ℝ) (hσ : 0 < σ) :
    ∫ E : ℝ, E * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
        Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))) = ε := by
  have hpos : (0:ℝ) < 2 * Real.pi * σ ^ 2 := by positivity
  have hb : (0:ℝ) < 1 / (2 * σ ^ 2) := by positivity
  set C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) with hC
  set b : ℝ := 1 / (2 * σ ^ 2) with hbdef
  have hshift : (∫ E : ℝ, E * (C * Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
      = ∫ x : ℝ, (x + ε) * (C * Real.exp (-b * x ^ 2)) := by
    have hfun : (fun E : ℝ => E * (C * Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))))
        = fun E => ((E - ε) + ε) * (C * Real.exp (-b * (E - ε) ^ 2)) := by
      funext E
      have hexp : -(E - ε) ^ 2 / (2 * σ ^ 2) = -b * (E - ε) ^ 2 := by
        rw [hbdef]
        field_simp
      rw [hexp, sub_add_cancel]
    rw [hfun]
    exact MeasureTheory.integral_sub_right_eq_self
      (fun y : ℝ => (y + ε) * (C * Real.exp (-b * y ^ 2))) ε
  have hIntOdd : MeasureTheory.Integrable (fun x : ℝ => x * (C * Real.exp (-b * x ^ 2))) := by
    have h := (integrable_mul_exp_neg_mul_sq hb).mul_const C
    have hfun : (fun x : ℝ => (x * Real.exp (-b * x ^ 2)) * C)
        = fun x => x * (C * Real.exp (-b * x ^ 2)) := by
      funext x
      ring
    rwa [hfun] at h
  have hIntEven : MeasureTheory.Integrable (fun x : ℝ => ε * (C * Real.exp (-b * x ^ 2))) :=
    ((integrable_exp_neg_mul_sq hb).const_mul C).const_mul ε
  have hsplit2 : (∫ x : ℝ, (x + ε) * (C * Real.exp (-b * x ^ 2)))
      = (∫ x : ℝ, x * (C * Real.exp (-b * x ^ 2)))
        + (∫ x : ℝ, ε * (C * Real.exp (-b * x ^ 2))) := by
    have hfun2 : (fun x : ℝ => (x + ε) * (C * Real.exp (-b * x ^ 2)))
        = fun x => (x * (C * Real.exp (-b * x ^ 2)))
          + (ε * (C * Real.exp (-b * x ^ 2))) := by
      funext x
      ring
    rw [hfun2]
    exact MeasureTheory.integral_add hIntOdd hIntEven
  have hodd_int : (∫ x : ℝ, x * (C * Real.exp (-b * x ^ 2))) = 0 := by
    have hfun3 : (fun x : ℝ => x * (C * Real.exp (-b * x ^ 2)))
        = fun x => C * (x * Real.exp (-b * x ^ 2)) := by
      funext x
      ring
    rw [hfun3]
    have hsmul : (∫ x : ℝ, C * (x * Real.exp (-b * x ^ 2)))
        = C * ∫ x : ℝ, x * Real.exp (-b * x ^ 2) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (C)
        (fun x : ℝ => x * Real.exp (-b * x ^ 2))
    rw [hsmul, qg8_gaussian_first_moment_odd b hb, mul_zero]
  have hCgauss : C * Real.sqrt (Real.pi / b) = 1 := by
    have hpb : Real.pi / b = 2 * Real.pi * σ ^ 2 := by
      rw [hbdef]
      field_simp
      ring
    rw [hpb, hC, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
    rw [show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]
  have heven_int : (∫ x : ℝ, ε * (C * Real.exp (-b * x ^ 2))) = ε := by
    have hfun4 : (fun x : ℝ => ε * (C * Real.exp (-b * x ^ 2)))
        = fun x => (ε * C) * Real.exp (-b * x ^ 2) := by
      funext x
      ring
    rw [hfun4]
    have hsmul : (∫ x : ℝ, (ε * C) * Real.exp (-b * x ^ 2))
        = (ε * C) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (ε * C)
        (fun x : ℝ => Real.exp (-b * x ^ 2))
    rw [hsmul, integral_gaussian, mul_assoc, hCgauss, mul_one]
  rw [hshift, hsplit2, hodd_int, heven_int, zero_add]

/-- 波束の期待値 ⟨Ĥ_YM⟩ = ε -/
theorem qg8_psi_expectation (σ ε l h : ℝ) (hσ : 0 < σ) (η : ℝ) :
    ∫ E : ℝ, E * Complex.normSq (qg8Psi σ ε l h η E) = ε := by
  have hfun : (fun E : ℝ => E * Complex.normSq (qg8Psi σ ε l h η E))
      = fun E => E * ((2 * Real.pi * σ ^ 2) ^ (-1 / 2 : ℝ) *
          Real.exp (-(E - ε) ^ 2 / (2 * σ ^ 2))) := by
    funext E
    rw [qg8_psi_normSq σ ε l h (ne_of_gt hσ) η E]
  rw [hfun]
  exact qg8_density_first_moment σ ε hσ

/-- 古典極限の完成: 波束の ⟨a²(θ)⟩ = (ℓ√ε cos η)²。
  η 依存が古典軌道 a = ℓ√ε cos η をなぞる (QG8-5b)。 -/
theorem qg8_classical_limit_wavepacket (l ε η : ℝ) (hε : 0 ≤ ε)
    (hη : 0 < Real.cos η) (σ h : ℝ) (hσ : 0 < σ) :
    l ^ 2 * Real.cos (Complex.arg (qg8c η)) ^ 2 *
        (∫ E : ℝ, E * Complex.normSq (qg8Psi σ ε l h η E))
      = (l * Real.sqrt ε * Real.cos η) ^ 2 := by
  rw [qg8_psi_expectation σ ε l h hσ η]
  exact qg8_classical_limit l ε η hε hη

end CFT.QG8
