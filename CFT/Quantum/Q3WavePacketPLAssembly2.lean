/-
Q3:水素原子 ― 第40段(波束上の期待値としての古典対応・第9段:
(p×L)_2 と sym_2 の期待値の 3 次元積分の組立てと閉形)

第38段で得た j = 1, 2 成分のスライス公式から、⟨p₀L₁⟩・⟨p₁L₀⟩
の 3 次元積分を組み立て、⟨(p×L)_2⟩・⟨sym_2⟩ の閉形と ħ → 0 の極限を
Lean で形式化する。

  ⟨p₀L₁⟩    = x₀₂p₀₀² - x₀₀p₀₀p₀₂ + iħp₀₂/2 + ħ²x₀₂/(4σ₀²)
  ⟨p₁L₀⟩    = x₀₁p₀₁p₀₂ - x₀₂p₀₁² - iħp₀₂/2 - ħ²x₀₂/(4σ₁²)
  ⟨(p×L)_2⟩ = (p₀×L₀)_2 + iħp₀₂ + ħ²x₀₂(1/(4σ₀²) + 1/(4σ₁²))
  ⟨sym_2⟩   = (p₀×L₀)_2 + ħ²x₀₂(1/(4σ₀²) + 1/(4σ₁²))
  (p₀×L₀)_2 = x₀₂(p₀₀² + p₀₁²) - p₀₂(x₀₀p₀₀ + x₀₁p₀₁)

すなわち iħ の項は対称化でちょうど打ち消し、ħ → 0 で ⟨sym_2⟩ は古典値
(p₀×L₀)_2 になぞる。sym_j = (p×L)_j - iħ p_j。

sympy による照合(2026-11-30): 8 項ずつの和と閉形の記号的な一致、
具体例 σ = (1,2,1)・x₀ = (1,-1,2)・p₀ = (1/2,1,2)・ħ = 1 での数値
(⟨p₀L₁⟩ = i・⟨p₁L₀⟩ = -4.125-i・⟨(p×L)_2⟩ = 4.125+2i・
⟨sym_2⟩ = 4.125・古典値 3.5)と Gauss–Hermite 求積による直接確認
(/tmp/q3_40_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

これで LRL ベクトルの対称化部分 sym_j の 3 成分すべてが、閉形と古典極限
つきで Lean に載った。

残る部分(未形式化、正直に記録): ⟨r̂⟩ の評価(erf を含むため別途扱う)、
⟨A'⟩ = ⟨sym⟩ - mk⟨r̂⟩ 全体の組立て、作用素ノルムでの一様な極限。
-/

import CFT.Quantum.Q3WavePacketPLExpectation12

open Real
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### ⟨p₀L₁⟩ の 4 項 -/

/-- ⟨p₀L₁⟩ の第1項: ∫ (x₂·(-1/(2σ₀²)))·|ψ₃|² = (-1/(2σ₀²))·x₀₂ -/
theorem q3_psi3_p0L1_termA (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * ((x₀ 2 : ℝ) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ) * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ) * ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      ((t : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = fun t : ℝ => (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
          ((t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_x_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      hIntA
  have hval : (∫ x : Fin 3 → ℝ,
        (((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * ((x₀ 2 : ℝ) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((t : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * ((x₀ 2 : ℝ) : ℂ) := by
      have hA' : (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
          = fun t : ℝ => (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
          = (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) *
            ∫ t : ℝ, (t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)
          (fun t : ℝ => (t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_x_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)]
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    rw [hB, hA, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₀L₁⟩ の第2項: ∫ (-g₂)·|ψ₃|² = -i p₀₂/ħ -/
theorem q3_psi3_p0L1_termB (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ) * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ) * ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = fun t => (-1 : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_g_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      hIntA
  have hval : (∫ x : Fin 3 → ℝ,
        (-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = -Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) := by
      have hA' : (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
          = fun t => (-1 : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (-1 : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
          = (-1 : ℂ) * ∫ t : ℝ, q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 : ℂ)
          (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_g_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh]
      ring
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    rw [hB, hA, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₀L₁⟩ の第3項: ∫ (x₂·g₀²)·|ψ₃|² = x₀₂·(1/(4σ₀²) - p₀₀²/ħ²) -/
theorem q3_psi3_p0L1_termC (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((x₀ 2 : ℝ) : ℂ) * (((1 / (4 * σ 0 ^ 2) - p₀ 0 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2 *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)) * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ) * (((x 2 : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_g_sq_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_x_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((x₀ 2 : ℝ) : ℂ) * (((1 / (4 * σ 0 ^ 2) - p₀ 0 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hB : (∫ t : ℝ, ((t : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = ((x₀ 2 : ℝ) : ℂ) :=
      q3_psi_x_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    have hC : (∫ t : ℝ, q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t ^ 2 *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = (((1 / (4 * σ 0 ^ 2) - p₀ 0 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) :=
      q3_psi_g_sq_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₀L₁⟩ の第4項: ∫ (-x₀·g₂·g₀)·|ψ₃|² = (-i p₀₂/ħ)·(-1/2 + i x₀₀p₀₀/ħ) -/
theorem q3_psi3_p0L1_termD (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (-Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 0 * p₀ 0 / hbar : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (((x 0 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)) * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ) * ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = fun t => (-1 : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_g_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_x_g_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      hIntA
  have hval : (∫ x : Fin 3 → ℝ,
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (-Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 0 * p₀ 0 / hbar : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hB : (∫ t : ℝ, -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = -Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) := by
      have hB' : (fun t : ℝ => -q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
          = fun t => (-1 : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hB']
      have hsmul : (∫ t : ℝ, (-1 : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
          = (-1 : ℂ) * ∫ t : ℝ, q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 : ℂ)
          (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_g_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh]
      ring
    have hC : (∫ t : ℝ, ((t : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = (((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 0 * p₀ 0 / hbar : ℝ)) : ℂ) :=
      q3_psi_x_g_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-! ### ⟨p₁L₀⟩ の 4 項 -/

/-- ⟨p₁L₀⟩ の第1項: ∫ g₂·|ψ₃|² = i p₀₂/ħ -/
theorem q3_psi3_p1L0_termE (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ) * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_g_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hB : (∫ t : ℝ, q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) :=
      q3_psi_g_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₁L₀⟩ の第2項: ∫ (-x₂·(-1/(2σ₁²)))·|ψ₃|² = -x₀₂·(-1/(2σ₁²)) -/
theorem q3_psi3_p1L0_termF (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ) * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ) * ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))) := by
    have hA : (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
        = fun t : ℝ => (-((( -1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_x_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      hIntA
  have hval : (∫ x : Fin 3 → ℝ,
        (-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
    rw [hfun, e]
    have hA : (∫ t : ℝ, -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
        = -(((x₀ 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) := by
      have hA' : (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
          = fun t : ℝ => (-((( -1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (-((( -1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
          = (-((( -1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
            ∫ t : ℝ, (t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (-((( -1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))
          (fun t : ℝ => (t : ℂ) * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_x_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)]
      ring
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    rw [hB, hA, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₁L₀⟩ の第3項: ∫ (x₁·g₂·g₁)·|ψ₃|² = (i p₀₂/ħ)·(-1/2 + i x₀₁p₀₁/ħ) -/
theorem q3_psi3_p1L0_termG (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 1 * p₀ 1 / hbar : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ) * (((x 1 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_x_g_density_integrable (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_g_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 1 * p₀ 1 / hbar : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((t : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
        = (((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 1 * p₀ 1 / hbar : ℝ)) : ℂ) :=
      q3_psi_x_g_expectation (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1) hh
    have hB : (∫ t : ℝ, q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = Complex.I * (((p₀ 2 / hbar : ℝ)) : ℂ) :=
      q3_psi_g_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₁L₀⟩ の第4項: ∫ (-x₂·g₁²)·|ψ₃|² = -x₀₂·(1/(4σ₁²) - p₀₁²/ħ²) -/
theorem q3_psi3_p1L0_termH (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 2 : ℝ) : ℂ) * (((1 / (4 * σ 1 ^ 2) - p₀ 1 ^ 2 / hbar ^ 2 : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2 *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)) * ((-((x 2 : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => -((t : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = fun t : ℝ => (-1 : ℂ) * ((t : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_x_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_g_sq_density_integrable (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      hIntA
  have hval : (∫ x : Fin 3 → ℝ,
        (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 2 : ℝ) : ℂ) * (((1 / (4 * σ 1 ^ 2) - p₀ 1 ^ 2 / hbar ^ 2 : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => -((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t ^ 2 *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
        = (((1 / (4 * σ 1 ^ 2) - p₀ 1 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) :=
      q3_psi_g_sq_expectation (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1) hh
    have hB : (∫ t : ℝ, -((t : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = -((x₀ 2 : ℝ) : ℂ) := by
      have hB' : (fun t : ℝ => -((t : ℝ) : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
          = fun t : ℝ => (-1 : ℂ) * ((t : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hB']
      have hsmul : (∫ t : ℝ, (-1 : ℂ) * ((t : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)))
          = (-1 : ℂ) * ∫ t : ℝ, (t : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 : ℂ)
          (fun t : ℝ => (t : ℂ) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_x_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)]
      ring
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-! ### ⟨p₀L₁⟩・⟨p₁L₀⟩ の閉形 -/

/-- ⟨p0L1⟩ の閉形 -/
theorem q3_psi3_p0L1_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
      = ((x₀ 2 * p₀ 0 ^ 2 - x₀ 0 * p₀ 2 * p₀ 0 : ℝ) : ℂ)
        + Complex.I * (((hbar * p₀ 2 / 2 : ℝ)) : ℂ)
        + (((hbar ^ 2 * x₀ 2 / (4 * σ 0 ^ 2) : ℝ)) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
          ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    intro x
    rw [q3_psi3_pOpC0_LGenC1 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
          ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) :=
    funext fun x => hpoint x
  have hInt1 := (q3_psi3_p0L1_termA σ x₀ p₀ hbar hσ hh).1
  have hInt2 := (q3_psi3_p0L1_termB σ x₀ p₀ hbar hσ hh).1
  have hInt3 := (q3_psi3_p0L1_termC σ x₀ p₀ hbar hσ hh).1
  have hInt4 := (q3_psi3_p0L1_termD σ x₀ p₀ hbar hσ hh).1
  have hsmul : (∫ x : Fin 3 → ℝ, -((hbar : ℂ)) ^ 2 * ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = -((hbar : ℂ)) ^ 2 * ∫ x : Fin 3 → ℝ, ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-((hbar : ℂ)) ^ 2)
      (fun x : Fin 3 → ℝ => ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
  have e1 : (∫ x : Fin 3 → ℝ, ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = (∫ x : Fin 3 → ℝ, (((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))) :=
    MeasureTheory.integral_add hInt1 (hInt2.add (hInt3.add hInt4))
  have e2 : (∫ x : Fin 3 → ℝ, ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))))
      = (∫ x : Fin 3 → ℝ, (-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
    MeasureTheory.integral_add hInt2 (hInt3.add hInt4)
  have e3 : (∫ x : Fin 3 → ℝ, ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))
      = (∫ x : Fin 3 → ℝ, (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    MeasureTheory.integral_add hInt3 hInt4
  rw [hfun, hsmul, e1, e2, e3,
    (q3_psi3_p0L1_termA σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_p0L1_termB σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_p0L1_termC σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_p0L1_termD σ x₀ p₀ hbar hσ hh).2]
  have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
  have hσc : ((σ 0 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 0)
  push_cast
  conv_lhs => ring_nf
  conv_rhs => ring_nf
  simp only [Complex.I_sq]
  field_simp [hhc, hσc]
  ring

/-- ⟨p1L0⟩ の閉形 -/
theorem q3_psi3_p1L0_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
      = ((x₀ 1 * p₀ 1 * p₀ 2 - x₀ 2 * p₀ 1 ^ 2 : ℝ) : ℂ)
        - Complex.I * (((hbar * p₀ 2 / 2 : ℝ)) : ℂ)
        - (((hbar ^ 2 * x₀ 2 / (4 * σ 1 ^ 2) : ℝ)) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
          (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    intro x
    rw [q3_psi3_pOpC1_LGenC0 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
          (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) :=
    funext fun x => hpoint x
  have hInt1 := (q3_psi3_p1L0_termE σ x₀ p₀ hbar hσ hh).1
  have hInt2 := (q3_psi3_p1L0_termF σ x₀ p₀ hbar hσ hh).1
  have hInt3 := (q3_psi3_p1L0_termG σ x₀ p₀ hbar hσ hh).1
  have hInt4 := (q3_psi3_p1L0_termH σ x₀ p₀ hbar hσ hh).1
  have hsmul : (∫ x : Fin 3 → ℝ, -((hbar : ℂ)) ^ 2 * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = -((hbar : ℂ)) ^ 2 * ∫ x : Fin 3 → ℝ, (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-((hbar : ℂ)) ^ 2)
      (fun x : Fin 3 → ℝ => (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
  have e1 : (∫ x : Fin 3 → ℝ, (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = (∫ x : Fin 3 → ℝ, q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))) :=
    MeasureTheory.integral_add hInt1 (hInt2.add (hInt3.add hInt4))
  have e2 : (∫ x : Fin 3 → ℝ, ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))))
      = (∫ x : Fin 3 → ℝ, (-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
    MeasureTheory.integral_add hInt2 (hInt3.add hInt4)
  have e3 : (∫ x : Fin 3 → ℝ, ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))
      = (∫ x : Fin 3 → ℝ, (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    MeasureTheory.integral_add hInt3 hInt4
  rw [hfun, hsmul, e1, e2, e3,
    (q3_psi3_p1L0_termE σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_p1L0_termF σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_p1L0_termG σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_p1L0_termH σ x₀ p₀ hbar hσ hh).2]
  have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
  have hσc : ((σ 1 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 1)
  push_cast
  conv_lhs => ring_nf
  conv_rhs => ring_nf
  simp only [Complex.I_sq]
  field_simp
  ring

/-! ### ⟨(p×L)_2⟩・⟨sym_2⟩ の閉形と ħ → 0 の極限 -/

/-- ⟨(p×L)_2⟩ = ⟨p₀L₁⟩ - ⟨p₁L₀⟩ の閉形 -/
theorem q3_psi3_pCrossL2_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ)
        + Complex.I * (((hbar * p₀ 2 : ℝ)) : ℂ)
        + (((hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ)) : ℂ) := by
  rw [q3_psi3_p0L1_expectation σ x₀ p₀ hbar hσ hh,
    q3_psi3_p1L0_expectation σ x₀ p₀ hbar hσ hh]
  have hσ2c : ((σ 0 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 0)
  have hσ0c : ((σ 1 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 1)
  push_cast
  conv_lhs => ring_nf
  conv_rhs => ring_nf
  field_simp
  ring

/-- ⟨sym_2⟩ = ⟨(p×L)_2⟩ - iħp₀₂ の閉形: iħ の項がちょうど打ち消す -/
theorem q3_psi3_sym2_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x))
      - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
      = ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ) := by
  rw [q3_psi3_pCrossL2_expectation σ x₀ p₀ hbar hσ hh]
  have hσ2c : ((σ 0 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 0)
  have hσ0c : ((σ 1 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 1)
  push_cast
  field_simp
  ring_nf

/-- ⟨sym_2⟩ → (p₀×L₀)_2 (ħ → 0): 対称化された LRL の 2 成分は古典値になぞる -/
theorem q3_psi3_sym2_expectation_tendsto (σ x₀ p₀ : Fin 3 → ℝ) (hσ : ∀ i, 0 < σ i) :
    Tendsto (fun hbar : ℝ =>
        ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ))
      (𝓝 0)
      (𝓝 (((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ)) : ℂ)) := by
  have hcont : Continuous (fun hbar : ℝ =>
      ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
        + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.add (((continuous_pow 2).mul continuous_const).mul continuous_const))
  have h := hcont.tendsto (0 : ℝ)
  simpa using h

/-- 波束上の (p×L)_2 と sym_2 の期待値の組立て: 閉形と ħ → 0 の古典極限 -/
theorem q3_wavepacket3_pCrossL_sym2 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ)
        + Complex.I * (((hbar * p₀ 2 : ℝ)) : ℂ)
        + (((hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ)) : ℂ))
      ∧ (((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x))
      - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
      = ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ))
      ∧ Tendsto (fun h : ℝ =>
        ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + h ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ))
      (𝓝 0)
      (𝓝 (((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ)) : ℂ)) :=
  ⟨q3_psi3_pCrossL2_expectation σ x₀ p₀ hbar hσ hh,
   q3_psi3_sym2_expectation σ x₀ p₀ hbar hσ hh,
   q3_psi3_sym2_expectation_tendsto σ x₀ p₀ hσ⟩

end CFT.Q3
