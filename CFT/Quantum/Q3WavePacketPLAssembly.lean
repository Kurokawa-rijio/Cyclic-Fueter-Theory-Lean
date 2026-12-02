/-
Q3:水素原子 ― 第37段(波束上の期待値としての古典対応・第7段:
(p×L)_0 と sym_0 の期待値の 3 次元積分の組立てと閉形)

第36段で得た 1 次元の g-モーメントとスライス公式から、⟨p₁L₂⟩・⟨p₂L₁⟩
の 3 次元積分を組み立て、⟨(p×L)_0⟩・⟨sym_0⟩ の閉形と ħ → 0 の極限を
Lean で形式化する。

  ⟨p₁L₂⟩    = x₀₀p₀₁² - x₀₁p₀₀p₀₁ + iħp₀₀/2 + ħ²x₀₀/(4σ₁²)
  ⟨p₂L₁⟩    = x₀₂p₀₀p₀₂ - x₀₀p₀₂² - iħp₀₀/2 - ħ²x₀₀/(4σ₂²)
  ⟨(p×L)_0⟩ = (p₀×L₀)_0 + iħp₀₀ + ħ²x₀₀(1/(4σ₁²) + 1/(4σ₂²))
  ⟨sym_0⟩   = (p₀×L₀)_0 + ħ²x₀₀(1/(4σ₁²) + 1/(4σ₂²))
  (p₀×L₀)_0 = x₀₀(p₀₁² + p₀₂²) - p₀₀(x₀₁p₀₁ + x₀₂p₀₂)

すなわち iħ の項は対称化でちょうど打ち消し、ħ → 0 で ⟨sym_0⟩ は古典値
(p₀×L₀)_0 になぞる。sym_j = (p×L)_j - iħ p_j。

sympy による照合(2026-11-30): 4 項ずつの和と閉形の記号的な一致、
具体例 σ = (1,2,1)・x₀ = (1,-1,2)・p₀ = (1/2,1,2)・ħ = 1 での数値
(⟨p₁L₂⟩ = 1.5625+0.25i・⟨p₂L₁⟩ = -2.25-0.25i・⟨(p×L)_0⟩ = 3.8125+0.5i・
⟨sym_0⟩ = 3.8125・古典値 3.5)と Gauss–Hermite 求積による直接確認
(/tmp/q3_37_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): ⟨(p×L)_j⟩・⟨sym_j⟩ の j = 1, 2 成分
(巡回対称性による)、⟨r̂⟩ の評価(erf を含むため別途扱う)、
⟨A'⟩ = ⟨sym⟩ - mk⟨r̂⟩ 全体の組立て、作用素ノルムでの一様な極限。
-/
import CFT.Quantum.Q3WavePacketPLExpectation

open Real
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### ⟨p₁L₂⟩ の 4 項 -/

/-- ⟨p₁L₂⟩ の第1項: ∫ (x₀·(-1/(2σ₁²)))·|ψ₃|² = (-1/(2σ₁²))·x₀₀ -/
theorem q3_psi3_pL2_termA (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) * ((x₀ 0 : ℝ) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)))
        * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
        * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      ((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = fun t : ℝ => (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_x_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      hIntA
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) * ((x₀ 0 : ℝ) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) * ((x₀ 0 : ℝ) : ℂ) := by
      have hA' : (fun t : ℝ => ((t : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
          = fun t : ℝ => (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
          = (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) *
            ∫ t : ℝ, (t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)
          (fun t : ℝ => (t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_x_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)]
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₁L₂⟩ の第2項: ∫ (-g₀)·|ψ₃|² = -i p₀₀/ħ -/
theorem q3_psi3_pL2_termB (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)))
        * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
        * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = fun t => (-1 : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_g_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      hIntA
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = -Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) := by
      have hA' : (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
          = fun t => (-1 : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (-1 : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
          = (-1 : ℂ) * ∫ t : ℝ, q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 : ℂ)
          (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_g_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh]
      ring
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₁L₂⟩ の第3項: ∫ (x₀·g₁²)·|ψ₃|² = x₀₀·(1/(4σ₁²) - p₀₁²/ħ²) -/
theorem q3_psi3_pL2_termC (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((x₀ 0 : ℝ) : ℂ) * (((1 / (4 * σ 1 ^ 2) - p₀ 1 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (((x 0 : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
        * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2 *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ))
        * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => ((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_x_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_g_sq_density_integrable (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((x₀ 0 : ℝ) : ℂ) * (((1 / (4 * σ 1 ^ 2) - p₀ 1 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, ((t : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = ((x₀ 0 : ℝ) : ℂ) :=
      q3_psi_x_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)
    have hB : (∫ t : ℝ, q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t ^ 2 *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
        = (((1 / (4 * σ 1 ^ 2) - p₀ 1 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) :=
      q3_psi_g_sq_expectation (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1) hh
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₁L₂⟩ の第4項: ∫ (-x₁·g₀·g₁)·|ψ₃|² = (-i p₀₀/ħ)·(-1/2 + i x₀₁p₀₁/ħ) -/
theorem q3_psi3_pL2_termD (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (-Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 1 * p₀ 1 / hbar : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)))
        * (((x 1 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ))
        * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = fun t => (-1 : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_g_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      hIntA
      (q3_psi_x_g_density_integrable (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (-Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 1 * p₀ 1 / hbar : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = -Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) := by
      have hA' : (fun t : ℝ => -q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
          = fun t => (-1 : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (-1 : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
          = (-1 : ℂ) * ∫ t : ℝ, q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 : ℂ)
          (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_g_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh]
      ring
    have hB : (∫ t : ℝ, ((t : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
          ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
        = (((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 1 * p₀ 1 / hbar : ℝ)) : ℂ) :=
      q3_psi_x_g_expectation (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1) hh
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-! ### ⟨p₂L₁⟩ の 4 項 -/

/-- ⟨p₂L₁⟩ の第1項: ∫ g₀·|ψ₃|² = i p₀₀/ħ -/
theorem q3_psi3_pL1_termE (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
        * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
        * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_g_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) :=
      q3_psi_g_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₂L₁⟩ の第2項: ∫ (-x₀·(-1/(2σ₂²)))·|ψ₃|² = -x₀₀·(-1/(2σ₂²)) -/
theorem q3_psi3_pL1_termF (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))))
        * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
        * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))) := by
    have hA : (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
        = fun t : ℝ => (-((( -1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) *
          ((t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_x_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      hIntA
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
        = -(((x₀ 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) := by
      have hA' : (fun t : ℝ => -(((t : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
          = fun t : ℝ => (-((( -1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (-((( -1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) *
            ((t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
          = (-((( -1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) *
            ∫ t : ℝ, (t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul
          (-((( -1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))
          (fun t : ℝ => (t : ℂ) * ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_x_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)]
      ring
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₂L₁⟩ の第3項: ∫ (x₂·g₀·g₂)·|ψ₃|² = (i p₀₀/ħ)·(-1/2 + i x₀₂p₀₂/ħ) -/
theorem q3_psi3_pL1_termG (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 2 * p₀ 2 / hbar : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
        * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
        * (((x 2 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_g_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_x_g_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ)) *
        ((((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 2 * p₀ 2 / hbar : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((t : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = Complex.I * (((p₀ 0 / hbar : ℝ)) : ℂ) :=
      q3_psi_g_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, ((t : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = (((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ 2 * p₀ 2 / hbar : ℝ)) : ℂ) :=
      q3_psi_x_g_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-- ⟨p₂L₁⟩ の第4項: ∫ (-x₀·g₂²)·|ψ₃|² = -x₀₀·(1/(4σ₂²) - p₀₂²/ħ²) -/
theorem q3_psi3_pL1_termH (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      ∧ (∫ x : Fin 3 → ℝ,
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 0 : ℝ) : ℂ) * (((1 / (4 * σ 2 ^ 2) - p₀ 2 ^ 2 / hbar ^ 2 : ℝ)) : ℂ)) := by
  have hfun : (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((-((x 0 : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)))
        * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
        * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2 *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hIntA : MeasureTheory.Integrable (fun t : ℝ =>
      -((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
    have hA : (fun t : ℝ => -((t : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = fun t : ℝ => (-1 : ℂ) * ((t : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
      funext t
      ring
    rw [hA]
    exact (q3_psi_x_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)).const_mul _
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ =>
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    rw [hfun]
    exact q3_integrable_three
      (fun t : ℝ => -((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      hIntA
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_g_sq_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))
  have hval : (∫ x : Fin 3 → ℝ,
        (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = -(((x₀ 0 : ℝ) : ℂ) * (((1 / (4 * σ 2 ^ 2) - p₀ 2 ^ 2 / hbar ^ 2 : ℝ)) : ℂ)) := by
    have e := q3_integral_three
      (fun t : ℝ => -((t : ℝ) : ℂ) *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t ^ 2 *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    rw [hfun, e]
    have hA : (∫ t : ℝ, -((t : ℝ) : ℂ) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
        = -((x₀ 0 : ℝ) : ℂ) := by
      have hA' : (fun t : ℝ => -((t : ℝ) : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
          = fun t : ℝ => (-1 : ℂ) * ((t : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)) := by
        funext t
        ring
      rw [hA']
      have hsmul : (∫ t : ℝ, (-1 : ℂ) * ((t : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ)))
          = (-1 : ℂ) * ∫ t : ℝ, (t : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 : ℂ)
          (fun t : ℝ => (t : ℂ) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      rw [hsmul, q3_psi_x_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0)]
      ring
    have hB : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ)) = 1 :=
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1)
    have hC : (∫ t : ℝ, q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t ^ 2 *
          ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
        = (((1 / (4 * σ 2 ^ 2) - p₀ 2 ^ 2 / hbar ^ 2 : ℝ)) : ℂ) :=
      q3_psi_g_sq_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh
    rw [hA, hB, hC]
    ring
  exact ⟨hInt, hval⟩

/-! ### ⟨p₁L₂⟩・⟨p₂L₁⟩ の閉形 -/

/-- ⟨p1L2⟩ の閉形 -/
theorem q3_psi3_pL2_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
      = ((x₀ 0 * p₀ 1 ^ 2 - x₀ 1 * p₀ 0 * p₀ 1 : ℝ) : ℂ)
        + Complex.I * (((hbar * p₀ 0 / 2 : ℝ)) : ℂ)
        + (((hbar ^ 2 * x₀ 0 / (4 * σ 1 ^ 2) : ℝ)) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
          ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    intro x
    rw [q3_psi3_pOpC_LGenC_2 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
          ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) :=
    funext fun x => hpoint x
  have hInt1 := (q3_psi3_pL2_termA σ x₀ p₀ hbar hσ hh).1
  have hInt2 := (q3_psi3_pL2_termB σ x₀ p₀ hbar hσ hh).1
  have hInt3 := (q3_psi3_pL2_termC σ x₀ p₀ hbar hσ hh).1
  have hInt4 := (q3_psi3_pL2_termD σ x₀ p₀ hbar hσ hh).1
  have hsmul : (∫ x : Fin 3 → ℝ, -((hbar : ℂ)) ^ 2 * ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = -((hbar : ℂ)) ^ 2 * ∫ x : Fin 3 → ℝ, ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-((hbar : ℂ)) ^ 2)
      (fun x : Fin 3 → ℝ => ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
  have e1 : (∫ x : Fin 3 → ℝ, ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = (∫ x : Fin 3 → ℝ, (((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))) :=
    MeasureTheory.integral_add hInt1 (hInt2.add (hInt3.add hInt4))
  have e2 : (∫ x : Fin 3 → ℝ, ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))))
      = (∫ x : Fin 3 → ℝ, (-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
    MeasureTheory.integral_add hInt2 (hInt3.add hInt4)
  have e3 : (∫ x : Fin 3 → ℝ, ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))
      = (∫ x : Fin 3 → ℝ, (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    MeasureTheory.integral_add hInt3 hInt4
  rw [hfun, hsmul, e1, e2, e3,
    (q3_psi3_pL2_termA σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_pL2_termB σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_pL2_termC σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_pL2_termD σ x₀ p₀ hbar hσ hh).2]
  have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
  have hσc : ((σ 1 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 1)
  push_cast
  conv_lhs => ring_nf
  conv_rhs => ring_nf
  simp only [Complex.I_sq]
  field_simp [hhc, hσc]
  ring

/-- ⟨p2L1⟩ の閉形 -/
theorem q3_psi3_pL1_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
      = ((x₀ 2 * p₀ 0 * p₀ 2 - x₀ 0 * p₀ 2 ^ 2 : ℝ) : ℂ)
        - Complex.I * (((hbar * p₀ 0 / 2 : ℝ)) : ℂ)
        - (((hbar ^ 2 * x₀ 0 / (4 * σ 2 ^ 2) : ℝ)) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
          (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    intro x
    rw [q3_psi3_pOpC_LGenC_1 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
          (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
                + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) :=
    funext fun x => hpoint x
  have hInt1 := (q3_psi3_pL1_termE σ x₀ p₀ hbar hσ hh).1
  have hInt2 := (q3_psi3_pL1_termF σ x₀ p₀ hbar hσ hh).1
  have hInt3 := (q3_psi3_pL1_termG σ x₀ p₀ hbar hσ hh).1
  have hInt4 := (q3_psi3_pL1_termH σ x₀ p₀ hbar hσ hh).1
  have hsmul : (∫ x : Fin 3 → ℝ, -((hbar : ℂ)) ^ 2 * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = -((hbar : ℂ)) ^ 2 * ∫ x : Fin 3 → ℝ, (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-((hbar : ℂ)) ^ 2)
      (fun x : Fin 3 → ℝ => (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
  have e1 : (∫ x : Fin 3 → ℝ, (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))))
      = (∫ x : Fin 3 → ℝ, q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))) :=
    MeasureTheory.integral_add hInt1 (hInt2.add (hInt3.add hInt4))
  have e2 : (∫ x : Fin 3 → ℝ, ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ))))
      = (∫ x : Fin 3 → ℝ, (-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
    MeasureTheory.integral_add hInt2 (hInt3.add hInt4)
  have e3 : (∫ x : Fin 3 → ℝ, ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))
      = (∫ x : Fin 3 → ℝ, (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) + ∫ x : Fin 3 → ℝ, (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) * ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    MeasureTheory.integral_add hInt3 hInt4
  rw [hfun, hsmul, e1, e2, e3,
    (q3_psi3_pL1_termE σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_pL1_termF σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_pL1_termG σ x₀ p₀ hbar hσ hh).2,
    (q3_psi3_pL1_termH σ x₀ p₀ hbar hσ hh).2]
  have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
  have hσc : ((σ 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 2)
  push_cast
  conv_lhs => ring_nf
  conv_rhs => ring_nf
  simp only [Complex.I_sq]
  field_simp
  ring

/-! ### ⟨(p×L)_0⟩・⟨sym_0⟩ の閉形と ħ → 0 の極限 -/

/-- ⟨(p×L)_0⟩ = ⟨p₁L₂⟩ - ⟨p₂L₁⟩ の閉形 -/
theorem q3_psi3_pCrossL0_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
        + Complex.I * (((hbar * p₀ 0 : ℝ)) : ℂ)
        + (((hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ)) : ℂ) := by
  rw [q3_psi3_pL2_expectation σ x₀ p₀ hbar hσ hh,
    q3_psi3_pL1_expectation σ x₀ p₀ hbar hσ hh]
  have hσ1c : ((σ 1 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 1)
  have hσ2c : ((σ 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 2)
  push_cast
  conv_lhs => ring_nf
  conv_rhs => ring_nf
  field_simp
  ring

/-- ⟨sym_0⟩ = ⟨(p×L)_0⟩ - iħp₀₀ の閉形: iħ の項がちょうど打ち消す -/
theorem q3_psi3_sym0_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x))
      - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
      = ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ) := by
  rw [q3_psi3_pCrossL0_expectation σ x₀ p₀ hbar hσ hh]
  have hσ1c : ((σ 1 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 1)
  have hσ2c : ((σ 2 : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt (hσ 2)
  push_cast
  field_simp
  ring_nf

/-- ⟨sym_0⟩ → (p₀×L₀)_0 (ħ → 0): 対称化された LRL の 0 成分は古典値になぞる -/
theorem q3_psi3_sym0_expectation_tendsto (σ x₀ p₀ : Fin 3 → ℝ) (hσ : ∀ i, 0 < σ i) :
    Tendsto (fun hbar : ℝ =>
        ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ))
      (𝓝 0)
      (𝓝 (((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ)) : ℂ)) := by
  have hcont : Continuous (fun hbar : ℝ =>
      ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
        + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.add (((continuous_pow 2).mul continuous_const).mul continuous_const))
  have h := hcont.tendsto (0 : ℝ)
  simpa using h

/-- 波束上の (p×L)_0 と sym_0 の期待値の組立て: 閉形と ħ → 0 の古典極限 -/
theorem q3_wavepacket3_pCrossL_sym0 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ)
        + Complex.I * (((hbar * p₀ 0 : ℝ)) : ℂ)
        + (((hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ)) : ℂ))
      ∧ (((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x))
      - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
      = ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ))
      ∧ Tendsto (fun h : ℝ =>
        ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + h ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ))
      (𝓝 0)
      (𝓝 (((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ)) : ℂ)) :=
  ⟨q3_psi3_pCrossL0_expectation σ x₀ p₀ hbar hσ hh,
   q3_psi3_sym0_expectation σ x₀ p₀ hbar hσ hh,
   q3_psi3_sym0_expectation_tendsto σ x₀ p₀ hσ⟩

end CFT.Q3
