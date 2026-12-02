/-
Q3:水素原子 ― 第51段(波束上の期待値としての古典対応・第18段:
sym 側の作用素同定・1・2 成分とベクトル形)

第50段で symC₀ の期待値の同定が閉じた。本段で残りの 1・2 成分
を同定し、ベクトル形に組み立てる。

  ∫ conj ψ·symC₁ ψ
    = (∫ conj ψ·pOpC₂(LGenC₀ ψ) - ∫ conj ψ·pOpC₀(LGenC₂ ψ)) - iħp₀₁
    = (p₀×L₀)₁ + ħ²x₀₁(1/(4σ₂²) + 1/(4σ₀²))
  ∫ conj ψ·symC₂ ψ
    = (∫ conj ψ·pOpC₀(LGenC₁ ψ) - ∫ conj ψ·pOpC₁(LGenC₀ ψ)) - iħp₀₂
    = (p₀×L₀)₂ + ħ²x₀₂(1/(4σ₀²) + 1/(4σ₁²))

核は第50段と同じ三つ。(i) 点ごとの pOpC の作用 q3_psi3_pOpC
(第50段)。(ii) ⟨p₁⟩ = p₀₁・⟨p₂⟩ = p₀₂ (q3_psi3_p1・
q3_psi3_p2: 第50段の q3_psi3_p0 の添字の置き換え)。(iii) pL 積分
の可積分性: (2,0)・(0,2) は第39段の 4 項(termA〜D・termE〜H)、
(0,1)・(1,0) は第40段の 4 項(termA〜D・termE〜H)からの
integral_sub の配管。symC の定義の展開と integral_sub・
integral_smul で同定が閉じる。ベクトル形 q3_psi3_symC_vector
は 3 成分の閉形を Fin 3 → ℂ のベクトルとしてまとめる。

sympy/mpmath による照合(/tmp/q3_51_sympy.py): (p₀×L₀)_1・(p₀×L₀)_2
の閉形は記号差 0。sym_1 は第39段のパラメータで -9.25 と一致。
sym_2 は 4.125 (p0L1 - p1L0 の組み立てとも一致)。⟨p⟩ = p₀ を
4 点で確認(差 ~1e-35)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): 作用素ノルムでの一様な極限。
異方的な場合の ⟨r̂⟩ は初等閉形を持たないため等方的な場合が先。
-/
import CFT.Quantum.Q3SymCOperatorId
import CFT.Quantum.Q3WavePacketPLAssembly12
import CFT.Quantum.Q3WavePacketPLAssembly2

open Real
open MeasureTheory
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### ⟨p₁⟩ = p₀₁: 可積分性と値 -/

/-- ⟨p₁⟩ の可積分性と値: ∫ conj ψ·pOpC₁ ψ = p₀₁. -/
theorem q3_psi3_p1 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x)
      ∧ (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x) = ((p₀ 1 : ℝ) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x
      = -Complex.I * (hbar : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
        ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    intro x
    rw [q3_psi3_pOpC σ x₀ p₀ hbar hσ 1 x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x)
      = fun x => (-Complex.I * (hbar : ℂ)) *
        (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
          * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
            ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ))
          * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [hpoint x, q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x) := by
    rw [hfun]
    exact (q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_g_density_integrable (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))).const_mul _
  have hval : (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x) = ((p₀ 1 : ℝ) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t *
        ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    have hsmul : (∫ x : Fin 3 → ℝ, (-Complex.I * (hbar : ℂ)) *
          (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
            * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
              ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ))
            * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)))
        = (-Complex.I * (hbar : ℂ)) * ∫ x : Fin 3 → ℝ,
          (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
            * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
              ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ))
            * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-Complex.I * (hbar : ℂ))
        (fun x : Fin 3 → ℝ =>
          (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
            * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
              ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ))
            * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)))
    rw [hfun, hsmul, e,
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0),
      q3_psi_g_expectation (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1) hh,
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)]
    have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
    push_cast
    conv_lhs => ring_nf
    conv_rhs => ring_nf
    simp only [Complex.I_sq]
    field_simp
  exact ⟨hInt, hval⟩

/-! ### ⟨p₂⟩ = p₀₂: 可積分性と値 -/

/-- ⟨p₂⟩ の可積分性と値: ∫ conj ψ·pOpC₂ ψ = p₀₂. -/
theorem q3_psi3_p2 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x)
      ∧ (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x) = ((p₀ 2 : ℝ) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x
      = -Complex.I * (hbar : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
        ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    intro x
    rw [q3_psi3_pOpC σ x₀ p₀ hbar hσ 2 x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x)
      = fun x => (-Complex.I * (hbar : ℂ)) *
        (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
          * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
          * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
            ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))) := by
    funext x
    rw [hpoint x, q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x) := by
    rw [hfun]
    exact (q3_integrable_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_density_integrable_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_g_density_integrable (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))).const_mul _
  have hval : (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x) = ((p₀ 2 : ℝ) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t *
        ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    have hsmul : (∫ x : Fin 3 → ℝ, (-Complex.I * (hbar : ℂ)) *
          (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
            * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
            * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
              ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))))
        = (-Complex.I * (hbar : ℂ)) * ∫ x : Fin 3 → ℝ,
          (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
            * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
            * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
              ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-Complex.I * (hbar : ℂ))
        (fun x : Fin 3 → ℝ =>
          (((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ)
            * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
            * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
              ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ))))
    rw [hfun, hsmul, e,
      q3_psi_density_expectation_complex (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0),
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1),
      q3_psi_g_expectation (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) hh]
    have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
    push_cast
    conv_lhs => ring_nf
    conv_rhs => ring_nf
    simp only [Complex.I_sq]
    field_simp
  exact ⟨hInt, hval⟩

/-! ### pL 積分の可積分性 (1 成分に要る 2 組) -/

/-- ⟨p₂L₀⟩ の被積分関数の可積分性 (4 項の和). -/
theorem q3_psi3_p2L0_integrable (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x) := by
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
        ((((x 1 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + ((-q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
            ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2) *
              ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
                q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2))) *
                ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_pOpC2_LGenC0 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  rw [hfun]
  exact ((q3_psi3_p2L0_termA σ x₀ p₀ hbar hσ hh).1.add
    ((q3_psi3_p2L0_termB σ x₀ p₀ hbar hσ hh).1.add
      ((q3_psi3_p2L0_termC σ x₀ p₀ hbar hσ hh).1.add
        (q3_psi3_p2L0_termD σ x₀ p₀ hbar hσ hh).1))).const_mul _

/-- ⟨p₀L₂⟩ の被積分関数の可積分性 (4 項の和). -/
theorem q3_psi3_p0L2_integrable (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x) := by
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
        (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + ((-(((x 1 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ))) *
            ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) *
              q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
              ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2)) *
                ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_pOpC0_LGenC2 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  rw [hfun]
  exact ((q3_psi3_p0L2_termE σ x₀ p₀ hbar hσ hh).1.add
    ((q3_psi3_p0L2_termF σ x₀ p₀ hbar hσ hh).1.add
      ((q3_psi3_p0L2_termG σ x₀ p₀ hbar hσ hh).1.add
        (q3_psi3_p0L2_termH σ x₀ p₀ hbar hσ hh).1))).const_mul _

/-! ### pL 積分の可積分性 (2 成分に要る 2 組) -/

/-- ⟨p₀L₁⟩ の被積分関数の可積分性 (4 項の和). -/
theorem q3_psi3_p0L1_integrable (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x) := by
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
        ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + ((-q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
            ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) ^ 2) *
              ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
                q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))) *
                ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_pOpC0_LGenC1 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  rw [hfun]
  exact ((q3_psi3_p0L1_termA σ x₀ p₀ hbar hσ hh).1.add
    ((q3_psi3_p0L1_termB σ x₀ p₀ hbar hσ hh).1.add
      ((q3_psi3_p0L1_termC σ x₀ p₀ hbar hσ hh).1.add
        (q3_psi3_p0L1_termD σ x₀ p₀ hbar hσ hh).1))).const_mul _

/-- ⟨p₁L₀⟩ の被積分関数の可積分性 (4 項の和). -/
theorem q3_psi3_p1L0_integrable (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x) := by
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
        (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + ((-(((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))) *
            ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) *
              q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) *
              ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + (-(((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2)) *
                ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_pOpC1_LGenC0 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  rw [hfun]
  exact ((q3_psi3_p1L0_termE σ x₀ p₀ hbar hσ hh).1.add
    ((q3_psi3_p1L0_termF σ x₀ p₀ hbar hσ hh).1.add
      ((q3_psi3_p1L0_termG σ x₀ p₀ hbar hσ hh).1.add
        (q3_psi3_p1L0_termH σ x₀ p₀ hbar hσ hh).1))).const_mul _

/-! ### symC₁ の期待値の同定 -/

/-- symC₁ の期待値 = 第41段の sym 積分表示 (1 成分). -/
theorem q3_psi3_symC1_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x
      = ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ) := by
  have hInt12 := q3_psi3_p2L0_integrable σ x₀ p₀ hbar hσ hh
  have hInt21 := q3_psi3_p0L2_integrable σ x₀ p₀ hbar hσ hh
  have hIntP := (q3_psi3_p1 σ x₀ p₀ hbar hσ hh).1
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x
      = (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x) := by
    intro x
    simp only [symC, pCrossLC, pCrossLC1, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.cons_val_two]
    ring
  have hsmul : (∫ x : Fin 3 → ℝ, Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x))
      = Complex.I * (hbar : ℂ) * ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (Complex.I * (hbar : ℂ))
      (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have e1 : (∫ x : Fin 3 → ℝ, (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x))
      = (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - ∫ x : Fin 3 → ℝ, Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x) :=
    MeasureTheory.integral_sub (hInt12.sub hInt21) (hIntP.const_mul _)
  have e2 : (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x) :=
    MeasureTheory.integral_sub hInt12 hInt21
  rw [e1, e2, hsmul, (q3_psi3_p1 σ x₀ p₀ hbar hσ hh).2]

/-- symC₁ の期待値の閉形: 作用素 symC の 1 成分は古典値に ħ² 補正つきでなぞる. -/
theorem q3_psi3_symC1_closed (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x
      = ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 1 * (1 / (4 * σ 2 ^ 2) + 1 / (4 * σ 0 ^ 2)) : ℝ) : ℂ) := by
  rw [q3_psi3_symC1_expectation σ x₀ p₀ hbar hσ hh,
    q3_psi3_sym1_expectation σ x₀ p₀ hbar hσ hh]

/-! ### symC₂ の期待値の同定 -/

/-- symC₂ の期待値 = 第41段の sym 積分表示 (2 成分). -/
theorem q3_psi3_symC2_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x
      = ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ) := by
  have hInt12 := q3_psi3_p0L1_integrable σ x₀ p₀ hbar hσ hh
  have hInt21 := q3_psi3_p1L0_integrable σ x₀ p₀ hbar hσ hh
  have hIntP := (q3_psi3_p2 σ x₀ p₀ hbar hσ hh).1
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x
      = (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x) := by
    intro x
    simp only [symC, pCrossLC, pCrossLC2, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.cons_val_two]
    ring
  have hsmul : (∫ x : Fin 3 → ℝ, Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x))
      = Complex.I * (hbar : ℂ) * ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (Complex.I * (hbar : ℂ))
      (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have e1 : (∫ x : Fin 3 → ℝ, (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x))
      = (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - ∫ x : Fin 3 → ℝ, Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x) :=
    MeasureTheory.integral_sub (hInt12.sub hInt21) (hIntP.const_mul _)
  have e2 : (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x) :=
    MeasureTheory.integral_sub hInt12 hInt21
  rw [e1, e2, hsmul, (q3_psi3_p2 σ x₀ p₀ hbar hσ hh).2]

/-- symC₂ の期待値の閉形: 作用素 symC の 2 成分は古典値に ħ² 補正つきでなぞる. -/
theorem q3_psi3_symC2_closed (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x
      = ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
          + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ) := by
  rw [q3_psi3_symC2_expectation σ x₀ p₀ hbar hσ hh,
    q3_psi3_sym2_expectation σ x₀ p₀ hbar hσ hh]

/-! ### symC の期待値のベクトル形 -/

/-- symC の期待値のベクトル形: 3 成分の閉形を Fin 3 → ℂ のベクトルとしてまとめる. -/
theorem q3_psi3_symC_vector (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    (fun j : Fin 3 => ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      = ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
            + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ),
          ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
            + hbar ^ 2 * x₀ 1 * (1 / (4 * σ 2 ^ 2) + 1 / (4 * σ 0 ^ 2)) : ℝ) : ℂ),
          ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
            + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ) ] := by
  funext i
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.tail_cons, Matrix.cons_val_two]
  · exact q3_psi3_symC0_closed σ x₀ p₀ hbar hσ hh
  · exact q3_psi3_symC1_closed σ x₀ p₀ hbar hσ hh
  · exact q3_psi3_symC2_closed σ x₀ p₀ hbar hσ hh

end CFT.Q3
