/-
Q3:水素原子 ― 第50段(波束上の期待値としての古典対応・第17段:
sym 側の作用素同定・0 成分)

第41段の ⟨sym⟩ の積分表示は、pOpC・LGenC の組み合わせの差
∫ conj ψ·pOpC₁(LGenC₂ ψ) - ∫ conj ψ·pOpC₂(LGenC₁ ψ) - iħp₀₀
として書かれていたが、作用素 symC j = (p × L)_j - iħ p_j
(第28段・Q3LSymCommutator) そのものの期待値であることは
まだ示されていなかった。本段で 0 成分の同定を Lean に載せる。

  ∫ conj ψ·symC₀ ψ
    = (∫ conj ψ·pOpC₁(LGenC₂ ψ) - ∫ conj ψ·pOpC₂(LGenC₁ ψ)) - iħp₀₀
    = (p₀×L₀)₀ + ħ²x₀₀(1/(4σ₁²) + 1/(4σ₂²))

核は三つ。(i) 点ごとの pOpC の作用 q3_psi3_pOpC:
pOpC_j ψ₃ = -iħ·g_j·ψ₃ (g = ψ'/ψ)。(ii) ⟨p₀⟩ = p₀₀
(q3_psi3_p0: 可積分性と値。1 次元の ⟨g⟩ = i p₀/ħ からの
Fubini)。(iii) pL 積分の可積分性 q3_psi3_pL2_integrable・
q3_psi3_pL1_integrable: 第37・39段の 4 項(termA〜D・termE〜H)
の可積分性からの integral_sub の配管。symC の定義の展開と
integral_sub・integral_smul で同定が閉じる。

mpmath による照合(/tmp/q3_50_sympy.py): ⟨p⟩ = p₀ を 4 点で確認
(差 ~1e-35)。sym_0 の閉形は第36段のパラメータで 3.8125 と一致。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): sym 側の作用素同定の 1・2 成分
(⟨p₁⟩・⟨p₂⟩ と pL 積分 (2,0)・(0,2)・(0,1)・(1,0) の可積分性が
要る)、ベクトル形への組立て、作用素ノルムでの一様な極限。
異方的な場合の ⟨r̂⟩ は初等閉形を持たないため等方的な場合が先。
-/
import CFT.Quantum.Q3WavePacketPLAssembly
import CFT.Quantum.Q3LSymCommutator

open Real
open MeasureTheory
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### pOpC の波束への点ごとの作用 -/

/-- pOpC_j ψ₃ = -iħ·g_j·ψ₃ (点ごと). -/
theorem q3_psi3_pOpC (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
      = -Complex.I * (hbar : ℂ) * q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j)
        * q3Psi3 σ x₀ p₀ hbar x := by
  show -Complex.I * (hbar : ℂ) *
      deriv (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x j t)) (x j) = _
  rw [(q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ j x).deriv]
  simp only [q3PsiG]
  ring

/-! ### ⟨p₀⟩ = p₀₀: 可積分性と値 -/

/-- ⟨p₀⟩ の可積分性と値: ∫ conj ψ·pOpC₀ ψ = p₀₀. -/
theorem q3_psi3_p0 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x)
      ∧ (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x) = ((p₀ 0 : ℝ) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x
      = -Complex.I * (hbar : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
        ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    intro x
    rw [q3_psi3_pOpC σ x₀ p₀ hbar hσ 0 x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x)
      = fun x => (-Complex.I * (hbar : ℂ)) *
        ((q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
          * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
          * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
    funext x
    rw [hpoint x, q3_psi3_density, Complex.ofReal_prod, Fin.prod_univ_three]
    ring
  have hInt : MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x) := by
    rw [hfun]
    exact (q3_integrable_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
      (q3_psi_g_density_integrable (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0))
      (q3_psi_density_integrable_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1))
      (q3_psi_density_integrable_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2))).const_mul _
  have hval : (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x) = ((p₀ 0 : ℝ) : ℂ) := by
    have e := q3_integral_three
      (fun t : ℝ => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t *
        ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar t) : ℝ) : ℂ))
      (fun t : ℝ => ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar t) : ℝ) : ℂ))
    have hsmul : (∫ x : Fin 3 → ℝ, (-Complex.I * (hbar : ℂ)) *
          ((q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
            * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
            * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)))
        = (-Complex.I * (hbar : ℂ)) * ∫ x : Fin 3 → ℝ,
          ((q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
            * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
            * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-Complex.I * (hbar : ℂ))
        (fun x : Fin 3 → ℝ =>
          ((q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
            ((Complex.normSq (q3Psi (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) : ℝ) : ℂ))
            * ((Complex.normSq (q3Psi (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)) : ℝ) : ℂ)
            * ((Complex.normSq (q3Psi (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) : ℝ) : ℂ)))
    rw [hfun, hsmul, e,
      q3_psi_g_expectation (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) hh,
      q3_psi_density_expectation_complex (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1),
      q3_psi_density_expectation_complex (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2)]
    have hhc : ((hbar : ℂ)) ≠ 0 := by exact_mod_cast hh
    push_cast
    conv_lhs => ring_nf
    conv_rhs => ring_nf
    simp only [Complex.I_sq]
    field_simp
  exact ⟨hInt, hval⟩

/-! ### pL 積分の可積分性 (0 成分に要る 2 組) -/

/-- ⟨p₁L₂⟩ の被積分関数の可積分性 (4 項の和). -/
theorem q3_psi3_pL2_integrable (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x) := by
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
        ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + ((-q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)) *
            ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) ^ 2) *
              ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + (-(((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
                q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))) *
                ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_pOpC_LGenC_2 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  rw [hfun]
  exact ((q3_psi3_pL2_termA σ x₀ p₀ hbar hσ hh).1.add
    ((q3_psi3_pL2_termB σ x₀ p₀ hbar hσ hh).1.add
      ((q3_psi3_pL2_termC σ x₀ p₀ hbar hσ hh).1.add
        (q3_psi3_pL2_termD σ x₀ p₀ hbar hσ hh).1))).const_mul _

/-- ⟨p₂L₁⟩ の被積分関数の可積分性 (4 項の和). -/
theorem q3_psi3_pL1_integrable (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x) := by
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = fun x => -((hbar : ℂ)) ^ 2 *
        (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + ((-(((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))) *
            ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
            + ((((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) *
              q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)) *
              ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)
              + (-(((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) ^ 2)) *
                ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)))) := by
    funext x
    rw [q3_psi3_pOpC_LGenC_1 σ x₀ p₀ hbar hσ x]
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [← hconj]
    ring
  rw [hfun]
  exact ((q3_psi3_pL1_termE σ x₀ p₀ hbar hσ hh).1.add
    ((q3_psi3_pL1_termF σ x₀ p₀ hbar hσ hh).1.add
      ((q3_psi3_pL1_termG σ x₀ p₀ hbar hσ hh).1.add
        (q3_psi3_pL1_termH σ x₀ p₀ hbar hσ hh).1))).const_mul _

/-! ### symC₀ の期待値の同定 -/

/-- symC₀ の期待値 = 第41段の sym 積分表示 (0 成分). -/
theorem q3_psi3_symC0_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x
      = ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ) := by
  have hInt12 := q3_psi3_pL2_integrable σ x₀ p₀ hbar hσ hh
  have hInt21 := q3_psi3_pL1_integrable σ x₀ p₀ hbar hσ hh
  have hIntP := (q3_psi3_p0 σ x₀ p₀ hbar hσ hh).1
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x
      = (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x) := by
    intro x
    simp only [symC, pCrossLC, pCrossLC0, Matrix.cons_val_zero, Matrix.head_cons]
    ring
  have hsmul : (∫ x : Fin 3 → ℝ, Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x))
      = Complex.I * (hbar : ℂ) * ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul (Complex.I * (hbar : ℂ))
      (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have e1 : (∫ x : Fin 3 → ℝ, (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x))
      = (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - ∫ x : Fin 3 → ℝ, Complex.I * (hbar : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x) :=
    MeasureTheory.integral_sub (hInt12.sub hInt21) (hIntP.const_mul _)
  have e2 : (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
        - starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
      = (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x) :=
    MeasureTheory.integral_sub hInt12 hInt21
  rw [e1, e2, hsmul, (q3_psi3_p0 σ x₀ p₀ hbar hσ hh).2]

/-- symC₀ の期待値の閉形: 作用素 symC の 0 成分は古典値に ħ² 補正つきでなぞる. -/
theorem q3_psi3_symC0_closed (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        symC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x
      = ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
          + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ) := by
  rw [q3_psi3_symC0_expectation σ x₀ p₀ hbar hσ hh,
    q3_psi3_sym0_expectation σ x₀ p₀ hbar hσ hh]

end CFT.Q3
