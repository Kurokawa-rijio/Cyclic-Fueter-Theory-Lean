/-
Q3:水素原子 ― 第38段(波束上の期待値としての古典対応・第7段:
(p×L)_j と sym_j の j = 1, 2 成分のスライス公式)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」のうち、
第37段で sym_0 の 0 成分が閉形と ħ → 0 の古典極限つきで閉じた。
本段は j = 1, 2 成分に向け、(p×L)_j を構成する 4 本のスライス公式
(点ごとの作用素恒等式)を Lean で形式化する。第36段の 2 本の巡回置換。

  pOpC₂(L₀ψ₃) = −ħ²·[(x₁·(−1/(2σ₂²)) − g₁) + (x₁g₂ − x₂g₁)g₂]·ψ₃
  pOpC₀(L₂ψ₃) = −ħ²·[(g₁ − x₁·(−1/(2σ₀²))) + (x₀g₁ − x₁g₀)g₀]·ψ₃
  pOpC₀(L₁ψ₃) = −ħ²·[(x₂·(−1/(2σ₀²)) − g₂) + (x₂g₀ − x₀g₂)g₀]·ψ₃
  pOpC₁(L₀ψ₃) = −ħ²·[(g₂ − x₂·(−1/(2σ₁²))) + (x₁g₂ − x₂g₁)g₁]·ψ₃

ここで L_b = x_{b+1}∂_{b+2} − x_{b+2}∂_{b+1} (添字は mod 3)、
g_j = −(x_j−x₀ⱼ)/(2σⱼ²) + i p₀ⱼ/ħ、g_j' = −1/(2σⱼ²)。

sympy による照合(2026-11-30): 4 本のスライス公式の記号的な一致と、
1 次元モーメント(⟨g⟩・⟨g²⟩・⟨xg⟩・⟨x⟩・⟨1⟩、第36段)による
閉形の導出、および具体例 σ = (1,2,1)・x₀ = (1,−1,2)・p₀ = (1/2,1,2)・
ħ = 1 での Gauss–Hermite 求積による数値確認(/tmp/q3_38_sympy.py)。
得られる閉形(次段の組立てで使う予定):

  ⟨(p×L)_1⟩ = (p₀×L₀)_1 + iħp₀₁ + ħ²x₀₁(1/(4σ₂²) + 1/(4σ₀²))
  ⟨(p×L)_2⟩ = (p₀×L₀)_2 + iħp₀₂ + ħ²x₀₂(1/(4σ₀²) + 1/(4σ₁²))
  ⟨sym_1⟩    = (p₀×L₀)_1 + ħ²x₀₁(1/(4σ₂²) + 1/(4σ₀²))
  ⟨sym_2⟩    = (p₀×L₀)_2 + ħ²x₀₂(1/(4σ₀²) + 1/(4σ₁²))
  (p₀×L₀)_1 = x₀₁(p₀₂² + p₀₀²) − p₀₁(x₀₂p₀₂ + x₀₀p₀₀)
  (p₀×L₀)_2 = x₀₂(p₀₀² + p₀₁²) − p₀₂(x₀₀p₀₀ + x₀₁p₀₁)
  (数値例: ⟨(p×L)_1⟩ = −9.25 + i、⟨(p×L)_2⟩ = 4.125 + 2i、
   ⟨sym_1⟩ = −9.25、⟨sym_2⟩ = 4.125、古典値 −8.75・3.5)
  すなわち iħ の項は対称化でちょうど打ち消す見込み。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): ⟨p₂L₀⟩・⟨p₀L₂⟩・⟨p₀L₁⟩・
⟨p₁L₀⟩ の 3 次元積分の組立て(1 次元項補題 16 個)と ⟨(p×L)_1⟩・
⟨(p×L)_2⟩・⟨sym_1⟩・⟨sym_2⟩ の閉形および ħ → 0 の古典極限、
⟨r̂⟩ の評価(erf を含むため別途扱う)、⟨A'⟩ 全体の組立て、
作用素ノルムでの一様な極限。
-/
import CFT.Quantum.Q3WavePacketPLExpectation

open Real

namespace CFT.Q3

/-! ### 第38段: (p × L)_j の j = 1, 2 成分のスライス公式 -/

set_option maxHeartbeats 800000 in
/-- p₂L₀ のスライス公式: pOpC₂(L₀ψ₃) = −ħ²·[(x₁·(−1/(2σ₂²)) − g₁) + (x₁g₂ − x₂g₁)g₂]·ψ₃ -/
theorem q3_psi3_pOpC2_LGenC0 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
        ((((x 1 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ)
          - q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))
          + (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
            - ((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))
            * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2))
        * q3Psi3 σ x₀ p₀ hbar x := by
  have hd2 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 2 (Function.update x 2 t)
      = q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 2 (Function.update x 2 t)).deriv
    rw [Function.update_self] at h
    have hfun : (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update (Function.update x 2 t) 2 s))
        = fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x 2 s) := by
      funext s
      rw [Function.update_idem]
    rw [hfun] at h
    exact h
  have hd1 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 1 (Function.update x 2 t)
      = q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 1 (Function.update x 2 t)).deriv
    have h1 : (Function.update x 2 t) 1 = x 1 := by
      rw [Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
    rw [h1] at h
    exact h
  have hFeq : (fun t => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 2 t))
      = fun t => -Complex.I * (hbar : ℂ) * (((x 1 : ℝ) : ℂ)
          * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t))
          - ((t : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t))) := by
    funext t
    have h12 : (Function.update x 2 t) 1 = x 1 := by
      rw [Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
    have h22 : (Function.update x 2 t) 2 = t := Function.update_self 2 t x
    simp only [LGenC, radRotGenC, cross3C, Matrix.cons_val_zero, Matrix.head_cons]
    rw [hd2 t, hd1 t, h12, h22]
  have hBder : HasDerivAt (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t))
      (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x) (x 2) :=
    q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 2 x
  have hgder : HasDerivAt (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar)
      (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) (x 2) :=
    q3PsiG_hasDerivAt (σ 2) (x₀ 2) (p₀ 2) hbar (hσ 2) (x 2)
  have hgB : HasDerivAt (fun t => q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t))
      ((((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
        + q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
          * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x)) (x 2) := by
    have h := hgder.mul hBder
    simpa only [Function.update_eq_self] using h
  have htgB : HasDerivAt (fun t => ((t : ℝ) : ℂ)
        * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
          * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t)))
      (1 * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x)
        + ((x 2 : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
          * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x))) (x 2) := by
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 (x 2) :=
      (hasDerivAt_id (x 2)).ofReal_comp
    have h := hid.mul (hBder.const_mul (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)))
    simpa only [Function.update_eq_self] using h
  have hF : HasDerivAt (fun t => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 2 t))
      (-Complex.I * (hbar : ℂ) * ((((x 1 : ℝ) : ℂ)
          * ((((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
            + q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
              * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x)))
          - (1 * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x)
            + ((x 2 : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
              * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x))))) (x 2) := by
    rw [hFeq]
    exact ((hgB.const_mul ((x 1 : ℝ) : ℂ)).sub htgB).const_mul (-Complex.I * (hbar : ℂ))
  have hII : (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ)) = -((hbar : ℂ)) ^ 2 := by
    rw [show (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ))
        = (Complex.I * Complex.I) * ((hbar : ℂ) * (hbar : ℂ)) from by ring,
      Complex.I_mul_I]
    ring
  show -Complex.I * (hbar : ℂ) * deriv (fun t => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar)
      (Function.update x 2 t)) (x 2) = _
  rw [hF.deriv, ← mul_assoc, hII]
  ring

set_option maxHeartbeats 800000 in
/-- p₀L₂ のスライス公式: pOpC₀(L₂ψ₃) = −ħ²·[(g₁ − x₁·(−1/(2σ₀²))) + (x₀g₁ − x₁g₀)g₀]·ψ₃ -/
theorem q3_psi3_pOpC0_LGenC2 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
        ((q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
          - ((x 1 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ))
          + (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
            - ((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))
            * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))
        * q3Psi3 σ x₀ p₀ hbar x := by
  have hd1 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 1 (Function.update x 0 t)
      = q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 1 (Function.update x 0 t)).deriv
    have h1 : (Function.update x 0 t) 1 = x 1 := by
      rw [Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
    rw [h1] at h
    exact h
  have hd0 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 0 (Function.update x 0 t)
      = q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 0 (Function.update x 0 t)).deriv
    rw [Function.update_self] at h
    have hfun : (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update (Function.update x 0 t) 0 s))
        = fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x 0 s) := by
      funext s
      rw [Function.update_idem]
    rw [hfun] at h
    exact h
  have hFeq : (fun t => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 0 t))
      = fun t => -Complex.I * (hbar : ℂ) * (((t : ℝ) : ℂ)
          * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))
          - ((x 1 : ℝ) : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))) := by
    funext t
    have h01 : (Function.update x 0 t) 1 = x 1 := by
      rw [Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
    have h00 : (Function.update x 0 t) 0 = t := Function.update_self 0 t x
    simp only [LGenC, radRotGenC, cross3C, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hd1 t, hd0 t, h01, h00]
  have hBder : HasDerivAt (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))
      (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x) (x 0) :=
    q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 0 x
  have hgder : HasDerivAt (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar)
      (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) (x 0) :=
    q3PsiG_hasDerivAt (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) (x 0)
  have hgB : HasDerivAt (fun t => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))
      ((((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
        + q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)) (x 0) := by
    have h := hgder.mul hBder
    simpa only [Function.update_eq_self] using h
  have htgB : HasDerivAt (fun t => ((t : ℝ) : ℂ)
        * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
          * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t)))
      (1 * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x)
        + ((x 0 : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
          * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x))) (x 0) := by
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 (x 0) :=
      (hasDerivAt_id (x 0)).ofReal_comp
    have h := hid.mul (hBder.const_mul (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)))
    simpa only [Function.update_eq_self] using h
  have hF : HasDerivAt (fun t => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 0 t))
      (-Complex.I * (hbar : ℂ) * ((1 * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
            * q3Psi3 σ x₀ p₀ hbar x)
            + ((x 0 : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
              * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)))
          - (((x 1 : ℝ) : ℂ)
            * ((((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
              + q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
                * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x))))) (x 0) := by
    rw [hFeq]
    exact ((htgB.sub (hgB.const_mul ((x 1 : ℝ) : ℂ))).const_mul (-Complex.I * (hbar : ℂ)))
  have hII : (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ)) = -((hbar : ℂ)) ^ 2 := by
    rw [show (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ))
        = (Complex.I * Complex.I) * ((hbar : ℂ) * (hbar : ℂ)) from by ring,
      Complex.I_mul_I]
    ring
  show -Complex.I * (hbar : ℂ) * deriv (fun t => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar)
      (Function.update x 0 t)) (x 0) = _
  rw [hF.deriv, ← mul_assoc, hII]
  ring

set_option maxHeartbeats 800000 in
/-- p₀L₁ のスライス公式: pOpC₀(L₁ψ₃) = −ħ²·[(x₂·(−1/(2σ₀²)) − g₂) + (x₂g₀ − x₀g₂)g₀]·ψ₃ -/
theorem q3_psi3_pOpC0_LGenC1 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
        ((((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ)
          - q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2))
          + (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
            - ((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2))
            * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))
        * q3Psi3 σ x₀ p₀ hbar x := by
  have hd0 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 0 (Function.update x 0 t)
      = q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 0 (Function.update x 0 t)).deriv
    rw [Function.update_self] at h
    have hfun : (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update (Function.update x 0 t) 0 s))
        = fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x 0 s) := by
      funext s
      rw [Function.update_idem]
    rw [hfun] at h
    exact h
  have hd2 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 2 (Function.update x 0 t)
      = q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 2 (Function.update x 0 t)).deriv
    have h2 : (Function.update x 0 t) 2 = x 2 := by
      rw [Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    rw [h2] at h
    exact h
  have hFeq : (fun t => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 0 t))
      = fun t => -Complex.I * (hbar : ℂ) * (((x 2 : ℝ) : ℂ)
          * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))
          - ((t : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))) := by
    funext t
    have h02 : (Function.update x 0 t) 2 = x 2 := by
      rw [Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    have h00 : (Function.update x 0 t) 0 = t := Function.update_self 0 t x
    simp only [LGenC, radRotGenC, cross3C, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hd0 t, hd2 t, h02, h00]
  have hBder : HasDerivAt (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))
      (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x) (x 0) :=
    q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 0 x
  have hgder : HasDerivAt (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar)
      (((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) (x 0) :=
    q3PsiG_hasDerivAt (σ 0) (x₀ 0) (p₀ 0) hbar (hσ 0) (x 0)
  have hgB : HasDerivAt (fun t => q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t))
      ((((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
        + q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)) (x 0) := by
    have h := hgder.mul hBder
    simpa only [Function.update_eq_self] using h
  have htgB : HasDerivAt (fun t => ((t : ℝ) : ℂ)
        * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
          * q3Psi3 σ x₀ p₀ hbar (Function.update x 0 t)))
      (1 * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x)
        + ((x 0 : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
          * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x))) (x 0) := by
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 (x 0) :=
      (hasDerivAt_id (x 0)).ofReal_comp
    have h := hid.mul (hBder.const_mul (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)))
    simpa only [Function.update_eq_self] using h
  have hF : HasDerivAt (fun t => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 0 t))
      (-Complex.I * (hbar : ℂ) * ((((x 2 : ℝ) : ℂ)
          * ((((-1 / (2 * σ 0 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
            + q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
              * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)))
          - (1 * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x)
            + ((x 0 : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
              * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x))))) (x 0) := by
    rw [hFeq]
    exact ((hgB.const_mul ((x 2 : ℝ) : ℂ)).sub htgB).const_mul (-Complex.I * (hbar : ℂ))
  have hII : (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ)) = -((hbar : ℂ)) ^ 2 := by
    rw [show (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ))
        = (Complex.I * Complex.I) * ((hbar : ℂ) * (hbar : ℂ)) from by ring,
      Complex.I_mul_I]
    ring
  show -Complex.I * (hbar : ℂ) * deriv (fun t => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar)
      (Function.update x 0 t)) (x 0) = _
  rw [hF.deriv, ← mul_assoc, hII]
  ring

set_option maxHeartbeats 800000 in
/-- p₁L₀ のスライス公式: pOpC₁(L₀ψ₃) = −ħ²·[(g₂ − x₂·(−1/(2σ₁²))) + (x₁g₂ − x₂g₁)g₁]·ψ₃ -/
theorem q3_psi3_pOpC1_LGenC0 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
        ((q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
          - ((x 2 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ))
          + (((x 1 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
            - ((x 2 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))
            * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))
        * q3Psi3 σ x₀ p₀ hbar x := by
  have hd2 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 2 (Function.update x 1 t)
      = q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 2 (Function.update x 1 t)).deriv
    have h2 : (Function.update x 1 t) 2 = x 2 := by
      rw [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
    rw [h2] at h
    exact h
  have hd1 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 1 (Function.update x 1 t)
      = q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 1 (Function.update x 1 t)).deriv
    rw [Function.update_self] at h
    have hfun : (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update (Function.update x 1 t) 1 s))
        = fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x 1 s) := by
      funext s
      rw [Function.update_idem]
    rw [hfun] at h
    exact h
  have hFeq : (fun t => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 1 t))
      = fun t => -Complex.I * (hbar : ℂ) * (((t : ℝ) : ℂ)
          * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t))
          - ((x 2 : ℝ) : ℂ) * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t))) := by
    funext t
    have h12 : (Function.update x 1 t) 2 = x 2 := by
      rw [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
    have h11 : (Function.update x 1 t) 1 = t := Function.update_self 1 t x
    simp only [LGenC, radRotGenC, cross3C, Matrix.cons_val_zero, Matrix.head_cons]
    rw [hd2 t, hd1 t, h12, h11]
  have hBder : HasDerivAt (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t))
      (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x) (x 1) :=
    q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 1 x
  have hgder : HasDerivAt (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar)
      (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) (x 1) :=
    q3PsiG_hasDerivAt (σ 1) (x₀ 1) (p₀ 1) hbar (hσ 1) (x 1)
  have hgB : HasDerivAt (fun t => q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t))
      ((((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
        + q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
          * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x)) (x 1) := by
    have h := hgder.mul hBder
    simpa only [Function.update_eq_self] using h
  have htgB : HasDerivAt (fun t => ((t : ℝ) : ℂ)
        * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
          * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t)))
      (1 * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x)
        + ((x 1 : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
          * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x))) (x 1) := by
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 (x 1) :=
      (hasDerivAt_id (x 1)).ofReal_comp
    have h := hid.mul (hBder.const_mul (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)))
    simpa only [Function.update_eq_self] using h
  have hF : HasDerivAt (fun t => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 1 t))
      (-Complex.I * (hbar : ℂ) * ((1 * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
            * q3Psi3 σ x₀ p₀ hbar x)
            + ((x 1 : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
              * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x)))
          - (((x 2 : ℝ) : ℂ)
            * ((((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
              + q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
                * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x))))) (x 1) := by
    rw [hFeq]
    exact ((htgB.sub (hgB.const_mul ((x 2 : ℝ) : ℂ))).const_mul (-Complex.I * (hbar : ℂ)))
  have hII : (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ)) = -((hbar : ℂ)) ^ 2 := by
    rw [show (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ))
        = (Complex.I * Complex.I) * ((hbar : ℂ) * (hbar : ℂ)) from by ring,
      Complex.I_mul_I]
    ring
  show -Complex.I * (hbar : ℂ) * deriv (fun t => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar)
      (Function.update x 1 t)) (x 1) = _
  rw [hF.deriv, ← mul_assoc, hII]
  ring

end CFT.Q3
