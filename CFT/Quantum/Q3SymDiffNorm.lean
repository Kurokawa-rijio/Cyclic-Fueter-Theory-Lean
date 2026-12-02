/-
Q3:水素原子 ― 第52段(波束上の期待値としての古典対応・第19段:
作用素ノルムでの一様な極限・第1段 ― 作用素差の同定と波束への
L² ノルムの閉形・一様評価)

命題帳 Q3 の残りだった「作用素ノルムでの一様な極限」の第1段。
symC は定義 (第28段・Q3LSymCommutator) により
  symC_j = (p × L)_j - iħ p_j
である。すなわち作用素差は
  symC_j - (p × L)_j = -iħ p_j
で、ε 縮約 Σ_{k,l} ε_{jkl}ε_{lkn} = -2δ_{jn} と
[L_l, p_k] = iħ ε_{lkn} p_n ([x_m, p_k] = iħδ_{mk} から) を
組み立てたものに一致する (sympy による照合 /tmp/q3_52_sympy.py:
ε 縮約は全ての j, n で確認)。
波束 ψ₃ への作用は点ごとに
  (symC_j - (p × L)_j) ψ₃ = -ħ² g_j ψ₃
(g_j = ψ'/ψ) となり、その L² ノルムの二乗は
  ‖(symC_j - (p × L)_j) ψ₃‖₂² = ħ² (p₀ⱼ² + ħ²/(4σⱼ²))
と閉じる (核は ∫|g_j|²|ψ_j|² = 1/(4σⱼ²) + p₀ⱼ²/ħ²)。
ここから波束族上の一様評価
  |p₀ⱼ| ≤ P, σⱼ ≥ σmin > 0, |ħ| ≤ 1 なら
  ‖(symC_j - (p × L)_j) ψ₃‖₂² ≤ ħ² (P² + 1/(4σmin²))
が従い、特に固定した波束族の上で ħ → 0 (ħ ≠ 0) で
ノルムは 0 へ収束する。

注意: 文字通りの作用素ノルム ‖symC_j - (p × L)_j‖ は、
差が非有界作用素 -iħ p_j であるため L² 上では ∞ であり、
作用素ノルムでの収束は成り立たない (診断として記録)。
成り立つ一様な極限は、波束族の上での評価である。
本段ではその一様評価を Lean に載せる。作用素ノルムの
非有界性そのものの形式化は残りとする。

数値照合 (mpmath, /tmp/q3_52_sympy.py): (σ, x₀, p₀, ħ) =
(1,1,0.5,1), (2,-1,1,1), (1,2,2,1), (0.7,0.3,1.5,0.4),
(3,0,-2,2) で ∫|g|²|ψ|² = 1/(4σ²) + p₀²/ħ² を確認
(差 ~1e-30 以下、広いガウスでは数値積分の誤差 ~1e-15)。
フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3SymCOperatorId
import CFT.Quantum.Q3WavePacket3DSecondMoments

open Real
open MeasureTheory
open Filter
open scoped Topology

namespace CFT.Q3

/-- 作用素差の同定: symC_j - (p × L)_j = -iħ p_j (定義より). -/
theorem q3_symC_sub_pCrossLC (hbar : ℂ) (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ)
    (x : Fin 3 → ℝ) :
    symC hbar j f x - pCrossLC hbar j f x
      = -Complex.I * hbar * pOpC hbar j f x := by
  simp only [symC]
  ring

/-- 波束への点ごとの作用: (symC_j - (p × L)_j) ψ₃ = -ħ² g_j ψ₃. -/
theorem q3_symC_sub_pCrossLC_psi3 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (j : Fin 3) (x : Fin 3 → ℝ) :
    symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
        - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
      = -((hbar : ℂ)) ^ 2 * q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j)
        * q3Psi3 σ x₀ p₀ hbar x := by
  rw [q3_symC_sub_pCrossLC, q3_psi3_pOpC σ x₀ p₀ hbar hσ j x]
  ring_nf
  rw [pow_two, Complex.I_mul_I]
  ring

/-- 1次元の核: ∫ |g|²|ψ|² = 1/(4σ²) + p₀²/ħ². -/
theorem q3_symC_diff_normSq_1d (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ t : ℝ, Complex.normSq (q3PsiG σ x₀ p₀ hbar t)
        * Complex.normSq (q3Psi σ x₀ p₀ hbar t)
      = 1 / (4 * σ ^ 2) + p₀ ^ 2 / hbar ^ 2 := by
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have haux : ∀ a b : ℝ, Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) = a ^ 2 + b ^ 2 := by
    intro a b
    simp [Complex.normSq_apply]
    ring
  have hnorm : ∀ t : ℝ, Complex.normSq (q3PsiG σ x₀ p₀ hbar t)
      = (t - x₀) ^ 2 / (2 * σ ^ 2) ^ 2 + (p₀ / hbar) ^ 2 := by
    intro t
    simp only [q3PsiG, haux]
    field_simp
    ring
  have hfun : (fun t : ℝ => Complex.normSq (q3PsiG σ x₀ p₀ hbar t)
        * Complex.normSq (q3Psi σ x₀ p₀ hbar t))
      = fun t => (1 / (2 * σ ^ 2) ^ 2)
          * ((t - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar t))
        + (p₀ / hbar) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar t) := by
    funext t
    rw [hnorm t]
    ring
  have hInt1 : Integrable (fun t : ℝ => (1 / (2 * σ ^ 2) ^ 2)
      * ((t - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar t))) :=
    (q3_density_sq_integrable σ x₀ p₀ hbar hσ).const_mul _
  have hInt2 : Integrable (fun t : ℝ => (p₀ / hbar) ^ 2
      * Complex.normSq (q3Psi σ x₀ p₀ hbar t)) :=
    (q3_density_integrable σ x₀ p₀ hbar hσ).const_mul _
  have hsmul1 : (∫ t : ℝ, (1 / (2 * σ ^ 2) ^ 2)
        * ((t - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar t)))
      = (1 / (2 * σ ^ 2) ^ 2)
        * ∫ t : ℝ, (t - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar t) := by
    have h := MeasureTheory.integral_smul (μ := volume) (1 / (2 * σ ^ 2) ^ 2 : ℝ)
      (fun t : ℝ => (t - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar t))
    simpa only [smul_eq_mul] using h
  have hsmul2 : (∫ t : ℝ, (p₀ / hbar) ^ 2
        * Complex.normSq (q3Psi σ x₀ p₀ hbar t))
      = (p₀ / hbar) ^ 2 * ∫ t : ℝ, Complex.normSq (q3Psi σ x₀ p₀ hbar t) := by
    have h := MeasureTheory.integral_smul (μ := volume) ((p₀ / hbar) ^ 2 : ℝ)
      (fun t : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar t))
    simpa only [smul_eq_mul] using h
  rw [hfun, MeasureTheory.integral_add hInt1 hInt2, hsmul1, hsmul2,
    q3_density_second_moment σ x₀ p₀ hbar hσ, q3_psi_normalized σ x₀ p₀ hbar hσ]
  field_simp
  ring

/-- 主定理: ‖(symC_j - (p × L)_j) ψ₃‖₂² = ħ² (p₀ⱼ² + ħ²/(4σⱼ²)). -/
theorem q3_symC_diff_normSq (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      = hbar ^ 2 * (p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2)) := by
  have hσj : σ j ≠ 0 := ne_of_gt (hσ j)
  have hpoint : ∀ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      = (hbar ^ 4) * (Complex.normSq (q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j))
        * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x)) := by
    intro x
    rw [q3_symC_sub_pCrossLC_psi3 σ x₀ p₀ hbar hσ j x, pow_two]
    simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal]
    ring
  have hfun : (fun x : Fin 3 → ℝ => Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x))
      = fun x => (hbar ^ 4) * ∏ i, (Function.update
          (fun i t => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) j
          (fun t => Complex.normSq (q3PsiG (σ j) (x₀ j) (p₀ j) hbar t)
            * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))) i (x i) := by
    funext x
    rw [hpoint x, q3_prod_update_apply, q3_psi3_density,
      ← Finset.mul_prod_erase Finset.univ
        (fun i => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)))
        (Finset.mem_univ j)]
    ring
  have hsmul : (∫ x : Fin 3 → ℝ, (hbar ^ 4) * ∏ i, (Function.update
          (fun i t => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) j
          (fun t => Complex.normSq (q3PsiG (σ j) (x₀ j) (p₀ j) hbar t)
            * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))) i (x i))
      = (hbar ^ 4) * ∫ x : Fin 3 → ℝ, ∏ i, (Function.update
          (fun i t => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) j
          (fun t => Complex.normSq (q3PsiG (σ j) (x₀ j) (p₀ j) hbar t)
            * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))) i (x i) := by
    have h := MeasureTheory.integral_smul (μ := volume) (hbar ^ 4 : ℝ)
      (fun x : Fin 3 → ℝ => ∏ i, (Function.update
          (fun i t => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) j
          (fun t => Complex.normSq (q3PsiG (σ j) (x₀ j) (p₀ j) hbar t)
            * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))) i (x i))
    simpa only [smul_eq_mul] using h
  have h2 : ∀ i ∈ Finset.univ.erase j,
      (∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) = 1 :=
    fun i _ => q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i)
  rw [hfun, hsmul, q3_integral_prod_update,
    q3_symC_diff_normSq_1d (σ j) (x₀ j) (p₀ j) hbar (hσ j) hh,
    Finset.prod_eq_one h2, mul_one]
  field_simp
  ring

/-- 波束族上の一様評価: |p₀ⱼ| ≤ P, σⱼ ≥ σmin, |ħ| ≤ 1 なら
‖(symC_j - (p × L)_j) ψ₃‖₂² ≤ ħ² (P² + 1/(4σmin²)). -/
theorem q3_symC_diff_normSq_bound (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) (j : Fin 3) (P σmin : ℝ)
    (hσmin : 0 < σmin) (hp₀ : |p₀ j| ≤ P) (hσj : σmin ≤ σ j)
    (hh1 : |hbar| ≤ 1) :
    ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      ≤ hbar ^ 2 * (P ^ 2 + 1 / (4 * σmin ^ 2)) := by
  have hσmin' : σmin ≠ 0 := ne_of_gt hσmin
  have hσj' : σ j ≠ 0 := ne_of_gt (hσ j)
  have hposmin : (0 : ℝ) < 4 * σmin ^ 2 := by positivity
  have hposj : (0 : ℝ) < 4 * σ j ^ 2 := by positivity
  rw [q3_symC_diff_normSq σ x₀ p₀ hbar hσ hh j]
  have hp2 : p₀ j ^ 2 ≤ P ^ 2 := sq_le_sq' (abs_le.mp hp₀).1 (abs_le.mp hp₀).2
  have hσ2 : 1 / (4 * σ j ^ 2) ≤ 1 / (4 * σmin ^ 2) := by
    apply one_div_le_one_div_of_le hposmin
    have hle : σmin ^ 2 ≤ σ j ^ 2 := pow_le_pow_left₀ (le_of_lt hσmin) hσj 2
    nlinarith [hle]
  have hh2 : hbar ^ 2 / (4 * σ j ^ 2) ≤ 1 / (4 * σmin ^ 2) := by
    have h1 : hbar ^ 2 ≤ 1 := by
      rw [← sq_abs hbar]
      exact pow_le_one₀ (abs_nonneg hbar) hh1
    calc hbar ^ 2 / (4 * σ j ^ 2) ≤ 1 / (4 * σ j ^ 2) :=
          (div_le_div_iff_of_pos_right hposj).mpr h1
      _ ≤ 1 / (4 * σmin ^ 2) := hσ2
  have hnn : (0 : ℝ) ≤ hbar ^ 2 := sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith [hp2, hh2]) hnn

/-- 固定した波束族の上で、ħ → 0 (ħ ≠ 0) で作用素差の L² ノルムは 0 へ. -/
theorem q3_symC_diff_normSq_tendsto (σ x₀ p₀ : Fin 3 → ℝ) (hσ : ∀ i, 0 < σ i)
    (j : Fin 3) :
    Tendsto (fun hbar : ℝ => ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x))
      (𝓝[≠] 0) (𝓝 0) := by
  have heq : (fun hbar : ℝ => hbar ^ 2 * (p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2)))
      =ᶠ[𝓝[≠] 0] (fun hbar : ℝ => ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)) := by
    filter_upwards [self_mem_nhdsWithin] with hbar hne
    have hne' : hbar ≠ 0 := hne
    exact (q3_symC_diff_normSq σ x₀ p₀ hbar hσ hne' j).symm
  have hcont : Tendsto (fun hbar : ℝ => hbar ^ 2 * (p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2)))
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun hbar : ℝ => hbar ^ 2 * (p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2))) := by
      continuity
    have h := hc.tendsto 0
    simpa using h
  exact (tendsto_nhdsWithin_of_tendsto_nhds hcont).congr' heq

end CFT.Q3
