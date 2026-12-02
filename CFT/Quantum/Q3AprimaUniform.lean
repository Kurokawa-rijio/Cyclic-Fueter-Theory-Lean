/-
Q3:水素原子 ― 第53段(波束上の期待値としての古典対応・第18段:
⟨A'⟩ の ħ → 0 収束の波束族上の一様性・O(ħ²) 上界)

第49段の等方閉形 ⟨A'_j⟩ = (p₀×L₀)_j + ħ²·x₀_j/(2σ²) - mk·(x₀_j/a)·g(a,σ)
から、ħ への依存は ħ²·x₀_j/(2σ²) の項だけである。よって
⟨A'⟩(ħ) と ⟨A'⟩(0) の差は成分ごとにちょうど
ħ²·x₀_j/(2σ²) で、そのノルムは ħ²·|x₀_j|/(2σ²)。
波束族 |x₀_j| ≤ X・σ ≥ σmin > 0 の上では一様に
‖⟨A'⟩(ħ) - ⟨A'⟩(0)‖ ≤ ħ²·X/(2σmin²) = O(ħ²) で、
右辺は ħ → 0 で 0 へ行く。すなわち ⟨A'⟩ の古典極限は
波束族の上で一様である。

第52段の診断とあわせて:文字通りの作用素ノルム
‖symC_j - (p×L)_j‖ は差が非有界作用素 -iħ·p_j であるため
L² 上では ∞ で、作用素ノルムでの収束は成り立たない。
成り立つ一様な極限は本段の波束族の上での評価である。
作用素ノルム非収束そのものの Lean 形式化は未着手で残る。

sympy による照合 (/tmp/q3_53_sympy.py):
差の閉形 ħ²x₀_j/(2σ²) は記号差 0。
ランダムな 5 波束族 × 3 成分で上界を確認。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録):
作用素ノルム非収束の形式化(p_j の非有界性。診断のみ)。
異方的な場合 (σ₀, σ₁, σ₂ が別々) の ⟨r̂⟩ は初等閉形を持たない
(楕円積分的な構造) ため等方的な場合が先。
-/
import CFT.Quantum.Q3AprimaAssembly

open Real
open MeasureTheory
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### ⟨A'⟩ の ħ 依存の差の閉形 -/

/-- 成分ごとの差: ⟨A'_j⟩(ħ) - ⟨A'_j⟩(0) = ħ²·x₀_j/(2σ²) -/
theorem q3_aprima_closed_diff (σ : ℝ) (x₀ p₀ : Fin 3 → ℝ) (hbar m k a : ℝ)
    (j : Fin 3) :
    q3AprimaClosed σ x₀ p₀ hbar m k a j - q3AprimaClosed σ x₀ p₀ 0 m k a j
      = ((hbar ^ 2 * x₀ j / (2 * σ ^ 2) : ℝ) : ℂ) := by
  have h0 : q3AprimaClosed σ x₀ p₀ hbar m k a 0 - q3AprimaClosed σ x₀ p₀ 0 m k a 0
      = ((hbar ^ 2 * x₀ 0 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    simp only [q3AprimaClosed, Matrix.cons_val_zero, Matrix.head_cons]
    push_cast
    ring
  have h1 : q3AprimaClosed σ x₀ p₀ hbar m k a 1 - q3AprimaClosed σ x₀ p₀ 0 m k a 1
      = ((hbar ^ 2 * x₀ 1 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    simp only [q3AprimaClosed, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast
    ring
  have h2 : q3AprimaClosed σ x₀ p₀ hbar m k a 2 - q3AprimaClosed σ x₀ p₀ 0 m k a 2
      = ((hbar ^ 2 * x₀ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    simp only [q3AprimaClosed, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    push_cast
    ring
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- 成分ごとの差のノルム: ‖⟨A'_j⟩(ħ) - ⟨A'_j⟩(0)‖ = ħ²·|x₀_j|/(2σ²) -/
theorem q3_aprima_diff_norm {σ : ℝ} (hσ : 0 < σ) (x₀ p₀ : Fin 3 → ℝ)
    (hbar m k a : ℝ) (j : Fin 3) :
    ‖q3AprimaClosed σ x₀ p₀ hbar m k a j - q3AprimaClosed σ x₀ p₀ 0 m k a j‖
      = hbar ^ 2 * |x₀ j| / (2 * σ ^ 2) := by
  rw [q3_aprima_closed_diff]
  rw [Complex.norm_eq_abs, Complex.abs_ofReal]
  have h2σ : (0 : ℝ) < 2 * σ ^ 2 := by positivity
  rw [abs_div, abs_mul, abs_pow, sq_abs, abs_of_nonneg h2σ.le]

/-- 成分ごとの一様上界: |x₀_j| ≤ X・σ ≥ σmin なら差 ≤ ħ²·X/(2σmin²) -/
theorem q3_aprima_diff_bound {σ σmin X : ℝ} (hσ : 0 < σ) (hσmin : 0 < σmin)
    (hσσ : σmin ≤ σ) (hX : 0 ≤ X) (x₀ p₀ : Fin 3 → ℝ) (hbar m k a : ℝ)
    (j : Fin 3) (hx₀ : |x₀ j| ≤ X) :
    ‖q3AprimaClosed σ x₀ p₀ hbar m k a j - q3AprimaClosed σ x₀ p₀ 0 m k a j‖
      ≤ hbar ^ 2 * X / (2 * σmin ^ 2) := by
  rw [q3_aprima_diff_norm hσ]
  have hσ2 : σmin ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hσmin.le hσσ 2
  calc hbar ^ 2 * |x₀ j| / (2 * σ ^ 2)
      ≤ hbar ^ 2 * X / (2 * σ ^ 2) := by
        rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * σ ^ 2)]
        exact mul_le_mul_of_nonneg_left hx₀ (by positivity)
    _ ≤ hbar ^ 2 * X / (2 * σmin ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ hbar ^ 2 * X)
          (by positivity : (0 : ℝ) < 2 * σmin ^ 2)
        linarith

/-- ベクトルノルムでの一様上界 (波束族の上での O(ħ²) 評価) -/
theorem q3_aprima_uniform_bound {σ σmin X : ℝ} (hσ : 0 < σ) (hσmin : 0 < σmin)
    (hσσ : σmin ≤ σ) (hX : 0 ≤ X) (x₀ p₀ : Fin 3 → ℝ) (hbar m k a : ℝ)
    (hx₀ : ∀ j, |x₀ j| ≤ X) :
    ‖q3AprimaClosed σ x₀ p₀ hbar m k a - q3AprimaClosed σ x₀ p₀ 0 m k a‖
      ≤ hbar ^ 2 * X / (2 * σmin ^ 2) := by
  rw [pi_norm_le_iff_of_nonneg
    (by positivity : (0 : ℝ) ≤ hbar ^ 2 * X / (2 * σmin ^ 2))]
  intro j
  rw [Pi.sub_apply]
  exact q3_aprima_diff_bound hσ hσmin hσσ hX x₀ p₀ hbar m k a j (hx₀ j)

/-- 上界そのものが ħ → 0 で 0 へ行く -/
theorem q3_aprima_bound_tendsto (σmin X : ℝ) :
    Tendsto (fun hbar : ℝ => hbar ^ 2 * X / (2 * σmin ^ 2)) (𝓝 0) (𝓝 0) := by
  have hcont : Continuous fun hbar : ℝ => hbar ^ 2 * X / (2 * σmin ^ 2) :=
    ((continuous_pow 2).mul continuous_const).div_const _
  have h := hcont.tendsto (0 : ℝ)
  simpa using h

/-! ### 波束上の ⟨A'⟩ の一様な古典極限の組立て -/

/-- 波束上の ⟨A'⟩ の組立て: 等方閉形と波束族上の一様 O(ħ²) 評価 -/
theorem q3_wavepacket3_aprima_uniform {σ σmin X : ℝ} (hσ : 0 < σ)
    (hσmin : 0 < σmin) (hσσ : σmin ≤ σ) (hX : 0 ≤ X) (x₀ p₀ : Fin 3 → ℝ)
    (hbar : ℝ) (hh : hbar ≠ 0) (m k a : ℝ) (ha : 0 < a)
    (hx₀ : Real.sqrt (∑ i, (x₀ i) ^ 2) = a) (hx₀b : ∀ j, |x₀ j| ≤ X) :
    ![ ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 0 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 1 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 2 x : ℝ) : ℂ) ]
      = q3AprimaClosed σ x₀ p₀ hbar m k a
      ∧ ‖![ ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 0 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 1 x : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 (fun _ => σ) x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 (fun _ => σ) x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ)
        - ((m * k : ℝ) : ℂ) * ((∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ 2 x : ℝ) : ℂ) ]
        - q3AprimaClosed σ x₀ p₀ 0 m k a‖
        ≤ hbar ^ 2 * X / (2 * σmin ^ 2)
      ∧ Tendsto (fun h : ℝ => h ^ 2 * X / (2 * σmin ^ 2)) (𝓝 0) (𝓝 0) := by
  refine ⟨q3_aprima_isotropic hσ x₀ p₀ hbar hh m k a ha hx₀, ?_,
    q3_aprima_bound_tendsto σmin X⟩
  rw [q3_aprima_isotropic hσ x₀ p₀ hbar hh m k a ha hx₀]
  exact q3_aprima_uniform_bound hσ hσmin hσσ hX x₀ p₀ hbar m k a hx₀b

end CFT.Q3
