/-
Q3:水素原子 ― 第41段(波束上の期待値としての古典対応・第10段:
sym のベクトル形と ⟨r̂⟩ 等方閉形の準備)

第37・39・40段で得た sym_j (j = 0, 1, 2) の閉形と ħ → 0 の古典極限を、
Fin 3 → ℂ のベクトルとして一つにまとめる。

  ⟨sym⟩ = (p₀×L₀) + ħ²·(x₀₀(1/(4σ₁²)+1/(4σ₂²)),
                        x₀₁(1/(4σ₂²)+1/(4σ₀²)),
                        x₀₂(1/(4σ₀²)+1/(4σ₁²)))
  ⟨sym⟩ → (p₀×L₀) (ħ → 0)

すなわち対称化された LRL ベクトルの期待値は、ベクトルとして古典値
(p₀×L₀) = x₀|p₀|² - p₀(x₀·p₀) に ħ² の補正つきでなぞる。

次段の準備(⟨r̂⟩ の等方的な場合の閉形、sympy で照合済み、/tmp/q3_41_sympy.py):
σ₀ = σ₁ = σ₂ = σ、a = |x₀| と置くと
  ⟨r⟩    = √(2/π)·σ·e^{-a²/(2σ²)} + ((a²+σ²)/a)·erf(a/(σ√2))
  ⟨x_j/r⟩ = (x₀_j/a)·g(a, σ)、
  g(a, σ) = (1-σ²/a²)·erf(a/(σ√2)) + √(2/π)·(σ/a)·e^{-a²/(2σ²)}
⟨r⟩ は sympy で記号的な一致(差 0)と 5 点での数値確認、
g は記号的な一致(erfc → erf の書き換え後に差 0)と 5 点での数値確認
(30 桁)。極限も整合: a → 0 で ⟨r⟩ → σ√(8/π)、g/a → (2/3)√(2/π);
a → ∞ で ⟨r⟩ → a、g → 1。よって等方的な場合の ⟨A'_j⟩ は
⟨A'_j⟩ = ⟨sym_j⟩ - (x₀_j/a)·g(a, σ) と書ける。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): ⟨r̂⟩ の Lean 形式化には erf が要るが、
このツリーの Mathlib には erf が無い(確認済み)。erf をガウス積分として
定義し、球座標での Fubini と erf の積分恒等式を整える必要があり、
本段の量を超えるため次段以降に回す。異方的な場合(σ₀, σ₁, σ₂ が別々)の
⟨r⟩ は初等閉形を持たない(楕円積分的な構造)ため、等方的な場合が
「小さい数から具体的な道筋を作る」一段になる。作用素ノルムでの一様な
極限も未形式化。
-/
import CFT.Quantum.Q3WavePacketPLAssembly
import CFT.Quantum.Q3WavePacketPLAssembly12
import CFT.Quantum.Q3WavePacketPLAssembly2

open Real
open Filter
open scoped Topology

namespace CFT.Q3

/-! ### ⟨sym⟩ のベクトル形: 3 成分の閉形 -/

/-- ⟨sym⟩ のベクトル形: 3 成分の閉形を Fin 3 → ℂ のベクトルとしてまとめる -/
theorem q3_psi3_sym_vector (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    ![ ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ) ]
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
  · exact q3_psi3_sym0_expectation σ x₀ p₀ hbar hσ hh
  · exact q3_psi3_sym1_expectation σ x₀ p₀ hbar hσ hh
  · exact q3_psi3_sym2_expectation σ x₀ p₀ hbar hσ hh

/-! ### ⟨sym⟩ のベクトル形: ħ → 0 の古典極限 -/

/-- ⟨sym⟩ → (p₀×L₀) (ħ → 0): ベクトルとして古典値になぞる -/
theorem q3_psi3_sym_vector_tendsto (σ x₀ p₀ : Fin 3 → ℝ) (hσ : ∀ i, 0 < σ i) :
    Tendsto (fun hbar : ℝ =>
        ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
              + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ),
            ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
              + hbar ^ 2 * x₀ 1 * (1 / (4 * σ 2 ^ 2) + 1 / (4 * σ 0 ^ 2)) : ℝ) : ℂ),
            ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
              + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ) ])
      (𝓝 0)
      (𝓝 ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ),
            ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2) : ℝ) : ℂ),
            ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ) ]) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.tail_cons, Matrix.cons_val_two]
  · exact q3_psi3_sym0_expectation_tendsto σ x₀ p₀ hσ
  · exact q3_psi3_sym1_expectation_tendsto σ x₀ p₀ hσ
  · exact q3_psi3_sym2_expectation_tendsto σ x₀ p₀ hσ

/-! ### 波束上の ⟨sym⟩ の組立て: ベクトル閉形と ħ → 0 の古典極限 -/

/-- 波束上の ⟨sym⟩ の組立て: ベクトル閉形と ħ → 0 の古典極限 -/
theorem q3_wavepacket3_sym_all (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    (![ ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 0 : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 1 : ℝ) : ℂ),
       ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 0 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x)
        - (∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) y) x))
        - Complex.I * (hbar : ℂ) * ((p₀ 2 : ℝ) : ℂ) ]
      = ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
            + hbar ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ),
          ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
            + hbar ^ 2 * x₀ 1 * (1 / (4 * σ 2 ^ 2) + 1 / (4 * σ 0 ^ 2)) : ℝ) : ℂ),
          ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
            + hbar ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ) ])
      ∧ Tendsto (fun h : ℝ =>
        ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2)
              + h ^ 2 * x₀ 0 * (1 / (4 * σ 1 ^ 2) + 1 / (4 * σ 2 ^ 2)) : ℝ) : ℂ),
            ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2)
              + h ^ 2 * x₀ 1 * (1 / (4 * σ 2 ^ 2) + 1 / (4 * σ 0 ^ 2)) : ℝ) : ℂ),
            ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0)
              + h ^ 2 * x₀ 2 * (1 / (4 * σ 0 ^ 2) + 1 / (4 * σ 1 ^ 2)) : ℝ) : ℂ) ])
      (𝓝 0)
      (𝓝 ![ ((x₀ 0 * (p₀ 1 ^ 2 + p₀ 2 ^ 2) - p₀ 0 * (x₀ 1 * p₀ 1 + x₀ 2 * p₀ 2) : ℝ) : ℂ),
            ((x₀ 1 * (p₀ 0 ^ 2 + p₀ 2 ^ 2) - p₀ 1 * (x₀ 0 * p₀ 0 + x₀ 2 * p₀ 2) : ℝ) : ℂ),
            ((x₀ 2 * (p₀ 1 ^ 2 + p₀ 0 ^ 2) - p₀ 2 * (x₀ 1 * p₀ 1 + x₀ 0 * p₀ 0) : ℝ) : ℂ) ]) :=
  ⟨q3_psi3_sym_vector σ x₀ p₀ hbar hσ hh, q3_psi3_sym_vector_tendsto σ x₀ p₀ hσ⟩

end CFT.Q3
