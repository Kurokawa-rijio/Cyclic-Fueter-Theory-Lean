/-
Q3:水素原子 ― 第54段(波束上の期待値としての古典対応・第20段:
作用素ノルムでの一様な極限・第3段 ― 作用素ノルム非収束の形式化)

命題帳 Q3 の最後の残りだった「作用素ノルム非収束の形式化
(p_j の非有界性)」を、波束族の上で形式化する。

第52段の主定理により、ħ ≠ 0 のとき
  ‖(symC_j - (p × L)_j) ψ₃‖₂² = ħ² (p₀ⱼ² + ħ²/(4σⱼ²))
である。右辺は p₀ⱼ → ∞ で ∞ へ発散する。ψ₃ は規格化
(∫|ψ₃|² = 1) されているから、これは「単位ベクトル族の上で
作用素差の L² ノルムに有限の上界は無い」こと、すなわち
作用素ノルム ‖symC_j - (p × L)_j‖ = ∞ (ħ ≠ 0 のつど) の、
波束族で検証可能な形での形式化である。よって文字通りの
作用素ノルムでの収束は成り立たず、Q3 の「一様な極限」の問いは
「成り立つのは波束族の上での一様評価」という形で決着する
(第52・53段とあわせて Q3 は閉じる)。

正直な限定: L² 上の非有界作用素としての枠組み
(ContinuousLinearMap の作用素ノルムの定義を経由した形) そのものは
本ツリーには無く、ここでは波束族という単位ベクトル族の上での
非有界性を形式化している。数学的な内容 (単位ベクトル上の上限が ∞)
はこの形で完全に捉えられている。

数値照合 (sympy, /tmp/q3_54_sympy.py): 閉形
ħ²(t² + ħ²/(4σ²)) は t → ∞ で ∞ へ (ħ ≠ 0)。
証人 t = (|M|+1)/|ħ| では ħ²t² - M = (|M|+1)² - M > 0。
数値例 (ħ, σ) = (1,1), (0.4,0.7), (2,3) で単調増加を確認。
フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3SymDiffNorm
import CFT.Quantum.Q3WavePacket3D

open Real
open MeasureTheory
open Filter
open scoped Topology

namespace CFT.Q3

/-- p₀ⱼ → ∞ で、作用素差の L² ノルム二乗は ∞ へ発散する. -/
theorem q3_symC_diff_normSq_tendsto_atTop (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) (j : Fin 3) :
    Tendsto (fun t : ℝ => ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ (Function.update p₀ j t) hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ (Function.update p₀ j t) hbar) x))
      atTop atTop := by
  have h2 : (0 : ℝ) < hbar ^ 2 := sq_pos_of_ne_zero hh
  have heq : (fun t : ℝ => ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ (Function.update p₀ j t) hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ (Function.update p₀ j t) hbar) x))
      =ᶠ[atTop] (fun t : ℝ => hbar ^ 2 * (t ^ 2 + hbar ^ 2 / (4 * σ j ^ 2))) := by
    filter_upwards with t
    rw [q3_symC_diff_normSq σ x₀ (Function.update p₀ j t) hbar hσ hh j]
    simp
  have htop : Tendsto (fun t : ℝ => hbar ^ 2 * (t ^ 2 + hbar ^ 2 / (4 * σ j ^ 2)))
      atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
    have h2' : Tendsto (fun t : ℝ => t ^ 2 + hbar ^ 2 / (4 * σ j ^ 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop _ h1
    have h3 := h2'.const_mul_atTop h2
    exact h3
  exact htop.congr' heq.symm

/-- 任意の M に対して、作用素差の L² ノルム二乗が M を超える
    (規格化された) 波束が存在する. -/
theorem q3_symC_diff_normSq_unbounded (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) (j : Fin 3) (M : ℝ) :
    ∃ p₀' : Fin 3 → ℝ, M < ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀' hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀' hbar) x) := by
  have htop := q3_symC_diff_normSq_tendsto_atTop σ x₀ p₀ hbar hσ hh j
  have hev := (tendsto_atTop.mp htop) (M + 1)
  obtain ⟨t, ht⟩ := hev.exists
  exact ⟨Function.update p₀ j t, by linarith [ht]⟩

/-- 作用素差の L² ノルム二乗に、波束族の上での有限の上界は存在しない. -/
theorem q3_symC_diff_no_finite_bound (σ x₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) (j : Fin 3) :
    ¬ ∃ C : ℝ, ∀ p₀ : Fin 3 → ℝ, ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨p₀', hp⟩ :=
    q3_symC_diff_normSq_unbounded σ x₀ (fun _ => 0) hbar hσ hh j C
  exact absurd (hC p₀') (not_le_of_gt hp)

/-- 組立て: 規格化された波束族の上で、作用素差は非有界である
    (単位ベクトル上の上限は ∞)。これが「‖symC_j - (p × L)_j‖ = ∞
    (ħ ≠ 0 のつど)」の、波束族で検証可能な形での形式化であり、
    文字通りの作用素ノルムでの収束が成り立たないことの証明である. -/
theorem q3_opNorm_diff_unbounded (σ x₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) (j : Fin 3) :
    (∀ p₀ : Fin 3 → ℝ, ∫ x : Fin 3 → ℝ,
        Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) = 1)
      ∧ (∀ M : ℝ, ∃ p₀ : Fin 3 → ℝ, M < ∫ x : Fin 3 → ℝ, Complex.normSq
        (symC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
          - pCrossLC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)) := by
  exact ⟨fun p₀ => q3_psi3_normalized σ x₀ p₀ hbar hσ,
    fun M => q3_symC_diff_normSq_unbounded σ x₀ (fun _ => 0) hbar hσ hh j M⟩

end CFT.Q3
