/-
Q3:水素原子 ― 第36段(波束上の期待値としての古典対応・第6段:
(p×L)_0 と sym_0 の期待値)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」のうち、
⟨L⟩ (第35段) の次の一手として、Laplace–Runge–Lenz ベクトルの
対称化部分 sym_j = (p×L)_j - iħ p_j の 0 成分の期待値を評価する。
古典の LRL ベクトルは A = p×L - mk r̂ で、⟨r̂⟩ は erf を含むため
本段では sym 側だけを扱い、⟨r̂⟩ は次段以降に回す。

  ⟨(p×L)_0⟩ = (p₀×L₀)_0 + iħp₀₀ + ħ²x₀₀(1/(4σ₁²) + 1/(4σ₂²))
  ⟨sym_0⟩    = (p₀×L₀)_0 + ħ²x₀₀(1/(4σ₁²) + 1/(4σ₂²))
  (p₀×L₀)_0 = x₀₀(p₀₁² + p₀₂²) - p₀₀(x₀₁p₀₁ + x₀₂p₀₂)

すなわち iħ の項は対称化でちょうど打ち消し、ħ → 0 で ⟨sym_0⟩ は
古典値 (p₀×L₀)_0 になぞる。第1段は 1 次元の g-モーメント
(⟨g⟩・⟨g²⟩・⟨xg⟩、g = ψ'/ψ) と 3 因子の Fubini ヘルパー。
第2段はスライス微分による点ごとの作用素恒等式と 3 次元の積分の組立て。

sympy による照合(2026-11-30): 1 次元の ⟨g⟩ = i p₀/ħ・
⟨g²⟩ = 1/(4σ²) - p₀²/ħ²・⟨xg⟩ = -1/2 + i x₀p₀/ħ・⟨u³⟩ = 0、
⟨p_1 L_2⟩・⟨p_2 L_1⟩・⟨(p×L)_0⟩・⟨sym_0⟩ の記号的な一致と、
具体例 σ = (1,2,1)・x₀ = (1,-1,2)・p₀ = (1/2,1,2)・ħ = 1 での
Gauss–Hermite 求積による数値確認(/tmp/q3_36_sympy.py)。
⟨p_2 L_1⟩ の符号は sympy が訂正した(L_1 = x_2 p_0 - x_0 p_2 の
微分は (g_0 - x_0 g_2') + (x_2 g_0 - x_0 g_2) g_2)。
フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): ⟨(p×L)_j⟩・⟨sym_j⟩ の j = 1, 2
成分(巡回対称性による)、⟨r̂⟩ の評価(erf を含むため別途扱う)、
⟨A'⟩ = ⟨sym⟩ - mk⟨r̂⟩ 全体の組立て、作用素ノルムでの一様な極限。
-/
import CFT.Quantum.Q3WavePacketCrossMoments
import CFT.Quantum.Q3LSymCommutator

open Real

namespace CFT.Q3

/-! ### 3 因子の Fubini ヘルパー -/

/-- 3 変数の積の積分は 1 変数の積分の積 (Fubini の有限積版の 3 因子形). -/
theorem q3_integral_three {𝕜 : Type*} [RCLike 𝕜] (A B C : ℝ → 𝕜) :
    ∫ x : Fin 3 → ℝ, A (x 0) * B (x 1) * C (x 2)
      = (∫ t, A t) * (∫ t, B t) * (∫ t, C t) := by
  have hfun : (fun x : Fin 3 → ℝ => A (x 0) * B (x 1) * C (x 2))
      = fun x => ∏ i, ![A, B, C] i (x i) := by
    funext x
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod (Fin 3)
    (fun i t => ![A, B, C] i t), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

/-- 3 変数の積の可積分性 (各因子が可積分なら積も可積分). -/
theorem q3_integrable_three {𝕜 : Type*} [RCLike 𝕜] (A B C : ℝ → 𝕜)
    (hA : MeasureTheory.Integrable A) (hB : MeasureTheory.Integrable B)
    (hC : MeasureTheory.Integrable C) :
    MeasureTheory.Integrable (fun x : Fin 3 → ℝ => A (x 0) * B (x 1) * C (x 2)) := by
  have hfun : (fun x : Fin 3 → ℝ => A (x 0) * B (x 1) * C (x 2))
      = fun x => ∏ i, ![A, B, C] i (x i) := by
    funext x
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [hfun]
  apply MeasureTheory.Integrable.fintype_prod
  intro i
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;>
    assumption

/-! ### 1 次元の g-モーメント: 密度の ℂ キャスト版 -/

/-- 密度の ℂ キャスト版の規格化: ∫ ↑D = 1 -/
theorem q3_psi_density_expectation_complex (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) = 1 := by
  have hof : (∫ x : ℝ, ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((∫ x : ℝ, Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hof, q3_psi_normalized σ x₀ p₀ hbar hσ, Complex.ofReal_one]

/-- 密度の ℂ キャスト版の可積分性 -/
theorem q3_psi_density_integrable_complex (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable
      (fun x : ℝ => ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
  (q3_density_integrable σ x₀ p₀ hbar hσ).ofReal

/-- 位置の ℂ キャスト版の期待値: ∫ x·↑D = ↑x₀ -/
theorem q3_psi_x_density_expectation_complex (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, (x : ℂ) * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = ((x₀ : ℝ) : ℂ) := by
  have hcast : (fun x : ℝ => (x : ℂ) * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  have hof : (∫ x : ℝ, ((x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((∫ x : ℝ, x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast, hof, q3_psi_expectation_x σ x₀ p₀ hbar hσ]

/-- 位置の ℂ キャスト版の可積分性 -/
theorem q3_psi_x_density_integrable_complex (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable
      (fun x : ℝ => (x : ℂ) * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
  have hIntX : MeasureTheory.Integrable
      (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hfun : (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
          + x₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      ring
    rw [hfun]
    exact (q3_density_mul_integrable σ x₀ p₀ hbar hσ).add
      ((q3_density_integrable σ x₀ p₀ hbar hσ).const_mul x₀)
  have hcast : (fun x : ℝ => (x : ℂ) * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hcast]
  exact hIntX.ofReal

/-- ∫ x(x−x₀)·D = σ² -/
theorem q3_density_x_x0_moment (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    ∫ x : ℝ, x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) = σ ^ 2 := by
  have hfun : (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
        + x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    funext x
    ring
  rw [hfun, MeasureTheory.integral_add
    (q3_density_sq_integrable σ x₀ p₀ hbar hσ)
    ((q3_density_mul_integrable σ x₀ p₀ hbar hσ).const_mul x₀),
    q3_density_second_moment σ x₀ p₀ hbar hσ]
  have hsmul : (∫ x : ℝ, x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
      = x₀ * ∫ x : ℝ, (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
    simpa only [smul_eq_mul] using MeasureTheory.integral_smul x₀
      (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
  rw [hsmul, q3_density_first_moment_zero σ x₀ p₀ hbar hσ, mul_zero, add_zero]

/-- x(x−x₀)·密度の可積分性 -/
theorem q3_density_x_x0_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable
      (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
  have hfun : (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = fun x => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
        + x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    funext x
    ring
  rw [hfun]
  exact (q3_density_sq_integrable σ x₀ p₀ hbar hσ).add
    ((q3_density_mul_integrable σ x₀ p₀ hbar hσ).const_mul x₀)

/-! ### ⟨g⟩ -/

/-- g·密度の可積分性 -/
theorem q3_psi_g_density_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun x : ℝ => q3PsiG σ x₀ p₀ hbar x *
      ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
  have hIntMul := q3_density_mul_integrable σ x₀ p₀ hbar hσ
  have hIntD := q3_density_integrable σ x₀ p₀ hbar hσ
  have hfun : (fun x : ℝ => q3PsiG σ x₀ p₀ hbar x *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (((-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
        + Complex.I * (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    funext x
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG]
    push_cast
    ring
  rw [hfun]
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (-1 / (2 * σ ^ 2)) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntMul.const_mul _
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => (p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) :=
    hIntD.const_mul _
  exact hIntA.ofReal.add ((hIntB.ofReal).const_mul Complex.I)

/-- 1 次元の ⟨g⟩ = i p₀/ħ -/
theorem q3_psi_g_expectation (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ x : ℝ, q3PsiG σ x₀ p₀ hbar x * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = Complex.I * ((p₀ / hbar : ℝ) : ℂ) := by
  have hIntMul := q3_density_mul_integrable σ x₀ p₀ hbar hσ
  have hIntD := q3_density_integrable σ x₀ p₀ hbar hσ
  have hpoint : ∀ x : ℝ, q3PsiG σ x₀ p₀ hbar x *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = (((-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
        + Complex.I * (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    intro x
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG]
    push_cast
    ring
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (-1 / (2 * σ ^ 2)) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntMul.const_mul _
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => (p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) :=
    hIntD.const_mul _
  have hsplit : (∫ x : ℝ, q3PsiG σ x₀ p₀ hbar x *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (∫ x : ℝ, (((-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        + (∫ x : ℝ, Complex.I * (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    have hfun : (fun x : ℝ => q3PsiG σ x₀ p₀ hbar x *
          ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = fun x => (((-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + Complex.I * (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      funext fun x => hpoint x
    rw [hfun]
    exact MeasureTheory.integral_add hIntA.ofReal ((hIntB.ofReal).const_mul Complex.I)
  rw [hsplit]
  have hA : (∫ x : ℝ, (((-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) = 0 := by
    have hof : (∫ x : ℝ, (((-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    have hval : (∫ x : ℝ, (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = 0 := by
      have hf : (fun x : ℝ => (-(x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => (-1 / (2 * σ ^ 2)) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
        funext x
        ring
      rw [hf]
      have hsmul : (∫ x : ℝ, (-1 / (2 * σ ^ 2)) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = (-1 / (2 * σ ^ 2)) * ∫ x : ℝ, (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 / (2 * σ ^ 2))
          (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul, q3_density_first_moment_zero σ x₀ p₀ hbar hσ, mul_zero]
    rw [hval, Complex.ofReal_zero]
  have hB : (∫ x : ℝ, Complex.I * (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * ((p₀ / hbar : ℝ) : ℂ) := by
    have hsmul : (∫ x : ℝ, Complex.I * (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = Complex.I * ∫ x : ℝ, (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul Complex.I
        (fun x : ℝ => (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
    rw [hsmul]
    have hof : (∫ x : ℝ, (((p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, (p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    have hval : (∫ x : ℝ, (p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = p₀ / hbar := by
      have hsmul2 : (∫ x : ℝ, (p₀ / hbar) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = (p₀ / hbar) * ∫ x : ℝ, Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (p₀ / hbar)
          (fun x : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul2, q3_psi_normalized σ x₀ p₀ hbar hσ, mul_one]
    rw [hval]
  rw [hA, hB, zero_add]

/-! ### ⟨g²⟩ -/

/-- g²·密度の可積分性 -/
theorem q3_psi_g_sq_density_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun x : ℝ => q3PsiG σ x₀ p₀ hbar x ^ 2 *
      ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
  have hIntMul := q3_density_mul_integrable σ x₀ p₀ hbar hσ
  have hIntSq := q3_density_sq_integrable σ x₀ p₀ hbar hσ
  have hIntD := q3_density_integrable σ x₀ p₀ hbar hσ
  have hfun : (fun x : ℝ => q3PsiG σ x₀ p₀ hbar x ^ 2 *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => (((((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
        + Complex.I * (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    funext x
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG, q3_complex_sq_ofReal_add_I_mul]
    push_cast
    ring
  rw [hfun]
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (1 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          - (p₀ / hbar) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      ring
    rw [hf]
    exact (hIntSq.const_mul _).sub (hIntD.const_mul _)
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (-(p₀ / hbar) / σ ^ 2) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntMul.const_mul _
  exact hIntA.ofReal.add ((hIntB.ofReal).const_mul Complex.I)

/-- 1 次元の ⟨g²⟩ = 1/(4σ²) - p₀²/ħ² -/
theorem q3_psi_g_sq_expectation (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ x : ℝ, q3PsiG σ x₀ p₀ hbar x ^ 2 * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = (((1 / (4 * σ ^ 2) - p₀ ^ 2 / hbar ^ 2 : ℝ)) : ℂ) := by
  have hIntMul := q3_density_mul_integrable σ x₀ p₀ hbar hσ
  have hIntSq := q3_density_sq_integrable σ x₀ p₀ hbar hσ
  have hIntD := q3_density_integrable σ x₀ p₀ hbar hσ
  have hpoint : ∀ x : ℝ, q3PsiG σ x₀ p₀ hbar x ^ 2 *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = (((((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
        + Complex.I * (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    intro x
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG, q3_complex_sq_ofReal_add_I_mul]
    push_cast
    ring
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (1 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          - (p₀ / hbar) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      ring
    rw [hf]
    exact (hIntSq.const_mul _).sub (hIntD.const_mul _)
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (-(p₀ / hbar) / σ ^ 2) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntMul.const_mul _
  have hsplit : (∫ x : ℝ, q3PsiG σ x₀ p₀ hbar x ^ 2 *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (∫ x : ℝ, ((((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        + (∫ x : ℝ, Complex.I * (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    have hfun : (fun x : ℝ => q3PsiG σ x₀ p₀ hbar x ^ 2 *
          ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = fun x => (((((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + Complex.I * (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
      funext fun x => hpoint x
    rw [hfun]
    exact MeasureTheory.integral_add hIntA.ofReal ((hIntB.ofReal).const_mul Complex.I)
  rw [hsplit]
  have hA : (∫ x : ℝ, ((((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (((1 / (4 * σ ^ 2) - p₀ ^ 2 / hbar ^ 2 : ℝ)) : ℂ) := by
    have hof : (∫ x : ℝ, ((((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    have hval : (∫ x : ℝ, ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = 1 / (4 * σ ^ 2) - p₀ ^ 2 / hbar ^ 2 := by
      have hf : (fun x : ℝ => ((-(x - x₀) / (2 * σ ^ 2)) ^ 2 - (p₀ / hbar) ^ 2) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => (1 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
            - (p₀ / hbar) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        funext x
        ring
      rw [hf, MeasureTheory.integral_sub
        ((q3_density_sq_integrable σ x₀ p₀ hbar hσ).const_mul _)
        ((q3_density_integrable σ x₀ p₀ hbar hσ).const_mul _)]
      have hsmul1 : (∫ x : ℝ, (1 / (4 * σ ^ 4)) * ((x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = (1 / (4 * σ ^ 4)) * ∫ x : ℝ, (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (1 / (4 * σ ^ 4))
          (fun x : ℝ => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      have hsmul2 : (∫ x : ℝ, (p₀ / hbar) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = (p₀ / hbar) ^ 2 * ∫ x : ℝ, Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul ((p₀ / hbar) ^ 2)
          (fun x : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul1, hsmul2, q3_density_second_moment σ x₀ p₀ hbar hσ,
        q3_psi_normalized σ x₀ p₀ hbar hσ, mul_one]
      have hσ' : σ ≠ 0 := ne_of_gt hσ
      field_simp
      ring
    rw [hval]
  have hB : (∫ x : ℝ, Complex.I * (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) = 0 := by
    have hsmul : (∫ x : ℝ, Complex.I * (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = Complex.I * ∫ x : ℝ, (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul Complex.I
        (fun x : ℝ => (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
    rw [hsmul]
    have hof : (∫ x : ℝ, (((2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    have hval : (∫ x : ℝ, (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = 0 := by
      have hf : (fun x : ℝ => (2 * (-(x - x₀) / (2 * σ ^ 2)) * (p₀ / hbar)) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => (-(p₀ / hbar) / σ ^ 2) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
        funext x
        ring
      rw [hf]
      have hsmul2 : (∫ x : ℝ, (-(p₀ / hbar) / σ ^ 2) * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = (-(p₀ / hbar) / σ ^ 2) * ∫ x : ℝ, (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-(p₀ / hbar) / σ ^ 2)
          (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul2, q3_density_first_moment_zero σ x₀ p₀ hbar hσ, mul_zero]
    rw [hval, Complex.ofReal_zero, mul_zero]
  rw [hA, hB, add_zero]

/-! ### ⟨xg⟩ -/

/-- x·g·密度の可積分性 -/
theorem q3_psi_x_g_density_integrable (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun x : ℝ => (x : ℂ) * q3PsiG σ x₀ p₀ hbar x *
      ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
  have hIntX := q3_density_x_x0_integrable σ x₀ p₀ hbar hσ
  have hIntXX : MeasureTheory.Integrable
      (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hfun : (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
          + x₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      ring
    rw [hfun]
    exact (q3_density_mul_integrable σ x₀ p₀ hbar hσ).add
      ((q3_density_integrable σ x₀ p₀ hbar hσ).const_mul x₀)
  have hfun : (fun x : ℝ => (x : ℂ) * q3PsiG σ x₀ p₀ hbar x *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = fun x => ((((-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
        + Complex.I * (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    funext x
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG]
    push_cast
    ring
  rw [hfun]
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (-1 / (2 * σ ^ 2)) * (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntX.const_mul _
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (p₀ / hbar) * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntXX.const_mul _
  exact hIntA.ofReal.add ((hIntB.ofReal).const_mul Complex.I)

/-- 1 次元の ⟨xg⟩ = -1/2 + i x₀p₀/ħ -/
theorem q3_psi_x_g_expectation (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ x : ℝ, (x : ℂ) * q3PsiG σ x₀ p₀ hbar x * ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = (((-1 / 2 : ℝ)) : ℂ) + Complex.I * (((x₀ * p₀ / hbar : ℝ)) : ℂ) := by
  have hIntX := q3_density_x_x0_integrable σ x₀ p₀ hbar hσ
  have hIntXX : MeasureTheory.Integrable
      (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hfun : (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
          + x₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      ring
    rw [hfun]
    exact (q3_density_mul_integrable σ x₀ p₀ hbar hσ).add
      ((q3_density_integrable σ x₀ p₀ hbar hσ).const_mul x₀)
  have hpoint : ∀ x : ℝ, (x : ℂ) * q3PsiG σ x₀ p₀ hbar x *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
      = ((((-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
        + Complex.I * (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    intro x
    have hG : q3PsiG σ x₀ p₀ hbar x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) := rfl
    rw [hG]
    push_cast
    ring
  have hIntA : MeasureTheory.Integrable
      (fun x : ℝ => (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (-1 / (2 * σ ^ 2)) * (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntX.const_mul _
  have hIntB : MeasureTheory.Integrable
      (fun x : ℝ => (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hf : (fun x : ℝ => (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (p₀ / hbar) * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hf]
    exact hIntXX.const_mul _
  have hsplit : (∫ x : ℝ, (x : ℂ) * q3PsiG σ x₀ p₀ hbar x *
        ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (∫ x : ℝ, (((-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        + (∫ x : ℝ, Complex.I * (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    have hfun : (fun x : ℝ => (x : ℂ) * q3PsiG σ x₀ p₀ hbar x *
          ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = fun x => ((((-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)
          + Complex.I * (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) :=
      funext fun x => hpoint x
    rw [hfun]
    exact MeasureTheory.integral_add hIntA.ofReal ((hIntB.ofReal).const_mul Complex.I)
  rw [hsplit]
  have hA : (∫ x : ℝ, (((-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = (((-1 / 2 : ℝ)) : ℂ) := by
    have hof : (∫ x : ℝ, (((-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    have hval : (∫ x : ℝ, (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = -1 / 2 := by
      have hf : (fun x : ℝ => (-x * (x - x₀) / (2 * σ ^ 2)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => (-1 / (2 * σ ^ 2)) * (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
        funext x
        ring
      rw [hf]
      have hsmul : (∫ x : ℝ, (-1 / (2 * σ ^ 2)) * (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = (-1 / (2 * σ ^ 2)) * ∫ x : ℝ, x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (-1 / (2 * σ ^ 2))
          (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul, q3_density_x_x0_moment σ x₀ p₀ hbar hσ]
      have hσ' : σ ≠ 0 := ne_of_gt hσ
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ'
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hσ2]
    rw [hval]
  have hB : (∫ x : ℝ, Complex.I * (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * (((x₀ * p₀ / hbar : ℝ)) : ℂ) := by
    have hsmul : (∫ x : ℝ, Complex.I * (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = Complex.I * ∫ x : ℝ, (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul Complex.I
        (fun x : ℝ => (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
    rw [hsmul]
    have hof : (∫ x : ℝ, (((x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof]
    have hval : (∫ x : ℝ, (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = x₀ * p₀ / hbar := by
      have hf : (fun x : ℝ => (x * (p₀ / hbar)) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => (p₀ / hbar) * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
        funext x
        ring
      rw [hf]
      have hsmul2 : (∫ x : ℝ, (p₀ / hbar) * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = (p₀ / hbar) * ∫ x : ℝ, x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (p₀ / hbar)
          (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul2, q3_psi_expectation_x σ x₀ p₀ hbar hσ]
      ring
    rw [hval]
  rw [hA, hB]

/-! ### 第36段 Part 2: (p × L)₀ のスライス公式 -/

/-- p₁L₂ のスライス公式: pOpC₁(L₂ψ₃) = −ħ²·[(x₀·(−1/(2σ₁²)) − g₀) + (x₀g₁ − x₁g₀)g₁]·ψ₃ -/
theorem q3_psi3_pOpC_LGenC_2 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) 1 (fun y => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
        ((((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ)
          - q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))
          + (((x 0 : ℝ) : ℂ) * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
            - ((x 1 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0))
            * q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1))
        * q3Psi3 σ x₀ p₀ hbar x := by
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
  have hd0 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 0 (Function.update x 1 t)
      = q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 0 (Function.update x 1 t)).deriv
    have h0 : (Function.update x 1 t) 0 = x 0 := by
      rw [Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
    rw [h0] at h
    exact h
  have hFeq : (fun t => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 1 t))
      = fun t => -Complex.I * (hbar : ℂ) * (((x 0 : ℝ) : ℂ)
          * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar t
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t))
          - ((t : ℝ) : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t))) := by
    funext t
    have h01 : (Function.update x 1 t) 0 = x 0 := by
      rw [Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
    have h11 : (Function.update x 1 t) 1 = t := Function.update_self 1 t x
    simp only [LGenC, radRotGenC, cross3C, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hd1 t, hd0 t, h01, h11]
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
        * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          * q3Psi3 σ x₀ p₀ hbar (Function.update x 1 t)))
      (1 * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)
        + ((x 1 : ℝ) : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x))) (x 1) := by
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 (x 1) :=
      (hasDerivAt_id (x 1)).ofReal_comp
    have h := hid.mul (hBder.const_mul (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)))
    simpa only [Function.update_eq_self] using h
  have hF : HasDerivAt (fun t => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 1 t))
      (-Complex.I * (hbar : ℂ) * ((((x 0 : ℝ) : ℂ)
          * ((((-1 / (2 * σ 1 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
            + q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1)
              * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x)))
          - (1 * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)
            + ((x 1 : ℝ) : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
              * (q3PsiG (σ 1) (x₀ 1) (p₀ 1) hbar (x 1) * q3Psi3 σ x₀ p₀ hbar x))))) (x 1) := by
    rw [hFeq]
    exact ((hgB.const_mul ((x 0 : ℝ) : ℂ)).sub htgB).const_mul (-Complex.I * (hbar : ℂ))
  have hII : (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ)) = -((hbar : ℂ)) ^ 2 := by
    rw [show (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ))
        = (Complex.I * Complex.I) * ((hbar : ℂ) * (hbar : ℂ)) from by ring,
      Complex.I_mul_I]
    ring
  show -Complex.I * (hbar : ℂ) * deriv (fun t => LGenC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar)
      (Function.update x 1 t)) (x 1) = _
  rw [hF.deriv, ← mul_assoc, hII]
  ring

set_option maxHeartbeats 800000 in
/-- p₂L₁ のスライス公式: pOpC₂(L₁ψ₃) = −ħ²·[(g₀ − x₀·(−1/(2σ₂²))) + (x₂g₀ − x₀g₂)g₂]·ψ₃ -/
theorem q3_psi3_pOpC_LGenC_1 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (x : Fin 3 → ℝ) :
    pOpC (hbar : ℂ) 2 (fun y => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) y) x
      = -((hbar : ℂ)) ^ 2 *
        ((q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          - ((x 0 : ℝ) : ℂ) * (((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ))
          + (((x 2 : ℝ) : ℂ) * q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
            - ((x 0 : ℝ) : ℂ) * q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2))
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
  have hd0 : ∀ t : ℝ, pderivSliceC (q3Psi3 σ x₀ p₀ hbar) 0 (Function.update x 2 t)
      = q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
        * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t) := by
    intro t
    have h := (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ 0 (Function.update x 2 t)).deriv
    have h0 : (Function.update x 2 t) 0 = x 0 := by
      rw [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
    rw [h0] at h
    exact h
  have hFeq : (fun t => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 2 t))
      = fun t => -Complex.I * (hbar : ℂ) * (((t : ℝ) : ℂ)
          * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t))
          - ((x 0 : ℝ) : ℂ) * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar t
            * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t))) := by
    funext t
    have h02 : (Function.update x 2 t) 0 = x 0 := by
      rw [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
    have h22 : (Function.update x 2 t) 2 = t := Function.update_self 2 t x
    simp only [LGenC, radRotGenC, cross3C, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons]
    rw [hd2 t, hd0 t, h02, h22]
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
        * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          * q3Psi3 σ x₀ p₀ hbar (Function.update x 2 t)))
      (1 * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0) * q3Psi3 σ x₀ p₀ hbar x)
        + ((x 2 : ℝ) : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
          * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x))) (x 2) := by
    have hid : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 (x 2) :=
      (hasDerivAt_id (x 2)).ofReal_comp
    have h := hid.mul (hBder.const_mul (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)))
    simpa only [Function.update_eq_self] using h
  have hF : HasDerivAt (fun t => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) (Function.update x 2 t))
      (-Complex.I * (hbar : ℂ) * ((1 * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
            * q3Psi3 σ x₀ p₀ hbar x)
            + ((x 2 : ℝ) : ℂ) * (q3PsiG (σ 0) (x₀ 0) (p₀ 0) hbar (x 0)
              * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x)))
          - (((x 0 : ℝ) : ℂ)
            * ((((-1 / (2 * σ 2 ^ 2) : ℝ)) : ℂ) * q3Psi3 σ x₀ p₀ hbar x
              + q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2)
                * (q3PsiG (σ 2) (x₀ 2) (p₀ 2) hbar (x 2) * q3Psi3 σ x₀ p₀ hbar x))))) (x 2) := by
    rw [hFeq]
    exact ((htgB.sub (hgB.const_mul ((x 0 : ℝ) : ℂ))).const_mul (-Complex.I * (hbar : ℂ)))
  have hII : (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ)) = -((hbar : ℂ)) ^ 2 := by
    rw [show (-Complex.I * (hbar : ℂ)) * (-Complex.I * (hbar : ℂ))
        = (Complex.I * Complex.I) * ((hbar : ℂ) * (hbar : ℂ)) from by ring,
      Complex.I_mul_I]
    ring
  show -Complex.I * (hbar : ℂ) * deriv (fun t => LGenC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar)
      (Function.update x 2 t)) (x 2) = _
  rw [hF.deriv, ← mul_assoc, hII]
  ring

end CFT.Q3
