/-
Q3:水素原子 ― 第33段(波束上の期待値としての古典対応・第3段:
3次元ガウス波束への拡張と一次モーメント)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」の 3 次元への拡張。
3 次元ガウス波束を座標ごとの 1 次元波束の積

  ψ₃(x) = ∏ j, ψ(σⱼ, x₀ⱼ, p₀ⱼ, ħ; xⱼ)

として定義し、(i) 密度 |ψ₃|² は座標ごとの密度の積、
(ii) 規格化 ∫|ψ₃|² = 1、(iii) ⟨xⱼ⟩ = x₀ⱼ、
(iv) スライス微分 ∂ⱼψ₃ = gⱼ·ψ₃（gⱼ は 1 次元の ψ'/ψ）、
(v) ⟨pⱼ⟩ = p₀ⱼ を示す。すなわち 3 次元波束は古典の相空間点
(x₀, p₀) にピークする。核は Fubini の有限積版
`MeasureTheory.integral_fintype_prod_eq_prod` と、
1 座標だけを変えた積の分解 (`Function.update` + `Finset.mul_prod_erase`)。

sympy による照合(2026-11-29): 密度の積への分解、規格化 1、
⟨xⱼ⟩ = x₀ⱼ、⟨pⱼ⟩ = p₀ⱼ、二次モーメント ⟨(xⱼ−x₀ⱼ)²⟩ = σⱼ²
(具体例 σ = (1,2,1), x₀ = (1,−1,2), p₀ = (1/2,1,2), ħ = 1。
⟨x₁⟩・⟨p₁⟩ の sympy の出力は erf+erfc の形で残るが
erf+erfc = 1 により期待値に一致することを数値でも確認)
/tmp/q3_33_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): 3 次元の二次モーメント
(⟨(xⱼ−x₀ⱼ)²⟩ = σⱼ²・⟨pⱼ²⟩ = p₀ⱼ² + ħ²/(4σⱼ²))、
⟨L⟩・⟨A'⟩ の評価、作用素ノルムでの一様な極限。
-/
import CFT.Quantum.Q3WavePacketMoments
import CFT.Quantum.Q3RotGenDeriv
import Mathlib.MeasureTheory.Integral.Pi

open Real

namespace CFT.Q3

/-- 3次元ガウス波束: 座標ごとの1次元波束の積 -/
noncomputable def q3Psi3 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ∏ j, q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)

/-- 1座標だけを変えた積の点での評価 -/
theorem q3_prod_update_apply {β : Type*} [CommMonoid β] (d : Fin 3 → ℝ → β)
    (g : ℝ → β) (j : Fin 3) (x : Fin 3 → ℝ) :
    (∏ i, (Function.update d j g) i (x i))
      = g (x j) * ∏ i ∈ Finset.univ.erase j, d i (x i) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (Function.update d j g) i (x i))
    (Finset.mem_univ j)]
  congr 1
  · simp only [Function.update_self]
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- 1座標だけを変えた積の積分 (Fubini の有限積版) -/
theorem q3_integral_prod_update {𝕜 : Type*} [RCLike 𝕜] (d : Fin 3 → ℝ → 𝕜)
    (g : ℝ → 𝕜) (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, (∏ i, (Function.update d j g) i (x i))
      = (∫ t, g t) * ∏ i ∈ Finset.univ.erase j, ∫ t, d i t := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  have hfun : (fun i => ∫ t, (Function.update d j g) i t)
      = Function.update (fun i => ∫ t, d i t) j (∫ t, g t) := by
    funext i
    by_cases hij : i = j
    · subst hij; simp [Function.update_self]
    · simp [Function.update_of_ne hij]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ j)]
  simp only [Finset.sdiff_singleton_eq_erase]

/-- 3次元波束の密度は座標ごとの密度の積 -/
theorem q3_psi3_density (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (x : Fin 3 → ℝ) :
    Complex.normSq (q3Psi3 σ x₀ p₀ hbar x)
      = ∏ j, Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) := by
  simp only [q3Psi3, Complex.normSq_eq_abs, Complex.abs_prod, ← Finset.prod_pow]

/-- 3次元波束は規格化されている: ∫ |ψ₃|² = 1 -/
theorem q3_psi3_normalized (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i) :
    ∫ x : Fin 3 → ℝ, Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) = 1 := by
  have hfun : (fun x : Fin 3 → ℝ => Complex.normSq (q3Psi3 σ x₀ p₀ hbar x))
      = fun x => ∏ j, Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) :=
    funext fun x => q3_psi3_density σ x₀ p₀ hbar x
  have h1 : ∀ j : Fin 3,
      ∫ x : ℝ, Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar x) = 1 :=
    fun j => q3_psi_normalized (σ j) (x₀ j) (p₀ j) hbar (hσ j)
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_prod (Fin 3)
    (fun j t => Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))]
  simp only [h1, Finset.prod_const_one]

/-- 位置の期待値 ⟨xⱼ⟩ = x₀ⱼ -/
theorem q3_psi3_expectation_x (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, x j * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) = x₀ j := by
  have hfun : (fun x : Fin 3 → ℝ => x j * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x))
      = fun x => ∏ i, (Function.update
          (fun i t => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) j
          (fun t => t * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))) i (x i) := by
    funext x
    rw [q3_prod_update_apply, q3_psi3_density,
      ← Finset.mul_prod_erase Finset.univ
        (fun i => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)))
        (Finset.mem_univ j)]
    ring
  have h1 : (∫ t : ℝ, t * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t)) = x₀ j :=
    q3_psi_expectation_x (σ j) (x₀ j) (p₀ j) hbar (hσ j)
  have h2 : ∀ i ∈ Finset.univ.erase j,
      (∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) = 1 :=
    fun i _ => q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i)
  rw [hfun, q3_integral_prod_update, h1, Finset.prod_eq_one h2, mul_one]

/-- スライスでの波束の分解: j 座標だけが t に依存する -/
theorem q3_psi3_slice_eq (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (j : Fin 3) (x : Fin 3 → ℝ)
    (t : ℝ) :
    q3Psi3 σ x₀ p₀ hbar (Function.update x j t)
      = q3Psi (σ j) (x₀ j) (p₀ j) hbar t
        * ∏ i ∈ Finset.univ.erase j, q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i) := by
  have h1 : q3Psi3 σ x₀ p₀ hbar (Function.update x j t)
      = q3Psi (σ j) (x₀ j) (p₀ j) hbar t
        * ∏ i ∈ Finset.univ.erase j,
          q3Psi (σ i) (x₀ i) (p₀ i) hbar (Function.update x j t i) := by
    simp only [q3Psi3]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => q3Psi (σ i) (x₀ i) (p₀ i) hbar (Function.update x j t i))
      (Finset.mem_univ j)]
    simp only [Function.update_self]
  rw [h1]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- 3次元波束のスライス微分: ∂ⱼψ₃ = gⱼ·ψ₃ -/
theorem q3_psi3_hasDerivAt_slice (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x j t))
      ((((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ)) *
        q3Psi3 σ x₀ p₀ hbar x) (x j) := by
  have hpsi3 : q3Psi3 σ x₀ p₀ hbar x
      = q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)
        * ∏ i ∈ Finset.univ.erase j, q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i) := by
    have h := q3_psi3_slice_eq σ x₀ p₀ hbar j x (x j)
    rwa [Function.update_eq_self] at h
  have hder : HasDerivAt (fun t => q3Psi (σ j) (x₀ j) (p₀ j) hbar t
        * ∏ i ∈ Finset.univ.erase j, q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i))
      ((((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ)) *
        q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)
        * ∏ i ∈ Finset.univ.erase j, q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) (x j) :=
    (q3_psi_hasDerivAt (σ j) (x₀ j) (p₀ j) hbar (hσ j) (x j)).mul_const _
  have hfun : (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x j t))
      =ᶠ[nhds (x j)] (fun t => q3Psi (σ j) (x₀ j) (p₀ j) hbar t
        * ∏ i ∈ Finset.univ.erase j, q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) :=
    Filter.EventuallyEq.of_eq (funext fun t => q3_psi3_slice_eq σ x₀ p₀ hbar j x t)
  have hder2 := hder.congr_of_eventuallyEq hfun
  apply hder2.congr_deriv
  rw [hpsi3]
  ring

/-- 運動量の期待値 ⟨pⱼ⟩ = p₀ⱼ -/
theorem q3_psi3_expectation_p (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x = (p₀ j : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
      = (starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) *
          (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) (x j)))
        * ∏ i ∈ Finset.univ.erase j,
          ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ) := by
    intro x
    have hderiv : deriv (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x j t)) (x j)
        = (((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ)) *
          q3Psi3 σ x₀ p₀ hbar x :=
      (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ j x).deriv
    have hderiv1 : deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) (x j)
        = (((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ)) *
          q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j) :=
      (q3_psi_hasDerivAt (σ j) (x₀ j) (p₀ j) hbar (hσ j) (x j)).deriv
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hconj1 : starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) *
          q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)
        = ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hLHS : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          (-Complex.I * (hbar : ℂ) *
            ((((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ)) *
              q3Psi3 σ x₀ p₀ hbar x))
        = (-Complex.I * (hbar : ℂ) *
            (((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ))) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [← hconj]; ring
    have hRHS1 : starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) *
          (-Complex.I * (hbar : ℂ) *
            ((((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ)) *
              q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)))
        = (-Complex.I * (hbar : ℂ) *
            (((-(x j - x₀ j) / (2 * σ j ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ j / hbar : ℝ) : ℂ))) *
          ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j)) : ℝ) : ℂ) := by
      rw [← hconj1]; ring
    simp only [pOpC, pderivSliceC]
    rw [hderiv, hLHS, hderiv1, hRHS1, q3_psi3_density, Complex.ofReal_prod,
      ← Finset.mul_prod_erase Finset.univ
        (fun i => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ))
        (Finset.mem_univ j)]
    ring
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      = fun x => ∏ i, (Function.update
          (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) j
          (fun t => starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
            (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) t))) i (x i) := by
    funext x
    rw [q3_prod_update_apply]
    exact hpoint x
  have h1 : (∫ t : ℝ, starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) t)) = (p₀ j : ℂ) :=
    q3_psi_expectation_p (σ j) (x₀ j) (p₀ j) hbar (hσ j) hh
  have h2 : ∀ i ∈ Finset.univ.erase j,
      (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) = 1 := by
    intro i _
    have h := q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i)
    have hof : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ))
        = ((∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, h, Complex.ofReal_one]
  rw [hfun, q3_integral_prod_update, h1, Finset.prod_eq_one h2, mul_one]

/-- 3次元波束の一次モーメント: 波束は古典の相空間点 (x₀, p₀) にピークする -/
theorem q3_wavepacket3_classical_first_moments (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    (∀ j, ∫ x : Fin 3 → ℝ, x j * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) = x₀ j) ∧
    (∀ j, ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x = (p₀ j : ℂ)) :=
  ⟨fun j => q3_psi3_expectation_x σ x₀ p₀ hbar hσ j,
   fun j => q3_psi3_expectation_p σ x₀ p₀ hbar hσ hh j⟩

end CFT.Q3
