/-
Q3:水素原子 ― 第35段(波束上の期待値としての古典対応・第5段:
交差モーメント ⟨xⱼpₖ⟩ と角運動量の期待値 ⟨L⟩ = x₀ × p₀)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」の 3 次元への
拡張の第 3 段。3 次元ガウス波束 ψ₃ について、(i) 1 次元の交差モーメント
⟨xp⟩ = x₀p₀ + iħ/2、(ii) 3 次元の交差モーメント ⟨xⱼpₖ⟩ = x₀ⱼp₀ₖ
(j ≠ k)・⟨xⱼpⱼ⟩ = x₀ⱼp₀ⱼ + iħ/2、(iii) 角運動量の期待値
⟨L⟩ = x₀ × p₀ (L = x × p、p はスライス微分による運動量作用素) を示す。
核は 1 次元の ⟨xp⟩ と Fubini の有限積版による 2 座標の分離
(`q3_integral_prod_update_two`)。j ≠ k の交差項では iħ/2 の項が
現れず、⟨L⟩ はちょうど古典の x₀ × p₀ になる。

sympy による照合(2026-11-30): 1 次元の ∫xD = x₀・∫x(x−x₀)D = σ²・
∫(x−x₀)²D = σ²・∫(x−x₀)D = 0、⟨xp⟩ = x₀p₀ + iħ/2、具体例
σ = (1,2,1), x₀ = (1,−1,2), p₀ = (1/2,1,2), ħ = 1 について
⟨xⱼpₖ⟩ の 9 成分と ⟨L⟩ = (−4, −1, 3/2) = x₀ × p₀ を確認
(/tmp/q3_35_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): ⟨A'⟩ の評価、作用素ノルムでの
一様な極限。⟨A'⟩ は ⟨r̂⟩ を含み、ガウス波束上の ⟨r̂⟩ は erf を
含む非初等的な形になるため、本段の交差モーメントの道具だけでは
届かない(次段以降で別途扱う)。
-/
import CFT.Quantum.Q3WavePacket3DSecondMoments
import CFT.Quantum.Q3LRLConservation

open Real

namespace CFT.Q3

/-- 1 次元の交差モーメント ⟨xp⟩ = x₀p₀ + iħ/2 -/
theorem q3_psi_expectation_xp (σ x₀ p₀ hbar : ℝ) (hσ : 0 < σ) (hh : hbar ≠ 0) :
    ∫ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        ((x : ℂ) * (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x))
      = ((x₀ * p₀ : ℝ) : ℂ) + Complex.I * ((hbar / 2 : ℝ) : ℂ) := by
  have hIntMul : MeasureTheory.Integrable
      (fun x : ℝ => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) :=
    q3_density_mul_integrable σ x₀ p₀ hbar hσ
  have hIntSq : MeasureTheory.Integrable
      (fun x : ℝ => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) :=
    q3_density_sq_integrable σ x₀ p₀ hbar hσ
  have hIntD : MeasureTheory.Integrable
      (fun x : ℝ => Complex.normSq (q3Psi σ x₀ p₀ hbar x)) :=
    q3_density_integrable σ x₀ p₀ hbar hσ
  have hIntX : MeasureTheory.Integrable
      (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hfun : (fun x : ℝ => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
          + x₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
      funext x
      ring
    rw [hfun]
    exact hIntMul.add (hIntD.const_mul x₀)
  have hIntXX0 : MeasureTheory.Integrable
      (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
    have hfun : (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
          + x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hfun]
    exact hIntSq.add (hIntMul.const_mul x₀)
  have hInt1 : MeasureTheory.Integrable
      (fun x : ℝ => ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    have hfun : (fun x : ℝ => ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = fun x => ((p₀ * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) : ℝ) : ℂ) := by
      funext x
      congr 1
      ring
    rw [hfun]
    exact (hIntX.const_mul p₀).ofReal
  have hInt2 : MeasureTheory.Integrable
      (fun x : ℝ => Complex.I * ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    have hfun : (fun x : ℝ => (hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ))
        = fun x => (hbar / (2 * σ ^ 2)) *
          (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    have hreal : MeasureTheory.Integrable
        (fun x : ℝ => (hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ)) := by
      rw [hfun]
      exact hIntXX0.const_mul _
    exact (hreal.ofReal).const_mul Complex.I
  have hpoint : ∀ x : ℝ, starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        ((x : ℂ) * (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x))
      = ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) +
        Complex.I * ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    intro x
    have hderiv : deriv (q3Psi σ x₀ p₀ hbar) x
        = (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ)) *
          q3Psi σ x₀ p₀ hbar x :=
      (q3_psi_hasDerivAt σ x₀ p₀ hbar hσ x).deriv
    have hph : ((p₀ / hbar : ℝ) : ℂ) * (hbar : ℂ) = (p₀ : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hh]
    have hscalar : -Complex.I * (hbar : ℂ) *
          (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ / hbar : ℝ) : ℂ))
        = (p₀ : ℂ) + Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) : ℝ) : ℂ) := by
      have e1 : -Complex.I * (hbar : ℂ) * ((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ)
          = Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) : ℝ) : ℂ) := by
        push_cast
        ring
      have e2 : -Complex.I * (hbar : ℂ) * (Complex.I * ((p₀ / hbar : ℝ) : ℂ)) = (p₀ : ℂ) := by
        have hrw : -Complex.I * (hbar : ℂ) * (Complex.I * ((p₀ / hbar : ℝ) : ℂ))
            = (-Complex.I * Complex.I) * ((hbar : ℂ) * ((p₀ / hbar : ℝ) : ℂ)) := by ring
        rw [hrw]
        have hII : -Complex.I * Complex.I = 1 := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        rw [hII, one_mul, mul_comm, hph]
      rw [mul_add, e1, e2, add_comm]
    have hconj : starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) * q3Psi σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hderiv]
    calc starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
          ((x : ℂ) * (-Complex.I * (hbar : ℂ) * (((( -(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) +
            Complex.I * ((p₀ / hbar : ℝ) : ℂ)) * q3Psi σ x₀ p₀ hbar x)))
        = (x : ℂ) * ((-Complex.I * (hbar : ℂ) * (((-(x - x₀) / (2 * σ ^ 2) : ℝ) : ℂ) +
            Complex.I * ((p₀ / hbar : ℝ) : ℂ))) *
          (starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) * q3Psi σ x₀ p₀ hbar x)) := by ring
      _ = (x : ℂ) * (((p₀ : ℂ) + Complex.I * ((hbar / (2 * σ ^ 2) * (x - x₀) : ℝ) : ℂ)) *
          ((Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by rw [hscalar, hconj]
      _ = ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) +
          Complex.I * ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
        push_cast
        ring
  have hfun : (fun x : ℝ => starRingEnd ℂ (q3Psi σ x₀ p₀ hbar x) *
        ((x : ℂ) * (-Complex.I * (hbar : ℂ) * deriv (q3Psi σ x₀ p₀ hbar) x)))
      = fun x => ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) +
        Complex.I * ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
    funext hpoint
  rw [hfun, MeasureTheory.integral_add hInt1 hInt2]
  have hval1 : (∫ x : ℝ, ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = ((x₀ * p₀ : ℝ) : ℂ) := by
    have h1 : (∫ x : ℝ, ((x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h1]
    have h2 : (∫ x : ℝ, x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = p₀ * x₀ := by
      have hfun2 : (fun x : ℝ => x * p₀ * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => p₀ * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
        funext x
        ring
      rw [hfun2]
      have hsmul : (∫ x : ℝ, p₀ * (x * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = p₀ * ∫ x : ℝ, x * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul p₀
          (fun x => x * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul, q3_psi_expectation_x σ x₀ p₀ hbar hσ]
    rw [h2, mul_comm]
  have hvalXX0 : (∫ x : ℝ, x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      = σ ^ 2 := by
    have hfun2 : (fun x : ℝ => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
        = fun x => (x - x₀) ^ 2 * Complex.normSq (q3Psi σ x₀ p₀ hbar x)
          + x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
      funext x
      ring
    rw [hfun2, MeasureTheory.integral_add hIntSq (hIntMul.const_mul x₀),
      q3_density_second_moment σ x₀ p₀ hbar hσ]
    have h2 : (∫ x : ℝ, x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))) = 0 := by
      have hsmul : (∫ x : ℝ, x₀ * ((x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = x₀ * ∫ x : ℝ, (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul x₀
          (fun x => (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul, q3_density_first_moment_zero σ x₀ p₀ hbar hσ, mul_zero]
    rw [h2, add_zero]
  have hval2 : (∫ x : ℝ, Complex.I * ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
      = Complex.I * ((hbar / 2 : ℝ) : ℂ) := by
    have hsmul : (∫ x : ℝ, Complex.I * ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = Complex.I * (∫ x : ℝ, ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
      simpa only [smul_eq_mul] using MeasureTheory.integral_smul Complex.I
        (fun x => ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
    rw [hsmul]
    have h2 : (∫ x : ℝ, ((hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ))
        = ((∫ x : ℝ, hbar / (2 * σ ^ 2) * x * (x - x₀) *
          Complex.normSq (q3Psi σ x₀ p₀ hbar x) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h2]
    have h3 : (∫ x : ℝ, hbar / (2 * σ ^ 2) * x * (x - x₀) *
        Complex.normSq (q3Psi σ x₀ p₀ hbar x)) = hbar / 2 := by
      have hfun2 : (fun x : ℝ => hbar / (2 * σ ^ 2) * x * (x - x₀) *
            Complex.normSq (q3Psi σ x₀ p₀ hbar x))
          = fun x => (hbar / (2 * σ ^ 2)) *
            (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)) := by
        funext x
        ring
      rw [hfun2]
      have hsmul2 : (∫ x : ℝ, (hbar / (2 * σ ^ 2)) *
            (x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x)))
          = (hbar / (2 * σ ^ 2)) *
            ∫ x : ℝ, x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x) := by
        simpa only [smul_eq_mul] using MeasureTheory.integral_smul (hbar / (2 * σ ^ 2))
          (fun x => x * (x - x₀) * Complex.normSq (q3Psi σ x₀ p₀ hbar x))
      rw [hsmul2, hvalXX0]
      have hσ2 : (2:ℝ) * σ ^ 2 ≠ 0 := by positivity
      have hhalf : σ ^ 2 / (2 * σ ^ 2) = 1 / 2 := by
        rw [div_eq_div_iff hσ2 (by norm_num : (2:ℝ) ≠ 0)]
        ring
      rw [div_mul_eq_mul_div, mul_div_assoc, hhalf]
      ring
    rw [h3]
  rw [hval1, hval2]

/-- 2 座標だけを変えた積の積分 (Fubini の有限積版、2 段) -/
theorem q3_integral_prod_update_two {𝕜 : Type*} [RCLike 𝕜] (d : Fin 3 → ℝ → 𝕜)
    (g₁ g₂ : ℝ → 𝕜) (j k : Fin 3) (hjk : j ≠ k) :
    ∫ x : Fin 3 → ℝ, (∏ i, (Function.update (Function.update d k g₂) j g₁) i (x i))
      = (∫ t, g₁ t) * ((∫ t, g₂ t) * ∏ i ∈ (Finset.univ.erase j).erase k, ∫ t, d i t) := by
  rw [q3_integral_prod_update]
  have hkmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j)
    (fun i => ∫ t, (Function.update d k g₂) i t) hkmem]
  have hkk : (∫ t, (Function.update d k g₂) k t) = ∫ t, g₂ t := by
    simp only [Function.update_self]
  have hprod : ∏ i ∈ (Finset.univ.erase j).erase k, (∫ t, (Function.update d k g₂) i t)
      = ∏ i ∈ (Finset.univ.erase j).erase k, ∫ t, d i t := by
    apply Finset.prod_congr rfl
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp only [Function.update_of_ne hik]
  rw [hkk, hprod]

/-- 3 次元波束の運動量被積分関数の座標分離 -/
theorem q3_psi3_p_integrand_factor (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) (k : Fin 3) (x : Fin 3 → ℝ) :
    starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) k (q3Psi3 σ x₀ p₀ hbar) x
      = (starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)) *
          (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) (x k)))
        * ∏ i ∈ Finset.univ.erase k,
          ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ) := by
  have hderiv : deriv (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x k t)) (x k)
      = (((-(x k - x₀ k) / (2 * σ k ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ k / hbar : ℝ) : ℂ)) *
        q3Psi3 σ x₀ p₀ hbar x :=
    (q3_psi3_hasDerivAt_slice σ x₀ p₀ hbar hσ k x).deriv
  have hderiv1 : deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) (x k)
      = (((-(x k - x₀ k) / (2 * σ k ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ k / hbar : ℝ) : ℂ)) *
        q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k) :=
    (q3_psi_hasDerivAt (σ k) (x₀ k) (p₀ k) hbar (hσ k) (x k)).deriv
  have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
      = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have hconj1 : starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)) *
        q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)
      = ((Complex.normSq (q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)) : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have hLHS : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        (-Complex.I * (hbar : ℂ) *
          ((((-(x k - x₀ k) / (2 * σ k ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ k / hbar : ℝ) : ℂ)) *
            q3Psi3 σ x₀ p₀ hbar x))
      = (-Complex.I * (hbar : ℂ) *
          (((-(x k - x₀ k) / (2 * σ k ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ k / hbar : ℝ) : ℂ))) *
        ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
    rw [← hconj]; ring
  have hRHS1 : starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)) *
        (-Complex.I * (hbar : ℂ) *
          ((((-(x k - x₀ k) / (2 * σ k ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ k / hbar : ℝ) : ℂ)) *
            q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)))
      = (-Complex.I * (hbar : ℂ) *
          (((-(x k - x₀ k) / (2 * σ k ^ 2) : ℝ) : ℂ) + Complex.I * ((p₀ k / hbar : ℝ) : ℂ))) *
        ((Complex.normSq (q3Psi (σ k) (x₀ k) (p₀ k) hbar (x k)) : ℝ) : ℂ) := by
    rw [← hconj1]; ring
  simp only [pOpC, pderivSliceC]
  rw [hderiv, hLHS, hderiv1, hRHS1, q3_psi3_density, Complex.ofReal_prod,
    ← Finset.mul_prod_erase Finset.univ
      (fun i => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ))
      (Finset.mem_univ k)]
  ring

/-- 3 次元の交差モーメント ⟨xⱼpₖ⟩ = x₀ⱼp₀ₖ (j ≠ k) -/
theorem q3_psi3_expectation_xp_ne (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) (j k : Fin 3) (hjk : j ≠ k) :
    ∫ x : Fin 3 → ℝ, (x j : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) k (q3Psi3 σ x₀ p₀ hbar) x)
      = ((x₀ j * p₀ k : ℝ) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ => (x j : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) k (q3Psi3 σ x₀ p₀ hbar) x))
      = fun x => ∏ i, (Function.update (Function.update
          (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) k
          (fun t => starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar t) *
            (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) t))) j
          (fun t => (t : ℂ) * ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ)))
        i (x i) := by
    funext x
    rw [q3_psi3_p_integrand_factor σ x₀ p₀ hbar hσ hh k x, q3_prod_update_apply]
    have hkmem : k ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase j)
      (fun i => (Function.update
          (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) k
          (fun t => starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar t) *
            (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) t))) i (x i))
      hkmem]
    simp only [Function.update_self]
    have hprod : ∏ i ∈ (Finset.univ.erase j).erase k,
          (Function.update
            (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) k
            (fun t => starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar t) *
              (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) t))) i (x i)
        = ∏ i ∈ (Finset.univ.erase j).erase k,
            ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp only [Function.update_of_ne hik]
    rw [hprod]
    have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase k)
      (fun i => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ)) hjmem,
      Finset.erase_right_comm]
    ring
  rw [hfun, q3_integral_prod_update_two
    (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ))
    (fun t => (t : ℂ) * ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ))
    (fun t => starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar t) *
      (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) t)) j k hjk]
  have h1 : (∫ t : ℝ, (t : ℂ) * ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ))
      = ((x₀ j : ℝ) : ℂ) := by
    have hcast : (fun t : ℝ => (t : ℂ) *
          ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ))
        = fun t => ((t * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ) := by
      funext t
      push_cast
      ring
    have hof : (∫ t : ℝ, ((t * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ))
        = ((∫ t : ℝ, t * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcast, hof, q3_psi_expectation_x (σ j) (x₀ j) (p₀ j) hbar (hσ j)]
  have h2 : (∫ t : ℝ, starRingEnd ℂ (q3Psi (σ k) (x₀ k) (p₀ k) hbar t) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ k) (x₀ k) (p₀ k) hbar) t))
      = (p₀ k : ℂ) :=
    q3_psi_expectation_p (σ k) (x₀ k) (p₀ k) hbar (hσ k) hh
  have h3 : ∏ i ∈ (Finset.univ.erase j).erase k,
        (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have hof : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ))
        = ((∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i), Complex.ofReal_one]
  rw [h1, h2, h3]
  push_cast
  ring

/-- 3 次元の交差モーメント ⟨xⱼpⱼ⟩ = x₀ⱼp₀ⱼ + iħ/2 -/
theorem q3_psi3_expectation_xp_eq (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, (x j : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      = ((x₀ j * p₀ j : ℝ) : ℂ) + Complex.I * ((hbar / 2 : ℝ) : ℂ) := by
  have hfun : (fun x : Fin 3 → ℝ => (x j : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x))
      = fun x => ∏ i, (Function.update
          (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) j
          (fun t => (t : ℂ) * (starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
            (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) t)))) i (x i) := by
    funext x
    rw [q3_prod_update_apply, q3_psi3_p_integrand_factor σ x₀ p₀ hbar hσ hh j x]
    ring
  rw [hfun, q3_integral_prod_update]
  have h1 : (∫ t : ℝ, (t : ℂ) * (starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
        (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) t)))
      = ((x₀ j * p₀ j : ℝ) : ℂ) + Complex.I * ((hbar / 2 : ℝ) : ℂ) := by
    have hcast : (fun t : ℝ => (t : ℂ) * (starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
          (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) t)))
        = fun t => starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
          ((t : ℂ) * (-Complex.I * (hbar : ℂ) * deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) t)) := by
      funext t
      ring
    rw [hcast]
    exact q3_psi_expectation_xp (σ j) (x₀ j) (p₀ j) hbar (hσ j) hh
  have h2 : ∏ i ∈ Finset.univ.erase j,
        (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have hof : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ))
        = ((∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i), Complex.ofReal_one]
  rw [h1, h2, mul_one]

/-- 角運動量の期待値 ⟨L⟩ = ⟨x × p⟩ (成分表示).
    注意: `∫ x, f x - ∫ y, g y` は `∫ x, (f x - ∫ y, g y)` と解釈されるため、
    各積分を括弧で囲むこと。 -/
noncomputable def q3AngMomExpectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) : Fin 3 → ℂ :=
  ![(∫ x : Fin 3 → ℝ, (x 1 : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x))
      - (∫ x : Fin 3 → ℝ, (x 2 : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x)),
    (∫ x : Fin 3 → ℝ, (x 2 : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x))
      - (∫ x : Fin 3 → ℝ, (x 0 : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 2 (q3Psi3 σ x₀ p₀ hbar) x)),
    (∫ x : Fin 3 → ℝ, (x 0 : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 1 (q3Psi3 σ x₀ p₀ hbar) x))
      - (∫ x : Fin 3 → ℝ, (x 1 : ℂ) * (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpC (hbar : ℂ) 0 (q3Psi3 σ x₀ p₀ hbar) x))]

/-- ⟨L⟩ の第 0 成分: ⟨x₁p₂⟩ − ⟨x₂p₁⟩ = x₀₁p₀₂ − x₀₂p₀₁ -/
theorem q3_angMom_expectation_0 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    q3AngMomExpectation σ x₀ p₀ hbar 0 = ((cross3 x₀ p₀ 0 : ℝ) : ℂ) := by
  simp only [q3AngMomExpectation, cross3, Matrix.cons_val_zero, Matrix.head_cons]
  rw [q3_psi3_expectation_xp_ne σ x₀ p₀ hbar hσ hh 1 2 (by decide),
    q3_psi3_expectation_xp_ne σ x₀ p₀ hbar hσ hh 2 1 (by decide)]
  push_cast
  ring

/-- ⟨L⟩ の第 1 成分: ⟨x₂p₀⟩ − ⟨x₀p₂⟩ = x₀₂p₀₀ − x₀₀p₀₂ -/
theorem q3_angMom_expectation_1 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    q3AngMomExpectation σ x₀ p₀ hbar 1 = ((cross3 x₀ p₀ 1 : ℝ) : ℂ) := by
  simp only [q3AngMomExpectation, cross3, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.tail_cons]
  rw [q3_psi3_expectation_xp_ne σ x₀ p₀ hbar hσ hh 2 0 (by decide),
    q3_psi3_expectation_xp_ne σ x₀ p₀ hbar hσ hh 0 2 (by decide)]
  push_cast
  ring

/-- ⟨L⟩ の第 2 成分: ⟨x₀p₁⟩ − ⟨x₁p₀⟩ = x₀₀p₀₁ − x₀₁p₀₀ -/
theorem q3_angMom_expectation_2 (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    q3AngMomExpectation σ x₀ p₀ hbar 2 = ((cross3 x₀ p₀ 2 : ℝ) : ℂ) := by
  simp only [q3AngMomExpectation, cross3, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.cons_val_zero, Matrix.tail_cons]
  rw [q3_psi3_expectation_xp_ne σ x₀ p₀ hbar hσ hh 0 1 (by decide),
    q3_psi3_expectation_xp_ne σ x₀ p₀ hbar hσ hh 1 0 (by decide)]
  push_cast
  ring

/-- 角運動量の期待値: ⟨L⟩ = x₀ × p₀ — 波束は古典の角運動量にピークする -/
theorem q3_wavepacket_angular_momentum_expectation (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    q3AngMomExpectation σ x₀ p₀ hbar
      = fun j => ((cross3 x₀ p₀ j : ℝ) : ℂ) := by
  funext j
  fin_cases j
  · exact q3_angMom_expectation_0 σ x₀ p₀ hbar hσ hh
  · exact q3_angMom_expectation_1 σ x₀ p₀ hbar hσ hh
  · exact q3_angMom_expectation_2 σ x₀ p₀ hbar hσ hh

end CFT.Q3
