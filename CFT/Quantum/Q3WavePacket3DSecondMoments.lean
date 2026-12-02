/-
Q3:水素原子 ― 第34段(波束上の期待値としての古典対応・第4段:
3次元ガウス波束の二次モーメントと不確定性関係の飽和)

命題帳 Q3 の残りだった「波束上の期待値としての古典対応」の 3 次元への拡張の
第 2 段。3 次元ガウス波束 ψ₃ について、(i) 位置の二次モーメント
⟨(xⱼ−x₀ⱼ)²⟩ = σⱼ²、(ii) 運動量の二乗の期待値 ⟨pⱼ²⟩ = p₀ⱼ² + ħ²/(4σⱼ²)
(ここで pⱼ² はスライス二階微分による pOpSqC)、(iii) 座標ごとの
不確定性関係の飽和 Δxⱼ·Δpⱼ = |ħ|/2 を示す。核は 1 次元の二次モーメント
(第32段) と Fubini の有限積版による座標分離。

sympy による照合(2026-11-29): 1 次元の二次モーメントと −ħ²(g'+g²) の
実部・虚部の展開、⟨p²⟩ = p₀² + ħ²/(4σ²) を記号的に確認。
具体例 σ = (1,2,1), x₀ = (1,−1,2), p₀ = (1/2,1,2), ħ = 1 について
⟨(xⱼ−x₀ⱼ)²⟩ = σⱼ²・⟨pⱼ²⟩ = p₀ⱼ² + ħ²/(4σⱼ²)・Δxⱼ·Δpⱼ = 1/2 を数値で確認
(/tmp/q3_34_sympy.py)。フロートの桁は証明に使わず、Lean の定理が本体。

残る部分(未形式化、正直に記録): ⟨L⟩・⟨A'⟩ の評価、作用素ノルムでの
一様な極限。
-/
import CFT.Quantum.Q3WavePacket3D
import CFT.Quantum.Q3WavePacketSecondMoments

open Real

namespace CFT.Q3

/-- 運動量の二乗の作用素 p_j^2 = -ħ² ∂_j² (関数模型、スライス二階微分). -/
noncomputable def pOpSqC (hbar : ℂ) (j : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  -(hbar ^ 2) * deriv (fun t => deriv (fun s => f (Function.update x j s)) t) (x j)

/-- 3次元波束のスライス二階微分: ∂ⱼ²ψ₃ = (gⱼ' + gⱼ²)·ψ₃ -/
theorem q3_psi3_second_deriv_slice (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (j : Fin 3) (x : Fin 3 → ℝ) :
    deriv (fun t => deriv (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x j s)) t) (x j)
      = ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) + q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) ^ 2) *
          q3Psi3 σ x₀ p₀ hbar x) := by
  set C : ℂ := ∏ i ∈ Finset.univ.erase j, q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i) with hC
  have hslice : ∀ t : ℝ, q3Psi3 σ x₀ p₀ hbar (Function.update x j t)
      = q3Psi (σ j) (x₀ j) (p₀ j) hbar t * C :=
    fun t => q3_psi3_slice_eq σ x₀ p₀ hbar j x t
  have hψ : ∀ t : ℝ, HasDerivAt (q3Psi (σ j) (x₀ j) (p₀ j) hbar)
      (q3PsiG (σ j) (x₀ j) (p₀ j) hbar t * q3Psi (σ j) (x₀ j) (p₀ j) hbar t) t :=
    fun t => q3_psi_hasDerivAt (σ j) (x₀ j) (p₀ j) hbar (hσ j) t
  have hderiv1 : deriv (fun t => q3Psi3 σ x₀ p₀ hbar (Function.update x j t))
      = fun t => q3PsiG (σ j) (x₀ j) (p₀ j) hbar t * q3Psi (σ j) (x₀ j) (p₀ j) hbar t * C := by
    funext t
    have hfun : (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x j s))
        = fun s => q3Psi (σ j) (x₀ j) (p₀ j) hbar s * C := funext hslice
    rw [hfun]
    exact ((hψ t).mul_const C).deriv
  have hg : HasDerivAt (q3PsiG (σ j) (x₀ j) (p₀ j) hbar)
      (((-1 / (2 * σ j ^ 2) : ℝ) : ℂ)) (x j) :=
    q3PsiG_hasDerivAt (σ j) (x₀ j) (p₀ j) hbar (hσ j) (x j)
  have hprod : HasDerivAt (fun t => q3PsiG (σ j) (x₀ j) (p₀ j) hbar t *
        q3Psi (σ j) (x₀ j) (p₀ j) hbar t)
      ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ)) * q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j) +
        q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) *
          (q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) * q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j))) (x j) :=
    hg.mul (hψ (x j))
  have hGeq : (fun t => deriv (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x j s)) t)
      = fun t => q3PsiG (σ j) (x₀ j) (p₀ j) hbar t * q3Psi (σ j) (x₀ j) (p₀ j) hbar t * C := by
    funext t
    exact congrFun hderiv1 t
  have hderiv2 : deriv (fun t => deriv (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x j s)) t) (x j)
      = ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ)) * q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j) +
        q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) *
          (q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) * q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j))) * C := by
    rw [hGeq]
    exact (hprod.mul_const C).deriv
  have hpsi3 : q3Psi3 σ x₀ p₀ hbar x
      = q3Psi (σ j) (x₀ j) (p₀ j) hbar (x j) * C := by
    have h := hslice (x j)
    rwa [Function.update_eq_self] at h
  rw [hderiv2, hpsi3]
  ring

/-- 位置の二次モーメント ⟨(xⱼ−x₀ⱼ)²⟩ = σⱼ² -/
theorem q3_psi3_expectation_x_sq (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, (x j - x₀ j) ^ 2 * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) = σ j ^ 2 := by
  have hfun : (fun x : Fin 3 → ℝ => (x j - x₀ j) ^ 2 * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x))
      = fun x => ∏ i, (Function.update
          (fun i t => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) j
          (fun t => (t - x₀ j) ^ 2 * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t))) i (x i) := by
    funext x
    rw [q3_prod_update_apply, q3_psi3_density,
      ← Finset.mul_prod_erase Finset.univ
        (fun i => Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)))
        (Finset.mem_univ j)]
    ring
  have h1 : (∫ t : ℝ, (t - x₀ j) ^ 2 * Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t)) = σ j ^ 2 :=
    q3_density_second_moment (σ j) (x₀ j) (p₀ j) hbar (hσ j)
  have h2 : ∀ i ∈ Finset.univ.erase j,
      (∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t)) = 1 :=
    fun i _ => q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i)
  rw [hfun, q3_integral_prod_update, h1, Finset.prod_eq_one h2, mul_one]

/-- 運動量の二乗の期待値 ⟨pⱼ²⟩ = p₀ⱼ² + ħ²/(4σⱼ²) -/
theorem q3_psi3_expectation_p_sq (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ) (hσ : ∀ i, 0 < σ i)
    (hh : hbar ≠ 0) (j : Fin 3) :
    ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpSqC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
      = ((p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2) : ℝ) : ℂ) := by
  have hpoint : ∀ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpSqC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
      = (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
          q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by
    intro x
    have hderiv : deriv (fun t => deriv (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x j s)) t) (x j)
        = ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) + q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) ^ 2) *
            q3Psi3 σ x₀ p₀ hbar x) :=
      q3_psi3_second_deriv_slice σ x₀ p₀ hbar hσ j x
    have hconj : starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x
        = ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    show starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        (-(hbar : ℂ) ^ 2 * deriv (fun t => deriv (fun s => q3Psi3 σ x₀ p₀ hbar (Function.update x j s)) t) (x j))
      = _
    rw [hderiv]
    calc starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
          (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
            q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) ^ 2) * q3Psi3 σ x₀ p₀ hbar x))
        = (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
            q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) ^ 2)) *
          (starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) * q3Psi3 σ x₀ p₀ hbar x)) := by ring
      _ = (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
            q3PsiG (σ j) (x₀ j) (p₀ j) hbar (x j) ^ 2)) *
          ((Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) : ℝ) : ℂ)) := by rw [hconj]
  have hfun : (fun x : Fin 3 → ℝ => starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpSqC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x)
      = fun x => ∏ i, (Function.update
          (fun i t => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) j
          (fun t => (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
            q3PsiG (σ j) (x₀ j) (p₀ j) hbar t ^ 2)) *
            ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ))) i (x i)) := by
    funext x
    rw [q3_prod_update_apply, hpoint x, q3_psi3_density, Complex.ofReal_prod,
      ← Finset.mul_prod_erase Finset.univ
        (fun i => ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar (x i)) : ℝ) : ℂ))
        (Finset.mem_univ j)]
    ring
  have h1 : (∫ t : ℝ, (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
        q3PsiG (σ j) (x₀ j) (p₀ j) hbar t ^ 2)) *
        ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ)))
      = ((p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2) : ℝ) : ℂ) := by
    have hfun1 : (fun t : ℝ => (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
          q3PsiG (σ j) (x₀ j) (p₀ j) hbar t ^ 2)) *
          ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ)))
        = fun t => starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
          (-(hbar : ℂ) ^ 2 * deriv (fun y => deriv (q3Psi (σ j) (x₀ j) (p₀ j) hbar) y) t) := by
      funext t
      rw [q3_psi_second_deriv (σ j) (x₀ j) (p₀ j) hbar (hσ j) t]
      have hconj : starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
            q3Psi (σ j) (x₀ j) (p₀ j) hbar t
          = ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      calc (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
              q3PsiG (σ j) (x₀ j) (p₀ j) hbar t ^ 2)) *
            ((Complex.normSq (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) : ℝ) : ℂ))
          = (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
              q3PsiG (σ j) (x₀ j) (p₀ j) hbar t ^ 2)) *
            (starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
              q3Psi (σ j) (x₀ j) (p₀ j) hbar t)) := by rw [hconj]
        _ = starRingEnd ℂ (q3Psi (σ j) (x₀ j) (p₀ j) hbar t) *
            (-(hbar : ℂ) ^ 2 * ((((-1 / (2 * σ j ^ 2) : ℝ) : ℂ) +
              q3PsiG (σ j) (x₀ j) (p₀ j) hbar t ^ 2) *
              q3Psi (σ j) (x₀ j) (p₀ j) hbar t)) := by ring
    rw [hfun1]
    exact q3_psi_expectation_p_sq (σ j) (x₀ j) (p₀ j) hbar (hσ j) hh
  have h2 : ∀ i ∈ Finset.univ.erase j,
      (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ)) = 1 := by
    intro i _
    have h := q3_psi_normalized (σ i) (x₀ i) (p₀ i) hbar (hσ i)
    have hof : (∫ t : ℝ, ((Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ))
        = ((∫ t : ℝ, Complex.normSq (q3Psi (σ i) (x₀ i) (p₀ i) hbar t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, h, Complex.ofReal_one]
  rw [hfun, q3_integral_prod_update, h1, Finset.prod_eq_one h2, mul_one]

/-- 3次元波束の二次モーメント: 分散は Δxⱼ² = σⱼ²・Δpⱼ² = ħ²/(4σⱼ²) -/
theorem q3_wavepacket3_classical_second_moments (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) :
    (∀ j, ∫ x : Fin 3 → ℝ, (x j - x₀ j) ^ 2 * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x) = σ j ^ 2) ∧
    (∀ j, ∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpSqC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x
      = ((p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2) : ℝ) : ℂ)) :=
  ⟨fun j => q3_psi3_expectation_x_sq σ x₀ p₀ hbar hσ j,
   fun j => q3_psi3_expectation_p_sq σ x₀ p₀ hbar hσ hh j⟩

/-- 座標ごとの不確定性関係の飽和: Δxⱼ·Δpⱼ = |ħ|/2 -/
theorem q3_wavepacket3_uncertainty_saturated (σ x₀ p₀ : Fin 3 → ℝ) (hbar : ℝ)
    (hσ : ∀ i, 0 < σ i) (hh : hbar ≠ 0) (j : Fin 3) :
    Real.sqrt (∫ x : Fin 3 → ℝ, (x j - x₀ j) ^ 2 * Complex.normSq (q3Psi3 σ x₀ p₀ hbar x)) *
    Real.sqrt ((∫ x : Fin 3 → ℝ, starRingEnd ℂ (q3Psi3 σ x₀ p₀ hbar x) *
        pOpSqC (hbar : ℂ) j (q3Psi3 σ x₀ p₀ hbar) x).re - (p₀ j) ^ 2) = |hbar| / 2 := by
  rw [q3_psi3_expectation_x_sq σ x₀ p₀ hbar hσ j,
    q3_psi3_expectation_p_sq σ x₀ p₀ hbar hσ hh j]
  simp only [Complex.ofReal_re]
  have hσj : (0:ℝ) < σ j := hσ j
  have hσj' : σ j ≠ 0 := ne_of_gt hσj
  have h1 : Real.sqrt (σ j ^ 2) = σ j := Real.sqrt_sq (le_of_lt hσj)
  have h2 : Real.sqrt (p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2) - p₀ j ^ 2) = |hbar| / (2 * σ j) := by
    have heq : p₀ j ^ 2 + hbar ^ 2 / (4 * σ j ^ 2) - p₀ j ^ 2 = (|hbar| / (2 * σ j)) ^ 2 := by
      rw [div_pow, sq_abs]
      field_simp
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  rw [h1, h2]
  field_simp
  ring

end CFT.Q3
