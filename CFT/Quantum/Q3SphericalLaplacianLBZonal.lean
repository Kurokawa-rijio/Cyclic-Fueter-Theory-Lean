/-
Q3:水素原子 ― Fock の立体射影、第17段(多様体レベルの Laplace–Beltrami の
定義からの導出、帯状の場合)

命題帳 Q3 の残りだった「多様体レベルの Laplace–Beltrami の定義そのもの
からの導出」のうち、帯状(χ のみ)の場合を Lean で形式化する。超球座標
(χ, θ, φ) での S³ の round 計量は
  ds² = dχ² + sin²χ (dθ² + sin²θ dφ²)
で、行列式 det g = sin⁴χ sin²θ、√det g = sin²χ sinθ (χ, θ ∈ (0, π))、
逆計量の対角成分 g^{χχ} = 1, g^{θθ} = 1/sin²χ, g^{φφ} = 1/(sin²χ sin²θ)。
Laplace–Beltrami の発散形
  Δ_{LB} f = (1/√g) ∂_i (√g g^{ij} ∂_j f)
を帯状関数 g(χ) に適用すると θ, φ の項は消え、
  Δ_{LB} g = (1/(sin²χ sinθ)) d/dχ (sin²χ sinθ · g')
          = g'' + 2 cot χ · g'
すなわち第8段の coordLapZonal に等しい。主結果は lbLapZonal_eq_coordLapZonal
で、g(χ) = f(cos χ) に対する ambient 表示の帯状版 ambientZonal との
同一視 lbLapZonal_comp_eq_ambientZonal も置く。具体例として cos χ
(固有値 −3)、cos²χ (2 − 8cos²χ)、cos²χ − 1/4 (固有値 −8)、
2cos³χ − cos χ (固有値 −15) を LB 側からも確認する。

* sympy による照合(2026-11-25):行列式・逆計量の対角成分・発散形の
  恒等式と上の 4 例を確認済み(`/tmp/q3_17_sympy.py`)。

残る部分(未形式化、正直に記録):(i) θ, φ にも依存する一般の関数に対する
  Laplace–Beltrami の発散形からの導出(全表示 coordLapFull との同一視)。
  (ii) 量子 LRL A' から古典 LRL A への対称化極限。
-/
import CFT.Quantum.Q3SphericalLaplacianCoords

namespace CFT.Q3

/-! ### 超球座標での round 計量 -/

/-- S³ の round 計量を超球座標 (χ, θ, φ) で表したもの. -/
noncomputable def roundMetric (χ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, (Real.sin χ) ^ 2, (Real.sin χ) ^ 2 * (Real.sin θ) ^ 2]

/-- round 計量の行列式 det g = sin⁴χ sin²θ. -/
theorem roundMetric_det (χ θ : ℝ) :
    (roundMetric χ θ).det = (Real.sin χ) ^ 4 * (Real.sin θ) ^ 2 := by
  have h : (roundMetric χ θ).det
      = 1 * (Real.sin χ) ^ 2 * ((Real.sin χ) ^ 2 * (Real.sin θ) ^ 2) := by
    rw [roundMetric, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  rw [h]
  ring

/-- √det g = sin²χ sinθ. -/
noncomputable def roundMetricSqrtDet (χ θ : ℝ) : ℝ := (Real.sin χ) ^ 2 * Real.sin θ

/-- (√det g)² = det g. -/
theorem roundMetricSqrtDet_sq (χ θ : ℝ) :
    (roundMetricSqrtDet χ θ) ^ 2 = (roundMetric χ θ).det := by
  rw [roundMetric_det, roundMetricSqrtDet]
  ring

/-- √det g > 0 (χ, θ ∈ (0, π) で sin > 0). -/
theorem roundMetricSqrtDet_pos {χ θ : ℝ} (hχ : 0 < Real.sin χ) (hθ : 0 < Real.sin θ) :
    0 < roundMetricSqrtDet χ θ := by
  rw [roundMetricSqrtDet]
  exact mul_pos (pow_pos hχ 2) hθ

/-! ### 逆計量の対角成分 -/

/-- round 計量の逆計量の対角成分. -/
noncomputable def roundMetricInvDiag (χ θ : ℝ) : Fin 3 → ℝ :=
  ![1, 1 / (Real.sin χ) ^ 2, 1 / ((Real.sin χ) ^ 2 * (Real.sin θ) ^ 2)]

/-- g^{χχ} = 1. -/
theorem roundMetricInvDiag_chichi (χ θ : ℝ) : roundMetricInvDiag χ θ 0 = 1 := by
  simp [roundMetricInvDiag]

/-- 逆計量の対角成分は正しい: g · g⁻¹ = 1. -/
theorem roundMetric_mul_invDiag {χ θ : ℝ} (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    roundMetric χ θ * Matrix.diagonal (roundMetricInvDiag χ θ) = 1 := by
  rw [roundMetric, roundMetricInvDiag, Matrix.diagonal_mul_diagonal]
  have hprod : (fun i => ![1, (Real.sin χ) ^ 2, (Real.sin χ) ^ 2 * (Real.sin θ) ^ 2] i
      * ![1, 1 / (Real.sin χ) ^ 2, 1 / ((Real.sin χ) ^ 2 * (Real.sin θ) ^ 2)] i)
      = fun _ => 1 := by
    funext i
    fin_cases i <;> simp <;> field_simp <;> ring
  rw [hprod]
  exact Matrix.diagonal_one

/-! ### Laplace–Beltrami の発散形(帯状の場合) -/

/-- Laplace–Beltrami の発散形を帯状関数に適用したもの:
    Δ_{LB} g = (1/√g) ∂_χ (√g g^{χχ} ∂_χ g). -/
noncomputable def lbLapZonal (g : ℝ → ℝ) (χ θ : ℝ) : ℝ :=
  (1 / roundMetricSqrtDet χ θ)
    * deriv (fun χ => roundMetricSqrtDet χ θ * roundMetricInvDiag χ θ 0 * deriv g χ) χ

/-- sin²χ の微分. -/
theorem deriv_sin_sq (χ : ℝ) :
    deriv (fun χ => (Real.sin χ) ^ 2) χ = 2 * Real.sin χ * Real.cos χ := by
  have h := (Real.hasDerivAt_sin χ).pow (n := 2)
  simpa using h.deriv

/-- Laplace–Beltrami の帯状表示は第8段の coordLapZonal に等しい. -/
theorem lbLapZonal_eq_coordLapZonal {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (χ θ : ℝ)
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapZonal g χ θ = coordLapZonal g χ := by
  have hdiff : DifferentiableAt ℝ (fun χ => (Real.sin χ) ^ 2 * deriv g χ) χ := by
    apply DifferentiableAt.mul _ hg'.differentiableAt
    fun_prop
  have hderiv : deriv (fun χ => (Real.sin χ) ^ 2 * Real.sin θ * deriv g χ) χ
      = Real.sin θ * (2 * Real.sin χ * Real.cos χ * deriv g χ
          + (Real.sin χ) ^ 2 * deriv (deriv g) χ) := by
    have hfun : (fun χ => (Real.sin χ) ^ 2 * Real.sin θ * deriv g χ)
        = fun χ => Real.sin θ * ((Real.sin χ) ^ 2 * deriv g χ) := by
      funext t; ring
    rw [hfun, deriv_const_mul _ hdiff,
      deriv_mul (by fun_prop : DifferentiableAt ℝ (fun χ => (Real.sin χ) ^ 2) χ)
        hg'.differentiableAt, deriv_sin_sq]
  have hfun2 : (fun χ => roundMetricSqrtDet χ θ * roundMetricInvDiag χ θ 0 * deriv g χ)
      = fun χ => (Real.sin χ) ^ 2 * Real.sin θ * deriv g χ := by
    funext t
    simp only [roundMetricSqrtDet, roundMetricInvDiag_chichi]
    ring
  unfold lbLapZonal coordLapZonal
  rw [hfun2, hderiv]
  simp only [roundMetricSqrtDet]
  field_simp
  ring

/-- Laplace–Beltrami の帯状表示は ambient 表示の帯状版に等しい. -/
theorem lbLapZonal_comp_eq_ambientZonal {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (χ θ : ℝ)
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapZonal (fun χ => f (Real.cos χ)) χ θ = ambientZonal f (Real.cos χ) := by
  have hg : Differentiable ℝ (fun χ => f (Real.cos χ)) :=
    hf.comp Real.differentiable_cos
  have hg' : Differentiable ℝ (deriv (fun χ => f (Real.cos χ))) := by
    have hd : deriv (fun χ => f (Real.cos χ))
        = fun χ => deriv f (Real.cos χ) * (-Real.sin χ) :=
      funext (deriv_comp_cos hf)
    rw [hd]
    fun_prop
  rw [lbLapZonal_eq_coordLapZonal hg hg' χ θ hχ hθ]
  exact coordLapZonal_comp_eq_ambientZonal hf hf' χ hχ

/-! ### 具体例 -/

/-- cos χ は LB でも固有値 −3 の固有関数. -/
theorem lbLapZonal_cos (χ θ : ℝ) (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapZonal Real.cos χ θ = -3 * Real.cos χ := by
  rw [lbLapZonal_eq_coordLapZonal Real.differentiable_cos ?_ χ θ hχ hθ]
  · exact coordLapZonal_cos χ hχ
  · rw [Real.deriv_cos']
    exact Real.differentiable_sin.neg

/-- cos²χ は LB でも非調和:Δ = 2 − 8cos²χ. -/
theorem lbLapZonal_cos_sq (χ θ : ℝ) (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapZonal (fun χ => (Real.cos χ) ^ 2) χ θ = 2 - 8 * (Real.cos χ) ^ 2 := by
  have hg : Differentiable ℝ (fun χ => (Real.cos χ) ^ 2) := by fun_prop
  have hg' : Differentiable ℝ (deriv (fun χ => (Real.cos χ) ^ 2)) := by
    have hd : deriv (fun χ => (Real.cos χ) ^ 2)
        = fun χ => 2 * Real.cos χ * (-Real.sin χ) := by
      funext t
      have h := (Real.hasDerivAt_cos t).pow (n := 2)
      rw [h.deriv]
      simp
    rw [hd]
    fun_prop
  rw [lbLapZonal_eq_coordLapZonal hg hg' χ θ hχ hθ]
  exact coordLapZonal_cos_sq χ hχ

/-- cos²χ − 1/4 は LB でも固有値 −8 の固有関数. -/
theorem lbLapZonal_cos_sq_sub_quarter (χ θ : ℝ) (hχ : Real.sin χ ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    lbLapZonal (fun χ => (Real.cos χ) ^ 2 - 1 / 4) χ θ
      = -8 * ((Real.cos χ) ^ 2 - 1 / 4) := by
  have hg : Differentiable ℝ (fun χ => (Real.cos χ) ^ 2 - 1 / 4) := by fun_prop
  have hg' : Differentiable ℝ (deriv (fun χ => (Real.cos χ) ^ 2 - 1 / 4)) := by
    have hd : deriv (fun χ => (Real.cos χ) ^ 2 - 1 / 4)
        = fun χ => 2 * Real.cos χ * (-Real.sin χ) := by
      funext t
      have h1 := (Real.hasDerivAt_cos t).pow (n := 2)
      have h2 := h1.sub (hasDerivAt_const t (1 / 4 : ℝ))
      rw [h2.deriv]
      simp
    rw [hd]
    fun_prop
  rw [lbLapZonal_eq_coordLapZonal hg hg' χ θ hχ hθ]
  exact coordLapZonal_cos_sq_sub_quarter χ hχ

/-- 2cos³χ − cos χ は LB でも固有値 −15 の固有関数. -/
theorem lbLapZonal_two_cos_cubic_sub_cos (χ θ : ℝ) (hχ : Real.sin χ ≠ 0)
    (hθ : Real.sin θ ≠ 0) :
    lbLapZonal (fun χ => 2 * (Real.cos χ) ^ 3 - Real.cos χ) χ θ
      = -15 * (2 * (Real.cos χ) ^ 3 - Real.cos χ) := by
  have hg : Differentiable ℝ (fun χ => 2 * (Real.cos χ) ^ 3 - Real.cos χ) := by
    fun_prop
  have hg' : Differentiable ℝ (deriv (fun χ => 2 * (Real.cos χ) ^ 3 - Real.cos χ)) := by
    have hd : deriv (fun χ => 2 * (Real.cos χ) ^ 3 - Real.cos χ)
        = fun χ => 6 * (Real.cos χ) ^ 2 * (-Real.sin χ) + Real.sin χ := by
      funext t
      have h1 := (Real.hasDerivAt_cos t).pow (n := 3)
      have h2 := Real.hasDerivAt_cos t
      have h3 := (h1.const_mul 2).sub h2
      rw [h3.deriv]
      ring
    rw [hd]
    fun_prop
  rw [lbLapZonal_eq_coordLapZonal hg hg' χ θ hχ hθ]
  exact coordLapZonal_two_cos_cubic_sub_cos χ hχ

end CFT.Q3
