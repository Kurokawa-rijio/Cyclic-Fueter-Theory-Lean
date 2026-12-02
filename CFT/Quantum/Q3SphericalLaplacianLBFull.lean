/-
Q3:水素原子 ― Fock の立体射影、第18段(多様体レベルの Laplace–Beltrami の
定義からの導出、一般の関数の場合)

命題帳 Q3 の残りだった「多様体レベルの Laplace–Beltrami の定義そのもの
からの導出」のうち、θ, φ にも依存する一般の関数に対する発散形
  Δ_{LB} g = (1/√g) Σ_i ∂_i (√g g^{ii} ∂_i g)
を Lean で形式化する。第17段の帯状版 lbLapZonal に θ・φ の項を加えた
lbLapFull を定義し、主定理 lbLapFull_eq_coordLapFull で第11段の全表示
coordLapFull と一致することを示す。χ 項は第17段の
lbLapZonal_eq_coordLapZonal の再利用、θ 項は
(1/√g)∂_θ(sinθ·g_θ) = (1/sin²χ)(g_{θθ} + cotθ·g_θ)、φ 項は
(1/√g)∂_φ((1/sinθ)·g_φ) = (1/sin²χ)(1/sin²θ)g_{φφ}。
具体例として ξ₁・ξ₂ (固有値 −3) と ξ₀ξ₁ (固有値 −8) を LB 側からも確認し、
φ に依らない関数に対しては軸対称表示 coordLapAxisym に帰着することも示す。

* sympy による照合(2026-11-25):一般の 3 変数関数に対する発散形と全表示の
  一致と、θ・φ 項それぞれの恒等式、上の 3 例を確認済み(`/tmp/q3_18_sympy.py`)。

残る部分(未形式化、正直に記録):(i) 一般の関数に対する LB の発散形と
  ambient 表示との同一視(軸対称の場合の橋は第14〜16段で済み、全表示への
  拡張が残る)。(ii) 量子 LRL A' から古典 LRL A への対称化極限。
-/
import CFT.Quantum.Q3SphericalLaplacianLBZonal
import CFT.Quantum.Q3SphericalLaplacianPhiTwo

namespace CFT.Q3

/-! ### 逆計量の対角成分(第2・第3成分) -/

/-- g^{θθ} = 1/sin²χ. -/
theorem roundMetricInvDiag_chitheta (χ θ : ℝ) :
    roundMetricInvDiag χ θ 1 = 1 / (Real.sin χ) ^ 2 := by
  simp [roundMetricInvDiag]

/-- g^{φφ} = 1/(sin²χ sin²θ). -/
theorem roundMetricInvDiag_phiphi (χ θ : ℝ) :
    roundMetricInvDiag χ θ 2 = 1 / ((Real.sin χ) ^ 2 * (Real.sin θ) ^ 2) := by
  simp [roundMetricInvDiag]

/-! ### Laplace–Beltrami の発散形(一般の関数) -/

/-- Laplace–Beltrami の発散形を一般の関数に適用したもの:
    Δ_{LB} g = (1/√g) Σ_i ∂_i (√g g^{ii} ∂_i g). -/
noncomputable def lbLapFull (g : ℝ → ℝ → ℝ → ℝ) (χ θ φ : ℝ) : ℝ :=
  (1 / roundMetricSqrtDet χ θ)
    * (deriv (fun χ' => roundMetricSqrtDet χ' θ * roundMetricInvDiag χ' θ 0
        * deriv (fun χ'' => g χ'' θ φ) χ') χ
      + deriv (fun θ' => roundMetricSqrtDet χ θ' * roundMetricInvDiag χ θ' 1
        * deriv (fun θ'' => g χ θ'' φ) θ') θ
      + deriv (fun φ' => roundMetricSqrtDet χ θ * roundMetricInvDiag χ θ 2
        * deriv (fun φ'' => g χ θ φ'') φ') φ)

/-! ### χ 項:第17段の再利用 -/

/-- LB の χ 項は帯状表示 coordLapZonal に等しい. -/
theorem lbLapFull_chi_term {g : ℝ → ℝ → ℝ → ℝ} (χ θ φ : ℝ)
    (hgχ : Differentiable ℝ (fun χ' => g χ' θ φ))
    (hgχ' : Differentiable ℝ (deriv (fun χ' => g χ' θ φ)))
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (1 / roundMetricSqrtDet χ θ)
        * deriv (fun χ' => roundMetricSqrtDet χ' θ * roundMetricInvDiag χ' θ 0
            * deriv (fun χ'' => g χ'' θ φ) χ') χ
      = coordLapZonal (fun χ' => g χ' θ φ) χ := by
  have h := lbLapZonal_eq_coordLapZonal hgχ hgχ' χ θ hχ hθ
  unfold lbLapZonal at h
  exact h

/-! ### θ 項 -/

/-- LB の θ 項は (1/sin²χ)(g_{θθ} + cotθ·g_θ) に等しい. -/
theorem lbLapFull_theta_term {g : ℝ → ℝ → ℝ → ℝ} (χ θ φ : ℝ)
    (hgθ : Differentiable ℝ (fun θ' => g χ θ' φ))
    (hgθ' : Differentiable ℝ (deriv (fun θ' => g χ θ' φ)))
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (1 / roundMetricSqrtDet χ θ)
        * deriv (fun θ' => roundMetricSqrtDet χ θ' * roundMetricInvDiag χ θ' 1
            * deriv (fun θ'' => g χ θ'' φ) θ') θ
      = (1 / Real.sin χ ^ 2)
        * (deriv (deriv (fun θ' => g χ θ' φ)) θ
          + (Real.cos θ / Real.sin θ) * deriv (fun θ' => g χ θ' φ) θ) := by
  have hfun : (fun θ' => roundMetricSqrtDet χ θ' * roundMetricInvDiag χ θ' 1
        * deriv (fun θ'' => g χ θ'' φ) θ')
      = fun θ' => Real.sin θ' * deriv (fun θ'' => g χ θ'' φ) θ' := by
    funext t
    simp only [roundMetricSqrtDet, roundMetricInvDiag_chitheta]
    field_simp
  have hderiv : deriv (fun θ' => Real.sin θ' * deriv (fun θ'' => g χ θ'' φ) θ') θ
      = Real.cos θ * deriv (fun θ' => g χ θ' φ) θ
        + Real.sin θ * deriv (deriv (fun θ' => g χ θ' φ)) θ := by
    rw [deriv_mul (by fun_prop : DifferentiableAt ℝ Real.sin θ) hgθ'.differentiableAt,
      Real.deriv_sin]
  rw [hfun, hderiv]
  simp only [roundMetricSqrtDet]
  field_simp
  ring

/-! ### φ 項 -/

/-- LB の φ 項は (1/sin²χ)(1/sin²θ)g_{φφ} に等しい. -/
theorem lbLapFull_phi_term {g : ℝ → ℝ → ℝ → ℝ} (χ θ φ : ℝ)
    (hgφ : Differentiable ℝ (fun φ' => g χ θ φ'))
    (hgφ' : Differentiable ℝ (deriv (fun φ' => g χ θ φ')))
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    (1 / roundMetricSqrtDet χ θ)
        * deriv (fun φ' => roundMetricSqrtDet χ θ * roundMetricInvDiag χ θ 2
            * deriv (fun φ'' => g χ θ φ'') φ') φ
      = (1 / Real.sin χ ^ 2)
        * ((1 / Real.sin θ ^ 2) * deriv (deriv (fun φ' => g χ θ φ')) φ) := by
  have hfun : (fun φ' => roundMetricSqrtDet χ θ * roundMetricInvDiag χ θ 2
        * deriv (fun φ'' => g χ θ φ'') φ')
      = fun φ' => (1 / Real.sin θ) * deriv (fun φ'' => g χ θ φ'') φ' := by
    funext t
    simp only [roundMetricSqrtDet, roundMetricInvDiag_phiphi]
    field_simp
    ring
  have hderiv : deriv (fun φ' => (1 / Real.sin θ) * deriv (fun φ'' => g χ θ φ'') φ') φ
      = (1 / Real.sin θ) * deriv (deriv (fun φ' => g χ θ φ')) φ := by
    rw [deriv_const_mul _ hgφ'.differentiableAt]
  rw [hfun, hderiv]
  simp only [roundMetricSqrtDet, one_div, mul_inv, inv_pow]
  ring

/-! ### 主定理:発散形 = 全表示 -/

/-- Laplace–Beltrami の発散形は超球座標の全表示 coordLapFull に等しい. -/
theorem lbLapFull_eq_coordLapFull {g : ℝ → ℝ → ℝ → ℝ} (χ θ φ : ℝ)
    (hgχ : Differentiable ℝ (fun χ' => g χ' θ φ))
    (hgχ' : Differentiable ℝ (deriv (fun χ' => g χ' θ φ)))
    (hgθ : Differentiable ℝ (fun θ' => g χ θ' φ))
    (hgθ' : Differentiable ℝ (deriv (fun θ' => g χ θ' φ)))
    (hgφ : Differentiable ℝ (fun φ' => g χ θ φ'))
    (hgφ' : Differentiable ℝ (deriv (fun φ' => g χ θ φ')))
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapFull g χ θ φ = coordLapFull g χ θ φ := by
  have hχt := lbLapFull_chi_term χ θ φ hgχ hgχ' hχ hθ
  have hθt := lbLapFull_theta_term χ θ φ hgθ hgθ' hχ hθ
  have hφt := lbLapFull_phi_term χ θ φ hgφ hgφ' hχ hθ
  unfold lbLapFull
  rw [mul_add, mul_add, hχt, hθt, hφt]
  unfold coordLapZonal coordLapFull
  ring

/-! ### 具体例 -/

/-- ξ₁ は LB でも固有値 −3 の固有関数. -/
theorem lbLapFull_xi1 (χ θ φ : ℝ) (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapFull (fun χ θ φ => Real.sin χ * Real.sin θ * Real.cos φ) χ θ φ
      = -3 * (Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hdχ : Differentiable ℝ (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ) := by
    fun_prop
  have hdχ' : Differentiable ℝ (deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ)) := by
    have h : deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ)
        = fun χ' => Real.cos χ' * Real.sin θ * Real.cos φ := by
      funext t
      exact deriv_xi1_chi t θ φ
    rw [h]
    fun_prop
  have hdθ : Differentiable ℝ (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ) := by
    fun_prop
  have hdθ' : Differentiable ℝ (deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ)) := by
    have h : deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ)
        = fun θ' => Real.sin χ * Real.cos θ' * Real.cos φ := by
      funext t
      exact deriv_xi1_theta χ t φ
    rw [h]
    fun_prop
  have hdφ : Differentiable ℝ (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ') := by
    fun_prop
  have hdφ' : Differentiable ℝ (deriv (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ')) := by
    have h : deriv (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ')
        = fun φ' => (Real.sin χ * Real.sin θ) * (-Real.sin φ') := by
      funext t
      exact deriv_xi1_phi χ θ t
    rw [h]
    fun_prop
  rw [lbLapFull_eq_coordLapFull χ θ φ hdχ hdχ' hdθ hdθ' hdφ hdφ' hχ hθ]
  exact coordLapFull_g1 χ θ φ hχ hθ

/-- ξ₂ は LB でも固有値 −3 の固有関数. -/
theorem lbLapFull_xi2 (χ θ φ : ℝ) (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapFull (fun χ θ φ => Real.sin χ * Real.sin θ * Real.sin φ) χ θ φ
      = -3 * (Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hdχ : Differentiable ℝ (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ) := by
    fun_prop
  have hdχ' : Differentiable ℝ (deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ)) := by
    have h : deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ)
        = fun χ' => Real.cos χ' * Real.sin θ * Real.sin φ := by
      funext t
      exact deriv_xi2_chi t θ φ
    rw [h]
    fun_prop
  have hdθ : Differentiable ℝ (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ) := by
    fun_prop
  have hdθ' : Differentiable ℝ (deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ)) := by
    have h : deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ)
        = fun θ' => Real.sin χ * Real.cos θ' * Real.sin φ := by
      funext t
      exact deriv_xi2_theta χ t φ
    rw [h]
    fun_prop
  have hdφ : Differentiable ℝ (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ') := by
    fun_prop
  have hdφ' : Differentiable ℝ (deriv (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ')) := by
    have h : deriv (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ')
        = fun φ' => Real.sin χ * Real.sin θ * Real.cos φ' := by
      funext t
      exact deriv_xi2_phi χ θ t
    rw [h]
    fun_prop
  rw [lbLapFull_eq_coordLapFull χ θ φ hdχ hdχ' hdθ hdθ' hdφ hdφ' hχ hθ]
  exact coordLapFull_g2 χ θ φ hχ hθ

/-- ξ₀ξ₁ は LB でも固有値 −8 の固有関数. -/
theorem lbLapFull_xi01 (χ θ φ : ℝ) (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    lbLapFull (fun χ θ φ => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) χ θ φ
      = -8 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hdχ : Differentiable ℝ (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ) := by
    fun_prop
  have hdχ' : Differentiable ℝ (deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ)) := by
    have h : deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ)
        = fun χ' => (Real.cos χ' * Real.cos χ' - Real.sin χ' * Real.sin χ')
          * Real.sin θ * Real.cos φ := by
      funext t
      exact deriv_xi01_chi t θ φ
    rw [h]
    fun_prop
  have hdθ : Differentiable ℝ (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ) := by
    fun_prop
  have hdθ' : Differentiable ℝ (deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ)) := by
    have h : deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ)
        = fun θ' => (Real.cos χ * Real.sin χ) * Real.cos θ' * Real.cos φ := by
      funext t
      exact deriv_xi01_theta χ t φ
    rw [h]
    fun_prop
  have hdφ : Differentiable ℝ (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ') := by
    fun_prop
  have hdφ' : Differentiable ℝ (deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ')) := by
    have h : deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ')
        = fun φ' => (Real.cos χ * Real.sin χ * Real.sin θ) * (-Real.sin φ') := by
      funext t
      exact deriv_xi01_phi χ θ t
    rw [h]
    fun_prop
  rw [lbLapFull_eq_coordLapFull χ θ φ hdχ hdχ' hdθ hdθ' hdφ hdφ' hχ hθ]
  exact coordLapFull_g3 χ θ φ hχ hθ

/-! ### φ に依らない関数への帰着 -/

/-- φ に依らない関数に対しては、LB の発散形は軸対称表示に帰着する. -/
theorem lbLapFull_of_phi_indep {g : ℝ → ℝ → ℝ → ℝ} (χ θ φ : ℝ)
    (hgχ : Differentiable ℝ (fun χ' => g χ' θ φ))
    (hgχ' : Differentiable ℝ (deriv (fun χ' => g χ' θ φ)))
    (hgθ : Differentiable ℝ (fun θ' => g χ θ' φ))
    (hgθ' : Differentiable ℝ (deriv (fun θ' => g χ θ' φ)))
    (hgφ : Differentiable ℝ (fun φ' => g χ θ φ'))
    (hgφ' : Differentiable ℝ (deriv (fun φ' => g χ θ φ')))
    (hχ : Real.sin χ ≠ 0) (hθ : Real.sin θ ≠ 0)
    (hφ : ∀ φ₁ φ₂ : ℝ, g χ θ φ₁ = g χ θ φ₂) :
    lbLapFull g χ θ φ = coordLapAxisym (fun χ' θ' => g χ' θ' φ) χ θ := by
  rw [lbLapFull_eq_coordLapFull χ θ φ hgχ hgχ' hgθ hgθ' hgφ hgφ' hχ hθ]
  exact coordLapFull_of_phi_indep χ θ φ hφ

end CFT.Q3
