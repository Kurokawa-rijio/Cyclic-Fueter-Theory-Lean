/-
Q3:水素原子 ― Fock の立体射影、第12段(超球座標での Δ_{S³} の全表示と
φ に依存する k = 2 の例 ξ₀ξ₁, ξ₁ξ₃, ξ₁²−ξ₂²)

命題帳 Q3 の残りだった「φ にも依存する一般の関数に対する超球座標表示と
ambient 表示の同一視」のうち、第11段で定義した全表示 `coordLapFull` を使い、
次数 2 の φ 依存の調和多項式
ξ₀ξ₁ = cos χ · sin χ sin θ cos φ、
ξ₁ξ₃ = sin²χ · sin θ cos θ · cos φ、
ξ₁²−ξ₂² = sin²χ · sin²θ · (cos²φ − sin²φ)
について、両表示が同じ固有値 −8 を与えることを評価形で結ぶ。

* 一般の滑らかな f に対する橋の定理は本段では扱わない。第9段の sympy 照合
  では、一般の f に対する両表示の差は sin χ cos χ cos θ · (f_{uv} − f_{vu})
  となり、混合偏微分の対称性 (Clairaut) が要る。
* 多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限も引き続き残る。

* 具体例:ξ₀ξ₁ (固有値 −8)、ξ₁ξ₃ (固有値 −8)、ξ₁²−ξ₂² (固有値 −8)。
  固有値は第2段の s3LapEigen (k ↦ −k(k+2)) と一致する。
* sympy による照合(2026-11-25):上の恒等式すべてを確認済み
  (`/tmp/q3_12_sympy.py`)。θ+φ 部の内側は ξ₀ξ₁ では −2g、
  ξ₁ξ₃・ξ₁²−ξ₂² では −6g。
-/
import CFT.Quantum.Q3SphericalLaplacianPhi

namespace CFT.Q3

open MvPolynomial Finset

/-! ### 第1例:ξ₀ξ₁ = cos χ · sin χ sin θ cos φ -/

/-- ξ₀ξ₁ の χ 微分. -/
theorem deriv_xi01_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ) χ
      = (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
        * Real.sin θ * Real.cos φ := by
  have h := (((Real.hasDerivAt_cos χ).mul (Real.hasDerivAt_sin χ)).mul_const
    (Real.sin θ)).mul_const (Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₀ξ₁ の χ 2 階微分. -/
theorem deriv_deriv_xi01_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ)) χ
      = -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.cos φ)) := by
  have hfun : deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ)
      = fun χ' => (Real.cos χ' * Real.cos χ' - Real.sin χ' * Real.sin χ')
        * Real.sin θ * Real.cos φ := by
    funext t
    show deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.cos φ) t
        = (Real.cos t * Real.cos t - Real.sin t * Real.sin t)
          * Real.sin θ * Real.cos φ
    exact deriv_xi01_chi t θ φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_cos χ).mul (Real.hasDerivAt_cos χ)).sub
    ((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ))).mul_const
    (Real.sin θ)).mul_const (Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₀ξ₁ の θ 微分. -/
theorem deriv_xi01_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ) θ
      = (Real.cos χ * Real.sin χ) * Real.cos θ * Real.cos φ :=
  deriv_sin_mid (Real.cos χ * Real.sin χ) (Real.cos φ) θ

/-- ξ₀ξ₁ の θ 2 階微分. -/
theorem deriv_deriv_xi01_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ)) θ
      = -(Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hfun : deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ)
      = fun θ' => (Real.cos χ * Real.sin χ) * Real.cos θ' * Real.cos φ := by
    funext t
    show deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.cos φ) t
        = (Real.cos χ * Real.sin χ) * Real.cos t * Real.cos φ
    exact deriv_xi01_theta χ t φ
  rw [hfun]
  exact deriv_cos_mid (Real.cos χ * Real.sin χ) (Real.cos φ) θ

/-- ξ₀ξ₁ の φ 微分. -/
theorem deriv_xi01_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ') φ
      = (Real.cos χ * Real.sin χ * Real.sin θ) * (-Real.sin φ) :=
  ((Real.hasDerivAt_cos φ).const_mul
    (Real.cos χ * Real.sin χ * Real.sin θ)).deriv

/-- ξ₀ξ₁ の φ 2 階微分. -/
theorem deriv_deriv_xi01_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ')) φ
      = -(Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hfun : deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ')
      = fun φ' => (Real.cos χ * Real.sin χ * Real.sin θ) * (-Real.sin φ') := by
    funext t
    show deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ') t
        = (Real.cos χ * Real.sin χ * Real.sin θ) * (-Real.sin t)
    exact deriv_xi01_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => (Real.cos χ * Real.sin χ * Real.sin θ)
        * (-Real.sin φ'))
      ((Real.cos χ * Real.sin χ * Real.sin θ) * (-Real.cos φ)) φ :=
    ((Real.hasDerivAt_sin φ).neg).const_mul
      (Real.cos χ * Real.sin χ * Real.sin θ)
  rw [h.deriv]
  ring

/-- cos χ sin χ sin θ cos φ は固有値 −8 の固有関数. -/
theorem coordLapFull_g3 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ)
        χ θ φ
      = -8 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hinner : -(Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ)
        + (Real.cos θ / Real.sin θ)
          * ((Real.cos χ * Real.sin χ) * Real.cos θ * Real.cos φ)
        + (1 / Real.sin θ ^ 2)
          * (-(Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ))
      = -2 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (Real.cos χ * Real.sin χ * Real.cos φ * Real.sin θ ^ 2) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (-2 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ))
      = -2 * (Real.cos χ * Real.sin θ * Real.cos φ) / Real.sin χ := by
    field_simp
    ring
  have hχpiece : -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.cos φ))
        + 2 * (Real.cos χ / Real.sin χ)
          * ((Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.cos φ)
      = -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.cos φ))
        + 2 * (Real.cos χ * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.cos φ) / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.cos φ)
        = 2 * (Real.cos χ * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.cos φ) / Real.sin χ := by
      field_simp
      ring
    rw [hat]
  have hcomb : -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.cos φ))
        + 2 * (Real.cos χ * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.cos φ) / Real.sin χ
        - 2 * (Real.cos χ * Real.sin θ * Real.cos φ) / Real.sin χ
      = -8 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.cos φ) := by
    have hcs : Real.cos χ ^ 2 - 1 = -(Real.sin χ ^ 2) := by
      have h := Real.sin_sq_add_cos_sq χ
      linarith
    have hstep : 2 * (Real.cos χ * (Real.cos χ * Real.cos χ
            - Real.sin χ * Real.sin χ) * Real.sin θ * Real.cos φ) / Real.sin χ
          - 2 * (Real.cos χ * Real.sin θ * Real.cos φ) / Real.sin χ
        = -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.cos φ)) := by
      have h1 : 2 * (Real.cos χ * (Real.cos χ * Real.cos χ
              - Real.sin χ * Real.sin χ) * Real.sin θ * Real.cos φ) / Real.sin χ
            - 2 * (Real.cos χ * Real.sin θ * Real.cos φ) / Real.sin χ
          = 2 * (Real.cos χ * Real.sin θ * Real.cos φ)
            * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ - 1)
            / Real.sin χ := by
        field_simp
        ring
      rw [h1]
      have h2 : Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ - 1
          = -(2 * (Real.sin χ * Real.sin χ)) := by
        have h := Real.sin_sq_add_cos_sq χ
        linear_combination h
      rw [h2]
      field_simp
      ring
    linarith [hstep]
  unfold coordLapFull
  rw [deriv_deriv_xi01_chi χ θ φ, deriv_xi01_chi χ θ φ,
    deriv_deriv_xi01_theta χ θ φ, deriv_xi01_theta χ θ φ,
    deriv_deriv_xi01_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 第2例:ξ₁ξ₃ = sin²χ · sin θ cos θ · cos φ -/

/-- ξ₁ξ₃ の χ 微分. -/
theorem deriv_xi13_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.cos φ) χ
      = (2 * (Real.sin χ * Real.cos χ))
        * (Real.sin θ * Real.cos θ) * Real.cos φ := by
  have h := (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).mul_const
    (Real.sin θ * Real.cos θ)).mul_const (Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₃ の χ 2 階微分. -/
theorem deriv_deriv_xi13_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.cos φ)) χ
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
        * (Real.sin θ * Real.cos θ) * Real.cos φ := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.cos φ)
      = fun χ' => (2 * (Real.sin χ' * Real.cos χ'))
        * (Real.sin θ * Real.cos θ) * Real.cos φ := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.cos φ) t
        = (2 * (Real.sin t * Real.cos t))
          * (Real.sin θ * Real.cos θ) * Real.cos φ
    exact deriv_xi13_chi t θ φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_cos χ)).const_mul
    (2 : ℝ)).mul_const (Real.sin θ * Real.cos θ)).mul_const (Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₃ の θ 微分. -/
theorem deriv_xi13_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.cos φ) θ
      = (Real.sin χ * Real.sin χ)
        * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)
        * Real.cos φ := by
  have h := (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul
    (Real.sin χ * Real.sin χ)).mul_const (Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₃ の θ 2 階微分. -/
theorem deriv_deriv_xi13_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.cos φ)) θ
      = -(4 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ)) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.cos φ)
      = fun θ' => (Real.sin χ * Real.sin χ)
        * (Real.cos θ' * Real.cos θ' - Real.sin θ' * Real.sin θ')
        * Real.cos φ := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.cos φ) t
        = (Real.sin χ * Real.sin χ)
          * (Real.cos t * Real.cos t - Real.sin t * Real.sin t)
          * Real.cos φ
    exact deriv_xi13_theta χ t φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)).sub
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ))).const_mul
    (Real.sin χ * Real.sin χ)).mul_const (Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₃ の φ 微分. -/
theorem deriv_xi13_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ') φ
      = ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
        * (-Real.sin φ) :=
  ((Real.hasDerivAt_cos φ).const_mul
    ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))).deriv

/-- ξ₁ξ₃ の φ 2 階微分. -/
theorem deriv_deriv_xi13_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ')) φ
      = -((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ)
        * Real.cos φ) := by
  have hfun : deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ')
      = fun φ' => ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
        * (-Real.sin φ') := by
    funext t
    show deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ') t
        = ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
          * (-Real.sin t)
    exact deriv_xi13_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => ((Real.sin χ * Real.sin χ)
        * (Real.sin θ * Real.cos θ)) * (-Real.sin φ'))
      (((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
        * (-Real.cos φ)) φ :=
    ((Real.hasDerivAt_sin φ).neg).const_mul
      ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
  rw [h.deriv]
  ring

/-- sin²χ sin θ cos θ cos φ は固有値 −8 の固有関数. -/
theorem coordLapFull_g4 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ) χ θ φ
      = -8 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ) := by
  have hinner : -(4 * (Real.sin χ * Real.sin χ
          * (Real.sin θ * Real.cos θ) * Real.cos φ))
        + (Real.cos θ / Real.sin θ)
          * ((Real.sin χ * Real.sin χ)
            * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)
            * Real.cos φ)
        + (1 / Real.sin θ ^ 2)
          * (-((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ)
            * Real.cos φ))
      = -6 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (Real.sin χ * Real.sin χ * Real.cos φ
      * Real.sin θ ^ 2 * Real.cos θ) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (-6 * (Real.sin χ * Real.sin χ
          * (Real.sin θ * Real.cos θ) * Real.cos φ))
      = -6 * ((Real.sin θ * Real.cos θ) * Real.cos φ) := by
    field_simp
    ring
  have hχpiece : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.cos θ) * Real.cos φ
        + 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.cos θ) * Real.cos φ)
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.cos θ) * Real.cos φ
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.cos θ) * Real.cos φ := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.cos θ) * Real.cos φ)
        = 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.cos θ) * Real.cos φ := by
      field_simp
      ring
    rw [hat]
  have hcomb : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.cos θ) * Real.cos φ
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.cos θ) * Real.cos φ
        - 6 * ((Real.sin θ * Real.cos θ) * Real.cos φ)
      = -8 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ) := by
    have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
    linear_combination (6 * ((Real.sin θ * Real.cos θ) * Real.cos φ)) * hχ
  unfold coordLapFull
  rw [deriv_deriv_xi13_chi χ θ φ, deriv_xi13_chi χ θ φ,
    deriv_deriv_xi13_theta χ θ φ, deriv_xi13_theta χ θ φ,
    deriv_deriv_xi13_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 第3例:ξ₁²−ξ₂² = sin²χ · sin²θ · (cos²φ − sin²φ) -/

/-- ξ₁²−ξ₂² の χ 微分. -/
theorem deriv_xi1sq_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) χ
      = (2 * (Real.sin χ * Real.cos χ))
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
  have h := (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).mul_const
    (Real.sin θ * Real.sin θ)).mul_const
    (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₁²−ξ₂² の χ 2 階微分. -/
theorem deriv_deriv_xi1sq_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))) χ
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
      = fun χ' => (2 * (Real.sin χ' * Real.cos χ'))
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) t
        = (2 * (Real.sin t * Real.cos t))
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
    exact deriv_xi1sq_chi t θ φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_cos χ)).const_mul
    (2 : ℝ)).mul_const (Real.sin θ * Real.sin θ)).mul_const
    (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₁²−ξ₂² の θ 微分. -/
theorem deriv_xi1sq_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) θ
      = (Real.sin χ * Real.sin χ)
        * (2 * (Real.sin θ * Real.cos θ))
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
  have h := (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).const_mul
    (Real.sin χ * Real.sin χ)).mul_const
    (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₁²−ξ₂² の θ 2 階微分. -/
theorem deriv_deriv_xi1sq_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))) θ
      = (Real.sin χ * Real.sin χ)
        * (2 * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ))
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
      = fun θ' => (Real.sin χ * Real.sin χ)
        * (2 * (Real.sin θ' * Real.cos θ'))
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) t
        = (Real.sin χ * Real.sin χ)
          * (2 * (Real.sin t * Real.cos t))
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
    exact deriv_xi1sq_theta χ t φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul
    (2 : ℝ)).const_mul (Real.sin χ * Real.sin χ)).mul_const
    (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₁²−ξ₂² の φ 微分. -/
theorem deriv_xi1sq_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ' * Real.cos φ' - Real.sin φ' * Real.sin φ')) φ
      = (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
        * (-(4 * (Real.sin φ * Real.cos φ))) := by
  have h := (((Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_cos φ)).sub
    ((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_sin φ))).const_mul
    (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
  rw [h.deriv]
  ring

/-- ξ₁²−ξ₂² の φ 2 階微分. -/
theorem deriv_deriv_xi1sq_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ' * Real.cos φ' - Real.sin φ' * Real.sin φ'))) φ
      = -(4 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))) := by
  have hfun : deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ' * Real.cos φ' - Real.sin φ' * Real.sin φ'))
      = fun φ' => (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
        * (-(4 * (Real.sin φ' * Real.cos φ'))) := by
    funext t
    show deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ' * Real.cos φ' - Real.sin φ' * Real.sin φ')) t
        = (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
          * (-(4 * (Real.sin t * Real.cos t)))
    exact deriv_xi1sq_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)) * (-(4 * (Real.sin φ' * Real.cos φ'))))
      ((Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
        * (-(4 * (Real.cos φ * Real.cos φ + Real.sin φ * -Real.sin φ)))) φ :=
    ((((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)).const_mul
      (4 : ℝ)).neg).const_mul
      (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
  rw [h.deriv]
  ring

/-- sin²χ sin²θ (cos²φ − sin²φ) は固有値 −8 の固有関数. -/
theorem coordLapFull_g5 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) χ θ φ
      = -8 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) := by
  have hinner : (Real.sin χ * Real.sin χ)
          * (2 * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ))
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
        + (Real.cos θ / Real.sin θ)
          * ((Real.sin χ * Real.sin χ)
            * (2 * (Real.sin θ * Real.cos θ))
            * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
        + (1 / Real.sin θ ^ 2)
          * (-(4 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
            * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))))
      = -6 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h1 : (Real.cos θ / Real.sin θ)
          * ((Real.sin χ * Real.sin χ)
            * (2 * (Real.sin θ * Real.cos θ))
            * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
        = 2 * (Real.sin χ * Real.sin χ) * (Real.cos θ * Real.cos θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
      field_simp
      ring
    have h2 : (1 / Real.sin θ ^ 2)
          * (-(4 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
            * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))))
        = -4 * (Real.sin χ * Real.sin χ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
      field_simp
      ring
    rw [h1, h2]
    linear_combination (4 * (Real.sin χ * Real.sin χ)
      * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (-6 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)))
      = -6 * ((Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) := by
    field_simp
    ring
  have hχpiece : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
        + 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.sin θ)
            * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.sin θ)
            * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
        = 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
      field_simp
      ring
    rw [hat]
  have hcomb : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)
        - 6 * ((Real.sin θ * Real.sin θ)
          * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))
      = -8 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) := by
    have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
    linear_combination (6 * ((Real.sin θ * Real.sin θ)
      * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ))) * hχ
  unfold coordLapFull
  rw [deriv_deriv_xi1sq_chi χ θ φ, deriv_xi1sq_chi χ θ φ,
    deriv_deriv_xi1sq_theta χ θ φ, deriv_xi1sq_theta χ θ φ,
    deriv_deriv_xi1sq_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### ambient 側:調和多項式と固有方程式 -/

/-- 固有方程式:Δ_{S³}(ξ₀ξ₁) = −8ξ₀ξ₁. -/
theorem sphLap_phi2_xi01 :
    sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (1 : Fin 4))
      = -8 • ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (1 : Fin 4)) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)
  · exact euclLap_X_mul_X (by decide : (0 : Fin 4) ≠ 1)

/-- 固有方程式:Δ_{S³}(ξ₁ξ₃) = −8ξ₁ξ₃. -/
theorem sphLap_phi2_xi13 :
    sphLap ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4))
      = -8 • ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4)) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X _ 1).mul (isHomogeneous_X _ 3)
  · exact euclLap_X_mul_X (by decide : (1 : Fin 4) ≠ 3)

/-- 固有方程式:Δ_{S³}(ξ₁²−ξ₂²) = −8(ξ₁²−ξ₂²). -/
theorem sphLap_phi2_xi1sq :
    sphLap ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2
      - (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2)
      = -8 • ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2
        - (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _)
  · rw [euclLap_sub, euclLap_X_pow_two, euclLap_X_pow_two, sub_self]

/-! ### 評価形での同一視 -/

/-- ξ₀ = cos χ、ξ₁ = sin χ sin θ cos φ の点で、sphLap (ξ₀ξ₁) の値は
    全表示の値に等しい. -/
theorem sphLap_phi2_xi01_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ0 : ξ 0 = Real.cos χ)
    (hξ1 : ξ 1 = Real.sin χ * Real.sin θ * Real.cos φ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (1 : Fin 4)))
      = coordLapFull (fun χ θ φ => Real.cos χ * Real.sin χ
        * Real.sin θ * Real.cos φ) χ θ φ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    (euclLap_X_mul_X (by decide : (0 : Fin 4) ≠ 1)) ξ]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [hξ0, hξ1, coordLapFull_g3 χ θ φ hsin hsinθ]
  ring

/-- ξ₁ = sin χ sin θ cos φ、ξ₃ = sin χ cos θ の点で、sphLap (ξ₁ξ₃) の値は
    全表示の値に等しい. -/
theorem sphLap_phi2_xi13_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ1 : ξ 1 = Real.sin χ * Real.sin θ * Real.cos φ)
    (hξ3 : ξ 3 = Real.sin χ * Real.cos θ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4)))
      = coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.cos φ) χ θ φ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    (euclLap_X_mul_X (by decide : (1 : Fin 4) ≠ 3)) ξ]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [hξ1, hξ3, coordLapFull_g4 χ θ φ hsin hsinθ]
  ring

/-- ξ₁ = sin χ sin θ cos φ、ξ₂ = sin χ sin θ sin φ の点で、sphLap (ξ₁²−ξ₂²)
    の値は全表示の値に等しい. -/
theorem sphLap_phi2_xi1sq_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ1 : ξ 1 = Real.sin χ * Real.sin θ * Real.cos φ)
    (hξ2 : ξ 2 = Real.sin χ * Real.sin θ * Real.sin φ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2
      - (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2))
      = coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ)) χ θ φ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _))
    (by rw [euclLap_sub, euclLap_X_pow_two, euclLap_X_pow_two, sub_self]) ξ]
  simp only [map_sub, map_pow, MvPolynomial.eval_X]
  rw [hξ1, hξ2, coordLapFull_g5 χ θ φ hsin hsinθ]
  ring

end CFT.Q3
