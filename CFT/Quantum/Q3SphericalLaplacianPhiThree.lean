/-
Q3:水素原子 ― Fock の立体射影、第13段(超球座標での Δ_{S³} の全表示と
φ に依存する k = 2 の残りの例 ξ₀ξ₂, ξ₂ξ₃, ξ₁ξ₂)

命題帳 Q3 の残りだった「φ にも依存する一般の関数に対する超球座標表示と
ambient 表示の同一視」のうち、第11段で定義した全表示 `coordLapFull` を使い、
次数 2 の φ 依存の調和多項式の残りの 3 例
ξ₀ξ₂ = cos χ · sin χ sin θ sin φ、
ξ₂ξ₃ = sin²χ · sin θ cos θ · sin φ、
ξ₁ξ₂ = sin²χ · sin²θ · sin φ cos φ
について、両表示が同じ固有値 −8 を与えることを評価形で結ぶ。
第12段の 3 例 (ξ₀ξ₁, ξ₁ξ₃, ξ₁²−ξ₂²) と合わせ、次数 2 の φ 依存の
調和多項式は 6 例すべてが揃った。

* 一般の滑らかな f に対する橋の定理は本段では扱わない。第9段の sympy 照合
  では、一般の f に対する両表示の差は sin χ cos χ cos θ · (f_{uv} − f_{vu})
  となり、混合偏微分の対称性 (Clairaut) が要る。
* 多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限も引き続き残る。

* 具体例:ξ₀ξ₂ (固有値 −8)、ξ₂ξ₃ (固有値 −8)、ξ₁ξ₂ (固有値 −8)。
  固有値は第2段の s3LapEigen (k ↦ −k(k+2)) と一致する。
* sympy による照合(2026-11-25):上の恒等式すべてを確認済み
  (`/tmp/q3_13_sympy.py`)。θ+φ 部の内側は ξ₀ξ₂ では −2g、
  ξ₂ξ₃・ξ₁ξ₂ では −6g。
-/
import CFT.Quantum.Q3SphericalLaplacianPhiTwo

namespace CFT.Q3

open MvPolynomial Finset

/-! ### 第1例:ξ₀ξ₂ = cos χ · sin χ sin θ sin φ -/

/-- ξ₀ξ₂ の χ 微分. -/
theorem deriv_xi02_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.sin φ) χ
      = (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
        * Real.sin θ * Real.sin φ := by
  have h := (((Real.hasDerivAt_cos χ).mul (Real.hasDerivAt_sin χ)).mul_const
    (Real.sin θ)).mul_const (Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₀ξ₂ の χ 2 階微分. -/
theorem deriv_deriv_xi02_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.sin φ)) χ
      = -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.sin φ)) := by
  have hfun : deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.sin φ)
      = fun χ' => (Real.cos χ' * Real.cos χ' - Real.sin χ' * Real.sin χ')
        * Real.sin θ * Real.sin φ := by
    funext t
    show deriv (fun χ' => Real.cos χ' * Real.sin χ' * Real.sin θ * Real.sin φ) t
        = (Real.cos t * Real.cos t - Real.sin t * Real.sin t)
          * Real.sin θ * Real.sin φ
    exact deriv_xi02_chi t θ φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_cos χ).mul (Real.hasDerivAt_cos χ)).sub
    ((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ))).mul_const
    (Real.sin θ)).mul_const (Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₀ξ₂ の θ 微分. -/
theorem deriv_xi02_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.sin φ) θ
      = (Real.cos χ * Real.sin χ) * Real.cos θ * Real.sin φ :=
  deriv_sin_mid (Real.cos χ * Real.sin χ) (Real.sin φ) θ

/-- ξ₀ξ₂ の θ 2 階微分. -/
theorem deriv_deriv_xi02_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.sin φ)) θ
      = -(Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hfun : deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.sin φ)
      = fun θ' => (Real.cos χ * Real.sin χ) * Real.cos θ' * Real.sin φ := by
    funext t
    show deriv (fun θ' => Real.cos χ * Real.sin χ * Real.sin θ' * Real.sin φ) t
        = (Real.cos χ * Real.sin χ) * Real.cos t * Real.sin φ
    exact deriv_xi02_theta χ t φ
  rw [hfun]
  exact deriv_cos_mid (Real.cos χ * Real.sin χ) (Real.sin φ) θ

/-- ξ₀ξ₂ の φ 微分. -/
theorem deriv_xi02_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ') φ
      = (Real.cos χ * Real.sin χ * Real.sin θ) * Real.cos φ :=
  ((Real.hasDerivAt_sin φ).const_mul
    (Real.cos χ * Real.sin χ * Real.sin θ)).deriv

/-- ξ₀ξ₂ の φ 2 階微分. -/
theorem deriv_deriv_xi02_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ')) φ
      = -(Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hfun : deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ')
      = fun φ' => (Real.cos χ * Real.sin χ * Real.sin θ) * Real.cos φ' := by
    funext t
    show deriv (fun φ' => Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ') t
        = (Real.cos χ * Real.sin χ * Real.sin θ) * Real.cos t
    exact deriv_xi02_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => (Real.cos χ * Real.sin χ * Real.sin θ)
        * Real.cos φ')
      ((Real.cos χ * Real.sin χ * Real.sin θ) * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul
      (Real.cos χ * Real.sin χ * Real.sin θ)
  rw [h.deriv]
  ring

/-- cos χ sin χ sin θ sin φ は固有値 −8 の固有関数. -/
theorem coordLapFull_g6 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ)
        χ θ φ
      = -8 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hinner : -(Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ)
        + (Real.cos θ / Real.sin θ)
          * ((Real.cos χ * Real.sin χ) * Real.cos θ * Real.sin φ)
        + (1 / Real.sin θ ^ 2)
          * (-(Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ))
      = -2 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (Real.cos χ * Real.sin χ * Real.sin φ * Real.sin θ ^ 2) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (-2 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ))
      = -2 * (Real.cos χ * Real.sin θ * Real.sin φ) / Real.sin χ := by
    field_simp
    ring
  have hχpiece : -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.sin φ))
        + 2 * (Real.cos χ / Real.sin χ)
          * ((Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.sin φ)
      = -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.sin φ))
        + 2 * (Real.cos χ * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.sin φ) / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.sin φ)
        = 2 * (Real.cos χ * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.sin φ) / Real.sin χ := by
      field_simp
      ring
    rw [hat]
  have hcomb : -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.sin φ))
        + 2 * (Real.cos χ * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ)
            * Real.sin θ * Real.sin φ) / Real.sin χ
        - 2 * (Real.cos χ * Real.sin θ * Real.sin φ) / Real.sin χ
      = -8 * (Real.cos χ * Real.sin χ * Real.sin θ * Real.sin φ) := by
    have hcs : Real.cos χ ^ 2 - 1 = -(Real.sin χ ^ 2) := by
      have h := Real.sin_sq_add_cos_sq χ
      linarith
    have hstep : 2 * (Real.cos χ * (Real.cos χ * Real.cos χ
            - Real.sin χ * Real.sin χ) * Real.sin θ * Real.sin φ) / Real.sin χ
          - 2 * (Real.cos χ * Real.sin θ * Real.sin φ) / Real.sin χ
        = -(4 * (Real.sin χ * Real.cos χ * Real.sin θ * Real.sin φ)) := by
      have h1 : 2 * (Real.cos χ * (Real.cos χ * Real.cos χ
              - Real.sin χ * Real.sin χ) * Real.sin θ * Real.sin φ) / Real.sin χ
            - 2 * (Real.cos χ * Real.sin θ * Real.sin φ) / Real.sin χ
          = 2 * (Real.cos χ * Real.sin θ * Real.sin φ)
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
  rw [deriv_deriv_xi02_chi χ θ φ, deriv_xi02_chi χ θ φ,
    deriv_deriv_xi02_theta χ θ φ, deriv_xi02_theta χ θ φ,
    deriv_deriv_xi02_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 第2例:ξ₂ξ₃ = sin²χ · sin θ cos θ · sin φ -/

/-- ξ₂ξ₃ の χ 微分. -/
theorem deriv_xi23_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.sin φ) χ
      = (2 * (Real.sin χ * Real.cos χ))
        * (Real.sin θ * Real.cos θ) * Real.sin φ := by
  have h := (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).mul_const
    (Real.sin θ * Real.cos θ)).mul_const (Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₂ξ₃ の χ 2 階微分. -/
theorem deriv_deriv_xi23_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.sin φ)) χ
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
        * (Real.sin θ * Real.cos θ) * Real.sin φ := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.sin φ)
      = fun χ' => (2 * (Real.sin χ' * Real.cos χ'))
        * (Real.sin θ * Real.cos θ) * Real.sin φ := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.cos θ) * Real.sin φ) t
        = (2 * (Real.sin t * Real.cos t))
          * (Real.sin θ * Real.cos θ) * Real.sin φ
    exact deriv_xi23_chi t θ φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_cos χ)).const_mul
    (2 : ℝ)).mul_const (Real.sin θ * Real.cos θ)).mul_const (Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₂ξ₃ の θ 微分. -/
theorem deriv_xi23_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.sin φ) θ
      = (Real.sin χ * Real.sin χ)
        * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)
        * Real.sin φ := by
  have h := (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul
    (Real.sin χ * Real.sin χ)).mul_const (Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₂ξ₃ の θ 2 階微分. -/
theorem deriv_deriv_xi23_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.sin φ)) θ
      = -(4 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ)) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.sin φ)
      = fun θ' => (Real.sin χ * Real.sin χ)
        * (Real.cos θ' * Real.cos θ' - Real.sin θ' * Real.sin θ')
        * Real.sin φ := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.cos θ') * Real.sin φ) t
        = (Real.sin χ * Real.sin χ)
          * (Real.cos t * Real.cos t - Real.sin t * Real.sin t)
          * Real.sin φ
    exact deriv_xi23_theta χ t φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_cos θ)).sub
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ))).const_mul
    (Real.sin χ * Real.sin χ)).mul_const (Real.sin φ)
  rw [h.deriv]
  ring

/-- ξ₂ξ₃ の φ 微分. -/
theorem deriv_xi23_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ') φ
      = ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
        * Real.cos φ :=
  ((Real.hasDerivAt_sin φ).const_mul
    ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))).deriv

/-- ξ₂ξ₃ の φ 2 階微分. -/
theorem deriv_deriv_xi23_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ')) φ
      = -((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ)
        * Real.sin φ) := by
  have hfun : deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ')
      = fun φ' => ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
        * Real.cos φ' := by
    funext t
    show deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ') t
        = ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
          * Real.cos t
    exact deriv_xi23_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => ((Real.sin χ * Real.sin χ)
        * (Real.sin θ * Real.cos θ)) * Real.cos φ')
      (((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
        * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul
      ((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ))
  rw [h.deriv]
  ring

/-- sin²χ sin θ cos θ sin φ は固有値 −8 の固有関数. -/
theorem coordLapFull_g7 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ) χ θ φ
      = -8 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ) := by
  have hinner : -(4 * (Real.sin χ * Real.sin χ
          * (Real.sin θ * Real.cos θ) * Real.sin φ))
        + (Real.cos θ / Real.sin θ)
          * ((Real.sin χ * Real.sin χ)
            * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ)
            * Real.sin φ)
        + (1 / Real.sin θ ^ 2)
          * (-((Real.sin χ * Real.sin χ) * (Real.sin θ * Real.cos θ)
            * Real.sin φ))
      = -6 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (Real.sin χ * Real.sin χ * Real.sin φ
      * Real.sin θ ^ 2 * Real.cos θ) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (-6 * (Real.sin χ * Real.sin χ
          * (Real.sin θ * Real.cos θ) * Real.sin φ))
      = -6 * ((Real.sin θ * Real.cos θ) * Real.sin φ) := by
    field_simp
    ring
  have hχpiece : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.cos θ) * Real.sin φ
        + 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.cos θ) * Real.sin φ)
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.cos θ) * Real.sin φ
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.cos θ) * Real.sin φ := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.cos θ) * Real.sin φ)
        = 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.cos θ) * Real.sin φ := by
      field_simp
      ring
    rw [hat]
  have hcomb : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.cos θ) * Real.sin φ
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.cos θ) * Real.sin φ
        - 6 * ((Real.sin θ * Real.cos θ) * Real.sin φ)
      = -8 * (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ) := by
    have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
    linear_combination (6 * ((Real.sin θ * Real.cos θ) * Real.sin φ)) * hχ
  unfold coordLapFull
  rw [deriv_deriv_xi23_chi χ θ φ, deriv_xi23_chi χ θ φ,
    deriv_deriv_xi23_theta χ θ φ, deriv_xi23_theta χ θ φ,
    deriv_deriv_xi23_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 第3例:ξ₁ξ₂ = sin²χ · sin²θ · sin φ cos φ -/

/-- ξ₁ξ₂ の χ 微分. -/
theorem deriv_xi12_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) χ
      = (2 * (Real.sin χ * Real.cos χ))
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ) := by
  have h := (((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_sin χ)).mul_const
    (Real.sin θ * Real.sin θ)).mul_const
    (Real.sin φ * Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₂ の χ 2 階微分. -/
theorem deriv_deriv_xi12_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ))) χ
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ) := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ))
      = fun χ' => (2 * (Real.sin χ' * Real.cos χ'))
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ) := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.sin χ'
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) t
        = (2 * (Real.sin t * Real.cos t))
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ)
    exact deriv_xi12_chi t θ φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_sin χ).mul (Real.hasDerivAt_cos χ)).const_mul
    (2 : ℝ)).mul_const (Real.sin θ * Real.sin θ)).mul_const
    (Real.sin φ * Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₂ の θ 微分. -/
theorem deriv_xi12_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.sin φ * Real.cos φ)) θ
      = (Real.sin χ * Real.sin χ)
        * (2 * (Real.sin θ * Real.cos θ))
        * (Real.sin φ * Real.cos φ) := by
  have h := (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).const_mul
    (Real.sin χ * Real.sin χ)).mul_const
    (Real.sin φ * Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₂ の θ 2 階微分. -/
theorem deriv_deriv_xi12_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.sin φ * Real.cos φ))) θ
      = (Real.sin χ * Real.sin χ)
        * (2 * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ))
        * (Real.sin φ * Real.cos φ) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.sin φ * Real.cos φ))
      = fun θ' => (Real.sin χ * Real.sin χ)
        * (2 * (Real.sin θ' * Real.cos θ'))
        * (Real.sin φ * Real.cos φ) := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.sin χ
        * (Real.sin θ' * Real.sin θ')
        * (Real.sin φ * Real.cos φ)) t
        = (Real.sin χ * Real.sin χ)
          * (2 * (Real.sin t * Real.cos t))
          * (Real.sin φ * Real.cos φ)
    exact deriv_xi12_theta χ t φ
  rw [hfun]
  have h := ((((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).const_mul
    (2 : ℝ)).const_mul (Real.sin χ * Real.sin χ)).mul_const
    (Real.sin φ * Real.cos φ)
  rw [h.deriv]
  ring

/-- ξ₁ξ₂ の φ 微分. -/
theorem deriv_xi12_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ' * Real.cos φ')) φ
      = (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
        * (Real.cos φ * Real.cos φ - Real.sin φ * Real.sin φ) := by
  have h := (((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)).const_mul
    (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)))
  rw [h.deriv]
  ring

/-- ξ₁ξ₂ の φ 2 階微分. -/
theorem deriv_deriv_xi12_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ' * Real.cos φ'))) φ
      = -(4 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ))) := by
  have hfun : deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ' * Real.cos φ'))
      = fun φ' => (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
        * (Real.cos φ' * Real.cos φ' - Real.sin φ' * Real.sin φ') := by
    funext t
    show deriv (fun φ' => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ' * Real.cos φ')) t
        = (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
          * (Real.cos t * Real.cos t - Real.sin t * Real.sin t)
    exact deriv_xi12_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => (Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ))
        * (Real.cos φ' * Real.cos φ' - Real.sin φ' * Real.sin φ'))
      ((Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
        * (((-Real.sin φ) * Real.cos φ + Real.cos φ * (-Real.sin φ))
          - (Real.cos φ * Real.sin φ + Real.sin φ * Real.cos φ))) φ :=
    (((Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_cos φ)).sub
      ((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_sin φ))).const_mul
      (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ))
  rw [h.deriv]
  ring

/-- sin²χ sin²θ sin φ cos φ は固有値 −8 の固有関数. -/
theorem coordLapFull_g8 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) χ θ φ
      = -8 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) := by
  have hinner : (Real.sin χ * Real.sin χ)
          * (2 * (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ))
          * (Real.sin φ * Real.cos φ)
        + (Real.cos θ / Real.sin θ)
          * ((Real.sin χ * Real.sin χ)
            * (2 * (Real.sin θ * Real.cos θ))
            * (Real.sin φ * Real.cos φ))
        + (1 / Real.sin θ ^ 2)
          * (-(4 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
            * (Real.sin φ * Real.cos φ))))
      = -6 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have h1 : (Real.cos θ / Real.sin θ)
          * ((Real.sin χ * Real.sin χ)
            * (2 * (Real.sin θ * Real.cos θ))
            * (Real.sin φ * Real.cos φ))
        = 2 * (Real.sin χ * Real.sin χ) * (Real.cos θ * Real.cos θ)
          * (Real.sin φ * Real.cos φ) := by
      field_simp
      ring
    have h2 : (1 / Real.sin θ ^ 2)
          * (-(4 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
            * (Real.sin φ * Real.cos φ))))
        = -4 * (Real.sin χ * Real.sin χ)
          * (Real.sin φ * Real.cos φ) := by
      field_simp
      ring
    rw [h1, h2]
    linear_combination (4 * (Real.sin χ * Real.sin χ)
      * (Real.sin φ * Real.cos φ)) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (-6 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ)))
      = -6 * ((Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) := by
    field_simp
    ring
  have hχpiece : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ)
        + 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.sin θ)
            * (Real.sin φ * Real.cos φ))
      = (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ)
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ) := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((2 * (Real.sin χ * Real.cos χ))
            * (Real.sin θ * Real.sin θ)
            * (Real.sin φ * Real.cos φ))
        = 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ) := by
      field_simp
      ring
    rw [hat]
  have hcomb : (2 * (Real.cos χ * Real.cos χ - Real.sin χ * Real.sin χ))
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ)
        + 4 * (Real.cos χ * Real.cos χ)
          * (Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ)
        - 6 * ((Real.sin θ * Real.sin θ)
          * (Real.sin φ * Real.cos φ))
      = -8 * (Real.sin χ * Real.sin χ * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) := by
    have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
    linear_combination (6 * ((Real.sin θ * Real.sin θ)
      * (Real.sin φ * Real.cos φ))) * hχ
  unfold coordLapFull
  rw [deriv_deriv_xi12_chi χ θ φ, deriv_xi12_chi χ θ φ,
    deriv_deriv_xi12_theta χ θ φ, deriv_xi12_theta χ θ φ,
    deriv_deriv_xi12_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### ambient 側:調和多項式と固有方程式 -/

/-- 固有方程式:Δ_{S³}(ξ₀ξ₂) = −8ξ₀ξ₂. -/
theorem sphLap_phi2_xi02 :
    sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (2 : Fin 4))
      = -8 • ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (2 : Fin 4)) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X _ 0).mul (isHomogeneous_X _ 2)
  · exact euclLap_X_mul_X (by decide : (0 : Fin 4) ≠ 2)

/-- 固有方程式:Δ_{S³}(ξ₂ξ₃) = −8ξ₂ξ₃. -/
theorem sphLap_phi2_xi23 :
    sphLap ((X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4))
      = -8 • ((X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4)) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X _ 2).mul (isHomogeneous_X _ 3)
  · exact euclLap_X_mul_X (by decide : (2 : Fin 4) ≠ 3)

/-- 固有方程式:Δ_{S³}(ξ₁ξ₂) = −8ξ₁ξ₂. -/
theorem sphLap_phi2_xi12 :
    sphLap ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (2 : Fin 4))
      = -8 • ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (2 : Fin 4)) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X _ 1).mul (isHomogeneous_X _ 2)
  · exact euclLap_X_mul_X (by decide : (1 : Fin 4) ≠ 2)

/-! ### 評価形での同一視 -/

/-- ξ₀ = cos χ、ξ₂ = sin χ sin θ sin φ の点で、sphLap (ξ₀ξ₂) の値は
    全表示の値に等しい. -/
theorem sphLap_phi2_xi02_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ0 : ξ 0 = Real.cos χ)
    (hξ2 : ξ 2 = Real.sin χ * Real.sin θ * Real.sin φ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (2 : Fin 4)))
      = coordLapFull (fun χ θ φ => Real.cos χ * Real.sin χ
        * Real.sin θ * Real.sin φ) χ θ φ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    (euclLap_X_mul_X (by decide : (0 : Fin 4) ≠ 2)) ξ]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [hξ0, hξ2, coordLapFull_g6 χ θ φ hsin hsinθ]
  ring

/-- ξ₂ = sin χ sin θ sin φ、ξ₃ = sin χ cos θ の点で、sphLap (ξ₂ξ₃) の値は
    全表示の値に等しい. -/
theorem sphLap_phi2_xi23_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ2 : ξ 2 = Real.sin χ * Real.sin θ * Real.sin φ)
    (hξ3 : ξ 3 = Real.sin χ * Real.cos θ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4)))
      = coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.cos θ) * Real.sin φ) χ θ φ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    (euclLap_X_mul_X (by decide : (2 : Fin 4) ≠ 3)) ξ]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [hξ2, hξ3, coordLapFull_g7 χ θ φ hsin hsinθ]
  ring

/-- ξ₁ = sin χ sin θ cos φ、ξ₂ = sin χ sin θ sin φ の点で、sphLap (ξ₁ξ₂)
    の値は全表示の値に等しい. -/
theorem sphLap_phi2_xi12_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ1 : ξ 1 = Real.sin χ * Real.sin θ * Real.cos φ)
    (hξ2 : ξ 2 = Real.sin χ * Real.sin θ * Real.sin φ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (2 : Fin 4)))
      = coordLapFull (fun χ θ φ => Real.sin χ * Real.sin χ
        * (Real.sin θ * Real.sin θ)
        * (Real.sin φ * Real.cos φ)) χ θ φ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    (euclLap_X_mul_X (by decide : (1 : Fin 4) ≠ 2)) ξ]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [hξ1, hξ2, coordLapFull_g8 χ θ φ hsin hsinθ]
  ring

end CFT.Q3
