/-
Q3:水素原子 ― Fock の立体射影、第11段(超球座標での Δ_{S³} の全表示と
φ に依存する最初の例 ξ₁, ξ₂)

命題帳 Q3 の残りだった「φ にも依存する一般の関数に対する超球座標表示と
ambient 表示の同一視」のうち、φ を含む全表示
  Δ_{S³} g = g_{χχ} + 2 cot χ · g_χ
    + (1/sin²χ)(g_{θθ} + cot θ · g_θ + (1/sin²θ) g_{φφ})
(以下 `coordLapFull`)を定義し、次数 1 の φ 依存の調和多項式
ξ₁ = sin χ sin θ cos φ、ξ₂ = sin χ sin θ sin φ について、両表示が同じ
固有値 −3 を与えることを評価形で結ぶ。さらに、φ に依らない関数に対しては
全表示が軸対称表示 `coordLapAxisym`(第9段)に帰着することも示す。

* 一般の滑らかな f に対する橋の定理は本段では扱わない。第9段の sympy 照合
  では、一般の f に対する両表示の差は sin χ cos χ cos θ · (f_{uv} − f_{vu})
  となり、混合偏微分の対称性 (Clairaut) が要る。
* k = 2 の φ 依存の例 (ξ₀ξ₁、ξ₁ξ₃、ξ₁²−ξ₂²、固有値 −8)も残る。座標側の
  恒等式は sympy で確認済み (`/tmp/q3_11_sympy.py`)。
* 多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限も引き続き残る。

* 具体例:ξ₁ (固有値 −3)、ξ₂ (固有値 −3)。
  固有値は第2段の s3LapEigen (k ↦ −k(k+2)) と一致する。
* sympy による照合(2026-11-25):上の恒等式すべてと、k = 2 の φ 依存の
  3 例を確認済み (`/tmp/q3_11_sympy.py`)。
-/
import CFT.Quantum.Q3SphericalLaplacianAxisym

namespace CFT.Q3

open MvPolynomial Finset

/-! ### 全表示の定義 -/

/-- 超球座標での S³ ラプラシアンの全(χ, θ, φ)表示:
    Δ_{S³} g = g_{χχ} + 2 cot χ · g_χ
      + (1/sin²χ)(g_{θθ} + cot θ · g_θ + (1/sin²θ) g_{φφ}). -/
noncomputable def coordLapFull (g : ℝ → ℝ → ℝ → ℝ) (χ θ φ : ℝ) : ℝ :=
  deriv (deriv (fun χ' => g χ' θ φ)) χ
    + 2 * (Real.cos χ / Real.sin χ) * deriv (fun χ' => g χ' θ φ) χ
    + (1 / Real.sin χ ^ 2)
      * (deriv (deriv (fun θ' => g χ θ' φ)) θ
        + (Real.cos θ / Real.sin θ) * deriv (fun θ' => g χ θ' φ) θ
        + (1 / Real.sin θ ^ 2) * deriv (deriv (fun φ' => g χ θ φ')) φ)

/-! ### 三因子の積の微分の補助補題 -/

/-- sin t' * a * b の微分. -/
theorem deriv_sin_first (a b t : ℝ) :
    deriv (fun t' => Real.sin t' * a * b) t = Real.cos t * a * b :=
  ((((Real.hasDerivAt_sin t).mul_const a)).mul_const b).deriv

/-- cos t' * a * b の微分. -/
theorem deriv_cos_first (a b t : ℝ) :
    deriv (fun t' => Real.cos t' * a * b) t = -(Real.sin t * a * b) := by
  have h := ((((Real.hasDerivAt_cos t).mul_const a)).mul_const b).deriv
  rw [h]
  ring

/-- a * sin t' * b の微分. -/
theorem deriv_sin_mid (a b t : ℝ) :
    deriv (fun t' => a * Real.sin t' * b) t = a * Real.cos t * b :=
  (((Real.hasDerivAt_sin t).const_mul a).mul_const b).deriv

/-- a * cos t' * b の微分. -/
theorem deriv_cos_mid (a b t : ℝ) :
    deriv (fun t' => a * Real.cos t' * b) t = -(a * Real.sin t * b) := by
  have h := (((Real.hasDerivAt_cos t).const_mul a).mul_const b).deriv
  rw [h]
  ring

/-- a * b * sin t' の微分. -/
theorem deriv_sin_last (a b t : ℝ) :
    deriv (fun t' => a * b * Real.sin t') t = a * b * Real.cos t :=
  ((Real.hasDerivAt_sin t).const_mul (a * b)).deriv

/-- a * b * cos t' の微分. -/
theorem deriv_cos_last (a b t : ℝ) :
    deriv (fun t' => a * b * Real.cos t') t = -(a * b * Real.sin t) := by
  have h := ((Real.hasDerivAt_cos t).const_mul (a * b)).deriv
  rw [h]
  ring

/-! ### 第1例:ξ₁ = sin χ sin θ cos φ -/

/-- ξ₁ の χ 微分. -/
theorem deriv_xi1_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ) χ
      = Real.cos χ * Real.sin θ * Real.cos φ :=
  deriv_sin_first (Real.sin θ) (Real.cos φ) χ

/-- ξ₁ の χ 2 階微分. -/
theorem deriv_deriv_xi1_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ)) χ
      = -(Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ)
      = fun χ' => Real.cos χ' * Real.sin θ * Real.cos φ := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.cos φ) t
        = Real.cos t * Real.sin θ * Real.cos φ
    exact deriv_xi1_chi t θ φ
  rw [hfun]
  exact deriv_cos_first (Real.sin θ) (Real.cos φ) χ

/-- ξ₁ の θ 微分. -/
theorem deriv_xi1_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ) θ
      = Real.sin χ * Real.cos θ * Real.cos φ :=
  deriv_sin_mid (Real.sin χ) (Real.cos φ) θ

/-- ξ₁ の θ 2 階微分. -/
theorem deriv_deriv_xi1_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ)) θ
      = -(Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ)
      = fun θ' => Real.sin χ * Real.cos θ' * Real.cos φ := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.cos φ) t
        = Real.sin χ * Real.cos t * Real.cos φ
    exact deriv_xi1_theta χ t φ
  rw [hfun]
  exact deriv_cos_mid (Real.sin χ) (Real.cos φ) θ

/-- ξ₁ の φ 微分. -/
theorem deriv_xi1_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ') φ
      = (Real.sin χ * Real.sin θ) * (-Real.sin φ) :=
  ((Real.hasDerivAt_cos φ).const_mul (Real.sin χ * Real.sin θ)).deriv

/-- ξ₁ の φ 2 階微分. -/
theorem deriv_deriv_xi1_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ')) φ
      = -(Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hfun : deriv (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ')
      = fun φ' => (Real.sin χ * Real.sin θ) * (-Real.sin φ') := by
    funext t
    show deriv (fun φ' => Real.sin χ * Real.sin θ * Real.cos φ') t
        = (Real.sin χ * Real.sin θ) * (-Real.sin t)
    exact deriv_xi1_phi χ θ t
  rw [hfun]
  have h : HasDerivAt (fun φ' => (Real.sin χ * Real.sin θ) * (-Real.sin φ'))
      ((Real.sin χ * Real.sin θ) * (-Real.cos φ)) φ :=
    ((Real.hasDerivAt_sin φ).neg).const_mul (Real.sin χ * Real.sin θ)
  rw [h.deriv]
  ring

/-- sin χ sin θ cos φ は固有値 −3 の固有関数. -/
theorem coordLapFull_g1 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.sin χ * Real.sin θ * Real.cos φ) χ θ φ
      = -3 * (Real.sin χ * Real.sin θ * Real.cos φ) := by
  have hinner : -(Real.sin χ * Real.sin θ * Real.cos φ)
        + (Real.cos θ / Real.sin θ) * (Real.sin χ * Real.cos θ * Real.cos φ)
        + (1 / Real.sin θ ^ 2) * (-(Real.sin χ * Real.sin θ * Real.cos φ))
      = -2 * (Real.sin χ * Real.sin θ * Real.cos φ) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (Real.sin χ * Real.cos φ * Real.sin θ ^ 2) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2) * (-2 * (Real.sin χ * Real.sin θ * Real.cos φ))
      = -2 * (Real.sin θ * Real.cos φ) / Real.sin χ := by
    field_simp
    ring
  have hχpiece : -(Real.sin χ * Real.sin θ * Real.cos φ)
        + 2 * (Real.cos χ / Real.sin χ) * (Real.cos χ * Real.sin θ * Real.cos φ)
      = -(Real.sin χ * Real.sin θ * Real.cos φ)
        + 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.cos φ) / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ) * (Real.cos χ * Real.sin θ * Real.cos φ)
        = 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.cos φ) / Real.sin χ := by
      field_simp
      ring
    rw [hat]
  have hcomb : -(Real.sin χ * Real.sin θ * Real.cos φ)
        + 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.cos φ) / Real.sin χ
        - 2 * (Real.sin θ * Real.cos φ) / Real.sin χ
      = -3 * (Real.sin χ * Real.sin θ * Real.cos φ) := by
    have hcs : Real.cos χ ^ 2 - 1 = -(Real.sin χ ^ 2) := by
      have h := Real.sin_sq_add_cos_sq χ
      linarith
    have hstep : 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.cos φ) / Real.sin χ
          - 2 * (Real.sin θ * Real.cos φ) / Real.sin χ
        = -2 * (Real.sin χ * Real.sin θ * Real.cos φ) := by
      have h1 : 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.cos φ) / Real.sin χ
            - 2 * (Real.sin θ * Real.cos φ) / Real.sin χ
          = 2 * (Real.sin θ * Real.cos φ) * (Real.cos χ ^ 2 - 1) / Real.sin χ := by
        field_simp
        ring
      rw [h1, hcs]
      field_simp
      ring
    linarith [hstep]
  unfold coordLapFull
  rw [deriv_deriv_xi1_chi χ θ φ, deriv_xi1_chi χ θ φ,
    deriv_deriv_xi1_theta χ θ φ, deriv_xi1_theta χ θ φ,
    deriv_deriv_xi1_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 第2例:ξ₂ = sin χ sin θ sin φ -/

/-- ξ₂ の χ 微分. -/
theorem deriv_xi2_chi (χ θ φ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ) χ
      = Real.cos χ * Real.sin θ * Real.sin φ :=
  deriv_sin_first (Real.sin θ) (Real.sin φ) χ

/-- ξ₂ の χ 2 階微分. -/
theorem deriv_deriv_xi2_chi (χ θ φ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ)) χ
      = -(Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ)
      = fun χ' => Real.cos χ' * Real.sin θ * Real.sin φ := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.sin θ * Real.sin φ) t
        = Real.cos t * Real.sin θ * Real.sin φ
    exact deriv_xi2_chi t θ φ
  rw [hfun]
  exact deriv_cos_first (Real.sin θ) (Real.sin φ) χ

/-- ξ₂ の θ 微分. -/
theorem deriv_xi2_theta (χ θ φ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ) θ
      = Real.sin χ * Real.cos θ * Real.sin φ :=
  deriv_sin_mid (Real.sin χ) (Real.sin φ) θ

/-- ξ₂ の θ 2 階微分. -/
theorem deriv_deriv_xi2_theta (χ θ φ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ)) θ
      = -(Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ)
      = fun θ' => Real.sin χ * Real.cos θ' * Real.sin φ := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.sin θ' * Real.sin φ) t
        = Real.sin χ * Real.cos t * Real.sin φ
    exact deriv_xi2_theta χ t φ
  rw [hfun]
  exact deriv_cos_mid (Real.sin χ) (Real.sin φ) θ

/-- ξ₂ の φ 微分. -/
theorem deriv_xi2_phi (χ θ φ : ℝ) :
    deriv (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ') φ
      = Real.sin χ * Real.sin θ * Real.cos φ :=
  deriv_sin_last (Real.sin χ) (Real.sin θ) φ

/-- ξ₂ の φ 2 階微分. -/
theorem deriv_deriv_xi2_phi (χ θ φ : ℝ) :
    deriv (deriv (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ')) φ
      = -(Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hfun : deriv (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ')
      = fun φ' => Real.sin χ * Real.sin θ * Real.cos φ' := by
    funext t
    show deriv (fun φ' => Real.sin χ * Real.sin θ * Real.sin φ') t
        = Real.sin χ * Real.sin θ * Real.cos t
    exact deriv_xi2_phi χ θ t
  rw [hfun]
  exact deriv_cos_last (Real.sin χ) (Real.sin θ) φ

/-- sin χ sin θ sin φ は固有値 −3 の固有関数. -/
theorem coordLapFull_g2 (χ θ φ : ℝ) (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    coordLapFull (fun χ θ φ => Real.sin χ * Real.sin θ * Real.sin φ) χ θ φ
      = -3 * (Real.sin χ * Real.sin θ * Real.sin φ) := by
  have hinner : -(Real.sin χ * Real.sin θ * Real.sin φ)
        + (Real.cos θ / Real.sin θ) * (Real.sin χ * Real.cos θ * Real.sin φ)
        + (1 / Real.sin θ ^ 2) * (-(Real.sin χ * Real.sin θ * Real.sin φ))
      = -2 * (Real.sin χ * Real.sin θ * Real.sin φ) := by
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (Real.sin χ * Real.sin φ * Real.sin θ ^ 2) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2) * (-2 * (Real.sin χ * Real.sin θ * Real.sin φ))
      = -2 * (Real.sin θ * Real.sin φ) / Real.sin χ := by
    field_simp
    ring
  have hχpiece : -(Real.sin χ * Real.sin θ * Real.sin φ)
        + 2 * (Real.cos χ / Real.sin χ) * (Real.cos χ * Real.sin θ * Real.sin φ)
      = -(Real.sin χ * Real.sin θ * Real.sin φ)
        + 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.sin φ) / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ) * (Real.cos χ * Real.sin θ * Real.sin φ)
        = 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.sin φ) / Real.sin χ := by
      field_simp
      ring
    rw [hat]
  have hcomb : -(Real.sin χ * Real.sin θ * Real.sin φ)
        + 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.sin φ) / Real.sin χ
        - 2 * (Real.sin θ * Real.sin φ) / Real.sin χ
      = -3 * (Real.sin χ * Real.sin θ * Real.sin φ) := by
    have hcs : Real.cos χ ^ 2 - 1 = -(Real.sin χ ^ 2) := by
      have h := Real.sin_sq_add_cos_sq χ
      linarith
    have hstep : 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.sin φ) / Real.sin χ
          - 2 * (Real.sin θ * Real.sin φ) / Real.sin χ
        = -2 * (Real.sin χ * Real.sin θ * Real.sin φ) := by
      have h1 : 2 * (Real.cos χ ^ 2 * Real.sin θ * Real.sin φ) / Real.sin χ
            - 2 * (Real.sin θ * Real.sin φ) / Real.sin χ
          = 2 * (Real.sin θ * Real.sin φ) * (Real.cos χ ^ 2 - 1) / Real.sin χ := by
        field_simp
        ring
      rw [h1, hcs]
      field_simp
      ring
    linarith [hstep]
  unfold coordLapFull
  rw [deriv_deriv_xi2_chi χ θ φ, deriv_xi2_chi χ θ φ,
    deriv_deriv_xi2_theta χ θ φ, deriv_xi2_theta χ θ φ,
    deriv_deriv_xi2_phi χ θ φ, hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 全表示から軸対称表示への帰着 -/

/-- φ に依らない関数に対しては、全表示は軸対称表示に帰着する. -/
theorem coordLapFull_of_phi_indep {g : ℝ → ℝ → ℝ → ℝ} (χ θ φ : ℝ)
    (hφ : ∀ φ₁ φ₂ : ℝ, g χ θ φ₁ = g χ θ φ₂) :
    coordLapFull g χ θ φ = coordLapAxisym (fun χ' θ' => g χ' θ' φ) χ θ := by
  have hconst : (fun φ' => g χ θ φ') = fun _ => g χ θ φ := by
    funext t
    exact hφ t φ
  have hd2 : deriv (deriv (fun φ' => g χ θ φ')) φ = 0 := by
    have e : deriv (fun φ' => g χ θ φ') = fun _ => (0 : ℝ) := by
      funext t
      rw [hconst]
      exact deriv_const t _
    rw [e]
    exact deriv_const φ _
  unfold coordLapFull coordLapAxisym
  rw [hd2]
  simp

/-! ### ambient 側:調和多項式と固有方程式 -/

/-- 固有方程式:Δ_{S³}ξ₁ = −3ξ₁. -/
theorem sphLap_phi_xi1 :
    sphLap (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ) = -3 • X 1 :=
  sphLap_eigen_one (isHomogeneous_X _ _) (euclLap_X _)

/-- 固有方程式:Δ_{S³}ξ₂ = −3ξ₂. -/
theorem sphLap_phi_xi2 :
    sphLap (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ) = -3 • X 2 :=
  sphLap_eigen_one (isHomogeneous_X _ _) (euclLap_X _)

/-! ### 評価形での同一視 -/

/-- ξ₁ = sin χ sin θ cos φ の点で、sphLap ξ₁ の値は全表示の値に等しい. -/
theorem sphLap_phi_xi1_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ1 : ξ 1 = Real.sin χ * Real.sin θ * Real.cos φ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap (X (1 : Fin 4) : MvPolynomial (Fin 4) ℝ))
      = coordLapFull (fun χ θ φ => Real.sin χ * Real.sin θ * Real.cos φ) χ θ φ := by
  rw [sphLap_eval_of_harmonic (isHomogeneous_X _ _) (euclLap_X 1) ξ]
  simp only [MvPolynomial.eval_X]
  rw [hξ1, coordLapFull_g1 χ θ φ hsin hsinθ]
  norm_num

/-- ξ₂ = sin χ sin θ sin φ の点で、sphLap ξ₂ の値は全表示の値に等しい. -/
theorem sphLap_phi_xi2_eval_eq_coordLapFull (ξ : Fin 4 → ℝ) (χ θ φ : ℝ)
    (hξ2 : ξ 2 = Real.sin χ * Real.sin θ * Real.sin φ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap (X (2 : Fin 4) : MvPolynomial (Fin 4) ℝ))
      = coordLapFull (fun χ θ φ => Real.sin χ * Real.sin θ * Real.sin φ) χ θ φ := by
  rw [sphLap_eval_of_harmonic (isHomogeneous_X _ _) (euclLap_X 2) ξ]
  simp only [MvPolynomial.eval_X]
  rw [hξ2, coordLapFull_g2 χ θ φ hsin hsinθ]
  norm_num

end CFT.Q3
