/-
Q3:水素原子 ― Fock の立体射影、第9段(超球座標での Δ_{S³} の軸対称表示と
ambient 表示の同一視、次数 ≤ 2)

命題帳 Q3 の残りだった「一般の関数に対する超球座標表示と ambient 表示の
同一視」のうち、χ, θ に依存する軸対称の場合を、次数 ≤ 2 の多項式の範囲で
Lean で形式化する。超球座標 (χ, θ, φ) での S³ の計量は
  ds² = dχ² + sin²χ (dθ² + sin²θ dφ²)
で、θ, φ に依らない帯状の場合は第8段で閉じた。軸対称な関数
g(χ, θ) = f(cos χ, sin χ cos θ) に対する Laplace–Beltrami は
  Δ_{S³} g = g_{χχ} + 2 cot χ · g_χ + (1/sin²χ)(g_{θθ} + cot θ · g_θ)
(以下 `coordLapAxisym`)。ξ₀ = cos χ、ξ₃ = sin χ cos θ とおくと、ambient
表示は
  sphLap F = (1−ξ₀²)F_{ξ₀ξ₀} − 2ξ₀ξ₃F_{ξ₀ξ₃} + (1−ξ₃²)F_{ξ₃ξ₃}
    − 3ξ₀F_{ξ₀} − 3ξ₃F_{ξ₃}
で、次数 ≤ 2 の軸対称な調和多項式 ξ₃、ξ₃²−ξ₀²、ξ₀ξ₃ について、両表示が
同じ固有値 (−3, −8, −8) を与えることを評価形で結ぶ。

* 一般の滑らかな f に対する橋の定理は本段では扱わない。sympy による照合
  (`/tmp/q3_9_sympy.py`)では、一般の f に対する両表示の差は
  sin χ cos χ cos θ · (f_{uv} − f_{vu}) となり、混合偏微分の対称性
  (Clairaut) が要る。Clairaut と全微分の連鎖律の Lean 形式化は残る。
* 次数 3 の軸対称な例 (ξ₃³−3ξ₀²ξ₃、固有値 −15) も残る。座標側の恒等式は
  sympy で確認済み (`/tmp/q3_9_pieces.py`)。
* 多様体レベルの Laplace–Beltrami の定義そのものからの導出、量子 LRL A'
  から古典 LRL A への対称化極限も引き続き残る。

* 具体例:ξ₃ (固有値 −3)、ξ₃²−ξ₀² (固有値 −8)、ξ₀ξ₃ (固有値 −8)。
  固有値は第2段の s3LapEigen (k ↦ −k(k+2)) と一致する。
* sympy による照合(2026-11-25):上の恒等式すべてと、一般の橋の差の形、
  次数 3 の例の各ピースを確認済み (`/tmp/q3_9_sympy.py`,
  `/tmp/q3_9_pieces.py`)。
-/
import CFT.Quantum.Q3SphericalLaplacianCoords

namespace CFT.Q3

open MvPolynomial Finset

/-! ### 軸対称表示の定義 -/

/-- 超球座標での S³ ラプラシアンの軸対称(χ, θ)表示:
    Δ_{S³} g = g_{χχ} + 2 cot χ · g_χ + (1/sin²χ)(g_{θθ} + cot θ · g_θ). -/
noncomputable def coordLapAxisym (g : ℝ → ℝ → ℝ) (χ θ : ℝ) : ℝ :=
  deriv (deriv (fun χ' => g χ' θ)) χ
    + 2 * (Real.cos χ / Real.sin χ) * deriv (fun χ' => g χ' θ) χ
    + (1 / Real.sin χ ^ 2)
      * (deriv (deriv (fun θ' => g χ θ')) θ
        + (Real.cos θ / Real.sin θ) * deriv (fun θ' => g χ θ') θ)

/-! ### 基本となる微分 -/

/-- v = sin χ cos θ の χ 微分. -/
theorem deriv_v_chi (χ θ : ℝ) :
    deriv (fun χ' => Real.sin χ' * Real.cos θ) χ = Real.cos χ * Real.cos θ :=
  ((Real.hasDerivAt_sin χ).mul_const (Real.cos θ)).deriv

/-- v = sin χ cos θ の χ 2 階微分. -/
theorem deriv_deriv_v_chi (χ θ : ℝ) :
    deriv (deriv (fun χ' => Real.sin χ' * Real.cos θ)) χ
      = -(Real.sin χ * Real.cos θ) := by
  have hfun : deriv (fun χ' => Real.sin χ' * Real.cos θ)
      = fun χ' => Real.cos χ' * Real.cos θ := by
    funext t
    show deriv (fun χ' => Real.sin χ' * Real.cos θ) t = Real.cos t * Real.cos θ
    exact deriv_v_chi t θ
  rw [hfun]
  have h : HasDerivAt (fun χ' => Real.cos χ' * Real.cos θ)
      (-(Real.sin χ * Real.cos θ)) χ := by
    have hc := Real.hasDerivAt_cos χ
    have := hc.mul_const (Real.cos θ)
    simpa using this
  exact h.deriv

/-- v = sin χ cos θ の θ 微分. -/
theorem deriv_v_theta (χ θ : ℝ) :
    deriv (fun θ' => Real.sin χ * Real.cos θ') θ = -(Real.sin χ * Real.sin θ) := by
  have h := ((Real.hasDerivAt_cos θ).const_mul (Real.sin χ)).deriv
  simpa using h

/-- v = sin χ cos θ の θ 2 階微分. -/
theorem deriv_deriv_v_theta (χ θ : ℝ) :
    deriv (deriv (fun θ' => Real.sin χ * Real.cos θ')) θ
      = -(Real.sin χ * Real.cos θ) := by
  have hfun : deriv (fun θ' => Real.sin χ * Real.cos θ')
      = fun θ' => -(Real.sin χ * Real.sin θ') := by
    funext t
    show deriv (fun θ' => Real.sin χ * Real.cos θ') t = -(Real.sin χ * Real.sin t)
    exact deriv_v_theta χ t
  rw [hfun]
  have h : HasDerivAt (fun θ' => -(Real.sin χ * Real.sin θ'))
      (-(Real.sin χ * Real.cos θ)) θ := by
    have hbase : HasDerivAt (fun θ' => Real.sin χ * Real.sin θ')
        (Real.sin χ * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (Real.sin χ)
    have := hbase.neg
    simpa using this
  exact h.deriv

/-- u = cos χ の χ 微分. -/
theorem deriv_u_chi (χ : ℝ) :
    deriv (fun χ' => Real.cos χ') χ = -Real.sin χ :=
  (Real.hasDerivAt_cos χ).deriv

/-- u = cos χ の χ 2 階微分. -/
theorem deriv_deriv_u_chi (χ : ℝ) :
    deriv (deriv (fun χ' => Real.cos χ')) χ = -Real.cos χ := by
  have hfun : deriv (fun χ' => Real.cos χ') = fun χ' => -Real.sin χ' := by
    funext t
    show deriv (fun χ' => Real.cos χ') t = -Real.sin t
    exact deriv_u_chi t
  rw [hfun]
  have h : HasDerivAt (fun χ' => -Real.sin χ') (-Real.cos χ) χ := by
    have hs := Real.hasDerivAt_sin χ
    have := hs.neg
    simpa using this
  exact h.deriv

/-! ### 第1例:ξ₃ -/

/-- sin χ cos θ は固有値 −3 の固有関数. -/
theorem coordLapAxisym_v (χ θ : ℝ) (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    coordLapAxisym (fun χ θ => Real.sin χ * Real.cos θ) χ θ
      = -3 * (Real.sin χ * Real.cos θ) := by
  have hinner : -(Real.sin χ * Real.cos θ)
        + (Real.cos θ / Real.sin θ) * (-(Real.sin χ * Real.sin θ))
      = -2 * (Real.sin χ * Real.cos θ) := by
    have hat : (Real.cos θ / Real.sin θ) * (-(Real.sin χ * Real.sin θ))
        = -(Real.sin χ * Real.cos θ) := by
      field_simp
      ring
    rw [hat]
    ring
  have hθpiece : (1 / Real.sin χ ^ 2) * (-2 * (Real.sin χ * Real.cos θ))
      = -2 * Real.cos θ / Real.sin χ := by
    field_simp
    ring
  have hχpiece : -(Real.sin χ * Real.cos θ)
        + 2 * (Real.cos χ / Real.sin χ) * (Real.cos χ * Real.cos θ)
      = -(Real.sin χ * Real.cos θ) + 2 * (Real.cos χ ^ 2 * Real.cos θ) / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ) * (Real.cos χ * Real.cos θ)
        = 2 * (Real.cos χ ^ 2 * Real.cos θ) / Real.sin χ := by
      field_simp
      ring
    rw [hat]
  have hcomb : -(Real.sin χ * Real.cos θ)
        + 2 * (Real.cos χ ^ 2 * Real.cos θ) / Real.sin χ - 2 * Real.cos θ / Real.sin χ
      = -3 * (Real.sin χ * Real.cos θ) := by
    have hcs : Real.cos χ ^ 2 - 1 = -(Real.sin χ ^ 2) := by
      have h := Real.sin_sq_add_cos_sq χ
      linarith
    have hstep : 2 * (Real.cos χ ^ 2 * Real.cos θ) / Real.sin χ
          - 2 * Real.cos θ / Real.sin χ
        = -2 * (Real.sin χ * Real.cos θ) := by
      have h1 : 2 * (Real.cos χ ^ 2 * Real.cos θ) / Real.sin χ
            - 2 * Real.cos θ / Real.sin χ
          = 2 * Real.cos θ * (Real.cos χ ^ 2 - 1) / Real.sin χ := by
        field_simp
        ring
      rw [h1, hcs]
      field_simp
      ring
    linarith [hstep]
  unfold coordLapAxisym
  rw [deriv_deriv_v_chi χ θ, deriv_v_chi χ θ, deriv_deriv_v_theta χ θ, deriv_v_theta χ θ,
    hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### 第2例:ξ₃²−ξ₀² -/

/-- v² − u² の χ 微分. -/
theorem deriv_g2_chi (χ θ : ℝ) :
    deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 2 - (Real.cos χ') ^ 2) χ
      = 2 * (Real.sin χ * Real.cos χ) * (Real.cos θ ^ 2 + 1) := by
  rw [deriv_sub (by fun_prop) (by fun_prop),
    deriv_pow'' 2 (by fun_prop), deriv_pow'' 2 (by fun_prop),
    deriv_v_chi χ θ, deriv_u_chi χ]
  ring

/-- v² − u² の χ 2 階微分. -/
theorem deriv_deriv_g2_chi (χ θ : ℝ) :
    deriv (deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 2 - (Real.cos χ') ^ 2)) χ
      = 2 * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * (Real.cos θ ^ 2 + 1) := by
  have hfun : deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 2 - (Real.cos χ') ^ 2)
      = fun χ' => 2 * (Real.sin χ' * Real.cos χ') * (Real.cos θ ^ 2 + 1) := by
    funext t
    show deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 2 - (Real.cos χ') ^ 2) t
        = 2 * (Real.sin t * Real.cos t) * (Real.cos θ ^ 2 + 1)
    rw [deriv_sub (by fun_prop) (by fun_prop),
      deriv_pow'' 2 (by fun_prop), deriv_pow'' 2 (by fun_prop),
      deriv_v_chi t θ, deriv_u_chi t]
    ring
  rw [hfun, deriv_mul (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun χ' => 2 * (Real.sin χ' * Real.cos χ')) χ
      = 2 * (Real.cos χ ^ 2 - Real.sin χ ^ 2) := by
    rw [deriv_const_mul 2 (by fun_prop), deriv_mul (by fun_prop) (by fun_prop)]
    have hs : deriv (fun χ' => Real.sin χ') χ = Real.cos χ :=
      (Real.hasDerivAt_sin χ).deriv
    have hc : deriv (fun χ' => Real.cos χ') χ = -Real.sin χ :=
      (Real.hasDerivAt_cos χ).deriv
    rw [hs, hc]
    ring
  rw [hd1]
  have hd2 : deriv (fun _ : ℝ => Real.cos θ ^ 2 + 1) χ = 0 := deriv_const _ _
  rw [hd2]
  ring

/-- v² − u² の θ 微分. -/
theorem deriv_g2_theta (χ θ : ℝ) :
    deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 2 - (Real.cos χ) ^ 2) θ
      = -2 * (Real.sin χ ^ 2 * Real.sin θ * Real.cos θ) := by
  rw [deriv_sub (by fun_prop) (by fun_prop),
    deriv_pow'' 2 (by fun_prop), deriv_v_theta χ θ]
  have hd : deriv (fun _ : ℝ => (Real.cos χ) ^ 2) θ = 0 := deriv_const _ _
  rw [hd]
  ring

/-- v² − u² の θ 2 階微分. -/
theorem deriv_deriv_g2_theta (χ θ : ℝ) :
    deriv (deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 2 - (Real.cos χ) ^ 2)) θ
      = 2 * (Real.sin χ ^ 2 * Real.sin θ ^ 2)
        - 2 * (Real.sin χ ^ 2 * Real.cos θ ^ 2) := by
  have hfun : deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 2 - (Real.cos χ) ^ 2)
      = fun θ' => 2 * (Real.sin χ * Real.cos θ') * (-(Real.sin χ * Real.sin θ')) := by
    funext t
    show deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 2 - (Real.cos χ) ^ 2) t
        = 2 * (Real.sin χ * Real.cos t) * (-(Real.sin χ * Real.sin t))
    rw [deriv_sub (by fun_prop) (by fun_prop),
      deriv_pow'' 2 (by fun_prop), deriv_v_theta χ t]
    have hd : deriv (fun _ : ℝ => (Real.cos χ) ^ 2) t = 0 := deriv_const _ _
    rw [hd]
    ring
  rw [hfun, deriv_mul (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun θ' => 2 * (Real.sin χ * Real.cos θ')) θ
      = 2 * (-(Real.sin χ * Real.sin θ)) := by
    rw [deriv_const_mul 2 (by fun_prop), deriv_v_theta χ θ]
  rw [hd1]
  have hd2 : deriv (fun θ' => -(Real.sin χ * Real.sin θ')) θ
      = -(Real.sin χ * Real.cos θ) :=
    (((Real.hasDerivAt_sin θ).const_mul (Real.sin χ)).neg).deriv
  rw [hd2]
  ring

/-- sin²χ cos²θ − cos²χ は固有値 −8 の固有関数. -/
theorem coordLapAxisym_v_sq_sub_u_sq (χ θ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapAxisym (fun χ θ => (Real.sin χ * Real.cos θ) ^ 2 - (Real.cos χ) ^ 2) χ θ
      = -8 * ((Real.sin χ * Real.cos θ) ^ 2 - (Real.cos χ) ^ 2) := by
  have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hinner : 2 * (Real.sin χ ^ 2 * Real.sin θ ^ 2)
        - 2 * (Real.sin χ ^ 2 * Real.cos θ ^ 2)
        + (Real.cos θ / Real.sin θ) * (-2 * (Real.sin χ ^ 2 * Real.sin θ * Real.cos θ))
      = (6 * Real.sin θ ^ 2 - 4) * Real.sin χ ^ 2 := by
    field_simp
    linear_combination (-4 * Real.sin χ ^ 2 * Real.sin θ) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2) * ((6 * Real.sin θ ^ 2 - 4) * Real.sin χ ^ 2)
      = 6 * Real.sin θ ^ 2 - 4 := by
    field_simp
  have hχpiece : 2 * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * (Real.cos θ ^ 2 + 1)
        + 2 * (Real.cos χ / Real.sin χ)
          * (2 * (Real.sin χ * Real.cos χ) * (Real.cos θ ^ 2 + 1))
      = 6 * Real.cos χ ^ 2 * Real.cos θ ^ 2 - 2 * Real.sin χ ^ 2 * Real.cos θ ^ 2
        - 2 * Real.sin χ ^ 2 + 6 * Real.cos χ ^ 2 := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * (2 * (Real.sin χ * Real.cos χ) * (Real.cos θ ^ 2 + 1))
        = 4 * Real.cos χ ^ 2 * (Real.cos θ ^ 2 + 1) := by
      field_simp
      ring
    rw [hat]
    ring
  unfold coordLapAxisym
  rw [deriv_deriv_g2_chi χ θ, deriv_g2_chi χ θ, deriv_deriv_g2_theta χ θ, deriv_g2_theta χ θ,
    hinner, hθpiece, hχpiece]
  linear_combination 6 * hθ + (6 * Real.cos θ ^ 2 - 2) * hχ

/-! ### 第3例:ξ₀ξ₃ -/

/-- u·v の χ 微分. -/
theorem deriv_g3_chi (χ θ : ℝ) :
    deriv (fun χ' => Real.cos χ' * (Real.sin χ' * Real.cos θ)) χ
      = (Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ := by
  rw [deriv_mul (by fun_prop) (by fun_prop), deriv_u_chi χ, deriv_v_chi χ θ]
  ring

/-- u·v の χ 2 階微分. -/
theorem deriv_deriv_g3_chi (χ θ : ℝ) :
    deriv (deriv (fun χ' => Real.cos χ' * (Real.sin χ' * Real.cos θ))) χ
      = -4 * (Real.sin χ * Real.cos χ) * Real.cos θ := by
  have hfun : deriv (fun χ' => Real.cos χ' * (Real.sin χ' * Real.cos θ))
      = fun χ' => (Real.cos χ' ^ 2 - Real.sin χ' ^ 2) * Real.cos θ := by
    funext t
    show deriv (fun χ' => Real.cos χ' * (Real.sin χ' * Real.cos θ)) t
        = (Real.cos t ^ 2 - Real.sin t ^ 2) * Real.cos θ
    rw [deriv_mul (by fun_prop) (by fun_prop), deriv_u_chi t, deriv_v_chi t θ]
    ring
  rw [hfun, deriv_mul (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun χ' => Real.cos χ' ^ 2 - Real.sin χ' ^ 2) χ
      = -4 * (Real.sin χ * Real.cos χ) := by
    rw [deriv_sub (by fun_prop) (by fun_prop),
      deriv_pow'' 2 (by fun_prop), deriv_pow'' 2 (by fun_prop)]
    have hs : deriv (fun χ' => Real.sin χ') χ = Real.cos χ :=
      (Real.hasDerivAt_sin χ).deriv
    have hc : deriv (fun χ' => Real.cos χ') χ = -Real.sin χ :=
      (Real.hasDerivAt_cos χ).deriv
    rw [hs, hc]
    ring
  rw [hd1]
  have hd2 : deriv (fun _ : ℝ => Real.cos θ) χ = 0 := deriv_const _ _
  rw [hd2]
  ring

/-- u·v の θ 微分. -/
theorem deriv_g3_theta (χ θ : ℝ) :
    deriv (fun θ' => Real.cos χ * (Real.sin χ * Real.cos θ')) θ
      = -(Real.cos χ * Real.sin χ) * Real.sin θ := by
  rw [deriv_const_mul (Real.cos χ) (by fun_prop), deriv_v_theta χ θ]
  ring

/-- u·v の θ 2 階微分. -/
theorem deriv_deriv_g3_theta (χ θ : ℝ) :
    deriv (deriv (fun θ' => Real.cos χ * (Real.sin χ * Real.cos θ'))) θ
      = -(Real.cos χ * Real.sin χ) * Real.cos θ := by
  have hfun : deriv (fun θ' => Real.cos χ * (Real.sin χ * Real.cos θ'))
      = fun θ' => -(Real.cos χ * Real.sin χ) * Real.sin θ' := by
    funext t
    show deriv (fun θ' => Real.cos χ * (Real.sin χ * Real.cos θ')) t
        = -(Real.cos χ * Real.sin χ) * Real.sin t
    rw [deriv_const_mul (Real.cos χ) (by fun_prop), deriv_v_theta χ t]
    ring
  rw [hfun, deriv_const_mul (-(Real.cos χ * Real.sin χ)) (by fun_prop)]
  have hs : deriv (fun θ' => Real.sin θ') θ = Real.cos θ :=
    (Real.hasDerivAt_sin θ).deriv
  rw [hs]

/-- cos χ sin χ cos θ は固有値 −8 の固有関数. -/
theorem coordLapAxisym_u_mul_v (χ θ : ℝ) (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    coordLapAxisym (fun χ θ => Real.cos χ * (Real.sin χ * Real.cos θ)) χ θ
      = -8 * (Real.cos χ * (Real.sin χ * Real.cos θ)) := by
  have hinner : -(Real.cos χ * Real.sin χ) * Real.cos θ
        + (Real.cos θ / Real.sin θ) * (-(Real.cos χ * Real.sin χ) * Real.sin θ)
      = -2 * (Real.cos χ * Real.sin χ) * Real.cos θ := by
    have hat : (Real.cos θ / Real.sin θ) * (-(Real.cos χ * Real.sin χ) * Real.sin θ)
        = -(Real.cos χ * Real.sin χ) * Real.cos θ := by
      field_simp
      ring
    rw [hat]
    ring
  have hθpiece : (1 / Real.sin χ ^ 2) * (-2 * (Real.cos χ * Real.sin χ) * Real.cos θ)
      = -2 * Real.cos χ * Real.cos θ / Real.sin χ := by
    field_simp
    ring
  have hχpiece : -4 * (Real.sin χ * Real.cos χ) * Real.cos θ
        + 2 * (Real.cos χ / Real.sin χ) * ((Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ)
      = -4 * (Real.sin χ * Real.cos χ) * Real.cos θ
        + 2 * Real.cos χ * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ / Real.sin χ := by
    have hat : 2 * (Real.cos χ / Real.sin χ)
          * ((Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ)
        = 2 * Real.cos χ * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ / Real.sin χ := by
      field_simp
      ring
    rw [hat]
  have hcomb : -4 * (Real.sin χ * Real.cos χ) * Real.cos θ
        + 2 * Real.cos χ * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ / Real.sin χ
        - 2 * Real.cos χ * Real.cos θ / Real.sin χ
      = -8 * (Real.cos χ * (Real.sin χ * Real.cos θ)) := by
    have hcs : (Real.cos χ ^ 2 - Real.sin χ ^ 2) - 1 = -2 * Real.sin χ ^ 2 := by
      have h := Real.sin_sq_add_cos_sq χ
      linarith
    have hstep : 2 * Real.cos χ * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ / Real.sin χ
          - 2 * Real.cos χ * Real.cos θ / Real.sin χ
        = -4 * (Real.sin χ * Real.cos χ) * Real.cos θ := by
      have h1 : 2 * Real.cos χ * (Real.cos χ ^ 2 - Real.sin χ ^ 2) * Real.cos θ / Real.sin χ
            - 2 * Real.cos χ * Real.cos θ / Real.sin χ
          = 2 * Real.cos χ * Real.cos θ * ((Real.cos χ ^ 2 - Real.sin χ ^ 2) - 1)
            / Real.sin χ := by
        field_simp
        ring
      rw [h1, hcs]
      field_simp
      ring
    linarith [hstep]
  unfold coordLapAxisym
  rw [deriv_deriv_g3_chi χ θ, deriv_g3_chi χ θ, deriv_deriv_g3_theta χ θ, deriv_g3_theta χ θ,
    hinner, hθpiece, hχpiece]
  linear_combination hcomb

/-! ### ambient 側:調和多項式と固有方程式 -/

/-- i ≠ j なら Δ(XᵢXⱼ) = 0. -/
theorem euclLap_X_mul_X {i j : Fin 4} (h : i ≠ j) :
    euclLap ((X i : MvPolynomial (Fin 4) ℝ) * X j) = 0 := by
  have hi : pderiv i ((X i : MvPolynomial (Fin 4) ℝ) * X j) = X j := by
    rw [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (Ne.symm h)]
    simp
  have hj : pderiv j ((X i : MvPolynomial (Fin 4) ℝ) * X j) = X i := by
    rw [pderiv_mul, pderiv_X_of_ne h, pderiv_X_self]
    simp
  have h0 : ∀ k : Fin 4,
      pderiv k (pderiv k ((X i : MvPolynomial (Fin 4) ℝ) * X j)) = 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      rw [hi, pderiv_X_of_ne (Ne.symm h)]
    · by_cases hkj : k = j
      · subst hkj
        rw [hj, pderiv_X_of_ne h]
      · have e : pderiv k ((X i : MvPolynomial (Fin 4) ℝ) * X j) = 0 := by
          rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hki), pderiv_X_of_ne (Ne.symm hkj)]
          simp
        rw [e, map_zero]
  unfold euclLap
  exact Finset.sum_eq_zero (fun k _ => h0 k)

/-- 固有方程式:Δ_{S³}ξ₃ = −3ξ₃. -/
theorem sphLap_axisym_v :
    sphLap (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = -3 • X 3 :=
  sphLap_eigen_one (isHomogeneous_X _ _) (euclLap_X _)

/-- 固有方程式:Δ_{S³}(ξ₃²−ξ₀²) = −8(ξ₃²−ξ₀²). -/
theorem sphLap_axisym_quad :
    sphLap ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 - (X (0 : Fin 4)) ^ 2)
      = -8 • ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 - (X (0 : Fin 4)) ^ 2) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _)
  · rw [euclLap_sub, euclLap_X_pow_two, euclLap_X_pow_two, sub_self]

/-- 固有方程式:Δ_{S³}(ξ₀ξ₃) = −8ξ₀ξ₃. -/
theorem sphLap_axisym_uv :
    sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4))
      = -8 • ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4)) := by
  apply sphLap_eigen_two
  · exact (isHomogeneous_X _ 0).mul (isHomogeneous_X _ 3)
  · exact euclLap_X_mul_X (by decide : (0 : Fin 4) ≠ 3)

/-! ### 評価形での同一視 -/

/-- ξ₃ = sin χ cos θ の点で、sphLap ξ₃ の値は軸対称表示の値に等しい. -/
theorem sphLap_axisym_v_eval_eq_coordLapAxisym (ξ : Fin 4 → ℝ) (χ θ : ℝ)
    (hξ3 : ξ 3 = Real.sin χ * Real.cos θ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap (X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ))
      = coordLapAxisym (fun χ θ => Real.sin χ * Real.cos θ) χ θ := by
  rw [sphLap_eval_of_harmonic (isHomogeneous_X _ _) (euclLap_X 3) ξ]
  simp only [MvPolynomial.eval_X]
  rw [hξ3, coordLapAxisym_v χ θ hsin hsinθ]
  norm_num

/-- ξ₀ = cos χ、ξ₃ = sin χ cos θ の点で、sphLap (ξ₃²−ξ₀²) の値は軸対称表示の値に等しい. -/
theorem sphLap_axisym_quad_eval_eq_coordLapAxisym (ξ : Fin 4 → ℝ) (χ θ : ℝ)
    (hξ0 : ξ 0 = Real.cos χ) (hξ3 : ξ 3 = Real.sin χ * Real.cos θ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 - (X (0 : Fin 4)) ^ 2))
      = coordLapAxisym (fun χ θ => (Real.sin χ * Real.cos θ) ^ 2 - (Real.cos χ) ^ 2)
        χ θ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X_pow _ _).sub (isHomogeneous_X_pow _ _))
    (by rw [euclLap_sub, euclLap_X_pow_two, euclLap_X_pow_two, sub_self]) ξ]
  simp only [map_sub, map_pow, MvPolynomial.eval_X]
  rw [hξ0, hξ3, coordLapAxisym_v_sq_sub_u_sq χ θ hsin hsinθ]
  norm_num

/-- ξ₀ = cos χ、ξ₃ = sin χ cos θ の点で、sphLap (ξ₀ξ₃) の値は軸対称表示の値に等しい. -/
theorem sphLap_axisym_uv_eval_eq_coordLapAxisym (ξ : Fin 4 → ℝ) (χ θ : ℝ)
    (hξ0 : ξ 0 = Real.cos χ) (hξ3 : ξ 3 = Real.sin χ * Real.cos θ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) * X (3 : Fin 4)))
      = coordLapAxisym (fun χ θ => Real.cos χ * (Real.sin χ * Real.cos θ)) χ θ := by
  rw [sphLap_eval_of_harmonic
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
    (euclLap_X_mul_X (by decide : (0 : Fin 4) ≠ 3)) ξ]
  simp only [map_mul, MvPolynomial.eval_X]
  rw [hξ0, hξ3, coordLapAxisym_u_mul_v χ θ hsin hsinθ]
  norm_num

end CFT.Q3
