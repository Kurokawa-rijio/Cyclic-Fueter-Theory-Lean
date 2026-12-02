/-
Q3:水素原子 ― Fock の立体射影、第10段(超球座標での Δ_{S³} の軸対称表示と
ambient 表示の同一視、次数 3 の例)

命題帳 Q3 の残りだった「一般の関数に対する超球座標表示と ambient 表示の
同一視」のうち、軸対称の場合を次数 3 の例 ξ₃³−3ξ₀²ξ₃ (固有値 −15) まで
進める。第9段で次数 ≤ 2 まで閉じた軸対称表示
  Δ_{S³} g = g_{χχ} + 2 cot χ · g_χ + (1/sin²χ)(g_{θθ} + cot θ · g_θ)
(以下 `coordLapAxisym`) について、g(χ, θ) = v³ − 3u²v
(u = cos χ、v = sin χ cos θ) が固有値 −15 の固有関数であることを示し、
ambient 側の調和多項式 X₃³ − 3X₀²X₃ の固有方程式 (sphLap = −15 • f) と
評価形で結ぶ。

* φ にも依存する一般の関数に対する超球座標表示と ambient 表示の同一視、
  一般の滑らかな f に対する橋 (Clairaut が要る)、多様体レベルの
  Laplace–Beltrami の定義そのものからの導出、量子 LRL A' から古典 LRL A
  への対称化極限は引き続き残る。
* 具体例:ξ₃³−3ξ₀²ξ₃ (固有値 −15)。固有値は第2段の s3LapEigen
  (k ↦ −k(k+2)) と一致する。
* sympy による照合(2026-11-25):上の恒等式すべてと、線形結合の係数
  (`/tmp/q3_10_final.py`) を確認済み。
-/
import CFT.Quantum.Q3SphericalLaplacianAxisym

namespace CFT.Q3

open MvPolynomial Finset

/-! ### 第4例:ξ₃³−3ξ₀²ξ₃ の微分 -/

/-- v³ − 3u²v の χ 微分. -/
theorem deriv_g4_chi (χ θ : ℝ) :
    deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 3
        - 3 * (Real.cos χ') ^ 2 * (Real.sin χ' * Real.cos θ)) χ
      = 3 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ ^ 3)
        + 6 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ)
        - 3 * (Real.cos χ ^ 3 * Real.cos θ) := by
  have h1 : deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 3) χ
      = 3 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ ^ 3) := by
    rw [deriv_pow'' 3 (by fun_prop), deriv_v_chi χ θ]
    ring
  have h2 : deriv (fun χ' => 3 * (Real.cos χ') ^ 2 * (Real.sin χ' * Real.cos θ)) χ
      = -6 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ)
        + 3 * (Real.cos χ ^ 3 * Real.cos θ) := by
    rw [deriv_mul (by fun_prop) (by fun_prop),
      deriv_const_mul 3 (by fun_prop), deriv_pow'' 2 (by fun_prop),
      deriv_v_chi χ θ, deriv_u_chi χ]
    ring
  rw [deriv_sub (by fun_prop) (by fun_prop), h1, h2]
  ring

/-- v³ − 3u²v の χ 2 階微分. -/
theorem deriv_deriv_g4_chi (χ θ : ℝ) :
    deriv (deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 3
        - 3 * (Real.cos χ') ^ 2 * (Real.sin χ' * Real.cos θ))) χ
      = 6 * (Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3)
        - 3 * (Real.sin χ ^ 3 * Real.cos θ ^ 3)
        + 12 * (Real.sin χ * Real.cos χ ^ 2 * Real.cos θ)
        - 6 * (Real.sin χ ^ 3 * Real.cos θ)
        + 9 * (Real.cos χ ^ 2 * Real.sin χ * Real.cos θ) := by
  have hfun : deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 3
        - 3 * (Real.cos χ') ^ 2 * (Real.sin χ' * Real.cos θ))
      = fun χ' => 3 * (Real.sin χ' ^ 2 * Real.cos χ' * Real.cos θ ^ 3)
        + 6 * (Real.sin χ' ^ 2 * Real.cos χ' * Real.cos θ)
        - 3 * (Real.cos χ' ^ 3 * Real.cos θ) := by
    funext t
    show deriv (fun χ' => (Real.sin χ' * Real.cos θ) ^ 3
        - 3 * (Real.cos χ') ^ 2 * (Real.sin χ' * Real.cos θ)) t
        = 3 * (Real.sin t ^ 2 * Real.cos t * Real.cos θ ^ 3)
          + 6 * (Real.sin t ^ 2 * Real.cos t * Real.cos θ)
          - 3 * (Real.cos t ^ 3 * Real.cos θ)
    exact deriv_g4_chi t θ
  rw [hfun, deriv_sub (by fun_prop) (by fun_prop), deriv_add (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun χ' => 3 * (Real.sin χ' ^ 2 * Real.cos χ' * Real.cos θ ^ 3)) χ
      = 6 * (Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3)
        - 3 * (Real.sin χ ^ 3 * Real.cos θ ^ 3) := by
    rw [deriv_const_mul 3 (by fun_prop), deriv_mul (by fun_prop) (by fun_prop),
      deriv_mul (by fun_prop) (by fun_prop), deriv_pow'' 2 (by fun_prop)]
    have hs : deriv (fun χ' => Real.sin χ') χ = Real.cos χ :=
      (Real.hasDerivAt_sin χ).deriv
    have hc : deriv (fun χ' => Real.cos χ') χ = -Real.sin χ :=
      (Real.hasDerivAt_cos χ).deriv
    rw [hs, hc]
    have hd : deriv (fun _ : ℝ => Real.cos θ ^ 3) χ = 0 := deriv_const _ _
    rw [hd]
    ring
  have hd2 : deriv (fun χ' => 6 * (Real.sin χ' ^ 2 * Real.cos χ' * Real.cos θ)) χ
      = 12 * (Real.sin χ * Real.cos χ ^ 2 * Real.cos θ)
        - 6 * (Real.sin χ ^ 3 * Real.cos θ) := by
    rw [deriv_const_mul 6 (by fun_prop), deriv_mul (by fun_prop) (by fun_prop),
      deriv_mul (by fun_prop) (by fun_prop), deriv_pow'' 2 (by fun_prop)]
    have hs : deriv (fun χ' => Real.sin χ') χ = Real.cos χ :=
      (Real.hasDerivAt_sin χ).deriv
    have hc : deriv (fun χ' => Real.cos χ') χ = -Real.sin χ :=
      (Real.hasDerivAt_cos χ).deriv
    rw [hs, hc]
    have hd : deriv (fun _ : ℝ => Real.cos θ) χ = 0 := deriv_const _ _
    rw [hd]
    ring
  have hd3 : deriv (fun χ' => 3 * (Real.cos χ' ^ 3 * Real.cos θ)) χ
      = -9 * (Real.cos χ ^ 2 * Real.sin χ * Real.cos θ) := by
    rw [deriv_const_mul 3 (by fun_prop), deriv_mul (by fun_prop) (by fun_prop),
      deriv_pow'' 3 (by fun_prop)]
    have hc : deriv (fun χ' => Real.cos χ') χ = -Real.sin χ :=
      (Real.hasDerivAt_cos χ).deriv
    rw [hc]
    have hd : deriv (fun _ : ℝ => Real.cos θ) χ = 0 := deriv_const _ _
    rw [hd]
    ring
  rw [hd1, hd2, hd3]
  ring

/-- v³ − 3u²v の θ 微分. -/
theorem deriv_g4_theta (χ θ : ℝ) :
    deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ')) θ
      = (-3 * Real.sin χ ^ 3) * (Real.cos θ ^ 2 * Real.sin θ)
        + (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.sin θ := by
  have h1 : deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 3) θ
      = -3 * (Real.sin χ ^ 3 * Real.cos θ ^ 2 * Real.sin θ) := by
    rw [deriv_pow'' 3 (by fun_prop), deriv_v_theta χ θ]
    ring
  have h2 : deriv (fun θ' => 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ')) θ
      = -3 * (Real.cos χ ^ 2 * Real.sin χ * Real.sin θ) := by
    rw [deriv_const_mul (3 * Real.cos χ ^ 2) (by fun_prop), deriv_v_theta χ θ]
    ring
  rw [deriv_sub (by fun_prop) (by fun_prop), h1, h2]
  ring

/-- v³ − 3u²v の θ 2 階微分. -/
theorem deriv_deriv_g4_theta (χ θ : ℝ) :
    deriv (deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ'))) θ
      = 6 * (Real.sin χ ^ 3 * Real.cos θ * Real.sin θ ^ 2)
        - 3 * (Real.sin χ ^ 3 * Real.cos θ ^ 3)
        + 3 * (Real.cos χ ^ 2 * Real.sin χ * Real.cos θ) := by
  have hfun : deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ'))
      = fun θ' => (-3 * Real.sin χ ^ 3) * (Real.cos θ' ^ 2 * Real.sin θ')
        + (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.sin θ' := by
    funext t
    show deriv (fun θ' => (Real.sin χ * Real.cos θ') ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ')) t
        = (-3 * Real.sin χ ^ 3) * (Real.cos t ^ 2 * Real.sin t)
          + (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.sin t
    exact deriv_g4_theta χ t
  rw [hfun, deriv_add (by fun_prop) (by fun_prop)]
  have hd1 : deriv (fun θ' => (-3 * Real.sin χ ^ 3) * (Real.cos θ' ^ 2 * Real.sin θ')) θ
      = 6 * (Real.sin χ ^ 3 * Real.cos θ * Real.sin θ ^ 2)
        - 3 * (Real.sin χ ^ 3 * Real.cos θ ^ 3) := by
    rw [deriv_const_mul (-3 * Real.sin χ ^ 3) (by fun_prop),
      deriv_mul (by fun_prop) (by fun_prop), deriv_pow'' 2 (by fun_prop)]
    have hc : deriv (fun θ' => Real.cos θ') θ = -Real.sin θ :=
      (Real.hasDerivAt_cos θ).deriv
    have hs : deriv (fun θ' => Real.sin θ') θ = Real.cos θ :=
      (Real.hasDerivAt_sin θ).deriv
    rw [hc, hs]
    ring
  have hd2 : deriv (fun θ' => (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.sin θ') θ
      = (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.cos θ := by
    rw [deriv_const_mul (3 * Real.cos χ ^ 2 * Real.sin χ) (by fun_prop)]
    have hs : deriv (fun θ' => Real.sin θ') θ = Real.cos θ :=
      (Real.hasDerivAt_sin θ).deriv
    rw [hs]
  rw [hd1, hd2]
  ring

/-! ### 第4例:ξ₃³−3ξ₀²ξ₃ は固有値 −15 -/

/-- sin³χ cos³θ − 3cos²χ sin χ cos θ は固有値 −15 の固有関数. -/
theorem coordLapAxisym_v_cub_sub_u_sq_v (χ θ : ℝ) (hsin : Real.sin χ ≠ 0)
    (hsinθ : Real.sin θ ≠ 0) :
    coordLapAxisym (fun χ θ => (Real.sin χ * Real.cos θ) ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ)) χ θ
      = -15 * ((Real.sin χ * Real.cos θ) ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ)) := by
  have hχ : Real.sin χ ^ 2 + Real.cos χ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hhat : (Real.cos θ / Real.sin θ)
        * ((-3 * Real.sin χ ^ 3) * (Real.cos θ ^ 2 * Real.sin θ)
          + (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.sin θ)
      = -3 * Real.sin χ ^ 3 * Real.cos θ ^ 3
        + 3 * Real.cos χ ^ 2 * Real.sin χ * Real.cos θ := by
    field_simp
    ring
  have hinner : (6 * (Real.sin χ ^ 3 * Real.cos θ * Real.sin θ ^ 2)
        - 3 * (Real.sin χ ^ 3 * Real.cos θ ^ 3)
        + 3 * (Real.cos χ ^ 2 * Real.sin χ * Real.cos θ))
        + (Real.cos θ / Real.sin θ)
          * ((-3 * Real.sin χ ^ 3) * (Real.cos θ ^ 2 * Real.sin θ)
            + (3 * Real.cos χ ^ 2 * Real.sin χ) * Real.sin θ)
      = 6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
        * (Real.sin χ * Real.cos θ) := by
    rw [hhat]
    linear_combination (6 * Real.sin χ * Real.cos θ) * hχ
      + (-6 * Real.sin χ ^ 3 * Real.cos θ) * hθ
  have hθpiece : (1 / Real.sin χ ^ 2)
        * (6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
          * (Real.sin χ * Real.cos θ))
      = 6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
        * Real.cos θ / Real.sin χ := by
    field_simp
    ring
  have hχhat : 2 * (Real.cos χ / Real.sin χ)
        * (3 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ ^ 3)
          + 6 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ)
          - 3 * (Real.cos χ ^ 3 * Real.cos θ))
      = 6 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3
        + 12 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ
        - 6 * Real.cos χ ^ 4 * Real.cos θ / Real.sin χ := by
    field_simp
    ring
  have hχpiece : (6 * (Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3)
        - 3 * (Real.sin χ ^ 3 * Real.cos θ ^ 3)
        + 12 * (Real.sin χ * Real.cos χ ^ 2 * Real.cos θ)
        - 6 * (Real.sin χ ^ 3 * Real.cos θ)
        + 9 * (Real.cos χ ^ 2 * Real.sin χ * Real.cos θ))
        + 2 * (Real.cos χ / Real.sin χ)
          * (3 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ ^ 3)
            + 6 * (Real.sin χ ^ 2 * Real.cos χ * Real.cos θ)
            - 3 * (Real.cos χ ^ 3 * Real.cos θ))
      = 12 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3
        - 3 * Real.sin χ ^ 3 * Real.cos θ ^ 3
        + 24 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ
        - 6 * Real.sin χ ^ 3 * Real.cos θ
        + 15 * Real.cos χ ^ 2 * Real.sin χ * Real.cos θ
        - 6 * Real.cos χ ^ 2 * Real.cos θ / Real.sin χ := by
    rw [hχhat]
    field_simp
    linear_combination (-6 * Real.cos χ ^ 2 * Real.cos θ) * hχ
  have hQR : (-6 * Real.cos χ ^ 2 * Real.cos θ / Real.sin χ)
        + (6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
          * Real.cos θ / Real.sin χ)
      = 6 * Real.sin χ * Real.cos θ * (2 * Real.sin θ ^ 2 - 1) := by
    rw [← add_div]
    have hsum : -6 * Real.cos χ ^ 2 * Real.cos θ
          + 6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
            * Real.cos θ
        = Real.sin χ * (6 * Real.sin χ * Real.cos θ * (2 * Real.sin θ ^ 2 - 1)) := by
      linear_combination (-6 * Real.cos θ) * hχ
    rw [hsum]
    field_simp
  unfold coordLapAxisym
  rw [deriv_deriv_g4_chi χ θ, deriv_g4_chi χ θ, deriv_deriv_g4_theta χ θ,
    deriv_g4_theta χ θ, hinner, hθpiece, hχpiece]
  rw [show (12 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3
        - 3 * Real.sin χ ^ 3 * Real.cos θ ^ 3
        + 24 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ
        - 6 * Real.sin χ ^ 3 * Real.cos θ
        + 15 * Real.cos χ ^ 2 * Real.sin χ * Real.cos θ
        - 6 * Real.cos χ ^ 2 * Real.cos θ / Real.sin χ)
        + 6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
          * Real.cos θ / Real.sin χ
      = (12 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ ^ 3
        - 3 * Real.sin χ ^ 3 * Real.cos θ ^ 3
        + 24 * Real.sin χ * Real.cos χ ^ 2 * Real.cos θ
        - 6 * Real.sin χ ^ 3 * Real.cos θ
        + 15 * Real.cos χ ^ 2 * Real.sin χ * Real.cos θ)
        + ((-6 * Real.cos χ ^ 2 * Real.cos θ / Real.sin χ)
          + 6 * (2 * Real.sin χ ^ 2 * Real.sin θ ^ 2 - 2 * Real.sin χ ^ 2 + 1)
            * Real.cos θ / Real.sin χ) by ring, hQR]
  linear_combination (12 * Real.sin χ * Real.cos θ ^ 3 - 6 * Real.sin χ * Real.cos θ) * hχ
    + (12 * Real.sin χ * Real.cos θ) * hθ

/-! ### ambient 側:調和多項式と固有方程式 -/

/-- ξ₃³ − 3ξ₀²ξ₃ は 3 次斉次. -/
theorem axisym_cubic_homogeneous :
    ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
      - C 3 * ((X (0 : Fin 4)) ^ 2 * X (3 : Fin 4))).IsHomogeneous 3 := by
  apply IsHomogeneous.sub
  · exact isHomogeneous_X_pow _ _
  · exact ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X _ _)).C_mul 3

/-- ξ₃³ − 3ξ₀²ξ₃ は調和. -/
theorem axisym_cubic_harmonic :
    euclLap ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
      - C 3 * ((X (0 : Fin 4)) ^ 2 * X (3 : Fin 4))) = 0 := by
  rw [euclLap_sub, euclLap_X_pow_three, euclLap_C_mul]
  have h : euclLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2 * X (3 : Fin 4))
      = 2 * X (3 : Fin 4) := by
    rw [mul_comm ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2) (X (3 : Fin 4))]
    exact euclLap_X_mul_X_pow_two (by decide : (3 : Fin 4) ≠ 0)
  rw [h]
  have e3 : C 3 * (2 * X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) = 6 * X (3 : Fin 4) := by
    rw [C_three]; ring
  rw [e3, sub_self]

/-- 固有方程式:Δ_{S³}(ξ₃³−3ξ₀²ξ₃) = −15(ξ₃³−3ξ₀²ξ₃). -/
theorem sphLap_axisym_cubic :
    sphLap ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
      - C 3 * ((X (0 : Fin 4)) ^ 2 * X (3 : Fin 4)))
      = -15 • ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
        - C 3 * ((X (0 : Fin 4)) ^ 2 * X (3 : Fin 4))) :=
  sphLap_eigen_three axisym_cubic_homogeneous axisym_cubic_harmonic

/-! ### 評価形での同一視 -/

/-- ξ₀ = cos χ、ξ₃ = sin χ cos θ の点で、sphLap (ξ₃³−3ξ₀²ξ₃) の値は
    軸対称表示の値に等しい. -/
theorem sphLap_axisym_cubic_eval_eq_coordLapAxisym (ξ : Fin 4 → ℝ) (χ θ : ℝ)
    (hξ0 : ξ 0 = Real.cos χ) (hξ3 : ξ 3 = Real.sin χ * Real.cos θ)
    (hsin : Real.sin χ ≠ 0) (hsinθ : Real.sin θ ≠ 0) :
    eval ξ (sphLap ((X (3 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
      - C 3 * ((X (0 : Fin 4)) ^ 2 * X (3 : Fin 4))))
      = coordLapAxisym (fun χ θ => (Real.sin χ * Real.cos θ) ^ 3
        - 3 * (Real.cos χ) ^ 2 * (Real.sin χ * Real.cos θ)) χ θ := by
  rw [sphLap_eval_of_harmonic axisym_cubic_homogeneous axisym_cubic_harmonic ξ]
  simp only [map_sub, map_pow, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [hξ0, hξ3, coordLapAxisym_v_cub_sub_u_sq_v χ θ hsin hsinθ]
  ring

end CFT.Q3
