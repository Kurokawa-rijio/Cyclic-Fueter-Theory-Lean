/-
Q3:水素原子 ― Fock の立体射影、第8段(超球座標での Δ_{S³} の帯状表示と
ambient 表示の同一視)

命題帳 Q3 の残りだった「多様体レベルの Laplace–Beltrami の定義と
ambient 表示の同一視」のうち、帯状(χ のみ)の場合を Lean で形式化する。
超球座標 (χ, θ, φ) での S³ の計量は
  ds² = dχ² + sin²χ (dθ² + sin²θ dφ²)
で、χ のみの関数 g に対する Laplace–Beltrami は
  Δ_{S³} g = g'' + 2 cot χ · g'
(以下 `coordLapZonal`)。主結果は、g(χ) = f(cos χ) に対する橋の定理
  Δ_{S³} g = (1 − cos²χ) f''(cos χ) − 3 cos χ f'(cos χ)
(`coordLapZonal_comp`)で、右辺は ambient 表示の帯状版
(`ambientZonal`: F(x) = f(x₀) に対し sphLap F の ξ₀ での値の形)と一致する。
第3段の `sphLap` との同一視は、評価形で結ぶ:
ξ₀ = cos χ の点で、sphLap harmLin の値は coordLapZonal cos χ に等しく、
sphLap (X 0)² の値は coordLapZonal (cos²χ) に等しく、
帯状 3 次固有関数 2cos³χ − cos χ についても同様。

* 具体例:cos χ (固有値 −3)、cos²χ (非調和、2 − 8cos²χ)、
  cos²χ − 1/4 (固有値 −8)、2cos³χ − cos χ (固有値 −15)。
  固有値は第2段の s3LapEigen (k ↦ −k(k+2)) と一致する。
* sympy による照合(2026-11-25):上の恒等式すべてと、一般の橋、
  ambient 側の多項式版 (f(t) = t², t³, t⁴) を確認済み
  (`/tmp/q3_8_sympy.py`)。

残る部分(未形式化、正直に記録):(i) θ, φ にも依存する一般の関数に対する
  超球座標表示(Δ = ∂²_χ + 2cotχ ∂_χ + (1/sin²χ)(∂²_θ + cotθ ∂_θ
  + (1/sin²θ)∂²_φ))と ambient 表示の同一視。(ii) 多様体レベルの
  Laplace–Beltrami の定義そのものからの導出。(iii) 量子 LRL A' から
  古典 LRL A への対称化極限。
-/
import CFT.Quantum.Q3SphericalLaplacian

namespace CFT.Q3

open MvPolynomial Finset

/-! ### 帯状表示の定義 -/

/-- 超球座標での S³ ラプラシアンの帯状(χ のみ)表示:
    Δ_{S³} g = g'' + 2 cot χ · g'. -/
noncomputable def coordLapZonal (g : ℝ → ℝ) (χ : ℝ) : ℝ :=
  deriv (deriv g) χ + 2 * (Real.cos χ / Real.sin χ) * deriv g χ

/-- ambient 表示の帯状版:F(x) = f(x₀) に対し、sphLap F の ξ₀ = x での値の形. -/
noncomputable def ambientZonal (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) * deriv (deriv f) x - 3 * x * deriv f x

/-! ### 橋の定理(一般の f) -/

/-- 合成 f ∘ cos の 1 階微分. -/
theorem deriv_comp_cos {f : ℝ → ℝ} (hf : Differentiable ℝ f) (χ : ℝ) :
    deriv (fun χ => f (Real.cos χ)) χ
      = deriv f (Real.cos χ) * (-Real.sin χ) :=
  (hf.differentiableAt.hasDerivAt.comp χ (Real.hasDerivAt_cos χ)).deriv

/-- 合成 f ∘ cos の 2 階微分. -/
theorem deriv_deriv_comp_cos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (χ : ℝ) :
    deriv (deriv (fun χ => f (Real.cos χ))) χ
      = deriv (deriv f) (Real.cos χ) * (Real.sin χ) ^ 2
        - deriv f (Real.cos χ) * Real.cos χ := by
  have hfun : deriv (fun χ => f (Real.cos χ))
      = fun χ => deriv f (Real.cos χ) * (-Real.sin χ) := by
    funext t
    exact deriv_comp_cos hf t
  rw [hfun]
  have hA : HasDerivAt (fun χ => deriv f (Real.cos χ))
      (deriv (deriv f) (Real.cos χ) * (-Real.sin χ)) χ :=
    hf'.differentiableAt.hasDerivAt.comp χ (Real.hasDerivAt_cos χ)
  have hB : HasDerivAt (fun χ => -Real.sin χ) (-Real.cos χ) χ :=
    (Real.hasDerivAt_sin χ).neg
  have hmul := hA.mul hB
  rw [hmul.deriv]
  ring

/-- 橋の定理:帯状表示は ambient 表示の帯状版に等しい. -/
theorem coordLapZonal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (χ : ℝ) (hsin : Real.sin χ ≠ 0) :
    coordLapZonal (fun χ => f (Real.cos χ)) χ
      = (1 - Real.cos χ ^ 2) * deriv (deriv f) (Real.cos χ)
        - 3 * Real.cos χ * deriv f (Real.cos χ) := by
  unfold coordLapZonal
  rw [deriv_comp_cos hf χ, deriv_deriv_comp_cos hf hf' χ, Real.sin_sq]
  field_simp
  ring

/-- 橋の定理の ambientZonal 形. -/
theorem coordLapZonal_comp_eq_ambientZonal {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (χ : ℝ) (hsin : Real.sin χ ≠ 0) :
    coordLapZonal (fun χ => f (Real.cos χ)) χ = ambientZonal f (Real.cos χ) := by
  rw [coordLapZonal_comp hf hf' χ hsin]
  rfl

/-! ### 具体例 -/

/-- cos χ は固有値 −3 の固有関数. -/
theorem coordLapZonal_cos (χ : ℝ) (hsin : Real.sin χ ≠ 0) :
    coordLapZonal (fun χ => Real.cos χ) χ = -3 * Real.cos χ := by
  have h := coordLapZonal_comp differentiable_id'
    (by rw [deriv_id'']; exact differentiable_const 1) χ hsin
  have e1 : deriv (fun t : ℝ => t) (Real.cos χ) = 1 := congrFun deriv_id'' _
  have e2 : deriv (deriv (fun t : ℝ => t)) (Real.cos χ) = 0 := by
    rw [deriv_id'']; exact deriv_const _ _
  rw [e1, e2] at h
  have h2 : (1 - Real.cos χ ^ 2) * (0 : ℝ) - 3 * Real.cos χ * 1
      = -3 * Real.cos χ := by ring
  rw [h2] at h
  exact h

/-- cos²χ は非調和:Δ = 2 − 8cos²χ. -/
theorem coordLapZonal_cos_sq (χ : ℝ) (hsin : Real.sin χ ≠ 0) :
    coordLapZonal (fun χ => (Real.cos χ) ^ 2) χ
      = 2 - 8 * (Real.cos χ) ^ 2 := by
  have hf : Differentiable ℝ (fun t : ℝ => t ^ 2) := by fun_prop
  have hf' : Differentiable ℝ (deriv (fun t : ℝ => t ^ 2)) := by
    have hd : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
      funext t; rw [deriv_pow]; simp
    rw [hd]; fun_prop
  have h := coordLapZonal_comp hf hf' χ hsin
  have e1 : deriv (fun t : ℝ => t ^ 2) (Real.cos χ) = 2 * Real.cos χ := by
    rw [deriv_pow]; simp
  have e2 : deriv (deriv (fun t : ℝ => t ^ 2)) (Real.cos χ) = 2 := by
    have hd : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
      funext t; rw [deriv_pow]; simp
    rw [hd]
    have h3 : deriv (fun t : ℝ => 2 * t) (Real.cos χ)
        = 2 * deriv (fun t : ℝ => t) (Real.cos χ) :=
      deriv_const_mul 2 (by fun_prop)
    rw [h3, congrFun deriv_id'' (Real.cos χ)]
    simp
  rw [e1, e2] at h
  have h2 : (1 - Real.cos χ ^ 2) * 2 - 3 * Real.cos χ * (2 * Real.cos χ)
      = 2 - 8 * (Real.cos χ) ^ 2 := by ring
  rw [h2] at h
  exact h

/-- cos²χ − 1/4 は固有値 −8 の固有関数. -/
theorem coordLapZonal_cos_sq_sub_quarter (χ : ℝ) (hsin : Real.sin χ ≠ 0) :
    coordLapZonal (fun χ => (Real.cos χ) ^ 2 - 1 / 4) χ
      = -8 * ((Real.cos χ) ^ 2 - 1 / 4) := by
  have hf : Differentiable ℝ (fun t : ℝ => t ^ 2 - 1 / 4) := by fun_prop
  have hf' : Differentiable ℝ (deriv (fun t : ℝ => t ^ 2 - 1 / 4)) := by
    have hd : deriv (fun t : ℝ => t ^ 2 - 1 / 4) = fun t => 2 * t := by
      funext t
      have hsub : deriv (fun t : ℝ => t ^ 2 - 1 / 4) t
          = deriv (fun t : ℝ => t ^ 2) t
            - deriv (fun _ : ℝ => (1 : ℝ) / 4) t :=
        deriv_sub (by fun_prop) (by fun_prop)
      rw [hsub, deriv_const]
      simp [deriv_pow]
    rw [hd]; fun_prop
  have h := coordLapZonal_comp hf hf' χ hsin
  have e1 : deriv (fun t : ℝ => t ^ 2 - 1 / 4) (Real.cos χ)
      = 2 * Real.cos χ := by
    have hsub : deriv (fun t : ℝ => t ^ 2 - 1 / 4) (Real.cos χ)
        = deriv (fun t : ℝ => t ^ 2) (Real.cos χ)
          - deriv (fun _ : ℝ => (1 : ℝ) / 4) (Real.cos χ) :=
      deriv_sub (by fun_prop) (by fun_prop)
    rw [hsub, deriv_const]
    simp [deriv_pow]
  have e2 : deriv (deriv (fun t : ℝ => t ^ 2 - 1 / 4)) (Real.cos χ) = 2 := by
    have hd : deriv (fun t : ℝ => t ^ 2 - 1 / 4) = fun t => 2 * t := by
      funext t
      have hsub : deriv (fun t : ℝ => t ^ 2 - 1 / 4) t
          = deriv (fun t : ℝ => t ^ 2) t
            - deriv (fun _ : ℝ => (1 : ℝ) / 4) t :=
        deriv_sub (by fun_prop) (by fun_prop)
      rw [hsub, deriv_const]
      simp [deriv_pow]
    rw [hd]
    have h3 : deriv (fun t : ℝ => 2 * t) (Real.cos χ)
        = 2 * deriv (fun t : ℝ => t) (Real.cos χ) :=
      deriv_const_mul 2 (by fun_prop)
    rw [h3, congrFun deriv_id'' (Real.cos χ)]
    simp
  rw [e1, e2] at h
  have h2 : (1 - Real.cos χ ^ 2) * 2
        - 3 * Real.cos χ * (2 * Real.cos χ)
      = -8 * ((Real.cos χ) ^ 2 - 1 / 4) := by ring
  rw [h2] at h
  exact h

/-- 2cos³χ − cos χ は固有値 −15 の固有関数. -/
theorem coordLapZonal_two_cos_cubic_sub_cos (χ : ℝ) (hsin : Real.sin χ ≠ 0) :
    coordLapZonal (fun χ => 2 * (Real.cos χ) ^ 3 - Real.cos χ) χ
      = -15 * (2 * (Real.cos χ) ^ 3 - Real.cos χ) := by
  have hf : Differentiable ℝ (fun t : ℝ => 2 * t ^ 3 - t) := by fun_prop
  have hf' : Differentiable ℝ (deriv (fun t : ℝ => 2 * t ^ 3 - t)) := by
    have hd : deriv (fun t : ℝ => 2 * t ^ 3 - t)
        = fun t => 6 * t ^ 2 - 1 := by
      funext t
      have hsub : deriv (fun t : ℝ => 2 * t ^ 3 - t) t
          = deriv (fun t : ℝ => 2 * t ^ 3) t - deriv (fun t : ℝ => t) t :=
        deriv_sub (by fun_prop) (by fun_prop)
      rw [hsub]
      have hcm : deriv (fun t : ℝ => 2 * t ^ 3) t
          = 2 * deriv (fun t : ℝ => t ^ 3) t :=
        deriv_const_mul 2 (by fun_prop)
      rw [hcm, deriv_pow, congrFun deriv_id'' t]
      simp; ring
    rw [hd]; fun_prop
  have h := coordLapZonal_comp hf hf' χ hsin
  have e1 : deriv (fun t : ℝ => 2 * t ^ 3 - t) (Real.cos χ)
      = 6 * (Real.cos χ) ^ 2 - 1 := by
    have hsub : deriv (fun t : ℝ => 2 * t ^ 3 - t) (Real.cos χ)
        = deriv (fun t : ℝ => 2 * t ^ 3) (Real.cos χ)
          - deriv (fun t : ℝ => t) (Real.cos χ) :=
      deriv_sub (by fun_prop) (by fun_prop)
    rw [hsub]
    have hcm : deriv (fun t : ℝ => 2 * t ^ 3) (Real.cos χ)
        = 2 * deriv (fun t : ℝ => t ^ 3) (Real.cos χ) :=
      deriv_const_mul 2 (by fun_prop)
    rw [hcm, deriv_pow, congrFun deriv_id'' (Real.cos χ)]
    simp; ring
  have e2 : deriv (deriv (fun t : ℝ => 2 * t ^ 3 - t)) (Real.cos χ)
      = 12 * Real.cos χ := by
    have hd : deriv (fun t : ℝ => 2 * t ^ 3 - t)
        = fun t => 6 * t ^ 2 - 1 := by
      funext t
      have hsub : deriv (fun t : ℝ => 2 * t ^ 3 - t) t
          = deriv (fun t : ℝ => 2 * t ^ 3) t - deriv (fun t : ℝ => t) t :=
        deriv_sub (by fun_prop) (by fun_prop)
      rw [hsub]
      have hcm : deriv (fun t : ℝ => 2 * t ^ 3) t
          = 2 * deriv (fun t : ℝ => t ^ 3) t :=
        deriv_const_mul 2 (by fun_prop)
      rw [hcm, deriv_pow, congrFun deriv_id'' t]
      simp; ring
    rw [hd]
    have h2 : deriv (fun t : ℝ => 6 * t ^ 2 - 1) (Real.cos χ)
        = deriv (fun t : ℝ => 6 * t ^ 2) (Real.cos χ)
          - deriv (fun _ : ℝ => (1 : ℝ)) (Real.cos χ) :=
      deriv_sub (by fun_prop) (by fun_prop)
    rw [h2, deriv_const, sub_zero]
    have h3 : deriv (fun t : ℝ => 6 * t ^ 2) (Real.cos χ)
        = 6 * deriv (fun t : ℝ => t ^ 2) (Real.cos χ) :=
      deriv_const_mul 6 (by fun_prop)
    rw [h3, deriv_pow]
    simp; ring
  rw [e1, e2] at h
  have h2 : (1 - Real.cos χ ^ 2) * (12 * Real.cos χ)
        - 3 * Real.cos χ * (6 * (Real.cos χ) ^ 2 - 1)
      = -15 * (2 * (Real.cos χ) ^ 3 - Real.cos χ) := by ring
  rw [h2] at h
  exact h

/-! ### sphLap の線形性と帯状 3 次固有関数 -/

/-- radial1 は定数倍を保つ. -/
theorem radial1_C_mul (r : ℝ) (F : MvPolynomial (Fin 4) ℝ) :
    radial1 (C r * F) = C r * radial1 F := by
  simp only [radial1, pderiv_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- radial2 は定数倍を保つ. -/
theorem radial2_C_mul (r : ℝ) (F : MvPolynomial (Fin 4) ℝ) :
    radial2 (C r * F) = C r * radial2 F := by
  simp only [radial2, pderiv_C_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- sphLap は定数倍を保つ. -/
theorem sphLap_C_mul (r : ℝ) (F : MvPolynomial (Fin 4) ℝ) :
    sphLap (C r * F) = C r * sphLap F := by
  simp only [sphLap, euclLap_C_mul, radial1_C_mul, radial2_C_mul, nsmul_eq_mul]
  ring

/-- sphLap は差を保つ. -/
theorem sphLap_sub (F G : MvPolynomial (Fin 4) ℝ) :
    sphLap (F - G) = sphLap F - sphLap G := by
  have h1 : radial1 (F - G) = radial1 F - radial1 G := by
    simp only [radial1, map_sub, mul_sub, Finset.sum_sub_distrib]
  have h2 : radial2 (F - G) = radial2 F - radial2 G := by
    simp only [radial2, map_sub, mul_sub, Finset.sum_sub_distrib]
  simp only [sphLap, euclLap_sub, h1, h2, nsmul_eq_mul]
  ring

/-- 帯状 3 次固有関数:Δ_{S³}(2ξ₀³ − ξ₀) = −15(2ξ₀³ − ξ₀). -/
theorem sphLap_zonal_cubic :
    sphLap (C (2 : ℝ) * (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
        - X (0 : Fin 4))
      = -15 • (C (2 : ℝ) * (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
        - X (0 : Fin 4)) := by
  have h3 : sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3)
      = 6 * X 0 - 15 • (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3 := by
    rw [sphLap_eq_of_homogeneous (isHomogeneous_X_pow _ _), euclLap_X_pow_three]
  have h1 : sphLap (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ)
      = -3 • (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) := by
    rw [sphLap_eq_of_homogeneous (isHomogeneous_X _ _), euclLap_X]
    simp
  rw [sphLap_sub, sphLap_C_mul, h3, h1, C_two]
  simp only [nsmul_eq_mul, zsmul_eq_mul]
  ring

/-! ### 評価形での同一視 -/

/-- ξ₀ = cos χ の点で、sphLap ξ₀ の値は帯状表示の cos χ の値に等しい. -/
theorem sphLap_harmLin_eval_eq_coordLapZonal (ξ : Fin 4 → ℝ) (χ : ℝ)
    (hξ : ξ 0 = Real.cos χ) (hsin : Real.sin χ ≠ 0) :
    eval ξ (sphLap harmLin) = coordLapZonal (fun t => Real.cos t) χ := by
  have h1 : eval ξ (sphLap harmLin) = -3 * ξ 0 := by
    rw [sphLap_eval_of_harmonic harmLin_homogeneous harmLin_harmonic]
    simp [harmLin]
  rw [h1, hξ, coordLapZonal_cos χ hsin]

/-- ξ₀ = cos χ の点で、sphLap (ξ₀²) の値は帯状表示の cos²χ の値に等しい. -/
theorem sphLap_X0_pow_two_eval_eq_coordLapZonal (ξ : Fin 4 → ℝ) (χ : ℝ)
    (hξ : ξ 0 = Real.cos χ) (hsin : Real.sin χ ≠ 0) :
    eval ξ (sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2))
      = coordLapZonal (fun t => (Real.cos t) ^ 2) χ := by
  have h1 : eval ξ (sphLap ((X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 2))
      = 2 - 8 * (ξ 0) ^ 2 := by
    rw [sphLap_X_pow_two 0]
    simp [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
  rw [h1, hξ, coordLapZonal_cos_sq χ hsin]

/-- ξ₀ = cos χ の点で、帯状 3 次固有関数の sphLap の値は帯状表示の値に等しい. -/
theorem sphLap_zonal_cubic_eval_eq_coordLapZonal (ξ : Fin 4 → ℝ) (χ : ℝ)
    (hξ : ξ 0 = Real.cos χ) (hsin : Real.sin χ ≠ 0) :
    eval ξ (sphLap (C (2 : ℝ) * (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
        - X (0 : Fin 4)))
      = coordLapZonal (fun t => 2 * (Real.cos t) ^ 3 - Real.cos t) χ := by
  have e : eval ξ (C (2 : ℝ) * (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3
        - X (0 : Fin 4))
      = 2 * (ξ 0) ^ 3 - ξ 0 := by
    simp [map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have h1 : eval ξ (sphLap (C (2 : ℝ)
        * (X (0 : Fin 4) : MvPolynomial (Fin 4) ℝ) ^ 3 - X (0 : Fin 4)))
      = -15 * (2 * (ξ 0) ^ 3 - ξ 0) := by
    rw [sphLap_zonal_cubic, zsmul_eq_mul, map_mul, map_intCast, e]
    ring
  rw [h1, hξ, coordLapZonal_two_cos_cubic_sub_cos χ hsin]

end CFT.Q3
