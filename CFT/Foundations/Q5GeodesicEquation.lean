/-
  Q5 第3段: CP¹ の Fubini–Study 測地線方程式 (子午線)
  (2026-11-24、qg-propositions-25min 23:56 の回)

  命題帳 Q5 の残り(第1段 Q5BornRule.lean、第2段 Q5FSDistanceMetric.lean
  の後)のうち、「一般の測地線方程式」を CP¹ の範囲で1段進める。
  アフィン座標 z での FS 計量係数は fsCoeff z = 1/(1+|z|²)²
  (CFT.Foundations.Q4FubiniStudy に既存)。

  ## 主結果
  - `geoResC_meridian`: 複素形の測地線方程式
    z'' − 2 z̄ (z')²/(1+|z|²) = 0 を、子午線
    z(t) = tan(t/2)·e^{iφ} (φ は定数)がみたす。
    証明の核は1次元 ODE u'' − 2u(u')²/(1+u²) = 0
    (u = tan(t/2)、u' = (1+u²)/2、u'' = u(1+u²)/2)。
  - `geodesic_equation_real_meridian`: 実座標 (x, y) 形の測地線方程式
    (共形計量の Christoffel 記号 Γ^x_xx = −2x/(1+r²) 等による表示)
    を子午線がみたす。複素残差の実部・虚部はちょうどこの2式。
  - `meridianC_fs_speed` / `meridianC_fs_length`: 子午線に沿う FS 速度は
    定数 1/2、北極からの FS 弧長は θ/2。
  - `meridian_arc_eq_fsDist_north_pole`: 弧長 θ/2 は北極からの FS 距離
    (CFT.Q5.fsDist、Bloch 状態経由)と一致。すなわち子午線は FS 距離を
    実現する測地線。

  ## 検証
  - 子午線の微分公式・ODE 核・実座標方程式・複素残差・FS 速度は
    sympy で照合済み(すべて 0。/tmp/q5_3_sympy.py)。
  - 証明中の注意: `star_mul` は反準同型で因子の順序が逆になる。
    `HasDerivAt.ofReal_comp` で実関数の微分を ℂ 値に持ち上げる。
    `deriv (meridianC φ)` と明示関数の一致は cos(t/2) ≠ 0 の
    近傍でのみ言える(特異点 t = π では meridian 自体が微分不能)
    ため、2階微分は eventuallyEq 経由で取る。

  ## 残り
  - 一般の CPⁿ (n ≥ 2): 測地線方程式の n 次元版は未着手。
  - 測地距離の経路長 (inf) としての定式化と同一視。
  - Gleason の定理 (dim ≥ 3) は OPEN のまま。
-/
import CFT.Foundations.Q4BlochSphere
import CFT.Foundations.Q5FSDistanceMetric

namespace CFT.Q5

/-! ### Q5-3a 半角 tan の微分計算 -/

/-- 子午線の1階導関数の明示形 (1 + tan²(t/2))/2 -/
noncomputable def uDeriv (t : ℝ) : ℝ := (1 + CFT.Q4.meridian t ^ 2) / 2

/-- 子午線の2階導関数の明示形 tan(t/2)·(1 + tan²(t/2))/2 -/
noncomputable def uSecond (t : ℝ) : ℝ :=
  CFT.Q4.meridian t * (1 + CFT.Q4.meridian t ^ 2) / 2

/-- deriv meridian t = (1 + tan²(t/2))/2 -/
theorem meridian_deriv_formula {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    deriv CFT.Q4.meridian t = (1 + CFT.Q4.meridian t ^ 2) / 2 := by
  have hc : Real.cos (t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [CFT.Q4.meridian_deriv ht, CFT.Q4.meridian_one_add_sq ht]
  field_simp
  ring

/-- uDeriv t は deriv meridian t そのもの -/
theorem uDeriv_eq_deriv {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    uDeriv t = deriv CFT.Q4.meridian t :=
  (meridian_deriv_formula ht).symm

/-- 子午線の導関数は正 -/
theorem meridian_deriv_pos {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    0 < deriv CFT.Q4.meridian t := by
  rw [meridian_deriv_formula ht]
  positivity

/-- uDeriv t > 0 -/
theorem uDeriv_pos {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) : 0 < uDeriv t := by
  rw [uDeriv_eq_deriv ht]
  exact meridian_deriv_pos ht

/-- uDeriv の微分は uSecond (u' = (1+u²)/2 の微分は u·(1+u²)/2) -/
theorem uDeriv_hasDerivAt {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    HasDerivAt uDeriv (uSecond t) t := by
  have hc : Real.cos (t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have htan := CFT.Q4.meridian_hasDerivAt ht
  have hsq : HasDerivAt (fun s : ℝ => CFT.Q4.meridian s ^ 2)
      (2 * CFT.Q4.meridian t * (1 / (2 * Real.cos (t / 2) ^ 2))) t := by
    have h2 := htan.mul htan
    have hfun : (fun y : ℝ => CFT.Q4.meridian y * CFT.Q4.meridian y)
        = (fun y : ℝ => CFT.Q4.meridian y ^ 2) := funext fun y => (pow_two _).symm
    rw [hfun] at h2
    convert h2 using 1
    ring
  have h4 := (hsq.const_add (1 : ℝ)).div_const (2 : ℝ)
  have hval : 2 * CFT.Q4.meridian t * (1 / (2 * Real.cos (t / 2) ^ 2)) / 2
      = uSecond t := by
    show 2 * CFT.Q4.meridian t * (1 / (2 * Real.cos (t / 2) ^ 2)) / 2
        = CFT.Q4.meridian t * (1 + CFT.Q4.meridian t ^ 2) / 2
    rw [CFT.Q4.meridian_one_add_sq ht]
    field_simp
    ring
  rw [hval] at h4
  exact h4

/-- 子午線の ODE 核: u''·(1+u²) = 2u·(u')² -/
theorem meridian_ode {t : ℝ} :
    uSecond t * (1 + CFT.Q4.meridian t ^ 2)
      = 2 * CFT.Q4.meridian t * uDeriv t ^ 2 := by
  show CFT.Q4.meridian t * (1 + CFT.Q4.meridian t ^ 2) / 2
        * (1 + CFT.Q4.meridian t ^ 2)
      = 2 * CFT.Q4.meridian t * ((1 + CFT.Q4.meridian t ^ 2) / 2) ^ 2
  ring

/-! ### Q5-3b 実座標 (x, y) 形の測地線方程式 -/

/-- 共形計量 λ²(dx²+dy²)、λ = 1/(1+r²) の Christoffel 記号 -/
noncomputable def gammaXxx (x y : ℝ) : ℝ := -2 * x / (1 + x ^ 2 + y ^ 2)

noncomputable def gammaXxy (x y : ℝ) : ℝ := -2 * y / (1 + x ^ 2 + y ^ 2)

noncomputable def gammaXyy (x y : ℝ) : ℝ := 2 * x / (1 + x ^ 2 + y ^ 2)

noncomputable def gammaYyy (x y : ℝ) : ℝ := -2 * y / (1 + x ^ 2 + y ^ 2)

noncomputable def gammaYxy (x y : ℝ) : ℝ := -2 * x / (1 + x ^ 2 + y ^ 2)

noncomputable def gammaYxx (x y : ℝ) : ℝ := 2 * y / (1 + x ^ 2 + y ^ 2)

/-- x 成分の測地線残差: x'' + Γ^x_xx (x')² + 2Γ^x_xy x'y' + Γ^x_yy (y')² -/
noncomputable def geoResX (x y vx vy ax ay : ℝ) : ℝ :=
  ax + gammaXxx x y * vx ^ 2 + 2 * gammaXxy x y * vx * vy + gammaXyy x y * vy ^ 2

/-- y 成分の測地線残差: y'' + Γ^y_xx (x')² + 2Γ^y_xy x'y' + Γ^y_yy (y')² -/
noncomputable def geoResY (x y vx vy ax ay : ℝ) : ℝ :=
  ay + gammaYxx x y * vx ^ 2 + 2 * gammaYxy x y * vx * vy + gammaYyy x y * vy ^ 2

/-- geoResX の展開形 (sympy 照合済み) -/
theorem geoResX_expand (x y vx vy ax ay : ℝ) :
    geoResX x y vx vy ax ay
      = ax - 2 * x / (1 + x ^ 2 + y ^ 2) * vx ^ 2
        - 4 * y / (1 + x ^ 2 + y ^ 2) * vx * vy
        + 2 * x / (1 + x ^ 2 + y ^ 2) * vy ^ 2 := by
  simp only [geoResX, gammaXxx, gammaXxy, gammaXyy]
  ring

/-- geoResY の展開形 (sympy 照合済み) -/
theorem geoResY_expand (x y vx vy ax ay : ℝ) :
    geoResY x y vx vy ax ay
      = ay - 2 * y / (1 + x ^ 2 + y ^ 2) * vy ^ 2
        - 4 * x / (1 + x ^ 2 + y ^ 2) * vx * vy
        + 2 * y / (1 + x ^ 2 + y ^ 2) * vx ^ 2 := by
  simp only [geoResY, gammaYxx, gammaYxy, gammaYyy]
  ring

/-- ODE 核 u''·(1+u²) = 2u·(u')² をみたす曲線は x 成分の測地線方程式をみたす -/
theorem geoResX_of_ode {u up upp : ℝ}
    (h : upp * (1 + u ^ 2) = 2 * u * up ^ 2) (φ : ℝ) :
    geoResX (u * Real.cos φ) (u * Real.sin φ) (up * Real.cos φ) (up * Real.sin φ)
      (upp * Real.cos φ) (upp * Real.sin φ) = 0 := by
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by
    have hsq := sq_nonneg u
    linarith
  have h1' : (1 : ℝ) + u ^ 2 ≠ 0 := ne_of_gt h1
  have hden : 1 + (u * Real.cos φ) ^ 2 + (u * Real.sin φ) ^ 2 = 1 + u ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq φ
    have h2 : (u * Real.cos φ) ^ 2 + (u * Real.sin φ) ^ 2 = u ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hcs, mul_one]
    linarith
  rw [geoResX_expand, hden]
  field_simp
  linear_combination (Real.cos φ) * h
    - (2 * u * up ^ 2 * Real.cos φ) * (Real.cos_sq_add_sin_sq φ)

/-- ODE 核をみたす曲線は y 成分の測地線方程式をみたす -/
theorem geoResY_of_ode {u up upp : ℝ}
    (h : upp * (1 + u ^ 2) = 2 * u * up ^ 2) (φ : ℝ) :
    geoResY (u * Real.cos φ) (u * Real.sin φ) (up * Real.cos φ) (up * Real.sin φ)
      (upp * Real.cos φ) (upp * Real.sin φ) = 0 := by
  have h1 : (0 : ℝ) < 1 + u ^ 2 := by
    have hsq := sq_nonneg u
    linarith
  have h1' : (1 : ℝ) + u ^ 2 ≠ 0 := ne_of_gt h1
  have hden : 1 + (u * Real.cos φ) ^ 2 + (u * Real.sin φ) ^ 2 = 1 + u ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq φ
    have h2 : (u * Real.cos φ) ^ 2 + (u * Real.sin φ) ^ 2 = u ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hcs, mul_one]
    linarith
  rw [geoResY_expand, hden]
  field_simp
  linear_combination (Real.sin φ) * h
    - (2 * u * up ^ 2 * Real.sin φ) * (Real.cos_sq_add_sin_sq φ)

/-- 子午線は x 成分の測地線方程式をみたす -/
theorem geoResX_meridian {t φ : ℝ} :
    geoResX (CFT.Q4.meridian t * Real.cos φ) (CFT.Q4.meridian t * Real.sin φ)
      (uDeriv t * Real.cos φ) (uDeriv t * Real.sin φ)
      (uSecond t * Real.cos φ) (uSecond t * Real.sin φ) = 0 :=
  geoResX_of_ode meridian_ode φ

/-- 子午線は y 成分の測地線方程式をみたす -/
theorem geoResY_meridian {t φ : ℝ} :
    geoResY (CFT.Q4.meridian t * Real.cos φ) (CFT.Q4.meridian t * Real.sin φ)
      (uDeriv t * Real.cos φ) (uDeriv t * Real.sin φ)
      (uSecond t * Real.cos φ) (uSecond t * Real.sin φ) = 0 :=
  geoResY_of_ode meridian_ode φ

/-- 子午線は実座標の測地線方程式 (両成分) をみたす -/
theorem geodesic_equation_real_meridian {t φ : ℝ} :
    geoResX (CFT.Q4.meridian t * Real.cos φ) (CFT.Q4.meridian t * Real.sin φ)
        (uDeriv t * Real.cos φ) (uDeriv t * Real.sin φ)
        (uSecond t * Real.cos φ) (uSecond t * Real.sin φ) = 0
      ∧ geoResY (CFT.Q4.meridian t * Real.cos φ) (CFT.Q4.meridian t * Real.sin φ)
        (uDeriv t * Real.cos φ) (uDeriv t * Real.sin φ)
        (uSecond t * Real.cos φ) (uSecond t * Real.sin φ) = 0 :=
  ⟨geoResX_meridian, geoResY_meridian⟩

/-! ### Q5-3c 複素形の測地線方程式 -/

/-- 複素子午線 z(t) = tan(t/2)·e^{iφ} -/
noncomputable def meridianC (φ t : ℝ) : ℂ :=
  ↑(CFT.Q4.meridian t) * Complex.exp (↑φ * Complex.I)

/-- φ = 0 の子午線は実数値 tan(t/2) -/
theorem meridianC_zero_phi (t : ℝ) : meridianC 0 t = ↑(CFT.Q4.meridian t) := by
  simp [meridianC]

/-- 複素子午線の実部は u·cos φ -/
theorem meridianC_re (φ t : ℝ) :
    (meridianC φ t).re = CFT.Q4.meridian t * Real.cos φ := by
  simp only [meridianC, Complex.exp_mul_I, Complex.mul_re, Complex.add_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- 複素子午線の虚部は u·sin φ -/
theorem meridianC_im (φ t : ℝ) :
    (meridianC φ t).im = CFT.Q4.meridian t * Real.sin φ := by
  simp only [meridianC, Complex.exp_mul_I, Complex.mul_im, Complex.add_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- |z(t)|² = tan²(t/2) -/
theorem meridianC_normSq (φ t : ℝ) :
    Complex.normSq (meridianC φ t) = CFT.Q4.meridian t ^ 2 := by
  rw [meridianC, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_abs, Complex.abs_exp_ofReal_mul_I]
  ring

/-- 子午線の共役は z̄ = u·e^{-iφ} -/
theorem meridianC_star (φ t : ℝ) :
    star (meridianC φ t)
      = ↑(CFT.Q4.meridian t) * Complex.exp (↑(-φ) * Complex.I) := by
  rw [meridianC, star_mul, CFT.Q4.star_exp_ofReal_mul_I, CFT.Q4.star_ofReal']
  ring

/-- 複素形の測地線残差: z'' − 2 z̄ (z')²/(1+|z|²) -/
noncomputable def geoResC (z dz ddz : ℂ) : ℂ :=
  ddz - 2 * star z * dz ^ 2 / ((1 + Complex.normSq z : ℝ) : ℂ)

/-- 子午線は複素形の測地線方程式をみたす (主定理) -/
theorem geoResC_meridian {t φ : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    geoResC (meridianC φ t)
      (↑(uDeriv t) * Complex.exp (↑φ * Complex.I))
      (↑(uSecond t) * Complex.exp (↑φ * Complex.I)) = 0 := by
  have hE : Complex.exp (↑(-φ) * Complex.I) * Complex.exp (↑φ * Complex.I) ^ 2
      = Complex.exp (↑φ * Complex.I) := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hreal : (2 : ℝ) * CFT.Q4.meridian t * uDeriv t ^ 2
      = uSecond t * (1 + CFT.Q4.meridian t ^ 2) := meridian_ode.symm
  have hden : ((1 + Complex.normSq (meridianC φ t) : ℝ) : ℂ) ≠ 0 := by
    rw [meridianC_normSq]
    have hpos : (0 : ℝ) < 1 + CFT.Q4.meridian t ^ 2 := by
      have hsq := sq_nonneg (CFT.Q4.meridian t)
      linarith
    exact_mod_cast ne_of_gt hpos
  have hC : (↑(uSecond t) : ℂ) * ((1 + CFT.Q4.meridian t ^ 2 : ℝ) : ℂ)
      = 2 * ↑(CFT.Q4.meridian t) * ↑(uDeriv t) ^ 2 := by
    exact_mod_cast hreal.symm
  simp only [geoResC, sub_eq_zero, eq_div_iff hden]
  rw [meridianC_star, meridianC_normSq, mul_pow]
  linear_combination (Complex.exp (↑φ * Complex.I)) * hC
    - (2 * ↑(CFT.Q4.meridian t) * ↑(uDeriv t) ^ 2) * hE

/-- φ = 0 の子午線 (実数値) も複素形の測地線方程式をみたす -/
theorem geoResC_meridian_zero_phi {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    geoResC (↑(CFT.Q4.meridian t)) (↑(uDeriv t)) (↑(uSecond t)) = 0 := by
  have h := geoResC_meridian (t := t) (φ := 0) ht
  rw [meridianC_zero_phi] at h
  simpa using h

/-! ### Q5-3d 子午線の微分 (HasDerivAt) -/

/-- 複素子午線の1階微分 -/
theorem meridianC_hasDerivAt {t φ : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (meridianC φ)
      (↑(deriv CFT.Q4.meridian t) * Complex.exp (↑φ * Complex.I)) t := by
  have h1 := (CFT.Q4.meridian_hasDerivAt ht).ofReal_comp
  rw [← CFT.Q4.meridian_deriv ht] at h1
  exact h1.mul_const _

/-- 複素子午線の導関数の値 -/
theorem meridianC_deriv {t φ : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    deriv (meridianC φ) t
      = ↑(uDeriv t) * Complex.exp (↑φ * Complex.I) := by
  rw [(meridianC_hasDerivAt ht).deriv, uDeriv_eq_deriv ht]

/-- 明示関数としての2階微分 (uDeriv の HasDerivAt を ℂ 値に持ち上げたもの) -/
theorem meridianC_second_deriv_fun {t φ : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (fun s => ↑(uDeriv s) * Complex.exp (↑φ * Complex.I))
      (↑(uSecond t) * Complex.exp (↑φ * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((uDeriv s : ℝ) : ℂ)) (↑(uSecond t)) t :=
    (uDeriv_hasDerivAt ht).ofReal_comp
  exact h1.mul_const _

/-- 複素子午線の2階微分 (deriv (meridianC φ) の HasDerivAt)。
    cos(s/2) ≠ 0 の近傍でのみ明示関数と一致するため eventuallyEq 経由 -/
theorem meridianC_second_hasDerivAt {t φ : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    HasDerivAt (deriv (meridianC φ))
      (↑(uSecond t) * Complex.exp (↑φ * Complex.I)) t := by
  apply (meridianC_second_deriv_fun ht).congr_of_eventuallyEq
  have hopen : IsOpen {s : ℝ | Real.cos (s / 2) ≠ 0} := by
    have hcont : Continuous fun s : ℝ => Real.cos (s / 2) := by fun_prop
    have h := hcont.isOpen_preimage {0}ᶜ isOpen_compl_singleton
    exact h
  filter_upwards [hopen.mem_nhds ht] with s hs
  exact meridianC_deriv hs

/-! ### Q5-3e FS 速度の一定性と北極からの弧長 -/

/-- 複素子午線での fsCoeff は実子午線でのものと等しい -/
theorem meridianC_fsCoeff (φ t : ℝ) :
    CFT.Q4.fsCoeff (meridianC φ t)
      = CFT.Q4.fsCoeff (↑(CFT.Q4.meridian t)) := by
  simp only [CFT.Q4.fsCoeff, meridianC_normSq, Complex.normSq_ofReal]
  ring

/-- 複素子午線に沿う FS 速度は定数 1/2 -/
theorem meridianC_fs_speed {t φ : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    Real.sqrt (CFT.Q4.fsCoeff (meridianC φ t))
      * Complex.abs (deriv (meridianC φ) t) = 1 / 2 := by
  rw [meridianC_fsCoeff, meridianC_deriv ht, map_mul Complex.abs, Complex.abs_ofReal,
    Complex.abs_exp_ofReal_mul_I, mul_one, abs_of_pos (uDeriv_pos ht),
    uDeriv_eq_deriv ht, ← abs_of_pos (meridian_deriv_pos ht)]
  exact CFT.Q4.meridian_fs_speed ht

/-- 北極からの複素子午線の FS 弧長は θ/2 -/
theorem meridianC_fs_length {θ φ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∫ t in (0)..θ,
        Real.sqrt (CFT.Q4.fsCoeff (meridianC φ t))
          * Complex.abs (deriv (meridianC φ) t) = θ / 2 := by
  have hcong : Set.EqOn
      (fun t => Real.sqrt (CFT.Q4.fsCoeff (meridianC φ t))
        * Complex.abs (deriv (meridianC φ) t))
      (fun _ => (1 : ℝ) / 2) (Set.uIcc 0 θ) := by
    intro t ht
    apply meridianC_fs_speed
    have htmem : t ∈ Set.Ioo (-Real.pi) Real.pi := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor
        · have hpi := Real.pi_pos
          linarith
        · linarith [hθ.2]
      · constructor
        · linarith [hθ.1]
        · have hpi := Real.pi_pos
          linarith
    have ht2 : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [htmem.1, htmem.2, Real.pi_pos]
    exact ne_of_gt (Real.cos_pos_of_mem_Ioo ht2)
  rw [intervalIntegral.integral_congr hcong, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  ring

/-- 子午線の弧長 θ/2 は北極からの FS 距離と一致 (子午線は測地線) -/
theorem meridian_arc_eq_fsDist_north_pole {θ φ₁ φ₂ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ < Real.pi) :
    ∫ t in (0)..θ,
        Real.sqrt (CFT.Q4.fsCoeff (meridianC φ₂ t))
          * Complex.abs (deriv (meridianC φ₂) t)
      = fsDist (CFT.Q4.blochState 0 φ₁) (CFT.Q4.blochState θ φ₂) := by
  rw [meridianC_fs_length ⟨by linarith [Real.pi_pos], hθπ⟩,
    CFT.Q4.bloch_fsDist_north_pole hθ0 (le_of_lt hθπ)]

end CFT.Q5
