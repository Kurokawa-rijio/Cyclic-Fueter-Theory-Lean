/-
  歪み積曲面（回転面）の Gauss–Bonnet 公式

  計量 ds² = dx² + r(x)² dθ²（θ ∈ [0, 2π]）を持つ曲面について、
  Gauss 曲率は K = -r''/r、面積要素は dA = r dx dθ である。
  したがって曲率密度 K dA/(dx dθ) = -r'' と r が消え、
  全曲率は基本定理により端点の傾きだけで決まる:

      ∫∫ K dA = 2π (r'(a) - r'(b)).

  ここでは密度 -r'' を曲率密度として定義する。これは r ≠ 0 の点では
  K と面積密度 r の積に一致し（`curvatureDensity_eq`）、r = 0 となる
  極でも滑らかに延びるため、閉じた回転面にもそのまま使える。

  特殊化:
    * 閉じた滑らかな回転面（両端が極 r = 0、傾き r'(a) = 1、r'(b) = -1）
      では全曲率 4π = 2πχ(S²)。
    * 円筒 r = 一定では K = 0、全曲率 0。より一般に両端の傾きが等しければ
      全曲率は 0（首の帯など）。
    * 球面 r = ℓ sin(x/ℓ) では K = 1/ℓ²、全曲率 4π、半球の帽子では 2π。
    * 双曲面 r = ℓ sinh(x/ℓ) では K = -1/ℓ²、全曲率 2π(1 - cosh(b/ℓ))。

  境界項: 円 x = 一定 の測地曲率は k_g = r'/r で、境界積分
  ∮ k_g ds = 2π r'(x)（`boundaryIntegral_eq`）。よって
    * 円板型（a が極で r'(a) = 1）: ∫∫ K dA + ∮_{x=b} k_g ds = 2π = 2πχ(円板)、
    * 円環型: ∫∫ K dA + ∮_{x=b} k_g ds - ∮_{x=a} k_g ds = 0 = 2πχ(円環)。
  一般の曲面に対する Gauss–Bonnet 定理そのものではなく、歪み積の形を
  仮定した曲面に対する公式である。K = -r''/r という同定はこの計量形に
  対する定義として置く。
-/
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Real

namespace CFT.WarpedSurface

/-- Gauss 曲率 K = -r''/r。 -/
noncomputable def gaussianCurvature (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv r) x / r x

/-- 面積密度: dA = areaDensity r x dx dθ、すなわち r(x)。 -/
def areaDensity (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  r x

/-- 曲率密度 K dA/(dx dθ) = -r''。r ≠ 0 では K と面積密度の積に一致し、
r = 0 の極でも滑らかに延びる。 -/
noncomputable def curvatureDensity (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv r) x

/-- 円 x = 一定 の測地曲率 k_g = r'/r。 -/
noncomputable def geodesicCurvature (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv r x / r x

/-- 境界積分 ∮ k_g ds（ds = r dθ）。 -/
noncomputable def boundaryIntegral (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ _θ in (0 : ℝ)..(2 * π), geodesicCurvature r x * r x

/-- r ≠ 0 の点では曲率密度は K と面積密度の積に一致する。 -/
theorem curvatureDensity_eq {r : ℝ → ℝ} {x : ℝ} (hx : r x ≠ 0) :
    curvatureDensity r x = gaussianCurvature r x * areaDensity r x := by
  unfold curvatureDensity gaussianCurvature areaDensity
  rw [div_mul_cancel₀ _ hx]

/-- 導関数を明示した形での Gauss 曲率: r' = r₁、r'' = r₂ なら K = -r₂/r。 -/
theorem gaussianCurvature_eq_of_hasDerivAt {r r₁ r₂ : ℝ → ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x) (x : ℝ) :
    gaussianCurvature r x = -r₂ x / r x := by
  have hd : deriv r = r₁ := funext fun y => (hr y).deriv
  unfold gaussianCurvature
  rw [hd, (hr₁ x).deriv]

/-- 導関数を明示した形での測地曲率: r' = r₁ なら k_g = r₁/r。 -/
theorem geodesicCurvature_eq_of_hasDerivAt {r r₁ : ℝ → ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x) (x : ℝ) :
    geodesicCurvature r x = r₁ x / r x := by
  unfold geodesicCurvature
  rw [(hr x).deriv]

/-- 円 x = 一定 の長さは 2π r(x)。 -/
theorem circle_length (r : ℝ → ℝ) (x : ℝ) :
    ∫ _θ in (0 : ℝ)..(2 * π), r x = 2 * π * r x := by
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- 帯 a ≤ x ≤ b の面積は 2π ∫ₐᵇ r dx。 -/
theorem area_eq (r : ℝ → ℝ) (a b : ℝ) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, areaDensity r x
      = 2 * π * ∫ x in a..b, r x := by
  simp only [areaDensity]
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- 主公式（密度形）: ∫∫ (-r'') dx dθ = 2π (r'(a) - r'(b))。
r が端点で消える場合（極）にもそのまま成り立つ。 -/
theorem integral_curvatureDensity {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, curvatureDensity r x
      = 2 * π * (r₁ a - r₁ b) := by
  have hd : deriv r = r₁ := funext fun y => (hr y).deriv
  have hinner : ∫ x in a..b, curvatureDensity r x = r₁ a - r₁ b := by
    have e : ∀ x, curvatureDensity r x = -r₂ x := by
      intro x
      unfold curvatureDensity
      rw [hd, (hr₁ x).deriv]
    simp only [e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hr₁ x).neg) (hc.neg.intervalIntegrable a b)]
    ring
  rw [hinner, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- 主公式（曲率形）: r が帯の上で消えなければ ∫∫ K dA = 2π (r'(a) - r'(b))。 -/
theorem integral_curvature {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (hrne : ∀ x ∈ Set.uIcc a b, r x ≠ 0) :
    ∫ _θ in (0 : ℝ)..(2 * π),
        ∫ x in a..b, gaussianCurvature r x * areaDensity r x
      = 2 * π * (r₁ a - r₁ b) := by
  have hinner : (∫ x in a..b, gaussianCurvature r x * areaDensity r x)
      = ∫ x in a..b, curvatureDensity r x :=
    intervalIntegral.integral_congr fun x hx => (curvatureDensity_eq (hrne x hx)).symm
  simp only [hinner]
  exact integral_curvatureDensity hr hr₁ hc

/-- 両端の傾きが等しければ全曲率は 0（首の帯、測地線で囲まれた帯など）。 -/
theorem integral_curvatureDensity_eq_zero_of_slope_eq {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (h : r₁ a = r₁ b) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, curvatureDensity r x = 0 := by
  rw [integral_curvatureDensity hr hr₁ hc, h]
  simp

/-- 閉じた滑らかな回転面（両端が極で傾き ±1）の全曲率は 4π = 2πχ(S²)。 -/
theorem closed_surface_total {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (_ha : r a = 0) (_hb : r b = 0)
    (ha₁ : r₁ a = 1) (hb₁ : r₁ b = -1) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, curvatureDensity r x = 4 * π := by
  rw [integral_curvatureDensity hr hr₁ hc, ha₁, hb₁]
  ring

/-- 境界積分 ∮ k_g ds = 2π r'(x)（r(x) ≠ 0）。 -/
theorem boundaryIntegral_eq {r r₁ : ℝ → ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x) {x : ℝ} (hx : r x ≠ 0) :
    boundaryIntegral r x = 2 * π * r₁ x := by
  have h : geodesicCurvature r x * r x = r₁ x := by
    unfold geodesicCurvature
    rw [(hr x).deriv, div_mul_cancel₀ _ hx]
  unfold boundaryIntegral
  rw [h, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- Gauss–Bonnet（円板型）: a が極（r'(a) = 1）なら
∫∫ K dA + ∮_{x=b} k_g ds = 2π = 2πχ(円板)。 -/
theorem gauss_bonnet_disk {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (ha : r₁ a = 1) (hb : r b ≠ 0) :
    (∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, curvatureDensity r x)
      + boundaryIntegral r b = 2 * π := by
  rw [integral_curvatureDensity hr hr₁ hc, boundaryIntegral_eq hr hb, ha]
  ring

/-- Gauss–Bonnet（円環型、密度形）:
∫∫ (-r'') dx dθ + ∮_{x=b} k_g ds - ∮_{x=a} k_g ds = 0 = 2πχ(円環)。 -/
theorem gauss_bonnet_annulus {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (ha : r a ≠ 0) (hb : r b ≠ 0) :
    (∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, curvatureDensity r x)
      + boundaryIntegral r b - boundaryIntegral r a = 0 := by
  rw [integral_curvatureDensity hr hr₁ hc, boundaryIntegral_eq hr hb,
    boundaryIntegral_eq hr ha]
  ring

/-- Gauss–Bonnet（円環型、曲率形）: r が帯の上で消えなければ
∫∫ K dA + ∮_{x=b} k_g ds - ∮_{x=a} k_g ds = 0。 -/
theorem gauss_bonnet_annulus_curvature {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (hrne : ∀ x ∈ Set.uIcc a b, r x ≠ 0) :
    (∫ _θ in (0 : ℝ)..(2 * π),
        ∫ x in a..b, gaussianCurvature r x * areaDensity r x)
      + boundaryIntegral r b - boundaryIntegral r a = 0 := by
  rw [integral_curvature hr hr₁ hc hrne,
    boundaryIntegral_eq hr (hrne b Set.right_mem_uIcc),
    boundaryIntegral_eq hr (hrne a Set.left_mem_uIcc)]
  ring

/-! ### 円筒 r = 一定 -/

/-- 円筒の Gauss 曲率は 0。 -/
theorem cylinder_curvature (c x : ℝ) :
    gaussianCurvature (fun _ => c) x = 0 := by
  rw [gaussianCurvature_eq_of_hasDerivAt (r₁ := fun _ => 0) (r₂ := fun _ => 0)
    (fun x => hasDerivAt_const x c) (fun x => hasDerivAt_const x 0)]
  simp

/-- 円筒の帯の全曲率は 0。 -/
theorem cylinder_total (c a b : ℝ) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in a..b, curvatureDensity (fun _ => c) x = 0 := by
  rw [integral_curvatureDensity (r := fun _ => c) (r₁ := fun _ => 0)
    (r₂ := fun _ => 0)
    (fun x => hasDerivAt_const x c) (fun x => hasDerivAt_const x 0)
    continuous_const]
  simp

/-! ### 球面 r = ℓ sin(x/ℓ) -/

theorem sphere_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => ℓ * sin (t / ℓ)) (cos (x / ℓ)) x := by
  have h := ((hasDerivAt_id x).div_const ℓ).sin.const_mul ℓ
  convert h using 1
  field_simp

theorem sphere_hasDerivAt_cos (ℓ : ℝ) (x : ℝ) :
    HasDerivAt (fun t => cos (t / ℓ)) (-(sin (x / ℓ)) / ℓ) x := by
  have h := ((hasDerivAt_id x).div_const ℓ).cos
  convert h using 1
  simp [div_eq_mul_inv, mul_comm]

/-- 半径 ℓ の球面の Gauss 曲率は 1/ℓ²（極以外）。 -/
theorem sphere_curvature (ℓ : ℝ) (hℓ : ℓ ≠ 0) {x : ℝ} (hx : sin (x / ℓ) ≠ 0) :
    gaussianCurvature (fun t => ℓ * sin (t / ℓ)) x = 1 / ℓ ^ 2 := by
  rw [gaussianCurvature_eq_of_hasDerivAt (r₁ := fun t => cos (t / ℓ))
    (r₂ := fun t => -(sin (t / ℓ)) / ℓ)
    (fun x => sphere_hasDerivAt ℓ hℓ x) (fun x => sphere_hasDerivAt_cos ℓ x)]
  show -(-(sin (x / ℓ)) / ℓ) / (ℓ * sin (x / ℓ)) = 1 / ℓ ^ 2
  field_simp <;> ring

/-- 半径 ℓ の球面全体（0 ≤ x ≤ πℓ）の全曲率は 4π。 -/
theorem sphere_total (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(π * ℓ),
      curvatureDensity (fun t => ℓ * sin (t / ℓ)) x = 4 * π := by
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  rw [integral_curvatureDensity (r := fun t => ℓ * sin (t / ℓ))
    (r₁ := fun t => cos (t / ℓ)) (r₂ := fun t => -(sin (t / ℓ)) / ℓ)
    (fun x => sphere_hasDerivAt ℓ hℓ' x) (fun x => sphere_hasDerivAt_cos ℓ x)
    ((Real.continuous_sin.comp (continuous_id.div_const ℓ)).neg.div_const ℓ)]
  show 2 * π * (cos (0 / ℓ) - cos (π * ℓ / ℓ)) = 4 * π
  have ha : cos ((0 : ℝ) / ℓ) = 1 := by simp
  have hb : cos (π * ℓ / ℓ) = -1 := by
    rw [show π * ℓ / ℓ = π by field_simp]
    exact cos_pi
  rw [ha, hb]
  ring

/-- 半径 ℓ の球面の半球の帽子（0 ≤ x ≤ πℓ/2）の全曲率は 2π。
赤道は測地線（r' = 0）で境界項は消える。 -/
theorem hemisphere_cap_total (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..(π * ℓ / 2),
      curvatureDensity (fun t => ℓ * sin (t / ℓ)) x = 2 * π := by
  have hℓ' : ℓ ≠ 0 := hℓ.ne'
  rw [integral_curvatureDensity (r := fun t => ℓ * sin (t / ℓ))
    (r₁ := fun t => cos (t / ℓ)) (r₂ := fun t => -(sin (t / ℓ)) / ℓ)
    (fun x => sphere_hasDerivAt ℓ hℓ' x) (fun x => sphere_hasDerivAt_cos ℓ x)
    ((Real.continuous_sin.comp (continuous_id.div_const ℓ)).neg.div_const ℓ)]
  show 2 * π * (cos (0 / ℓ) - cos (π * ℓ / 2 / ℓ)) = 2 * π
  have ha : cos ((0 : ℝ) / ℓ) = 1 := by simp
  have hb : cos (π * ℓ / 2 / ℓ) = 0 := by
    rw [show π * ℓ / 2 / ℓ = π / 2 by field_simp; ring]
    exact cos_pi_div_two
  rw [ha, hb]
  ring

/-! ### 双曲面 r = ℓ sinh(x/ℓ) -/

theorem hyperbolic_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => ℓ * sinh (t / ℓ)) (cosh (x / ℓ)) x := by
  have hlin : HasDerivAt (fun t : ℝ => t / ℓ) (1 / ℓ) x := by
    simpa using (hasDerivAt_id x).div_const ℓ
  have hsinh : HasDerivAt (fun t => sinh (t / ℓ)) (cosh (x / ℓ) * (1 / ℓ)) x := by
    have h := (hasDerivAt_sinh (x / ℓ)).comp x hlin
    simpa [Function.comp] using h
  have h := hsinh.const_mul ℓ
  convert h using 1
  field_simp

theorem hyperbolic_hasDerivAt_cosh (ℓ : ℝ) (x : ℝ) :
    HasDerivAt (fun t => cosh (t / ℓ)) (sinh (x / ℓ) / ℓ) x := by
  have hlin : HasDerivAt (fun t : ℝ => t / ℓ) (1 / ℓ) x := by
    simpa using (hasDerivAt_id x).div_const ℓ
  have hcosh : HasDerivAt (fun t => cosh (t / ℓ)) (sinh (x / ℓ) * (1 / ℓ)) x := by
    have h := (hasDerivAt_cosh (x / ℓ)).comp x hlin
    simpa [Function.comp] using h
  convert hcosh using 1
  ring

/-- 双曲面 r = ℓ sinh(x/ℓ) の Gauss 曲率は -1/ℓ²（x ≠ 0）。 -/
theorem hyperbolic_curvature (ℓ : ℝ) (hℓ : ℓ ≠ 0) {x : ℝ} (hx : sinh (x / ℓ) ≠ 0) :
    gaussianCurvature (fun t => ℓ * sinh (t / ℓ)) x = -1 / ℓ ^ 2 := by
  rw [gaussianCurvature_eq_of_hasDerivAt (r₁ := fun t => cosh (t / ℓ))
    (r₂ := fun t => sinh (t / ℓ) / ℓ)
    (fun x => hyperbolic_hasDerivAt ℓ hℓ x)
    (fun x => hyperbolic_hasDerivAt_cosh ℓ x)]
  show -(sinh (x / ℓ) / ℓ) / (ℓ * sinh (x / ℓ)) = -1 / ℓ ^ 2
  field_simp <;> ring

/-- 双曲面の帯 0 ≤ x ≤ b の全曲率は 2π (1 - cosh(b/ℓ))。 -/
theorem hyperbolic_total (ℓ : ℝ) (hℓ : ℓ ≠ 0) (b : ℝ) :
    ∫ _θ in (0 : ℝ)..(2 * π), ∫ x in (0 : ℝ)..b,
      curvatureDensity (fun t => ℓ * sinh (t / ℓ)) x
      = 2 * π * (1 - cosh (b / ℓ)) := by
  rw [integral_curvatureDensity (r := fun t => ℓ * sinh (t / ℓ))
    (r₁ := fun t => cosh (t / ℓ)) (r₂ := fun t => sinh (t / ℓ) / ℓ)
    (fun x => hyperbolic_hasDerivAt ℓ hℓ x)
    (fun x => hyperbolic_hasDerivAt_cosh ℓ x)
    ((Real.continuous_sinh.comp (continuous_id.div_const ℓ)).div_const ℓ)]
  show 2 * π * (cosh (0 / ℓ) - cosh (b / ℓ)) = 2 * π * (1 - cosh (b / ℓ))
  have ha : cosh ((0 : ℝ) / ℓ) = 1 := by simp
  rw [ha]

end CFT.WarpedSurface
