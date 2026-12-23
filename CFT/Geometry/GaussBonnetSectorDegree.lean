/-
  角のある歪み積領域の Gauss–Bonnet 公式、細胞分割の Euler 標数、
  軸対称写像の次数

  計量 `ds² = dx² + r(x)² dθ²` の座標矩形（扇形）
  `a ≤ x ≤ b`、`0 ≤ θ ≤ α` については、全曲率・境界円の測地曲率の
  積分・四つの角の欠損をすべて計算でき、Gauss–Bonnet 公式

      ∫∫ K dA + ∮_{x=b} k_g ds - ∮_{x=a} k_g ds
        + Σ (π - θ_i) = 2πχ

  が `χ = 1`（円板型）で成り立つ。子午線 `θ = 一定` は測地線であり
  （`Γ^x_{xx} = Γ^θ_{xx} = 0`）、境界積分への寄与は消える。座標線が
  直交するので四つの内角はすべて `π/2` である。`a` が極
  （`r'(a) = 1`）の扇形では頂点の内角が `α` となり、欠損
  `π - α` と底の二つの欠損 `π/2` ずつで同じく `2π` になる。
  `α = 2π` で両側を同一視すると角が消えて円環型（`χ = 0`）に戻る。
  首の輪郭 `r(ρ) = ℓcosh(ρ/ℓ)` の扇形では面積と体積の項が境界円の
  積分だけで書け、角の欠損と位相の項が相殺する形も示す。

  Euler 標数は細胞分割の `χ = V - E + F` として定義する。整数である
  ことは定義から従い、辺の細分（頂点を一つ増やす）と面の細分
  （対角線を一本増やす）で不変である。球面・円板・円環の分割では
  それぞれ `2`・`1`・`0` となり、上の Gauss–Bonnet 公式の右辺
  `2πχ` と一致する。一般の位相空間に対する Euler 標数との同定は
  ここでは主張しない。

  軸対称写像
  `n(θ, φ) = (sin f(θ) cos kφ, sin f(θ) sin kφ, cos f(θ))`
  （`k ∈ ℤ`）については Jacobian が `k sin f(θ) f'(θ)` となり、
  次数は端点の値だけで決まる:

      (1/4π) ∫∫ n·(∂_θn × ∂_φn) dθ dφ
        = (k/2) (cos f(0) - cos f(π)).

  したがって両端が極にある（`cos f(0) = 1`、`cos f(π) = -1`）場合は
  次数はちょうど整数 `k` であり、端点が同じ極にある場合は `0`、
  端点が極のいずれかである限り次数は `{0, k, -k}` のいずれかである。
  はりねずみ `f(θ) = θ`、`k = 1` では次数 `1`、対蹠写像
  `f(θ) = π - θ` では次数 `-1` である。任意の写像 `S² → S²` の
  ホモトピー類の分類はここでは主張しない。
-/
import CFT.Geometry.NeckActionGaussBonnet

open Real

namespace CFT.GaussBonnetSectorDegree

/-! ### 扇形領域の全曲率と境界積分 -/

/-- 扇形 `a ≤ x ≤ b`、`0 ≤ θ ≤ α` の全曲率 `∫∫ K dA`
（曲率密度 `-r''` の積分）。 -/
noncomputable def sectorCurvature (r : ℝ → ℝ) (α a b : ℝ) : ℝ :=
  ∫ _θ in (0 : ℝ)..α, ∫ x in a..b, CFT.WarpedSurface.curvatureDensity r x

/-- 扇形の境界円 `x = 一定` の測地曲率の積分
`∫₀^α k_g r dθ`。 -/
noncomputable def sectorBoundary (r : ℝ → ℝ) (α x : ℝ) : ℝ :=
  ∫ _θ in (0 : ℝ)..α, CFT.WarpedSurface.geodesicCurvature r x * r x

/-- 扇形の面積 `∫∫ r dx dθ`。 -/
noncomputable def sectorArea (r : ℝ → ℝ) (α a b : ℝ) : ℝ :=
  ∫ _θ in (0 : ℝ)..α, ∫ x in a..b, CFT.WarpedSurface.areaDensity r x

/-- 扇形の全曲率は開き角と端点の傾きだけで決まる:
`∫∫ K dA = α (r'(a) - r'(b))`。 -/
theorem sectorCurvature_eq {r r₁ r₂ : ℝ → ℝ} {α a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) :
    sectorCurvature r α a b = α * (r₁ a - r₁ b) := by
  have hd : deriv r = r₁ := funext fun y => (hr y).deriv
  have hinner : ∫ x in a..b, CFT.WarpedSurface.curvatureDensity r x
      = r₁ a - r₁ b := by
    have e : ∀ x, CFT.WarpedSurface.curvatureDensity r x = -r₂ x := by
      intro x
      unfold CFT.WarpedSurface.curvatureDensity
      rw [hd, (hr₁ x).deriv]
    simp only [e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hr₁ x).neg) (hc.neg.intervalIntegrable a b)]
    ring
  unfold sectorCurvature
  rw [hinner, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- 境界円の積分は開き角と傾きの積である:
`∫₀^α k_g ds = α r'(x)`（`r(x) ≠ 0`）。 -/
theorem sectorBoundary_eq {r r₁ : ℝ → ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x) {α x : ℝ} (hx : r x ≠ 0) :
    sectorBoundary r α x = α * r₁ x := by
  have h : CFT.WarpedSurface.geodesicCurvature r x * r x = r₁ x := by
    unfold CFT.WarpedSurface.geodesicCurvature
    rw [(hr x).deriv, div_mul_cancel₀ _ hx]
  unfold sectorBoundary
  rw [h, intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- 扇形の面積は `α ∫ₐᵇ r dx` である。 -/
theorem sectorArea_eq (r : ℝ → ℝ) (α a b : ℝ) :
    sectorArea r α a b = α * ∫ x in a..b, r x := by
  unfold sectorArea CFT.WarpedSurface.areaDensity
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]

/-- 原始関数 `F`（`F' = r`）による扇形の面積:
`∫∫ r dx dθ = α (F(b) - F(a))`。 -/
theorem sectorArea_eq_of_hasDerivAt {r F : ℝ → ℝ} {α a b : ℝ}
    (hF : ∀ x, HasDerivAt F (r x) x) (hc : Continuous r) :
    sectorArea r α a b = α * (F b - F a) := by
  rw [sectorArea_eq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hF x) (hc.intervalIntegrable a b)]

/-- 全曲率は帯の分割について加法的である。境界円の積分が
内部の切断面で相殺することに対応する。 -/
theorem sectorCurvature_add {r r₁ r₂ : ℝ → ℝ} {α a b c : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) :
    sectorCurvature r α a b + sectorCurvature r α b c
      = sectorCurvature r α a c := by
  rw [sectorCurvature_eq hr hr₁ hc, sectorCurvature_eq hr hr₁ hc,
    sectorCurvature_eq hr hr₁ hc]
  ring

/-! ### 細胞分割の Euler 標数 -/

/-- 細胞分割の Euler 標数 `χ = V - E + F`。 -/
def cellEulerCharacteristic (V E F : ℤ) : ℤ :=
  V - E + F

/-- 球面の分割（頂点 2、辺 3、面 3）の Euler 標数は `2`。 -/
theorem cellEulerCharacteristic_sphere :
    cellEulerCharacteristic 2 3 3 = 2 := by
  unfold cellEulerCharacteristic
  norm_num

/-- 円板（扇形の座標矩形）の分割（頂点 4、辺 4、面 1）の
Euler 標数は `1`。 -/
theorem cellEulerCharacteristic_disk :
    cellEulerCharacteristic 4 4 1 = 1 := by
  unfold cellEulerCharacteristic
  norm_num

/-- 円環の分割（頂点 2、辺 3、面 1）の Euler 標数は `0`。 -/
theorem cellEulerCharacteristic_annulus :
    cellEulerCharacteristic 2 3 1 = 0 := by
  unfold cellEulerCharacteristic
  norm_num

/-- 辺の細分（辺の上に頂点を一つ置く）で Euler 標数は変わらない。 -/
theorem cellEulerCharacteristic_edge_subdivision (V E F : ℤ) :
    cellEulerCharacteristic (V + 1) (E + 1) F
      = cellEulerCharacteristic V E F := by
  unfold cellEulerCharacteristic
  ring

/-- 面の細分（対角線を一本引く）で Euler 標数は変わらない。 -/
theorem cellEulerCharacteristic_face_subdivision (V E F : ℤ) :
    cellEulerCharacteristic V (E + 1) (F + 1)
      = cellEulerCharacteristic V E F := by
  unfold cellEulerCharacteristic
  ring

/-- 球面は二つの円板を円（`χ = 0`）に沿って貼り合わせたもので、
Euler 標数は和になる。 -/
theorem cellEulerCharacteristic_sphere_gluing :
    cellEulerCharacteristic 2 3 3
      = cellEulerCharacteristic 4 4 1 + cellEulerCharacteristic 4 4 1
        - cellEulerCharacteristic 2 3 1 := by
  unfold cellEulerCharacteristic
  norm_num

/-! ### 角のある Gauss–Bonnet 公式 -/

/-- Gauss–Bonnet 公式（座標矩形型）: 扇形 `a ≤ x ≤ b`、
`0 ≤ θ ≤ α` について、全曲率、境界円の積分、四つの直角の
欠損 `π - π/2` の和は `2π` である。子午線の辺は測地線で
境界積分への寄与を持たない。 -/
theorem gauss_bonnet_sector_rectangle {r r₁ r₂ : ℝ → ℝ} {α a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) (ha : r a ≠ 0) (hb : r b ≠ 0) :
    sectorCurvature r α a b
      + sectorBoundary r α b - sectorBoundary r α a
      + 4 * (π - π / 2) = 2 * π := by
  rw [sectorCurvature_eq hr hr₁ hc, sectorBoundary_eq hr hb,
    sectorBoundary_eq hr ha]
  ring

/-- 座標矩形型の Gauss–Bonnet 公式の右辺は `2πχ`（円板の
分割の Euler 標数）である。 -/
theorem gauss_bonnet_sector_rectangle_chi {r r₁ r₂ : ℝ → ℝ} {α a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) (ha : r a ≠ 0) (hb : r b ≠ 0) :
    sectorCurvature r α a b
      + sectorBoundary r α b - sectorBoundary r α a
      + 4 * (π - π / 2)
      = 2 * π * (cellEulerCharacteristic 4 4 1 : ℝ) := by
  rw [gauss_bonnet_sector_rectangle hr hr₁ hc ha hb,
    cellEulerCharacteristic_disk]
  norm_num

/-- Gauss–Bonnet 公式（極を持つ扇形型）: `a` が極
（`r'(a) = 1`）の扇形について、全曲率、底の境界円の積分、
頂点の欠損 `π - α` と底の二つの直角の欠損の和は `2π` である。
開き角 `α` によらない。 -/
theorem gauss_bonnet_sector_disk {r r₁ r₂ : ℝ → ℝ} {α a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) (ha : r₁ a = 1) (hb : r b ≠ 0) :
    sectorCurvature r α a b + sectorBoundary r α b
      + (π - α) + 2 * (π - π / 2) = 2 * π := by
  rw [sectorCurvature_eq hr hr₁ hc, sectorBoundary_eq hr hb, ha]
  ring

/-- 閉じた滑らかな回転面の全曲率は `2πχ`（球面の分割の
Euler 標数）である。 -/
theorem gauss_bonnet_closed_chi {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂)
    (ha : r a = 0) (hb : r b = 0)
    (ha₁ : r₁ a = 1) (hb₁ : r₁ b = -1) :
    (∫ _θ in (0 : ℝ)..(2 * π),
        ∫ x in a..b, CFT.WarpedSurface.curvatureDensity r x)
      = 2 * π * (cellEulerCharacteristic 2 3 3 : ℝ) := by
  rw [CFT.WarpedSurface.closed_surface_total hr hr₁ hc ha hb ha₁ hb₁,
    cellEulerCharacteristic_sphere]
  push_cast
  ring

/-- 円環型の Gauss–Bonnet 公式の右辺は `2πχ`（円環の分割の
Euler 標数）である。開き角 `2π` の扇形の両側を同一視すると
四つの角が消え、Euler 標数は円板の `1` から `0` になる。 -/
theorem gauss_bonnet_annulus_chi {r r₁ r₂ : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ x, HasDerivAt r (r₁ x) x)
    (hr₁ : ∀ x, HasDerivAt r₁ (r₂ x) x)
    (hc : Continuous r₂) (ha : r a ≠ 0) (hb : r b ≠ 0) :
    sectorCurvature r (2 * π) a b
      + sectorBoundary r (2 * π) b - sectorBoundary r (2 * π) a
      = 2 * π * (cellEulerCharacteristic 2 3 1 : ℝ) := by
  rw [sectorCurvature_eq hr hr₁ hc, sectorBoundary_eq hr hb,
    sectorBoundary_eq hr ha, cellEulerCharacteristic_annulus]
  push_cast
  ring

/-! ### 首の扇形の面積と体積の項 -/

/-- 首の輪郭 `r(ρ) = ℓcosh(ρ/ℓ)` の扇形の面積:
`A = αℓ² (sinh(b/ℓ) - sinh(a/ℓ))`。 -/
theorem neck_sectorArea_eq (l : ℝ) (hl : l ≠ 0) (α a b : ℝ) :
    sectorArea (CFT.NeckActionGaussBonnet.neckProfile l) α a b
      = α * (l ^ 2 * (sinh (b / l) - sinh (a / l))) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => l ^ 2 * sinh (y / l))
        (CFT.NeckActionGaussBonnet.neckProfile l x) x := by
    intro x
    have h := (CFT.NeckActionGaussBonnet.neckSlope_hasDerivAt l hl x).const_mul
      (l ^ 2)
    convert h using 1
    show CFT.NeckActionGaussBonnet.neckProfile l x
      = l ^ 2 * (cosh (x / l) / l)
    show l * cosh (x / l) = l ^ 2 * (cosh (x / l) / l)
    field_simp <;> ring
  have hcont : Continuous (CFT.NeckActionGaussBonnet.neckProfile l) := by
    show Continuous (fun x : ℝ => l * cosh (x / l))
    exact continuous_const.mul
      (Real.continuous_cosh.comp (continuous_id.div_const l))
  rw [sectorArea_eq_of_hasDerivAt hderiv hcont]
  ring

/-- 首の扇形の体積の項は境界円の積分だけで決まる:
`A/(2G) = (ℓ²/(2G)) (∫_{ρ=b} k_g ds - ∫_{ρ=a} k_g ds)`。 -/
theorem neck_sector_volumeAction_eq_boundary (l G : ℝ) (hl : l ≠ 0)
    (α a b : ℝ) :
    CFT.NeckActionGaussBonnet.volumeAction G
        (sectorArea (CFT.NeckActionGaussBonnet.neckProfile l) α a b)
      = l ^ 2 / (2 * G)
        * (sectorBoundary (CFT.NeckActionGaussBonnet.neckProfile l) α b
          - sectorBoundary (CFT.NeckActionGaussBonnet.neckProfile l) α a) := by
  rw [sectorBoundary_eq
      (fun y => CFT.NeckActionGaussBonnet.neckProfile_hasDerivAt l hl y)
      (CFT.NeckActionGaussBonnet.neckProfile_ne_zero l hl b),
    sectorBoundary_eq
      (fun y => CFT.NeckActionGaussBonnet.neckProfile_hasDerivAt l hl y)
      (CFT.NeckActionGaussBonnet.neckProfile_ne_zero l hl a),
    neck_sectorArea_eq l hl α a b]
  unfold CFT.NeckActionGaussBonnet.volumeAction
  ring

/-- 首の扇形の体積の項の Gauss–Bonnet 型の表示:
境界円の積分の差から角の欠損の和を引き、`2πχ` を加えた形で
書け、欠損の和 `2π` と位相の項 `2πχ = 2π` は相殺する。 -/
theorem neck_sector_volumeAction_gauss_bonnet_form (l G : ℝ) (hl : l ≠ 0)
    (α a b : ℝ) :
    CFT.NeckActionGaussBonnet.volumeAction G
        (sectorArea (CFT.NeckActionGaussBonnet.neckProfile l) α a b)
      = l ^ 2 / (2 * G)
        * ((sectorBoundary (CFT.NeckActionGaussBonnet.neckProfile l) α b
            - sectorBoundary (CFT.NeckActionGaussBonnet.neckProfile l) α a)
          - 4 * (π - π / 2)
          + 2 * π * (cellEulerCharacteristic 4 4 1 : ℝ)) := by
  rw [neck_sector_volumeAction_eq_boundary l G hl α a b,
    cellEulerCharacteristic_disk]
  push_cast
  ring

/-! ### 軸対称写像の Jacobian と次数 -/

/-- 軸対称写像
`n = (sin f(θ) cos kφ, sin f(θ) sin kφ, cos f(θ))` について
`n·(∂_θn × ∂_φn)` の成分表示。`f₁` は `f` の微分である。 -/
noncomputable def axisymJacobian (k : ℤ) (f f₁ : ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  (sin (f θ) * cos ((k : ℝ) * φ))
      * ((cos (f θ) * f₁ θ * sin ((k : ℝ) * φ)) * 0
        - (-(sin (f θ) * f₁ θ))
          * ((k : ℝ) * sin (f θ) * cos ((k : ℝ) * φ)))
    + (sin (f θ) * sin ((k : ℝ) * φ))
      * ((-(sin (f θ) * f₁ θ))
          * (-((k : ℝ) * sin (f θ) * sin ((k : ℝ) * φ)))
        - (cos (f θ) * f₁ θ * cos ((k : ℝ) * φ)) * 0)
    + cos (f θ)
      * ((cos (f θ) * f₁ θ * cos ((k : ℝ) * φ))
          * ((k : ℝ) * sin (f θ) * cos ((k : ℝ) * φ))
        - (cos (f θ) * f₁ θ * sin ((k : ℝ) * φ))
          * (-((k : ℝ) * sin (f θ) * sin ((k : ℝ) * φ))))

/-- 軸対称写像の次数
`(1/4π) ∫₀^{2π} ∫₀^π n·(∂_θn × ∂_φn) dθ dφ`。 -/
noncomputable def axisymDegree (k : ℤ) (f f₁ : ℝ → ℝ) : ℝ :=
  1 / (4 * π) * ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
    axisymJacobian k f f₁ θ φ

/-- 軸対称写像の Jacobian は `k sin f(θ) f'(θ)` である。
方位角 `φ` にはよらない。 -/
theorem axisymJacobian_eq (k : ℤ) (f f₁ : ℝ → ℝ) (θ φ : ℝ) :
    axisymJacobian k f f₁ θ φ = (k : ℝ) * sin (f θ) * f₁ θ := by
  unfold axisymJacobian
  have h1 := sin_sq_add_cos_sq (f θ)
  have h2 := sin_sq_add_cos_sq ((k : ℝ) * φ)
  linear_combination
    ((k : ℝ) * sin (f θ) * f₁ θ * (sin (f θ) ^ 2 + cos (f θ) ^ 2)) * h2
      + ((k : ℝ) * sin (f θ) * f₁ θ) * h1

/-- 軸対称写像の次数は端点の値だけで決まる:
`(k/2) (cos f(0) - cos f(π))`。内部の形 `f` にはよらない。 -/
theorem axisymDegree_eq {k : ℤ} {f f₁ : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f₁ θ) θ)
    (hfc : Continuous f) (hf₁c : Continuous f₁) :
    axisymDegree k f f₁ = (k : ℝ) / 2 * (cos (f 0) - cos (f π)) := by
  have hcong : (∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
        axisymJacobian k f f₁ θ φ)
      = ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
          (k : ℝ) * sin (f θ) * f₁ θ := by
    apply intervalIntegral.integral_congr
    intro φ _
    apply intervalIntegral.integral_congr
    intro θ _
    exact axisymJacobian_eq k f f₁ θ φ
  have hG : ∀ θ : ℝ,
      HasDerivAt (fun t => -((k : ℝ) * cos (f t)))
        ((k : ℝ) * sin (f θ) * f₁ θ) θ := by
    intro θ
    have h := ((hf θ).cos).const_mul (-(k : ℝ))
    convert h using 1
    · funext t
      ring
    · ring
  have hcont : Continuous (fun θ => (k : ℝ) * sin (f θ) * f₁ θ) :=
    (continuous_const.mul (Real.continuous_sin.comp hfc)).mul hf₁c
  have hinner : (∫ θ in (0 : ℝ)..π, (k : ℝ) * sin (f θ) * f₁ θ)
      = (k : ℝ) * (cos (f 0) - cos (f π)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hG θ) (hcont.intervalIntegrable 0 π)]
    ring
  unfold axisymDegree
  rw [hcong, hinner, intervalIntegral.integral_const]
  simp only [smul_eq_mul, sub_zero]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- 両端が反対の極にある軸対称写像（`cos f(0) = 1`、
`cos f(π) = -1`）の次数はちょうど整数 `k` である。 -/
theorem axisymDegree_pole_to_pole {k : ℤ} {f f₁ : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f₁ θ) θ)
    (hfc : Continuous f) (hf₁c : Continuous f₁)
    (h0 : cos (f 0) = 1) (hπ : cos (f π) = -1) :
    axisymDegree k f f₁ = (k : ℝ) := by
  rw [axisymDegree_eq hf hfc hf₁c, h0, hπ]
  ring

/-- 両端が同じ極にある軸対称写像の次数は `0` である。 -/
theorem axisymDegree_same_pole {k : ℤ} {f f₁ : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f₁ θ) θ)
    (hfc : Continuous f) (hf₁c : Continuous f₁)
    (h : cos (f 0) = cos (f π)) :
    axisymDegree k f f₁ = 0 := by
  rw [axisymDegree_eq hf hfc hf₁c, h]
  ring

/-- 端点が極のいずれかである軸対称写像の次数は整数であり、
`{0, k, -k}` のいずれかである。 -/
theorem axisymDegree_mem {k : ℤ} {f f₁ : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f₁ θ) θ)
    (hfc : Continuous f) (hf₁c : Continuous f₁)
    (h0 : cos (f 0) = 1 ∨ cos (f 0) = -1)
    (hπ : cos (f π) = 1 ∨ cos (f π) = -1) :
    ∃ m : ℤ, axisymDegree k f f₁ = (m : ℝ) ∧ (m = 0 ∨ m = k ∨ m = -k) := by
  rw [axisymDegree_eq hf hfc hf₁c]
  rcases h0 with h0 | h0 <;> rcases hπ with hπ | hπ <;> rw [h0, hπ]
  · exact ⟨0, by norm_num, Or.inl rfl⟩
  · exact ⟨k, by push_cast; ring, Or.inr (Or.inl rfl)⟩
  · exact ⟨-k, by push_cast; ring, Or.inr (Or.inr rfl)⟩
  · exact ⟨0, by norm_num, Or.inl rfl⟩

/-- 端点の `cos` の値が同じ軸対称写像どうしでは次数が等しい。
端点を固定した変形で次数は変わらない。 -/
theorem axisymDegree_eq_of_endpoint_cos_eq {k : ℤ} {f f₁ g g₁ : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f₁ θ) θ)
    (hfc : Continuous f) (hf₁c : Continuous f₁)
    (hg : ∀ θ, HasDerivAt g (g₁ θ) θ)
    (hgc : Continuous g) (hg₁c : Continuous g₁)
    (h0 : cos (f 0) = cos (g 0)) (hπ : cos (f π) = cos (g π)) :
    axisymDegree k f f₁ = axisymDegree k g g₁ := by
  rw [axisymDegree_eq hf hfc hf₁c, axisymDegree_eq hg hgc hg₁c, h0, hπ]

/-- はりねずみ `f(θ) = θ`、巻き数 `k` の次数は `k` である。
次数としてすべての整数が実現される。 -/
theorem hedgehog_winding_axisymDegree (k : ℤ) :
    axisymDegree k id (fun _ => 1) = (k : ℝ) := by
  apply axisymDegree_pole_to_pole (f := id) (f₁ := fun _ => 1)
  · intro θ
    exact hasDerivAt_id θ
  · exact continuous_id
  · exact continuous_const
  · simp
  · simp [cos_pi]

/-- はりねずみ（恒等写像）の次数は `1` である。 -/
theorem hedgehog_axisymDegree :
    axisymDegree 1 id (fun _ => 1) = 1 := by
  rw [hedgehog_winding_axisymDegree 1]
  norm_num

/-- 対蹠写像 `f(θ) = π - θ` の次数は `-1` である。 -/
theorem antipodal_axisymDegree :
    axisymDegree 1 (fun θ => π - θ) (fun _ => -1) = -1 := by
  have hf : ∀ θ : ℝ, HasDerivAt (fun t => π - t) (-1) θ := by
    intro θ
    have h := (hasDerivAt_const θ π).sub (hasDerivAt_id θ)
    convert h using 1
    norm_num
  rw [axisymDegree_eq hf (continuous_const.sub continuous_id)
    continuous_const]
  show ((1 : ℤ) : ℝ) / 2 * (cos (π - (0 : ℝ)) - cos (π - π)) = -1
  have h0 : cos (π - (0 : ℝ)) = -1 := by simp [cos_pi]
  have hπ : cos (π - π) = 1 := by simp
  rw [h0, hπ]
  norm_num

/-- はりねずみの Jacobian は単位球面の曲率密度
`-r''`（`r = sin x`）に一致する。次数の積分と球面の
Gauss–Bonnet の積分は同じ密度の積分である。 -/
theorem hedgehog_jacobian_eq_curvatureDensity (θ φ : ℝ) :
    axisymJacobian 1 id (fun _ => 1) θ φ
      = CFT.WarpedSurface.curvatureDensity sin θ := by
  rw [axisymJacobian_eq]
  unfold CFT.WarpedSurface.curvatureDensity
  rw [Real.deriv_sin]
  simp [Real.deriv_cos]

/-- はりねずみの次数 `1` は球面の Euler 標数の半分である。 -/
theorem hedgehog_degree_eq_half_euler :
    axisymDegree 1 id (fun _ => 1)
      = (cellEulerCharacteristic 2 3 3 : ℝ) / 2 := by
  rw [hedgehog_axisymDegree, cellEulerCharacteristic_sphere]
  norm_num

end CFT.GaussBonnetSectorDegree
