/-
  首の Euclid 作用の体積の項と Gauss–Bonnet 公式

  首（`R = 0`、磁場だけ）の Euclid 作用の体積の項は、2 次元の部分の
  面積 `A` を用いて `A/(2G)` と書ける。2 次元の部分は曲率
  `K = -1/ℓ²` の双曲面であり、Gauss–Bonnet 公式

      ∫∫ K dA + ∮ k ds + Σ (π - θ_i) = 2πχ

  の左辺第一項は `-A/ℓ²` である。したがって

      A = ℓ² (∮ k ds + Σ (π - θ_i) - 2πχ),

  体積の項は `(ℓ²/(2G)) (∮ k ds + Σ (π - θ_i) - 2πχ)` となる。
  測地線で囲まれた領域では境界積分が消え、体積の項は内角と
  Euler 標数だけで決まる。辺の長さ、とくに首の長さは、内角と位相を
  固定する限り体積の項の平坦な方向である。位相の項は
  `-πℓ²χ/G` で、`χ = 1` では `-πℓ²/G` である。

  歪み積の帯 `dρ² + ℓ²cosh²(ρ/ℓ) dτ²` については、Gauss–Bonnet 公式
  （円環型、`χ = 0`）と面積の境界表示を直接証明する。一般の多角形領域に
  対する Gauss–Bonnet 公式そのものは、ここでは仮定として型に明示し、
  その帰結（面積・作用の表示、長さによらないこと、位相の項）を示す。
  境界の Gibbons–Hawking–York 項は体積の項には含まれない。
-/
import CFT.Geometry.WarpedSurfaceGaussBonnet
import CFT.Geometry.EuclideanNeckHyperbolicCurvature
import CFT.Spherical.DumbbellBogomolnyBound

open Real

namespace CFT.NeckActionGaussBonnet

/-! ### 定義 -/

/-- 首の 2 次元の部分の輪郭 `r(ρ) = ℓcosh(ρ/ℓ)`。計量は
`dρ² + r(ρ)² dτ²`。 -/
noncomputable def neckProfile (l : ℝ) : ℝ → ℝ :=
  fun x => l * cosh (x / l)

/-- 体積の項 `A/(2G)`（`A` は 2 次元の部分の面積）。 -/
noncomputable def volumeAction (G A : ℝ) : ℝ :=
  A / (2 * G)

/-- 内角 `θ_i` に対する角の欠損の和 `Σ (π - θ_i)`。 -/
noncomputable def angleDefectSum {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∑ i, (π - θ i)

/-- 位相の項 `-πℓ²χ/G`。 -/
noncomputable def topologicalTerm (G l χ : ℝ) : ℝ :=
  -(π * l ^ 2 * χ / G)

/-- 帯 `a ≤ ρ ≤ b` の面積 `∫∫ r dρ dτ`（`τ ∈ [0, 2π]`）。 -/
noncomputable def neckArea (l a b : ℝ) : ℝ :=
  ∫ _θ in (0 : ℝ)..(2 * π),
    ∫ x in a..b, CFT.WarpedSurface.areaDensity (neckProfile l) x

/-! ### 首の輪郭の微分と曲率 -/

/-- 輪郭の微分: `r'(ρ) = sinh(ρ/ℓ)`。 -/
theorem neckProfile_hasDerivAt (l : ℝ) (hl : l ≠ 0) (x : ℝ) :
    HasDerivAt (neckProfile l) (sinh (x / l)) x := by
  show HasDerivAt (fun y : ℝ => l * cosh (y / l)) (sinh (x / l)) x
  exact (CFT.EuclideanNeck.euclidean_neck_gauss_curvature l x hl).1

/-- 傾きの微分: `(sinh(ρ/ℓ))' = cosh(ρ/ℓ)/ℓ`。 -/
theorem neckSlope_hasDerivAt (l : ℝ) (hl : l ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => sinh (y / l)) (cosh (x / l) / l) x :=
  (CFT.EuclideanNeck.euclidean_neck_gauss_curvature l x hl).2.1

/-- 輪郭は消えない: `ℓcosh(ρ/ℓ) ≠ 0`（`ℓ ≠ 0`）。 -/
theorem neckProfile_ne_zero (l : ℝ) (hl : l ≠ 0) (x : ℝ) :
    neckProfile l x ≠ 0 := by
  show l * cosh (x / l) ≠ 0
  exact mul_ne_zero hl (cosh_pos _).ne'

/-- 首の 2 次元の部分の Gauss 曲率は各点で `K = -1/ℓ²`。 -/
theorem neck_curvature (l : ℝ) (hl : l ≠ 0) (x : ℝ) :
    CFT.WarpedSurface.gaussianCurvature (neckProfile l) x = -1 / l ^ 2 := by
  have hc : cosh (x / l) ≠ 0 := (cosh_pos _).ne'
  rw [CFT.WarpedSurface.gaussianCurvature_eq_of_hasDerivAt
    (fun y => neckProfile_hasDerivAt l hl y)
    (fun y => neckSlope_hasDerivAt l hl y) x]
  show -(cosh (x / l) / l) / (l * cosh (x / l)) = -1 / l ^ 2
  field_simp <;> ring

/-! ### 帯の面積、全曲率、境界積分 -/

/-- 帯の面積: `A = 2πℓ² (sinh(b/ℓ) - sinh(a/ℓ))`。 -/
theorem neckArea_eq (l : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    neckArea l a b = 2 * π * (l ^ 2 * (sinh (b / l) - sinh (a / l))) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => l ^ 2 * sinh (y / l)) (neckProfile l x) x := by
    intro x
    have h := (neckSlope_hasDerivAt l hl x).const_mul (l ^ 2)
    convert h using 1
    show neckProfile l x = l ^ 2 * (cosh (x / l) / l)
    show l * cosh (x / l) = l ^ 2 * (cosh (x / l) / l)
    field_simp <;> ring
  have hcont : Continuous (neckProfile l) := by
    show Continuous (fun x : ℝ => l * cosh (x / l))
    exact continuous_const.mul
      (Real.continuous_cosh.comp (continuous_id.div_const l))
  unfold neckArea
  rw [CFT.WarpedSurface.area_eq]
  congr 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) (hcont.intervalIntegrable a b)]
  ring

/-- 帯の全曲率: `∫∫ K dA = 2π (sinh(a/ℓ) - sinh(b/ℓ))`。
端点の傾き `r'(a) - r'(b)` だけで決まる。 -/
theorem neck_total_curvature_eq (l : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    (∫ _θ in (0 : ℝ)..(2 * π),
        ∫ x in a..b, CFT.WarpedSurface.curvatureDensity (neckProfile l) x)
      = 2 * π * (sinh (a / l) - sinh (b / l)) :=
  CFT.WarpedSurface.integral_curvatureDensity
    (fun x => neckProfile_hasDerivAt l hl x)
    (fun x => neckSlope_hasDerivAt l hl x)
    ((Real.continuous_cosh.comp (continuous_id.div_const l)).div_const l)

/-- 面積と全曲率の関係: `A = -ℓ² ∫∫ K dA`（`K = -1/ℓ²` の積分形）。 -/
theorem neckArea_eq_neg_l_sq_total_curvature (l : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    neckArea l a b
      = -l ^ 2 * (∫ _θ in (0 : ℝ)..(2 * π),
          ∫ x in a..b, CFT.WarpedSurface.curvatureDensity (neckProfile l) x) := by
  rw [neckArea_eq l hl a b, neck_total_curvature_eq l hl a b]
  ring

/-- 境界円 `ρ = x` の測地曲率の境界積分: `∮ k_g ds = 2π sinh(x/ℓ)`。 -/
theorem neck_boundaryIntegral_eq (l : ℝ) (hl : l ≠ 0) (x : ℝ) :
    CFT.WarpedSurface.boundaryIntegral (neckProfile l) x
      = 2 * π * sinh (x / l) :=
  CFT.WarpedSurface.boundaryIntegral_eq
    (fun y => neckProfile_hasDerivAt l hl y) (neckProfile_ne_zero l hl x)

/-- Gauss–Bonnet 公式（円環型、`χ = 0`）:
`∫∫ K dA + ∮_{ρ=b} k_g ds - ∮_{ρ=a} k_g ds = 2πχ = 0`。 -/
theorem neck_gauss_bonnet_annulus (l : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    (∫ _θ in (0 : ℝ)..(2 * π),
        ∫ x in a..b, CFT.WarpedSurface.curvatureDensity (neckProfile l) x)
      + CFT.WarpedSurface.boundaryIntegral (neckProfile l) b
      - CFT.WarpedSurface.boundaryIntegral (neckProfile l) a
      = 2 * π * (0 : ℝ) := by
  have h := CFT.WarpedSurface.gauss_bonnet_annulus
    (fun x => neckProfile_hasDerivAt l hl x)
    (fun x => neckSlope_hasDerivAt l hl x)
    ((Real.continuous_cosh.comp (continuous_id.div_const l)).div_const l)
    (neckProfile_ne_zero l hl a) (neckProfile_ne_zero l hl b)
  linarith [h]

/-- 帯の面積の境界表示:
`A = ℓ² (∮_{ρ=b} k_g ds - ∮_{ρ=a} k_g ds)`。 -/
theorem neckArea_eq_boundary (l : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    neckArea l a b
      = l ^ 2 * (CFT.WarpedSurface.boundaryIntegral (neckProfile l) b
          - CFT.WarpedSurface.boundaryIntegral (neckProfile l) a) := by
  rw [neckArea_eq l hl a b, neck_boundaryIntegral_eq l hl b,
    neck_boundaryIntegral_eq l hl a]
  ring

/-- 帯の体積の項の境界表示:
`A/(2G) = (ℓ²/(2G)) (∮_{ρ=b} k_g ds - ∮_{ρ=a} k_g ds)`。 -/
theorem neck_volumeAction_eq_boundary (l G : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    volumeAction G (neckArea l a b)
      = l ^ 2 / (2 * G)
        * (CFT.WarpedSurface.boundaryIntegral (neckProfile l) b
          - CFT.WarpedSurface.boundaryIntegral (neckProfile l) a) := by
  unfold volumeAction
  rw [neckArea_eq_boundary l hl a b]
  ring

/-- 帯の体積の項は端点の傾きだけで決まる:
`A/(2G) = (ℓ²/(2G)) · 2π (sinh(b/ℓ) - sinh(a/ℓ))`。 -/
theorem neck_volumeAction_eq_slope (l G : ℝ) (hl : l ≠ 0) (a b : ℝ) :
    volumeAction G (neckArea l a b)
      = l ^ 2 / (2 * G) * (2 * π * (sinh (b / l) - sinh (a / l))) := by
  rw [neck_volumeAction_eq_boundary l G hl a b,
    neck_boundaryIntegral_eq l hl b, neck_boundaryIntegral_eq l hl a]
  ring

/-! ### Gauss–Bonnet 公式の帰結（多角形領域）

一般の領域に対する Gauss–Bonnet 公式は、曲率項を `-A/ℓ²`
（`K = -1/ℓ²`）として仮定 `hGB` の形で型に明示する。
境界積分を `kInt`、角の欠損の和を `defect` と書く。 -/

/-- Gauss–Bonnet 公式 `-A/ℓ² + ∮ k ds + Σ (π - θ_i) = 2πχ` から
面積の表示 `A = ℓ² (∮ k ds + Σ (π - θ_i) - 2πχ)` が従う。 -/
theorem area_eq_of_gaussBonnet {l A kInt defect χ : ℝ} (hl : l ≠ 0)
    (hGB : -A / l ^ 2 + kInt + defect = 2 * π * χ) :
    A = l ^ 2 * (kInt + defect - 2 * π * χ) := by
  have key : A / l ^ 2 = kInt + defect - 2 * π * χ := by linear_combination -hGB
  calc A = l ^ 2 * (A / l ^ 2) := by field_simp <;> ring
    _ = l ^ 2 * (kInt + defect - 2 * π * χ) := by rw [key]

/-- 体積の項の表示:
`A/(2G) = (ℓ²/(2G)) (∮ k ds + Σ (π - θ_i) - 2πχ)`。 -/
theorem volumeAction_eq_of_gaussBonnet {l G A kInt defect χ : ℝ} (hl : l ≠ 0)
    (hGB : -A / l ^ 2 + kInt + defect = 2 * π * χ) :
    volumeAction G A
      = l ^ 2 / (2 * G) * (kInt + defect - 2 * π * χ) := by
  unfold volumeAction
  rw [area_eq_of_gaussBonnet hl hGB]
  ring

/-- 測地線で囲まれた領域（境界積分 `∮ k ds = 0`）では、体積の項は
内角と Euler 標数だけで決まる:
`A/(2G) = (ℓ²/(2G)) (Σ (π - θ_i) - 2πχ)`。 -/
theorem volumeAction_geodesic {n : ℕ} {l G A kInt χ : ℝ} {θ : Fin n → ℝ}
    (hl : l ≠ 0)
    (hGB : -A / l ^ 2 + kInt + angleDefectSum θ = 2 * π * χ)
    (hk : kInt = 0) :
    volumeAction G A
      = l ^ 2 / (2 * G) * (angleDefectSum θ - 2 * π * χ) := by
  rw [volumeAction_eq_of_gaussBonnet hl hGB, hk]
  ring

/-- 体積の項の分解: 境界と角の寄与と位相の項 `-πℓ²χ/G` の和。 -/
theorem volumeAction_decomp {l G A kInt defect χ : ℝ}
    (hl : l ≠ 0) (hG : G ≠ 0)
    (hGB : -A / l ^ 2 + kInt + defect = 2 * π * χ) :
    volumeAction G A
      = l ^ 2 / (2 * G) * (kInt + defect) + topologicalTerm G l χ := by
  have h2G : (2 : ℝ) * G ≠ 0 := mul_ne_zero two_ne_zero hG
  rw [volumeAction_eq_of_gaussBonnet hl hGB]
  unfold topologicalTerm
  field_simp <;> ring

/-! ### 位相の項 -/

/-- `χ = 1` の位相の項は `-πℓ²/G`。 -/
theorem topologicalTerm_chi_one (G l : ℝ) :
    topologicalTerm G l 1 = -(π * l ^ 2 / G) := by
  unfold topologicalTerm
  ring

/-- `χ = 1` の位相の項は負である（`G > 0`、`ℓ ≠ 0`）。 -/
theorem topologicalTerm_chi_one_neg {G l : ℝ} (hG : 0 < G) (hl : l ≠ 0) :
    topologicalTerm G l 1 < 0 := by
  rw [topologicalTerm_chi_one]
  have hpos : 0 < π * l ^ 2 / G :=
    div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hl)) hG
  linarith [hpos]

/-- `χ = 1` の位相の項の絶対値は `πℓ²/G`（`G > 0`、`ℓ ≠ 0`）。 -/
theorem abs_topologicalTerm_chi_one {G l : ℝ} (hG : 0 < G) (hl : l ≠ 0) :
    |topologicalTerm G l 1| = π * l ^ 2 / G := by
  rw [topologicalTerm_chi_one, abs_neg]
  exact abs_of_pos
    (div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hl)) hG)

/-! ### 長さによらないこと（平坦な方向） -/

/-- 角の欠損の和と Euler 標数が同じ測地線領域どうしでは、面積が
先験的に異なっても体積の項は等しい。 -/
theorem volumeAction_eq_of_same_defect_chi {l G A₁ A₂ defect χ : ℝ}
    (hl : l ≠ 0)
    (h₁ : -A₁ / l ^ 2 + defect = 2 * π * χ)
    (h₂ : -A₂ / l ^ 2 + defect = 2 * π * χ) :
    volumeAction G A₁ = volumeAction G A₂ := by
  have e₁ := area_eq_of_gaussBonnet (l := l) (A := A₁) (kInt := 0) (defect := defect) (χ := χ) hl (by linear_combination h₁)
  have e₂ := area_eq_of_gaussBonnet (l := l) (A := A₂) (kInt := 0) (defect := defect) (χ := χ) hl (by linear_combination h₂)
  unfold volumeAction
  rw [e₁, e₂]

/-- 内角の組と Euler 標数が同じ測地線領域どうしでは体積の項は等しい。 -/
theorem volumeAction_eq_of_same_angles_chi {n : ℕ}
    {l G A₁ A₂ k₁ k₂ χ : ℝ} {θ : Fin n → ℝ} (hl : l ≠ 0)
    (h₁ : -A₁ / l ^ 2 + k₁ + angleDefectSum θ = 2 * π * χ) (hk₁ : k₁ = 0)
    (h₂ : -A₂ / l ^ 2 + k₂ + angleDefectSum θ = 2 * π * χ) (hk₂ : k₂ = 0) :
    volumeAction G A₁ = volumeAction G A₂ :=
  volumeAction_eq_of_same_defect_chi (l := l) (G := G) (A₁ := A₁) (A₂ := A₂)
    (defect := angleDefectSum θ) (χ := χ) hl
    (by rw [hk₁] at h₁; linear_combination h₁) (by rw [hk₂] at h₂; linear_combination h₂)

/-- 首の長さ `L` の族について、角の欠損の和と Euler 標数が
`L` によらなければ、体積の項は `L` の関数として定数であり、
微分は消える。長さは体積の項の平坦な方向である。 -/
theorem volumeAction_flat_direction {l G defect χ : ℝ} (hl : l ≠ 0)
    (A : ℝ → ℝ) (hA : ∀ L : ℝ, -A L / l ^ 2 + defect = 2 * π * χ)
    (L : ℝ) :
    HasDerivAt (fun L => volumeAction G (A L)) 0 L := by
  have hconst : (fun L => volumeAction G (A L))
      = fun _ => l ^ 2 / (2 * G) * (defect - 2 * π * χ) := by
    funext L
    unfold volumeAction
    rw [area_eq_of_gaussBonnet (l := l) (A := A L) (kInt := 0) (defect := defect) (χ := χ) hl (by linear_combination hA L)]
    ring
  rw [hconst]
  exact hasDerivAt_const L _

/-- 平坦な方向の定数性: 長さの異なる二つの値でも体積の項は等しい。 -/
theorem volumeAction_const_in_length {l G defect χ : ℝ} (hl : l ≠ 0)
    (A : ℝ → ℝ) (hA : ∀ L : ℝ, -A L / l ^ 2 + defect = 2 * π * χ)
    (L₁ L₂ : ℝ) :
    volumeAction G (A L₁) = volumeAction G (A L₂) :=
  volumeAction_eq_of_same_defect_chi hl (hA L₁) (hA L₂)

/-! ### 作用密度との同定 -/

/-- 体積の項の密度表示:
`(1/(8πGℓ²)) · 4πℓ² · A = A/(2G)`。 -/
theorem volumeAction_eq_prefactor {G l A : ℝ} (hG : G ≠ 0) (hl : l ≠ 0) :
    1 / (8 * π * G * l ^ 2) * (4 * π * l ^ 2) * A = volumeAction G A := by
  show 1 / (8 * π * G * l ^ 2) * (4 * π * l ^ 2) * A = A / (2 * G)
  exact CFT.DS.ds2_neck_action G l A hG hl

/-! ### 組立て -/

/-- 首の作用は角と位相で決まる。

仮定として型に明示するもの:
* `hVol`: 体積の項 `Svol` の密度表示への同定
  （`R = 0` の磁場だけの首の縮約。境界の Gibbons–Hawking–York 項は
  `Svol` に含まれない）。
* `hGB`: 領域に対する Gauss–Bonnet 公式（曲率項は `K = -1/ℓ²` により
  `-A/ℓ²`）。一般の多角形領域に対する公式そのものはここでは仮定であり、
  歪み積の帯については円環型の公式を別途証明して連言に含める。
* `hk`: 境界が測地線であること（境界積分が消えること）。

結論: 体積の項は `A/(2G)` であり、内角と Euler 標数だけで決まり、
位相の項 `-πℓ²χ/G`（`χ = 1` で `-πℓ²/G`）に分解し、同じ内角と位相を
持つ領域どうしで等しく、長さの関数として微分が消える。あわせて
歪み積の帯については、面積の境界表示、円環型 Gauss–Bonnet 公式、
`A = -ℓ²∫∫ K dA`、各点の曲率 `K = -1/ℓ²` を述べる。 -/
theorem neck_action_gauss_bonnet_headline {n : ℕ}
    (l G a b A kInt χ Svol : ℝ) (θ : Fin n → ℝ)
    (hl : l ≠ 0) (hG : G ≠ 0)
    (hVol : Svol = 1 / (8 * π * G * l ^ 2) * (4 * π * l ^ 2) * A)
    (hGB : -A / l ^ 2 + kInt + angleDefectSum θ = 2 * π * χ)
    (hk : kInt = 0) :
    Svol = volumeAction G A
    ∧ volumeAction G A
        = l ^ 2 / (2 * G) * (angleDefectSum θ - 2 * π * χ)
    ∧ volumeAction G A
        = l ^ 2 / (2 * G) * (kInt + angleDefectSum θ)
          + topologicalTerm G l χ
    ∧ topologicalTerm G l 1 = -(π * l ^ 2 / G)
    ∧ (∀ A' : ℝ, -A' / l ^ 2 + angleDefectSum θ = 2 * π * χ →
        volumeAction G A' = volumeAction G A)
    ∧ (∀ A' : ℝ → ℝ,
        (∀ L : ℝ, -A' L / l ^ 2 + angleDefectSum θ = 2 * π * χ) →
        ∀ L : ℝ, HasDerivAt (fun L => volumeAction G (A' L)) 0 L)
    ∧ neckArea l a b
        = l ^ 2 * (CFT.WarpedSurface.boundaryIntegral (neckProfile l) b
            - CFT.WarpedSurface.boundaryIntegral (neckProfile l) a)
    ∧ (∫ _θ in (0 : ℝ)..(2 * π),
          ∫ x in a..b, CFT.WarpedSurface.curvatureDensity (neckProfile l) x)
        + CFT.WarpedSurface.boundaryIntegral (neckProfile l) b
        - CFT.WarpedSurface.boundaryIntegral (neckProfile l) a
        = 2 * π * (0 : ℝ)
    ∧ neckArea l a b
        = -l ^ 2 * (∫ _θ in (0 : ℝ)..(2 * π),
            ∫ x in a..b, CFT.WarpedSurface.curvatureDensity (neckProfile l) x)
    ∧ (∀ x : ℝ,
        CFT.WarpedSurface.gaussianCurvature (neckProfile l) x
          = -1 / l ^ 2) := by
  refine ⟨?_, volumeAction_geodesic hl hGB hk,
    volumeAction_decomp hl hG hGB, topologicalTerm_chi_one G l, ?_, ?_,
    neckArea_eq_boundary l hl a b, neck_gauss_bonnet_annulus l hl a b,
    neckArea_eq_neg_l_sq_total_curvature l hl a b,
    fun x => neck_curvature l hl x⟩
  · rw [hVol]
    exact volumeAction_eq_prefactor hG hl
  · intro A' hA'
    exact volumeAction_eq_of_same_defect_chi hl hA' (by linarith [hGB, hk])
  · intro A' hA' L
    exact volumeAction_flat_direction hl A' hA' L

end CFT.NeckActionGaussBonnet
