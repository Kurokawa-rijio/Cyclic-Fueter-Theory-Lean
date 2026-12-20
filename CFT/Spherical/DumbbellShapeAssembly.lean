/-
  ダンベルの形と有限時間崩壊の組立て（各点の水準）。

  * 時間対称・`W = r'`・共形平坦（`1 − W² = ℓ²(1 − W²)²/r²`、`W² ≠ 1`）なら
    各点で円の方程式 `r² + ℓ²r'² = ℓ²` が成り立ち、2 回微分できる点では
    `r' = 0`（首、包絡線）か `r'' = −r/ℓ²`（帽子）のどちらかである。
  * 帽子 `r = ℓ sin(x/ℓ)`、`W = cos(x/ℓ)` は接合 `x = πℓ/2` で首の点 `(ℓ, 0)` に達し、
    そこで `W` の微分は `−1/ℓ`（首の側の微分 `0` と異なる）。
  * 中心の式の解は、静止した初期値 `r(τ₁) = r₁ > 0`、`ṙ(τ₁) = 0` から、
    時刻 `τ₁ + πr₁/2` までに `r = 0` に達する。

  `C¹` 解すべての分類（正則な解と特異解の貼り合わせ方の列挙）は含まない。
-/
import CFT.Spherical.NeckThroatCollapse
import CFT.Spherical.DumbbellShapeCircle

open Real Set

namespace CFT.DumbbellAssembly

/-- 共形平坦な切り口の各点：円の方程式と、帽子／首の二分法。
    仮定：`ℓ ≠ 0`、`r x ≠ 0`、`1 − W² ≠ 0`、共形平坦の式、`W = r' x`、
    円の方程式が全点で成り立つこと、`r` と `r'` の微分可能性 -/
theorem circle_and_branch {r r' : ℝ → ℝ} {l x r'' W : ℝ} (hl : l ≠ 0)
    (hr : r x ≠ 0) (hW : 1 - W ^ 2 ≠ 0)
    (hflat : 1 - W ^ 2 = l ^ 2 * (1 - W ^ 2) ^ 2 / r x ^ 2)
    (hWr : W = r' x)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * r' y ^ 2 = l ^ 2)
    (hdr : HasDerivAt r (r' x) x) (hdr' : HasDerivAt r' r'' x) :
    r x ^ 2 + l ^ 2 * r' x ^ 2 = l ^ 2 ∧ (r' x = 0 ∨ r'' = -r x / l ^ 2) := by
  have h := CFT.DS.ds_circle_of_flat (r x) W l hr hW hflat
  rw [hWr] at h
  exact ⟨h, CFT.DS.ds_branch hl hcirc hdr hdr'⟩

/-- 帽子は接合 `x = πℓ/2` で首の点 `(ℓ, 0)` に達し、円の上にある。仮定：`ℓ ≠ 0` -/
theorem cap_reaches_neck_point (l : ℝ) (hl : l ≠ 0) :
    l * sin (π * l / 2 / l) = l ∧ cos (π * l / 2 / l) = 0 ∧
      (l * sin (π * l / 2 / l)) ^ 2 + l ^ 2 * cos (π * l / 2 / l) ^ 2 = l ^ 2 := by
  have h : π * l / 2 / l = π / 2 := by field_simp; ring
  refine ⟨?_, ?_, CFT.DS.ds_cap_on_circle l (π * l / 2)⟩
  · rw [h, sin_pi_div_two]; ring
  · rw [h, cos_pi_div_two]

/-- 接合での `W` の微分の跳び：帽子の側 `W = cos(x/ℓ)` の微分は `−1/ℓ`、
    首の側（定数 `0`）の微分は `0`。仮定：`ℓ ≠ 0` -/
theorem w_deriv_jump_at_junction (l : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun x => cos (x / l)) (-1 / l) (π * l / 2) ∧
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (π * l / 2) := by
  have h : π * l / 2 / l = π / 2 := by field_simp; ring
  constructor
  · have hd := (hasDerivAt_cos (π * l / 2 / l)).comp (π * l / 2)
      ((hasDerivAt_id (π * l / 2)).div_const l)
    convert hd using 1
    rw [h, sin_pi_div_two]
    ring
  · exact hasDerivAt_const _ _

/-- 有限時間崩壊：中心の式の解は `τ₁ + πr₁/2` までに `r = 0` に達し、
    その時刻は `τ₁` より後である。
    仮定：`r₁ > 0`、`r` と `ṙ` の微分可能性、加速度の式、
    `ℓ² ≤ 2κ` と `κ ≤ W²r²`、`ṙ(τ₁) = 0`、`r(τ₁) = r₁` -/
theorem collapse_before_half_period (r rp W : ℝ → ℝ) (l κ τ₁ r₁ : ℝ) (hr₁ : 0 < r₁)
    (h1 : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2), HasDerivAt r (rp τ) τ)
    (h2 : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2),
      HasDerivAt rp (CFT.Z9.acc l (r τ) (rp τ) (W τ)) τ)
    (hk : l ^ 2 ≤ 2 * κ)
    (hW : ∀ τ ∈ Icc τ₁ (τ₁ + π * r₁ / 2), κ ≤ W τ ^ 2 * r τ ^ 2)
    (h0 : rp τ₁ = 0) (hr : r τ₁ = r₁) :
    ∃ T, τ₁ < T ∧ T ≤ τ₁ + π * r₁ / 2 ∧ r T = 0 := by
  obtain ⟨T, hT, hrT⟩ := CFT.Z9.z9_reaches_zero r rp W l κ τ₁ r₁ hr₁ h1 h2 hk hW h0 hr
  refine ⟨T, ?_, hT.2, hrT⟩
  rcases eq_or_lt_of_le hT.1 with heq | hlt
  · exfalso
    rw [← heq, hr] at hrT
    exact hr₁.ne' hrT
  · exact hlt

end CFT.DumbbellAssembly
