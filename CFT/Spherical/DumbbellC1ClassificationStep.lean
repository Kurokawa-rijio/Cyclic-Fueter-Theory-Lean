/-
  円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の分類への段

  正則な弧（`r′ ≠ 0` の区間）と特異解（首 `r ≡ ±ℓ`）の貼り合わせとして
  `C¹` 解を列挙する分類に向け、次の三つを示す。

  1. `r′` が消えない区間では `r′` の符号は一定である（中間値の定理）。
  2. その区間では `r` は狭義単調増加か狭義単調減少のどちらかである。
  3. 各点は、正則（`r′ ≠ 0`、`|r| < ℓ` で、近傍でも `r′` の符号と
     `|r| < ℓ` が保たれる）か、特異（`r′ = 0` かつ `r = ±ℓ`）かの
     どちらかである。

  正則な弧が帽子の弧 `r = ℓ sin((x − a)/ℓ)` に一致すること、および
  特異点での貼り合わせ方の列挙は含まない。
-/
import CFT.Spherical.DumbbellShapeConstraintC1
import Mathlib.Analysis.Calculus.MeanValue

open Real Set Filter Topology

namespace CFT.DumbbellC1Class

/-- `r′` が消えない区間では `r′` の符号は一定である。
    仮定：区間が空でないこと、`r′` の区間上の連続性、区間上で `r′ ≠ 0` -/
theorem rp_sign_const {rp : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hcont : ContinuousOn rp (Ioo p q)) (hne : ∀ s ∈ Ioo p q, rp s ≠ 0) :
    (∀ s ∈ Ioo p q, 0 < rp s) ∨ (∀ s ∈ Ioo p q, rp s < 0) := by
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  have key : ∀ s ∈ Ioo p q,
      (0 < rp ((p + q) / 2) → 0 < rp s) ∧ (rp ((p + q) / 2) < 0 → rp s < 0) := by
    intro s hs
    have hsub : uIcc ((p + q) / 2) s ⊆ Ioo p q := by
      intro y hy
      exact ⟨by
        rcases le_total ((p + q) / 2) s with h | h
        · rw [uIcc_of_le h] at hy; linarith [hy.1, hm.1]
        · rw [uIcc_of_ge h] at hy; linarith [hy.1, hs.1], by
        rcases le_total ((p + q) / 2) s with h | h
        · rw [uIcc_of_le h] at hy; linarith [hy.2, hs.2]
        · rw [uIcc_of_ge h] at hy; linarith [hy.2, hm.2]⟩
    constructor
    · intro hpos
      by_contra hnot
      have hsneg : rp s < 0 := lt_of_le_of_ne (le_of_not_gt hnot) (hne s hs)
      have h0mem : (0 : ℝ) ∈ uIcc (rp ((p + q) / 2)) (rp s) := by
        rw [uIcc_of_ge (le_of_lt (lt_trans hsneg hpos))]
        exact ⟨hsneg.le, hpos.le⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hcont.mono hsub) h0mem
      exact hne c (hsub hc) hfc
    · intro hneg
      by_contra hnot
      have hspos : 0 < rp s := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm (hne s hs))
      have h0mem : (0 : ℝ) ∈ uIcc (rp ((p + q) / 2)) (rp s) := by
        rw [uIcc_of_le (le_of_lt (lt_trans hneg hspos))]
        exact ⟨hneg.le, hspos.le⟩
      obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hcont.mono hsub) h0mem
      exact hne c (hsub hc) hfc
  rcases lt_or_gt_of_ne (hne _ hm) with h | h
  · exact Or.inr (fun s hs => (key s hs).2 h)
  · exact Or.inl (fun s hs => (key s hs).1 h)

/-- `r′` が消えない区間では、面積半径 `r` は狭義単調増加か狭義単調減少の
    どちらかである（正則な弧は一方向に進む）。
    仮定：区間が空でないこと、区間上で `r` の微分が `r′` であること、
    `r′` の区間上の連続性、区間上で `r′ ≠ 0` -/
theorem strictMono_or_strictAnti_of_rp_ne_zero {r rp : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hdr : ∀ s ∈ Ioo p q, HasDerivAt r (rp s) s)
    (hcont : ContinuousOn rp (Ioo p q)) (hne : ∀ s ∈ Ioo p q, rp s ≠ 0) :
    StrictMonoOn r (Ioo p q) ∨ StrictAntiOn r (Ioo p q) := by
  rcases rp_sign_const hpq hcont hne with hpos | hneg
  · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Ioo p q) ?_ ?_)
    · intro s hs
      exact (hdr s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hdr s hs).deriv]
      exact hpos s hs
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Ioo p q) ?_ ?_)
    · intro s hs
      exact (hdr s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hdr s hs).deriv]
      exact hneg s hs

/-- 円の方程式の `C¹` 解の各点は、正則（`r′ ≠ 0`、`|r| < ℓ` で、近傍でも
    `r′` の符号と `|r| < ℓ` が保たれる）か、特異（`r′ = 0` かつ
    `r = ℓ` または `r = −ℓ`、すなわち首の値）かのどちらかである。
    仮定：`0 < ℓ`、`r′` の連続性、各点で円の方程式 -/
theorem regular_or_singular {r rp : ℝ → ℝ} {l x : ℝ} (hl : 0 < l)
    (hcont : Continuous rp) (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    (rp x ≠ 0 ∧ |r x| < l ∧
      ∀ᶠ y in 𝓝 x, (0 < rp y ↔ 0 < rp x) ∧ |r y| < l) ∨
    (rp x = 0 ∧ (r x = l ∨ r x = -l)) := by
  by_cases hx : rp x = 0
  · exact Or.inr ⟨hx, (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc x)).mp hx⟩
  · refine Or.inl ⟨hx, CFT.DumbbellC1.abs_r_lt_of_rp_ne_zero hl (hcirc x) hx, ?_⟩
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hev : ∀ᶠ y in 𝓝 x, rp y < 0 := hcont.continuousAt (Iio_mem_nhds hneg)
      filter_upwards [hev] with y hy
      exact ⟨⟨fun h => absurd h (not_lt.mpr hy.le),
              fun h => absurd h (not_lt.mpr hneg.le)⟩,
        CFT.DumbbellC1.abs_r_lt_of_rp_ne_zero hl (hcirc y) (ne_of_lt hy)⟩
    · have hev : ∀ᶠ y in 𝓝 x, 0 < rp y := hcont.continuousAt (Ioi_mem_nhds hpos)
      filter_upwards [hev] with y hy
      exact ⟨⟨fun _ => hpos, fun _ => hy⟩,
        CFT.DumbbellC1.abs_r_lt_of_rp_ne_zero hl (hcirc y) (ne_of_gt hy)⟩

end CFT.DumbbellC1Class
