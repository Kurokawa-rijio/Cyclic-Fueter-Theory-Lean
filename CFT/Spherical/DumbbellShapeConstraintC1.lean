/-
  ダンベルの形:拘束からの円の導出と、`C¹` 解の部品

  時間対称な切り口で Misner–Sharp の質量は `m = (r/2)(1 − r′²)` であり、
  `W = r′` のとき共形平坦の条件は `2mr = ℓ²(1 − W²)²` である。
  この二つから、共形平坦の式 `1 − W² = ℓ²(1 − W²)²/r²` と円の方程式
  `r² + ℓ²r′² = ℓ²` が従う（`W² ≠ 1` のとき）。逆に円の方程式からは
  `2mr = ℓ²(1 − W²)²` が従う。

  円の方程式の `C¹` 解については次を示す:各点で `|r| ≤ ℓ`、`|r′| ≤ 1` で、
  `r′ = 0` であるのは `r = ±ℓ` のときに限る。帽子の族
  `r = ℓ sin((x − a)/ℓ)` と首 `r ≡ ℓ` は解であり、帽子と首を接合
  `x = πℓ/2` でつないだ関数は円の方程式をみたし、`C¹` であるが、
  その微分は接合で微分できない（`C²` でない）。`C¹` 解すべての分類
  （正則な弧と特異解の貼り合わせ方の列挙）は含まない。
-/
import CFT.Spherical.DumbbellShapeCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Set Filter Topology

namespace CFT.DumbbellC1

/-! ### 拘束と共形平坦から円の方程式 -/

/-- 質量の形 `m = (r/2)(1 − W²)`（時間対称・`W = r′`）と共形平坦
    `2mr = ℓ²(1 − W²)²` から、共形平坦の式 `1 − W² = ℓ²(1 − W²)²/r²` が従う。
    仮定：`r ≠ 0` -/
theorem flat_eq_of_mass (r W l m : ℝ) (hr : r ≠ 0)
    (hm : m = r / 2 * (1 - W ^ 2))
    (hflat : 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2) :
    1 - W ^ 2 = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hr)]
  linear_combination hflat - 2 * r * hm

/-- 質量の形と共形平坦から円の方程式 `r² + ℓ²W² = ℓ²` が従う。
    仮定：`r ≠ 0`、`1 − W² ≠ 0` -/
theorem circle_of_constraint_flat (r W l m : ℝ) (hr : r ≠ 0) (hW : 1 - W ^ 2 ≠ 0)
    (hm : m = r / 2 * (1 - W ^ 2))
    (hflat : 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2) :
    r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2 :=
  CFT.DS.ds_circle_of_flat r W l hr hW (flat_eq_of_mass r W l m hr hm hflat)

/-- 逆向き:質量の形のもとで円の方程式からは共形平坦 `2mr = ℓ²(1 − W²)²` が従う -/
theorem flat_of_circle (r W l m : ℝ)
    (hm : m = r / 2 * (1 - W ^ 2))
    (hcirc : r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2) :
    2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2 := by
  linear_combination 2 * r * hm + (1 - W ^ 2) * hcirc

/-- 質量の形のもとで、円の方程式と共形平坦は同値である。
    仮定：`r ≠ 0`、`1 − W² ≠ 0` -/
theorem circle_iff_flat (r W l m : ℝ) (hr : r ≠ 0) (hW : 1 - W ^ 2 ≠ 0)
    (hm : m = r / 2 * (1 - W ^ 2)) :
    r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2 ↔ 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2 :=
  ⟨flat_of_circle r W l m hm, circle_of_constraint_flat r W l m hr hW hm⟩

/-- 切り口全体:各点で質量の形と共形平坦が成り立てば、各点で円の方程式が成り立つ。
    仮定：各点で `r ≠ 0`、`1 − r′² ≠ 0` -/
theorem circle_forall_of_constraint {r rp m : ℝ → ℝ} {l : ℝ}
    (hr : ∀ y, r y ≠ 0) (hW : ∀ y, 1 - rp y ^ 2 ≠ 0)
    (hm : ∀ y, m y = r y / 2 * (1 - rp y ^ 2))
    (hflat : ∀ y, 2 * m y * r y = l ^ 2 * (1 - rp y ^ 2) ^ 2) :
    ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2 :=
  fun y => circle_of_constraint_flat (r y) (rp y) l (m y) (hr y) (hW y) (hm y) (hflat y)

/-- 拘束・共形平坦からの組立て:円の方程式と、2 回微分できる点での
    帽子／首の二分法。仮定：`ℓ ≠ 0`、各点で `r ≠ 0`、`1 − r′² ≠ 0`、
    質量の形、共形平坦、`r` と `r′` の微分可能性 -/
theorem circle_and_branch_of_constraint {r rp m : ℝ → ℝ} {l x r'' : ℝ} (hl : l ≠ 0)
    (hr : ∀ y, r y ≠ 0) (hW : ∀ y, 1 - rp y ^ 2 ≠ 0)
    (hm : ∀ y, m y = r y / 2 * (1 - rp y ^ 2))
    (hflat : ∀ y, 2 * m y * r y = l ^ 2 * (1 - rp y ^ 2) ^ 2)
    (hdr : HasDerivAt r (rp x) x) (hdr' : HasDerivAt rp r'' x) :
    r x ^ 2 + l ^ 2 * rp x ^ 2 = l ^ 2 ∧ (rp x = 0 ∨ r'' = -r x / l ^ 2) :=
  ⟨circle_forall_of_constraint hr hW hm hflat x,
    CFT.DS.ds_branch hl (circle_forall_of_constraint hr hW hm hflat) hdr hdr'⟩

/-! ### 円の方程式の解の各点の性質 -/

/-- 円の方程式のもとで `|r| ≤ ℓ` かつ `|r′| ≤ 1`。仮定：`0 < ℓ` -/
theorem bounds_of_circle {r rp l : ℝ} (hl : 0 < l)
    (h : r ^ 2 + l ^ 2 * rp ^ 2 = l ^ 2) : |r| ≤ l ∧ |rp| ≤ 1 := by
  have h1 : r ^ 2 ≤ l ^ 2 := by
    have := mul_nonneg (sq_nonneg l) (sq_nonneg rp)
    linarith
  have h2 : rp ^ 2 ≤ 1 := by
    have hl2 : (0 : ℝ) < l ^ 2 := pow_pos hl 2
    have h3 : l ^ 2 * rp ^ 2 ≤ l ^ 2 := by
      have := sq_nonneg r
      linarith
    have h4 : l ^ 2 * rp ^ 2 ≤ l ^ 2 * 1 := by rw [mul_one]; exact h3
    exact (mul_le_mul_left hl2).mp h4
  exact ⟨abs_le_of_sq_le_sq h1 hl.le, (sq_le_one_iff_abs_le_one rp).mp h2⟩

/-- 円の方程式のもとで、`r′ = 0` であるのは `r = ℓ` または `r = −ℓ` のときに限る。
    仮定：`ℓ ≠ 0` -/
theorem rp_eq_zero_iff {r rp l : ℝ} (hl : l ≠ 0)
    (h : r ^ 2 + l ^ 2 * rp ^ 2 = l ^ 2) : rp = 0 ↔ r = l ∨ r = -l := by
  constructor
  · intro h0
    rw [h0] at h
    have h' : r ^ 2 = l ^ 2 := by simpa using h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h'
  · intro hr
    have hsq : r ^ 2 = l ^ 2 := by
      rcases hr with h1 | h1 <;> rw [h1] <;> ring
    have h3 : l ^ 2 * rp ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h4) hl
    · exact (pow_eq_zero_iff two_ne_zero).mp h4

/-- 円の方程式のもとで `r′ ≠ 0` なら `|r| < ℓ`（首の点の外では円板の内側）。
    仮定：`0 < ℓ` -/
theorem abs_r_lt_of_rp_ne_zero {r rp l : ℝ} (hl : 0 < l)
    (h : r ^ 2 + l ^ 2 * rp ^ 2 = l ^ 2) (h0 : rp ≠ 0) : |r| < l := by
  have hpos : 0 < l ^ 2 * rp ^ 2 :=
    mul_pos (pow_pos hl 2) (lt_of_le_of_ne (sq_nonneg rp) (Ne.symm (pow_ne_zero 2 h0)))
  have h1 : r ^ 2 < l ^ 2 := by linarith
  exact abs_lt_of_sq_lt_sq h1 hl.le

/-! ### 帽子の族と首 -/

/-- 帽子の族 `r = ℓ sin((x − a)/ℓ)` の微分は `cos((x − a)/ℓ)` で、
    円の方程式をみたす。仮定：`ℓ ≠ 0` -/
theorem cap_family (l a x : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun t => l * sin ((t - a) / l)) (cos ((x - a) / l)) x ∧
      (l * sin ((x - a) / l)) ^ 2 + l ^ 2 * cos ((x - a) / l) ^ 2 = l ^ 2 := by
  refine ⟨?_, CFT.DS.ds_cap_on_circle l (x - a)⟩
  have h := (((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const l).sin.const_mul l
  convert h using 1
  field_simp

/-- 首 `r ≡ ℓ` の微分は `0` で、円の方程式をみたす -/
theorem neck_const (l x : ℝ) :
    HasDerivAt (fun _ : ℝ => l) 0 x ∧ l ^ 2 + l ^ 2 * (0 : ℝ) ^ 2 = l ^ 2 :=
  ⟨hasDerivAt_const x l, by ring⟩

/-- 帽子 `r = ℓ sin(x/ℓ)` の微分。仮定：`ℓ ≠ 0` -/
theorem cap_hasDeriv (l x : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun t => l * sin (t / l)) (cos (x / l)) x := by
  have h := ((hasDerivAt_id x).div_const l).sin.const_mul l
  convert h using 1
  field_simp

/-- `W = cos(x/ℓ)` の微分は `−sin(x/ℓ)/ℓ`。仮定：`ℓ ≠ 0` -/
theorem cos_hasDeriv (l x : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun t => cos (t / l)) (-sin (x / l) / l) x := by
  have h := ((hasDerivAt_id x).div_const l).cos
  convert h using 1
  simp [div_eq_mul_inv, mul_comm]

/-! ### 帽子と首の `C¹` 貼り合わせ -/

/-- 帽子と首を接合 `x = πℓ/2` でつないだ面積半径 -/
noncomputable def capNeck (l x : ℝ) : ℝ := if x ≤ π * l / 2 then l * sin (x / l) else l

/-- つないだ面積半径の微分の候補:帽子の側 `cos(x/ℓ)`、首の側 `0` -/
noncomputable def capNeckDeriv (l x : ℝ) : ℝ := if x ≤ π * l / 2 then cos (x / l) else 0

/-- つないだ関数は各点で円の方程式をみたす。仮定：`ℓ ≠ 0` -/
theorem capNeck_circle (l x : ℝ) (hl : l ≠ 0) :
    capNeck l x ^ 2 + l ^ 2 * capNeckDeriv l x ^ 2 = l ^ 2 := by
  unfold capNeck capNeckDeriv
  by_cases hx : x ≤ π * l / 2
  · rw [if_pos hx, if_pos hx]
    exact CFT.DS.ds_cap_on_circle l x
  · rw [if_neg hx, if_neg hx]
    ring

/-- つないだ関数は接合でも微分でき、微分は `capNeckDeriv` である。
    仮定：`ℓ ≠ 0` -/
theorem capNeck_hasDeriv (l x : ℝ) (hl : l ≠ 0) :
    HasDerivAt (capNeck l) (capNeckDeriv l x) x := by
  have ha : π * l / 2 / l = π / 2 := by field_simp; ring
  rcases lt_trichotomy x (π * l / 2) with hx | hx | hx
  · have hev : capNeck l =ᶠ[𝓝 x] fun t => l * sin (t / l) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      unfold capNeck
      rw [if_pos ht.le]
    have hd : capNeckDeriv l x = cos (x / l) := by
      unfold capNeckDeriv
      rw [if_pos hx.le]
    rw [hd]
    exact (cap_hasDeriv l x hl).congr_of_eventuallyEq hev
  · subst hx
    have hd : capNeckDeriv l (π * l / 2) = 0 := by
      unfold capNeckDeriv
      rw [if_pos le_rfl, ha, cos_pi_div_two]
    rw [hd]
    have hleft : HasDerivWithinAt (capNeck l) 0 (Iic (π * l / 2)) (π * l / 2) := by
      have hev : capNeck l =ᶠ[𝓝[Iic (π * l / 2)] (π * l / 2)] fun t => l * sin (t / l) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        unfold capNeck
        rw [if_pos (mem_Iic.mp ht)]
      have hcap : HasDerivAt (fun t => l * sin (t / l)) 0 (π * l / 2) := by
        have h := cap_hasDeriv l (π * l / 2) hl
        rw [ha, cos_pi_div_two] at h
        exact h
      exact hcap.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev (mem_Iic.mpr le_rfl)
    have hright : HasDerivWithinAt (capNeck l) 0 (Ici (π * l / 2)) (π * l / 2) := by
      have hev : capNeck l =ᶠ[𝓝[Ici (π * l / 2)] (π * l / 2)] fun _ : ℝ => l := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        unfold capNeck
        by_cases hle : t ≤ π * l / 2
        · rw [if_pos hle]
          have hteq : t = π * l / 2 := le_antisymm hle ht
          rw [hteq, ha, sin_pi_div_two, mul_one]
        · rw [if_neg hle]
      exact (hasDerivAt_const (π * l / 2) l).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        hev (mem_Ici.mpr le_rfl)
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt univ_mem
  · have hev : capNeck l =ᶠ[𝓝 x] fun _ : ℝ => l := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold capNeck
      rw [if_neg (not_le.mpr ht)]
    have hd : capNeckDeriv l x = 0 := by
      unfold capNeckDeriv
      rw [if_neg (not_le.mpr hx)]
    rw [hd]
    exact (hasDerivAt_const x l).congr_of_eventuallyEq hev

/-- つないだ関数の微分は連続である（`C¹`）。仮定：`ℓ ≠ 0` -/
theorem capNeckDeriv_continuous (l : ℝ) (hl : l ≠ 0) : Continuous (capNeckDeriv l) := by
  have ha : π * l / 2 / l = π / 2 := by field_simp; ring
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x (π * l / 2) with hx | hx | hx
  · have hev : (fun t => cos (t / l)) =ᶠ[𝓝 x] capNeckDeriv l := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      unfold capNeckDeriv
      rw [if_pos ht.le]
    exact (cos_hasDeriv l x hl).continuousAt.congr hev
  · subst hx
    have hd : capNeckDeriv l (π * l / 2) = 0 := by
      unfold capNeckDeriv
      rw [if_pos le_rfl, ha, cos_pi_div_two]
    show Tendsto (capNeckDeriv l) (𝓝 (π * l / 2)) (𝓝 (capNeckDeriv l (π * l / 2)))
    rw [hd]
    apply squeeze_zero_norm' (a := fun t => |t - π * l / 2| / |l|)
    · filter_upwards with t
      by_cases ht : t ≤ π * l / 2
      · have hval : capNeckDeriv l t = cos (t / l) := by
          unfold capNeckDeriv
          rw [if_pos ht]
        have hcos : cos (t / l) = sin ((π * l / 2 - t) / l) := by
          have e : (π * l / 2 - t) / l = π / 2 - t / l := by field_simp
          rw [e, sin_pi_div_two_sub]
        rw [hval, hcos, Real.norm_eq_abs]
        calc |sin ((π * l / 2 - t) / l)| ≤ |(π * l / 2 - t) / l| := abs_sin_le_abs
          _ = |t - π * l / 2| / |l| := by rw [abs_div, abs_sub_comm]
      · have hval : capNeckDeriv l t = 0 := by
          unfold capNeckDeriv
          rw [if_neg ht]
        rw [hval]
        simp only [norm_zero]
        exact div_nonneg (abs_nonneg _) (abs_nonneg _)
    · have hg : ContinuousAt (fun t => |t - π * l / 2| / |l|) (π * l / 2) :=
        ((continuousAt_id.sub continuousAt_const).abs).div_const _
      have := hg.tendsto
      simpa using this
  · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] capNeckDeriv l := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold capNeckDeriv
      rw [if_neg (not_le.mpr ht)]
    exact (hasDerivAt_const x (0 : ℝ)).continuousAt.congr hev

/-- つないだ関数の微分は接合で微分できない（`C¹` で `C²` でない:
    帽子の側の微分は `−1/ℓ`、首の側は `0`）。仮定：`ℓ ≠ 0` -/
theorem capNeckDeriv_not_hasDeriv (l : ℝ) (hl : l ≠ 0) :
    ¬ ∃ d, HasDerivAt (capNeckDeriv l) d (π * l / 2) := by
  have ha : π * l / 2 / l = π / 2 := by field_simp; ring
  rintro ⟨d, hd⟩
  have hleft : d = -1 / l := by
    have hev : capNeckDeriv l =ᶠ[𝓝[Iic (π * l / 2)] (π * l / 2)] fun t => cos (t / l) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold capNeckDeriv
      rw [if_pos (mem_Iic.mp ht)]
    have h1 : HasDerivWithinAt (fun t => cos (t / l)) d (Iic (π * l / 2)) (π * l / 2) :=
      hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev.symm (mem_Iic.mpr le_rfl)
    have h2 : HasDerivWithinAt (fun t => cos (t / l)) (-1 / l) (Iic (π * l / 2)) (π * l / 2) := by
      have h := (cos_hasDeriv l (π * l / 2) hl).hasDerivWithinAt (s := Iic (π * l / 2))
      rw [ha, sin_pi_div_two] at h
      exact h
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Iic _ _ (mem_Iic.mpr le_rfl)) h1 h2
  have hright : d = 0 := by
    have hev : capNeckDeriv l =ᶠ[𝓝[Ici (π * l / 2)] (π * l / 2)] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      unfold capNeckDeriv
      by_cases hle : t ≤ π * l / 2
      · rw [if_pos hle]
        have hteq : t = π * l / 2 := le_antisymm hle ht
        rw [hteq, ha, cos_pi_div_two]
      · rw [if_neg hle]
    have h1 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) d (Ici (π * l / 2)) (π * l / 2) :=
      hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev.symm (mem_Ici.mpr le_rfl)
    have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici (π * l / 2)) (π * l / 2) :=
      (hasDerivAt_const (π * l / 2) (0 : ℝ)).hasDerivWithinAt
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici _ _ (mem_Ici.mpr le_rfl)) h1 h2
  rw [hleft] at hright
  have : (-1 : ℝ) / l ≠ 0 := by
    rw [div_ne_zero_iff]
    exact ⟨by norm_num, hl⟩
  exact this hright

end CFT.DumbbellC1
