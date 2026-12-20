/-
  ダンベルの形:拘束・共形平坦の導出、除外点、包絡線、正則弧の分類

  時間対称な切り口で `W = r′` とし、Misner–Sharp 質量を
  `2m/r = 1 + 2r_u r_v/Ω` で定義する。時間対称な同定
  `1 + 2r_u r_v/Ω = 1 − W²`（入力）のもとで質量の形
  `m = (r/2)(1 − W²)` が従い、Weyl 不変量の消滅からは共形平坦
  `2mr = ℓ²(1 − W²)²` が従う。

  質量の形と共形平坦からは、除外点なしに「円の方程式
  `r² + ℓ²W² = ℓ²`、または `W² = 1`」という二分法が従う。
  `W² = 1` の点では質量の形と共形平坦は円の方程式を含意しない
  （反例を与える）。`r = 0` の点では `W² = 1` が強制される。

  首 `r ≡ ℓ` は帽子の族 `r = ℓ sin((x − a)/ℓ)` の包絡線である:
  首の各点で、値と微分が首に接する帽子が存在し、首そのものは
  帽子の族の元ではない。円の方程式の定数解は `r ≡ ±ℓ` に限る。

  円の方程式の `C¹` 解については、正則な弧（`r′ ≠ 0` の区間）が
  帽子の弧 `r = ℓ sin((x − a)/ℓ)`、`r′ = cos((x − a)/ℓ)` に一致し、
  特異な弧（`r′ = 0` の区間）が定数 `±ℓ` であることを示す。
  特異点での貼り合わせ方（首の区間の長さ、帽子への離脱の向き）の
  列挙は含まない。
-/
import CFT.Spherical.DumbbellC1ClassificationStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Real Set Filter Topology

namespace CFT.DumbbellC1Env

/-! ### 質量の形と共形平坦の導出 -/

/-- Misner–Sharp 質量の定義 `2m/r = 1 + 2r_u r_v/Ω` と時間対称な同定
    `1 + 2r_u r_v/Ω = 1 − W²`（入力）から、質量の形 `m = (r/2)(1 − W²)`
    が従う。仮定：`r ≠ 0` -/
theorem mass_eq_of_ms_time_symm (r ru rv Om W m : ℝ) (hr : r ≠ 0)
    (hms : 2 * m / r = 1 + 2 * ru * rv / Om)
    (hts : 1 + 2 * ru * rv / Om = 1 - W ^ 2) :
    m = r / 2 * (1 - W ^ 2) := by
  have h : 2 * m / r = 1 - W ^ 2 := by rw [hms, hts]
  rw [div_eq_iff hr] at h
  linear_combination h / 2

/-- Misner–Sharp 質量の定義と Weyl 不変量の消滅から、共形平坦
    `2mr = ℓ²(1 − W²)²` が従う。Weyl 不変量の式は
    `CFT.DS.ds_weyl_mass` による。仮定：`r ≠ 0`、`Ω ≠ 0` -/
theorem flat_of_weyl_zero (r ru rv Om W l m : ℝ) (hr : r ≠ 0) (hO : Om ≠ 0)
    (hms : 2 * m / r = 1 + 2 * ru * rv / Om)
    (hweyl : r ^ 2 / Om * (6 * ru * rv / r ^ 2
        - 3 * Om * l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 4 + 2 * Om / r ^ 2) + 1 = 0) :
    2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2 := by
  rw [CFT.DS.ds_weyl_mass r ru rv Om W l hr hO] at hweyl
  have h1 : 1 + 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 := by
    have h3 : (3 : ℝ) * ((1 + 2 * ru * rv / Om) - l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2) = 0 :=
      hweyl
    have h4 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
    linarith [sub_eq_zero.mp h4]
  have h2 : 2 * m / r = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 := by rw [hms, h1]
  calc 2 * m * r = (2 * m / r) * r ^ 2 := by field_simp; ring
    _ = l ^ 2 * (1 - W ^ 2) ^ 2 := by rw [h2]; field_simp

/-! ### 除外点 `r = 0`、`W² = 1` -/

/-- 質量の形と共形平坦からは、除外点なしに、円の方程式か `W² = 1` の
    どちらかが従う。因数分解 `(1 − W²)(r² − ℓ²(1 − W²)) = 0` による -/
theorem circle_or_W_sq_eq_one (r W l m : ℝ)
    (hm : m = r / 2 * (1 - W ^ 2))
    (hflat : 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2) :
    r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2 ∨ W ^ 2 = 1 := by
  have hfact : (1 - W ^ 2) * (r ^ 2 - l ^ 2 * (1 - W ^ 2)) = 0 := by
    linear_combination hflat - 2 * r * hm
  rcases mul_eq_zero.mp hfact with h | h
  · right
    linarith
  · left
    linear_combination sub_eq_zero.mp h

/-- `r = 0` の点では、質量の形と共形平坦から `W² = 1` が強制される。
    仮定：`ℓ ≠ 0` -/
theorem W_sq_eq_one_of_r_eq_zero (W l m : ℝ) (hl : l ≠ 0)
    (hm : m = 0 / 2 * (1 - W ^ 2))
    (hflat : 2 * m * 0 = l ^ 2 * (1 - W ^ 2) ^ 2) :
    W ^ 2 = 1 := by
  rcases circle_or_W_sq_eq_one 0 W l m hm hflat with h | h
  · have h2 : l ^ 2 * W ^ 2 = l ^ 2 := by simpa using h
    have h3 : l ^ 2 * W ^ 2 = l ^ 2 * 1 := by rw [mul_one]; exact h2
    exact (mul_left_cancel₀ (pow_ne_zero 2 hl) h3)
  · exact h

/-- `W² = 1` の点では、質量の形と共形平坦は円の方程式を含意しない:
    `r = 2`、`W = 1`、`ℓ = 1`、`m = 0` が反例である -/
theorem excluded_point_counterexample :
    ∃ r W l m : ℝ, m = r / 2 * (1 - W ^ 2)
      ∧ 2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2
      ∧ ¬ (r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2) :=
  ⟨2, 1, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-! ### 包絡線としての首 -/

/-- 首 `r ≡ ℓ` の各点で、値と微分が首に接する帽子が存在する
    （包絡線の接すること）。仮定：`ℓ ≠ 0` -/
theorem cap_tangent_neck (l x : ℝ) (hl : l ≠ 0) :
    ∃ a, l * sin ((x - a) / l) = l ∧ cos ((x - a) / l) = 0 := by
  refine ⟨x - π * l / 2, ?_, ?_⟩
  · have e : (x - (x - π * l / 2)) / l = π / 2 := by field_simp; ring
    rw [e, sin_pi_div_two, mul_one]
  · have e : (x - (x - π * l / 2)) / l = π / 2 := by field_simp; ring
    rw [e, cos_pi_div_two]

/-- 首は帽子の族の元ではない:どの帽子も定数関数 `ℓ` には一致しない。
    仮定：`ℓ ≠ 0` -/
theorem neck_not_in_cap_family (l : ℝ) (hl : l ≠ 0) :
    ∀ a, ¬ ∀ x, l * sin ((x - a) / l) = l := by
  intro a h
  have h0 := h a
  simp only [sub_self, zero_div, sin_zero, mul_zero] at h0
  exact hl h0.symm

/-- 円の方程式の定数解は `r ≡ ℓ` と `r ≡ −ℓ` に限る -/
theorem const_solution_iff (c l : ℝ) :
    c ^ 2 + l ^ 2 * (0 : ℝ) ^ 2 = l ^ 2 ↔ c = l ∨ c = -l := by
  constructor
  · intro h
    have h' : c ^ 2 = l ^ 2 := by simpa using h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h'
  · intro h
    rcases h with h1 | h1 <;> rw [h1] <;> ring

/-! ### 正則弧の分類 -/

/-- 二乗が微分でき、値が消えず、連続なら、関数自体が微分できる -/
theorem hasDerivAt_of_sq {f : ℝ → ℝ} {x d : ℝ}
    (hcont : ContinuousAt f x) (hfx : f x ≠ 0)
    (h : HasDerivAt (fun y => f y ^ 2) d x) :
    HasDerivAt f (d / (2 * f x)) x := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hne : ∀ᶠ y in 𝓝 x, f y + f x ≠ 0 := by
    have hlim : Tendsto (fun y => f y + f x) (𝓝 x) (𝓝 (f x + f x)) :=
      hcont.add continuousAt_const
    apply hlim.eventually_ne
    intro hzero
    apply hfx
    linarith
  have heq : (fun y => slope f x y) =ᶠ[𝓝[≠] x]
      fun y => slope (fun z => f z ^ 2) x y / (f y + f x) := by
    filter_upwards [self_mem_nhdsWithin, hne.filter_mono nhdsWithin_le_nhds] with y hy hfy
    have hyx : y ≠ x := by simpa using hy
    have hyx' : y - x ≠ 0 := sub_ne_zero.mpr hyx
    unfold slope
    rw [smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [tendsto_congr' heq]
  have hlim2 : Tendsto (fun y => f y + f x) (𝓝[≠] x) (𝓝 (f x + f x)) :=
    (hcont.add continuousAt_const).mono_left nhdsWithin_le_nhds
  have := h.div hlim2 (by intro hzero; apply hfx; linarith)
  simpa only [Pi.div_apply, two_mul] using this

/-- 円の方程式の `C¹` 解は、`r′ ≠ 0` の点で 2 回微分でき、
    `r″ = −r/ℓ²` をみたす。仮定：`ℓ ≠ 0`、`r′` の連続性 -/
theorem rp_hasDeriv_of_ne_zero {r rp : ℝ → ℝ} {l x : ℝ} (hl : l ≠ 0)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) (hx : rp x ≠ 0) :
    HasDerivAt rp (-r x / l ^ 2) x := by
  have hsq : (fun y => rp y ^ 2) = fun y => (l ^ 2 - r y ^ 2) / l ^ 2 := by
    funext y
    rw [eq_div_iff (pow_ne_zero 2 hl)]
    linear_combination hcirc y
  have hderiv : HasDerivAt (fun y => rp y ^ 2)
      ((0 - 2 * r x * rp x) / l ^ 2) x := by
    rw [hsq]
    have h1 : HasDerivAt (fun y => l ^ 2 - r y ^ 2) (0 - 2 * r x * rp x) x := by
      have h2 : HasDerivAt (fun y => r y ^ 2) (2 * r x * rp x) x := by
        have h3 := (hdr x).pow 2
        convert h3 using 1
        ring
      exact (hasDerivAt_const x (l ^ 2)).sub h2
    exact h1.div_const _
  have h4 := hasDerivAt_of_sq hcont.continuousAt hx hderiv
  rcases CFT.DS.ds_branch hl hcirc (hdr x) h4 with h0 | hval
  · exact absurd h0 hx
  · rwa [hval] at h4

/-- 帽子候補 `A cos((t − x₀)/ℓ) + B sin((t − x₀)/ℓ)` の微分。
    仮定：`ℓ ≠ 0` -/
theorem cap_candidate_hasDeriv (A B l x0 y : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun t => A * cos ((t - x0) / l) + B * sin ((t - x0) / l))
      (-(A / l) * sin ((y - x0) / l) + (B / l) * cos ((y - x0) / l)) y := by
  have hbase : HasDerivAt (fun t => (t - x0) / l) (1 / l) y := by
    exact ((hasDerivAt_id y).sub_const x0).div_const l
  have h := ((hbase.cos).const_mul A).add ((hbase.sin).const_mul B)
  convert h using 1
  field_simp

/-- 帽子候補の微分の微分は、候補の `−1/ℓ²` 倍である。仮定：`ℓ ≠ 0` -/
theorem cap_candidate_deriv_hasDeriv (A B l x0 y : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun t => -(A / l) * sin ((t - x0) / l) + (B / l) * cos ((t - x0) / l))
      (-(A * cos ((y - x0) / l) + B * sin ((y - x0) / l)) / l ^ 2) y := by
  have hbase : HasDerivAt (fun t => (t - x0) / l) (1 / l) y := by
    exact ((hasDerivAt_id y).sub_const x0).div_const l
  have h := ((hbase.sin).const_mul (-(A / l))).add ((hbase.cos).const_mul (B / l))
  convert h using 1
  field_simp
  ring

/-- `A² + B² = ℓ²` なら、位相 `θ` があって `sin θ = A/ℓ`、`cos θ = B/ℓ`。
    仮定：`ℓ ≠ 0` -/
theorem exists_sin_cos_of_sq_add_sq {A B l : ℝ} (hl : l ≠ 0)
    (h : A ^ 2 + B ^ 2 = l ^ 2) :
    ∃ θ, sin θ = A / l ∧ cos θ = B / l := by
  have hA : |A / l| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.mpr hl)]
    apply abs_le_of_sq_le_sq _ (abs_nonneg l)
    rw [sq_abs]
    nlinarith [sq_nonneg B]
  have hsin : sin (arcsin (A / l)) = A / l :=
    sin_arcsin (neg_le_of_abs_le hA) (le_of_abs_le hA)
  have hcos_sq : cos (arcsin (A / l)) ^ 2 = (B / l) ^ 2 := by
    have hAle := abs_le.mp hA
    rw [cos_arcsin, Real.sq_sqrt (by nlinarith [hAle.1, hAle.2])]
    field_simp
    linarith [h]
  have hcos_abs : |cos (arcsin (A / l))| = |B / l| := by
    have := congrArg (fun t => Real.sqrt t) hcos_sq
    simpa [Real.sqrt_sq_eq_abs] using this
  rcases le_or_lt 0 (B / l) with hB | hB
  · refine ⟨arcsin (A / l), hsin, ?_⟩
    have hc0 : 0 ≤ cos (arcsin (A / l)) := cos_arcsin_nonneg _
    rw [abs_of_nonneg hc0, abs_of_nonneg hB] at hcos_abs
    exact hcos_abs
  · refine ⟨π - arcsin (A / l), by rw [sin_pi_sub]; exact hsin, ?_⟩
    rw [cos_pi_sub]
    have hc0 : 0 ≤ cos (arcsin (A / l)) := cos_arcsin_nonneg _
    rw [abs_of_nonneg hc0, abs_of_neg hB] at hcos_abs
    linarith

/-- 正則な弧は帽子の弧に一致する:`r′ ≠ 0` の区間では、ある `a` があって
    `r = ℓ sin((x − a)/ℓ)`、`r′ = cos((x − a)/ℓ)`。
    仮定：`ℓ ≠ 0`、区間内の基準点、`r` の微分が `r′`、`r′` の連続性、
    円の方程式、区間上で `r′ ≠ 0` -/
theorem regular_arc_eq_cap {r rp : ℝ → ℝ} {l p q x0 : ℝ} (hl : l ≠ 0)
    (hx0 : x0 ∈ Ioo p q)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hne : ∀ y ∈ Ioo p q, rp y ≠ 0) :
    ∃ a, ∀ x ∈ Ioo p q, r x = l * sin ((x - a) / l) ∧ rp x = cos ((x - a) / l) := by
  -- 帽子候補とその微分、差のエネルギー
  set A := r x0 with hA
  set B := l * rp x0 with hB
  set cand : ℝ → ℝ := fun t => A * cos ((t - x0) / l) + B * sin ((t - x0) / l) with hcand
  set candp : ℝ → ℝ :=
    fun t => -(A / l) * sin ((t - x0) / l) + (B / l) * cos ((t - x0) / l) with hcandp
  set E : ℝ → ℝ := fun t => (r t - cand t) ^ 2 + l ^ 2 * (rp t - candp t) ^ 2 with hE
  have hcand_x0 : cand x0 = r x0 := by simp [hcand, hA]
  have hcandp_x0 : candp x0 = rp x0 := by
    simp only [hcandp, sub_self, zero_div, sin_zero, cos_zero, mul_zero, mul_one,
      zero_add]
    rw [hB]
    field_simp
  have hE_x0 : E x0 = 0 := by simp [hE, hcand_x0, hcandp_x0]
  have hE_deriv : ∀ y ∈ Ioo p q, HasDerivAt E 0 y := by
    intro y hy
    have hw : HasDerivAt (fun t => r t - cand t) (rp y - candp y) y :=
      (hdr y).sub (cap_candidate_hasDeriv A B l x0 y hl)
    have hwp : HasDerivAt (fun t => rp t - candp t)
        (-r y / l ^ 2 - (-cand y / l ^ 2)) y := by
      have h1 := rp_hasDeriv_of_ne_zero hl hdr hcont hcirc (hne y hy)
      have h2 := cap_candidate_deriv_hasDeriv A B l x0 y hl
      have h2' : HasDerivAt candp (-cand y / l ^ 2) y := by
        have hval : (-(A * cos ((y - x0) / l) + B * sin ((y - x0) / l))) / l ^ 2
            = -cand y / l ^ 2 := by
          simp only [hcand]
        rw [hval] at h2
        exact h2
      exact h1.sub h2'
    have hE1 : HasDerivAt E
        (2 * (r y - cand y) * (rp y - candp y)
          + l ^ 2 * (2 * (rp y - candp y) * (-r y / l ^ 2 - (-cand y / l ^ 2)))) y := by
      have hsq1 : HasDerivAt (fun t => (r t - cand t) ^ 2)
          (2 * (r y - cand y) * (rp y - candp y)) y := by
        have h3 := hw.pow 2
        convert h3 using 1
        ring
      have hsq2 : HasDerivAt (fun t => (rp t - candp t) ^ 2)
          (2 * (rp y - candp y) * (-r y / l ^ 2 - (-cand y / l ^ 2))) y := by
        have h3 := hwp.pow 2
        convert h3 using 1
        ring
      exact hsq1.add (hsq2.const_mul (l ^ 2))
    convert hE1 using 1
    field_simp
    ring
  have hE_cont : Continuous E := by
    apply Continuous.add
    · apply Continuous.pow
      exact (continuous_iff_continuousAt.mpr fun y => (hdr y).continuousAt).sub
        (continuous_iff_continuousAt.mpr
          fun y => (cap_candidate_hasDeriv A B l x0 y hl).continuousAt)
    · apply Continuous.mul continuous_const
      apply Continuous.pow
      exact hcont.sub
        (continuous_iff_continuousAt.mpr
          fun y => (cap_candidate_deriv_hasDeriv A B l x0 y hl).continuousAt)
  have hE_zero : ∀ x ∈ Ioo p q, E x = 0 := by
    intro x hx
    rcases lt_trichotomy x x0 with hlt | heq | hgt
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope E hlt hE_cont.continuousOn
        (fun y hy => (hE_deriv y ⟨lt_trans hx.1 hy.1, lt_trans hy.2 hx0.2⟩).differentiableAt.differentiableWithinAt)
      have hc0 : deriv E c = 0 :=
        (hE_deriv c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hx0.2⟩).deriv
      rw [hc0] at hderiv
      have : E x0 - E x = 0 := by
        have hne' : x0 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
        exact (div_eq_zero_iff.mp hderiv.symm).resolve_right hne'
      rw [hE_x0] at this
      linarith
    · rw [heq]; exact hE_x0
    · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope E hgt hE_cont.continuousOn
        (fun y hy => (hE_deriv y ⟨lt_trans hx0.1 hy.1, lt_trans hy.2 hx.2⟩).differentiableAt.differentiableWithinAt)
      have hc0 : deriv E c = 0 :=
        (hE_deriv c ⟨lt_trans hx0.1 hc.1, lt_trans hc.2 hx.2⟩).deriv
      rw [hc0] at hderiv
      have : E x - E x0 = 0 := by
        have hne' : x - x0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
        exact (div_eq_zero_iff.mp hderiv.symm).resolve_right hne'
      rw [hE_x0] at this
      linarith
  -- 位相を取って帽子の形に書き換える
  have hAB : A ^ 2 + B ^ 2 = l ^ 2 := by
    have h := hcirc x0
    rw [hA, hB]
    linear_combination h
  obtain ⟨θ, hsinθ, hcosθ⟩ := exists_sin_cos_of_sq_add_sq hl hAB
  refine ⟨x0 - l * θ, fun x hx => ?_⟩
  have hEx := hE_zero x hx
  have hw0 : r x = cand x := by
    have h1 : (r x - cand x) ^ 2 = 0 := by
      have h2 : 0 ≤ l ^ 2 * (rp x - candp x) ^ 2 :=
        mul_nonneg (sq_nonneg l) (sq_nonneg _)
      have h3 : 0 ≤ (r x - cand x) ^ 2 := sq_nonneg _
      simp only [hE] at hEx
      linarith
    have := (pow_eq_zero_iff two_ne_zero).mp h1
    linarith [sub_eq_zero.mp this]
  have hwp0 : rp x = candp x := by
    have h1 : l ^ 2 * (rp x - candp x) ^ 2 = 0 := by
      have h2 : 0 ≤ (r x - cand x) ^ 2 := sq_nonneg _
      have h3 : (r x - cand x) ^ 2 = 0 := by rw [hw0]; simp
      simp only [hE] at hEx
      linarith
    rcases mul_eq_zero.mp h1 with h4 | h4
    · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h4) hl
    · have := (pow_eq_zero_iff two_ne_zero).mp h4
      linarith [sub_eq_zero.mp this]
  have hphase : (x - (x0 - l * θ)) / l = θ + (x - x0) / l := by
    field_simp
    ring
  constructor
  · rw [hw0, hphase, sin_add]
    simp only [hcand, hsinθ, hcosθ]
    field_simp
  · rw [hwp0, hphase, cos_add]
    simp only [hcandp, hsinθ, hcosθ, hB]
    field_simp
    ring

/-- 特異な弧は定数である:`r′ = 0` の区間では `r` は定数で、その値は
    `ℓ` か `−ℓ` である。仮定：`ℓ ≠ 0`、区間内の基準点、`r` の微分が
    `r′`、円の方程式、区間上で `r′ = 0` -/
theorem singular_arc_const {r rp : ℝ → ℝ} {l p q x0 : ℝ} (hl : l ≠ 0)
    (hx0 : x0 ∈ Ioo p q)
    (hdr : ∀ y, HasDerivAt r (rp y) y)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hzero : ∀ y ∈ Ioo p q, rp y = 0) :
    (∀ x ∈ Ioo p q, r x = r x0) ∧ (r x0 = l ∨ r x0 = -l) := by
  have hval : r x0 = l ∨ r x0 = -l :=
    (CFT.DumbbellC1.rp_eq_zero_iff hl (hcirc x0)).mp (hzero x0 hx0)
  refine ⟨fun x hx => ?_, hval⟩
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun y => (hdr y).continuousAt
  rcases lt_trichotomy x x0 with hlt | heq | hgt
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope r hlt hr_cont.continuousOn
      (fun y _ => (hdr y).differentiableAt.differentiableWithinAt)
    have hc0 : deriv r c = 0 := by
      rw [(hdr c).deriv]
      exact hzero c ⟨lt_trans hx.1 hc.1, lt_trans hc.2 hx0.2⟩
    rw [hc0] at hderiv
    have hne' : x0 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    have hdiff : r x0 - r x = 0 :=
      (div_eq_zero_iff.mp hderiv.symm).resolve_right hne'
    linarith
  · rw [heq]
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope r hgt hr_cont.continuousOn
      (fun y _ => (hdr y).differentiableAt.differentiableWithinAt)
    have hc0 : deriv r c = 0 := by
      rw [(hdr c).deriv]
      exact hzero c ⟨lt_trans hx0.1 hc.1, lt_trans hc.2 hx.2⟩
    rw [hc0] at hderiv
    have hne' : x - x0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
    have hdiff : r x - r x0 = 0 :=
      (div_eq_zero_iff.mp hderiv.symm).resolve_right hne'
    linarith

end CFT.DumbbellC1Env
