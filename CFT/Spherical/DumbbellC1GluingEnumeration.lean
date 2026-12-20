/-
  ダンベルの形:円の方程式 `r² + ℓ²r′² = ℓ²` の `C¹` 解の貼り合わせ条件

  正則な弧（`r′ ≠ 0` の区間）は帽子の弧 `r = ℓ sin((x − a)/ℓ)` に一致し、
  特異な弧（`r′ = 0` の区間）は定数 `±ℓ` であることが知られている。
  ここでは特異点での貼り合わせの許容条件と禁止条件を示す。

  1. 特異集合 `{x | r′ x = 0}` は閉集合、正則集合は開集合である。
  2. 正則な弧の帽子の表示は区間の端点まで連続に延びる。
  3. 正則な区間の長さは `πℓ` 以下である。したがって正則な半直線は
     存在しない。
  4. 両端が特異点で内部が正則な区間は、長さがちょうど `πℓ` で、
     両端の値は符号が反対である（帽子の山から谷まで、またはその逆）。
     特異点の孤立した集積は起こらない。
  5. 特異点からの離脱の向きは強制される:`r = ℓ` の点では右へは
     下降（`r′ < 0`）、左からは上昇して到達し（`r′ > 0`）、
     `r = −ℓ` の点では逆である。
  6. 首の長さは任意である:任意の `L ≥ 0` に対して、帽子・長さ `L` の
     首・帽子をつないだ `C¹` 解が存在する。
  7. 正則な弧と首の接合では `r′` は微分できない（`C¹` で `C²` でない）。

  残る列挙の段は、正則集合（開集合）を連結成分である開区間の族へ
  分解し、上記の条件で各成分と首の区間を並べる組立てである。
  成分分解そのものは含まない。
-/
import CFT.Spherical.DumbbellC1EnvelopeClassification

open Real Set Filter Topology

namespace CFT.DumbbellC1Glue

/-! ### 特異集合と正則集合 -/

/-- 特異集合 `{x | r′ x = 0}` は閉集合である。仮定：`r′` の連続性 -/
theorem singular_set_isClosed {rp : ℝ → ℝ} (hcont : Continuous rp) :
    IsClosed {x | rp x = 0} :=
  isClosed_eq hcont continuous_const

/-- 正則集合 `{x | r′ x ≠ 0}` は開集合である。仮定：`r′` の連続性 -/
theorem regular_set_isOpen {rp : ℝ → ℝ} (hcont : Continuous rp) :
    IsOpen {x | rp x ≠ 0} := by
  have h : {x | rp x ≠ 0} = {x | rp x = 0}ᶜ := by
    ext x
    simp
  rw [h]
  exact (singular_set_isClosed hcont).isOpen_compl

/-! ### 端点への連続な延長 -/

/-- 開区間で一致する連続関数は左端点でも一致する -/
theorem eq_at_left_endpoint {f g : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Ioo p q, f x = g x) : f p = g p := by
  have h1 : Tendsto f (𝓝[>] p) (𝓝 (f p)) := hf.continuousAt.continuousWithinAt
  have h2 : Tendsto g (𝓝[>] p) (𝓝 (g p)) := hg.continuousAt.continuousWithinAt
  have hev : f =ᶠ[𝓝[>] p] g := by
    filter_upwards [Ioo_mem_nhdsGT hpq] with x hx
    exact h x hx
  exact tendsto_nhds_unique h1 ((tendsto_congr' hev).mpr h2)

/-- 開区間で一致する連続関数は右端点でも一致する -/
theorem eq_at_right_endpoint {f g : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Ioo p q, f x = g x) : f q = g q := by
  have h1 : Tendsto f (𝓝[<] q) (𝓝 (f q)) := hf.continuousAt.continuousWithinAt
  have h2 : Tendsto g (𝓝[<] q) (𝓝 (g q)) := hg.continuousAt.continuousWithinAt
  have hev : f =ᶠ[𝓝[<] q] g := by
    filter_upwards [Ioo_mem_nhdsLT hpq] with x hx
    exact h x hx
  exact tendsto_nhds_unique h1 ((tendsto_congr' hev).mpr h2)

/-- 正則な弧の帽子の表示は、区間の両端点まで連続に延びる。
    仮定：`0 < ℓ`、区間が空でないこと、`r` の微分が `r′`、`r′` の連続性、
    円の方程式、区間上で `r′ ≠ 0` -/
theorem regular_arc_endpoint_values {r rp : ℝ → ℝ} {l p q : ℝ} (hl : 0 < l)
    (hpq : p < q)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hne : ∀ y ∈ Ioo p q, rp y ≠ 0) :
    ∃ a, (∀ x ∈ Ioo p q, r x = l * sin ((x - a) / l) ∧ rp x = cos ((x - a) / l))
      ∧ r p = l * sin ((p - a) / l) ∧ rp p = cos ((p - a) / l)
      ∧ r q = l * sin ((q - a) / l) ∧ rp q = cos ((q - a) / l) := by
  obtain ⟨a, ha⟩ := CFT.DumbbellC1Env.regular_arc_eq_cap (x0 := (p + q) / 2)
    hl.ne' ⟨by linarith, by linarith⟩ hdr hcont hcirc hne
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun y => (hdr y).continuousAt
  have hcap_cont : Continuous fun x => l * sin ((x - a) / l) :=
    continuous_const.mul
      (Real.continuous_sin.comp ((continuous_id.sub continuous_const).div_const l))
  have hcos_cont : Continuous fun x => cos ((x - a) / l) :=
    Real.continuous_cos.comp ((continuous_id.sub continuous_const).div_const l)
  exact ⟨a, ha,
    eq_at_left_endpoint hpq hr_cont hcap_cont (fun x hx => (ha x hx).1),
    eq_at_left_endpoint hpq hcont hcos_cont (fun x hx => (ha x hx).2),
    eq_at_right_endpoint hpq hr_cont hcap_cont (fun x hx => (ha x hx).1),
    eq_at_right_endpoint hpq hcont hcos_cont (fun x hx => (ha x hx).2)⟩

/-! ### 正則な区間の長さ -/

/-- 正則な区間の長さは `πℓ` 以下である（帽子の弧の微分 `cos` の零点は
    `πℓ` ごとに現れる）。仮定：`0 < ℓ`、区間が空でないこと、
    `r` の微分が `r′`、`r′` の連続性、円の方程式、区間上で `r′ ≠ 0` -/
theorem regular_interval_length_le {r rp : ℝ → ℝ} {l p q : ℝ} (hl : 0 < l)
    (hpq : p < q)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hne : ∀ y ∈ Ioo p q, rp y ≠ 0) :
    q - p ≤ π * l := by
  have hl' : l ≠ 0 := hl.ne'
  obtain ⟨a, ha, -, hrp_p, -, -⟩ :=
    regular_arc_endpoint_values hl hpq hdr hcont hcirc hne
  by_contra hlt
  push_neg at hlt
  -- 角度の区間 `((p−a)/ℓ, (q−a)/ℓ)` の長さが `π` を超える
  have hα : (p - a) / l + π < (q - a) / l := by
    have h1 : π < (q - p) / l := by
      rw [lt_div_iff₀ hl]
      linarith [hlt]
    have h2 : (q - a) / l - (p - a) / l = (q - p) / l := by ring
    linarith
  -- `cos` の零点が角度の区間の内部にある
  obtain ⟨θ, hθ1, hθ2, hcosθ⟩ :
      ∃ θ, (p - a) / l < θ ∧ θ < (q - a) / l ∧ cos θ = 0 := by
    by_cases hcosα : cos ((p - a) / l) = 0
    · refine ⟨(p - a) / l + π, by linarith [Real.pi_pos], hα, ?_⟩
      rw [cos_add_pi, hcosα, neg_zero]
    · have hmem : (0 : ℝ) ∈ Icc (cos ((p - a) / l + π)) (cos ((p - a) / l))
          ∨ (0 : ℝ) ∈ Icc (cos ((p - a) / l)) (cos ((p - a) / l + π)) := by
        rw [cos_add_pi]
        rcases lt_or_gt_of_ne hcosα with h | h
        · exact Or.inr ⟨h.le, by linarith⟩
        · exact Or.inl ⟨by linarith, h.le⟩
      have hle : (p - a) / l ≤ (p - a) / l + π := by linarith [Real.pi_pos.le]
      rcases hmem with hmem | hmem
      · obtain ⟨θ, hθ, hcosθ⟩ :=
          intermediate_value_Icc' hle Real.continuous_cos.continuousOn hmem
        refine ⟨θ, ?_, lt_of_le_of_lt hθ.2 hα, hcosθ⟩
        rcases hθ.1.eq_or_lt with heq | hlt'
        · exact absurd (by rw [heq]; exact hcosθ) hcosα
        · exact hlt'
      · obtain ⟨θ, hθ, hcosθ⟩ :=
          intermediate_value_Icc hle Real.continuous_cos.continuousOn hmem
        refine ⟨θ, ?_, lt_of_le_of_lt hθ.2 hα, hcosθ⟩
        rcases hθ.1.eq_or_lt with heq | hlt'
        · exact absurd (by rw [heq]; exact hcosθ) hcosα
        · exact hlt'
  -- 対応する点で `r′ = 0` となり、正則性に反する
  set x := a + l * θ with hx
  have hxp : p < x := by
    have h1 : l * ((p - a) / l) < l * θ := mul_lt_mul_of_pos_left hθ1 hl
    rw [hx]
    have h2 : l * ((p - a) / l) = p - a := by field_simp
    linarith
  have hxq : x < q := by
    have h1 : l * θ < l * ((q - a) / l) := mul_lt_mul_of_pos_left hθ2 hl
    rw [hx]
    have h2 : l * ((q - a) / l) = q - a := by field_simp
    linarith
  have hrpx : rp x = 0 := by
    rw [(ha x ⟨hxp, hxq⟩).2]
    have e : (x - a) / l = θ := by
      rw [hx]
      field_simp
    rw [e, hcosθ]
  exact hne x ⟨hxp, hxq⟩ hrpx

/-- 正則な半直線は右へは存在しない:十分右で必ず特異点が現れる。
    仮定：`0 < ℓ`、`r` の微分が `r′`、`r′` の連続性、円の方程式 -/
theorem not_regular_ray_right {r rp : ℝ → ℝ} {l p : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    ¬ ∀ y ∈ Ioi p, rp y ≠ 0 := by
  intro hray
  have hle := regular_interval_length_le hl
    (show p < p + π * l + 1 by
      have := mul_pos Real.pi_pos hl
      linarith)
    hdr hcont hcirc (fun y hy => hray y hy.1)
  linarith

/-- 正則な半直線は左へも存在しない。
    仮定：`0 < ℓ`、`r` の微分が `r′`、`r′` の連続性、円の方程式 -/
theorem not_regular_ray_left {r rp : ℝ → ℝ} {l q : ℝ} (hl : 0 < l)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2) :
    ¬ ∀ y ∈ Iio q, rp y ≠ 0 := by
  intro hray
  have hle := regular_interval_length_le hl
    (show q - π * l - 1 < q by
      have := mul_pos Real.pi_pos hl
      linarith)
    hdr hcont hcirc (fun y hy => hray y hy.2)
  linarith

/-! ### 隣り合う特異点 -/

/-- 両端が特異点で内部が正則な区間は、長さがちょうど `πℓ` で、
    両端の値は符号が反対である。帽子の山 `ℓ` から谷 `−ℓ` まで
    （またはその逆）をちょうど半周期進む。
    仮定：`0 < ℓ`、区間が空でないこと、`r` の微分が `r′`、`r′` の連続性、
    円の方程式、両端で `r′ = 0`、内部で `r′ ≠ 0` -/
theorem adjacent_singular_eq {r rp : ℝ → ℝ} {l p q : ℝ} (hl : 0 < l)
    (hpq : p < q)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hp0 : rp p = 0) (hq0 : rp q = 0)
    (hne : ∀ y ∈ Ioo p q, rp y ≠ 0) :
    q - p = π * l ∧ r q = -r p := by
  obtain ⟨a, -, hr_p, hrp_p, hr_q, hrp_q⟩ :=
    regular_arc_endpoint_values hl hpq hdr hcont hcirc hne
  have hlen := regular_interval_length_le hl hpq hdr hcont hcirc hne
  set α := (p - a) / l with hαdef
  set δ := (q - p) / l with hδdef
  have hβ : (q - a) / l = α + δ := by
    rw [hαdef, hδdef]
    ring
  have hcosα : cos α = 0 := by rw [← hrp_p]; exact hp0
  have hcosβ : cos (α + δ) = 0 := by rw [← hβ, ← hrp_q]; exact hq0
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact div_pos (by linarith) hl
  have hδle : δ ≤ π := by
    rw [hδdef, div_le_iff₀ hl]
    linarith [hlen]
  have hsinα : sin α ≠ 0 := by
    intro h0
    have h := sin_sq_add_cos_sq α
    rw [h0, hcosα] at h
    norm_num at h
  have hsinδ : sin δ = 0 := by
    have h := hcosβ
    rw [cos_add, hcosα, zero_mul, zero_sub] at h
    have h2 : sin α * sin δ = 0 := by linarith [h]
    exact (mul_eq_zero.mp h2).resolve_left hsinα
  have hδ : δ = π := by
    rcases hδle.eq_or_lt with heq | hlt
    · exact heq
    · exact absurd hsinδ (ne_of_gt (sin_pos_of_mem_Ioo ⟨hδpos, hlt⟩))
  constructor
  · have h1 : (q - p) / l = π := by rw [← hδdef]; exact hδ
    rw [div_eq_iff hl.ne'] at h1
    linarith [h1]
  · rw [hr_q, hr_p, hβ, hδ, sin_add_pi]
    ring

/-! ### 特異点からの離脱の向き -/

/-- 特異点から右への離脱の向きは強制される:`r = ℓ` なら下降、
    `r = −ℓ` なら上昇する。仮定：`0 < ℓ`、区間が空でないこと、
    `r` の微分が `r′`、`r′` の連続性、円の方程式、区間上で `r′ ≠ 0` -/
theorem departure_sign_right {r rp : ℝ → ℝ} {l x0 q : ℝ} (hl : 0 < l)
    (hxq : x0 < q)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hne : ∀ y ∈ Ioo x0 q, rp y ≠ 0) :
    (r x0 = l → ∀ y ∈ Ioo x0 q, rp y < 0)
      ∧ (r x0 = -l → ∀ y ∈ Ioo x0 q, 0 < rp y) := by
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun y => (hdr y).continuousAt
  have hsign := CFT.DumbbellC1Class.rp_sign_const hxq hcont.continuousOn hne
  have hmid : (x0 + q) / 2 ∈ Ioo x0 q := ⟨by linarith, by linarith⟩
  have hbound : |r ((x0 + q) / 2)| ≤ l :=
    (CFT.DumbbellC1.bounds_of_circle hl (hcirc _)).1
  -- 符号が正なら中点で `r` は `r x0` より大きい
  have hgt : (∀ y ∈ Ioo x0 q, 0 < rp y) → r x0 < r ((x0 + q) / 2) := by
    intro hpos
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope r hmid.1 hr_cont.continuousOn
      (fun y _ => (hdr y).differentiableAt.differentiableWithinAt)
    rw [(hdr c).deriv] at hderiv
    have hcpos : 0 < rp c := hpos c ⟨hc.1, lt_trans hc.2 hmid.2⟩
    rw [hderiv] at hcpos
    have h1 : (0 : ℝ) < (r ((x0 + q) / 2) - r x0) / ((x0 + q) / 2 - x0) := hcpos
    have h2 : (0 : ℝ) < (x0 + q) / 2 - x0 := by linarith
    have h3 : (0 : ℝ) < r ((x0 + q) / 2) - r x0 := by
      have h4 := mul_pos h1 h2
      rwa [div_mul_cancel₀ _ h2.ne'] at h4
    linarith
  have hlt : (∀ y ∈ Ioo x0 q, rp y < 0) → r ((x0 + q) / 2) < r x0 := by
    intro hneg
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope r hmid.1 hr_cont.continuousOn
      (fun y _ => (hdr y).differentiableAt.differentiableWithinAt)
    rw [(hdr c).deriv] at hderiv
    have hcneg : rp c < 0 := hneg c ⟨hc.1, lt_trans hc.2 hmid.2⟩
    rw [hderiv] at hcneg
    have h2 : (0 : ℝ) < (x0 + q) / 2 - x0 := by linarith
    have h3 : r ((x0 + q) / 2) - r x0 < 0 := by
      have h4 := mul_neg_of_neg_of_pos hcneg h2
      rwa [div_mul_cancel₀ _ h2.ne'] at h4
    linarith
  rcases hsign with hpos | hneg
  · refine ⟨fun hr0 => ?_, fun _ => hpos⟩
    have h1 := hgt hpos
    rw [hr0] at h1
    have h2 : r ((x0 + q) / 2) ≤ l := le_trans (le_abs_self _) hbound
    linarith
  · refine ⟨fun _ => hneg, fun hr0 => ?_⟩
    have h1 := hlt hneg
    rw [hr0] at h1
    have h2 : -l ≤ r ((x0 + q) / 2) := by
      have := neg_abs_le (r ((x0 + q) / 2))
      linarith
    linarith

/-- 特異点への左からの到達の向きは強制される:`r = ℓ` へは上昇して
    到達し、`r = −ℓ` へは下降して到達する。仮定は右への離脱と同じ -/
theorem departure_sign_left {r rp : ℝ → ℝ} {l p x0 : ℝ} (hl : 0 < l)
    (hpx : p < x0)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hne : ∀ y ∈ Ioo p x0, rp y ≠ 0) :
    (r x0 = l → ∀ y ∈ Ioo p x0, 0 < rp y)
      ∧ (r x0 = -l → ∀ y ∈ Ioo p x0, rp y < 0) := by
  have hr_cont : Continuous r :=
    continuous_iff_continuousAt.mpr fun y => (hdr y).continuousAt
  have hsign := CFT.DumbbellC1Class.rp_sign_const hpx hcont.continuousOn hne
  have hmid : (p + x0) / 2 ∈ Ioo p x0 := ⟨by linarith, by linarith⟩
  have hbound : |r ((p + x0) / 2)| ≤ l :=
    (CFT.DumbbellC1.bounds_of_circle hl (hcirc _)).1
  have hgt : (∀ y ∈ Ioo p x0, 0 < rp y) → r ((p + x0) / 2) < r x0 := by
    intro hpos
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope r hmid.2 hr_cont.continuousOn
      (fun y _ => (hdr y).differentiableAt.differentiableWithinAt)
    rw [(hdr c).deriv] at hderiv
    have hcpos : 0 < rp c := hpos c ⟨lt_trans hmid.1 hc.1, hc.2⟩
    rw [hderiv] at hcpos
    have h2 : (0 : ℝ) < x0 - (p + x0) / 2 := by linarith
    have h3 : (0 : ℝ) < r x0 - r ((p + x0) / 2) := by
      have h4 := mul_pos hcpos h2
      rwa [div_mul_cancel₀ _ h2.ne'] at h4
    linarith
  have hlt : (∀ y ∈ Ioo p x0, rp y < 0) → r x0 < r ((p + x0) / 2) := by
    intro hneg
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope r hmid.2 hr_cont.continuousOn
      (fun y _ => (hdr y).differentiableAt.differentiableWithinAt)
    rw [(hdr c).deriv] at hderiv
    have hcneg : rp c < 0 := hneg c ⟨lt_trans hmid.1 hc.1, hc.2⟩
    rw [hderiv] at hcneg
    have h2 : (0 : ℝ) < x0 - (p + x0) / 2 := by linarith
    have h3 : r x0 - r ((p + x0) / 2) < 0 := by
      have h4 := mul_neg_of_neg_of_pos hcneg h2
      rwa [div_mul_cancel₀ _ h2.ne'] at h4
    linarith
  rcases hsign with hpos | hneg
  · refine ⟨fun _ => hpos, fun hr0 => ?_⟩
    have h1 := hgt hpos
    rw [hr0] at h1
    have h2 : -l ≤ r ((p + x0) / 2) := by
      have := neg_abs_le (r ((p + x0) / 2))
      linarith
    linarith
  · refine ⟨fun hr0 => ?_, fun _ => hneg⟩
    have h1 := hlt hneg
    rw [hr0] at h1
    have h2 : r ((p + x0) / 2) ≤ l := le_trans (le_abs_self _) hbound
    linarith

/-! ### 首の長さの任意性 -/

/-- 帽子・長さ `L` の首・帽子をつないだ面積半径。
    接合は `x = πℓ/2` と `x = πℓ/2 + L` -/
noncomputable def capNeckCap (l L x : ℝ) : ℝ :=
  if x ≤ π * l / 2 then l * sin (x / l)
  else if x ≤ π * l / 2 + L then l
  else l * sin ((x - L) / l)

/-- つないだ面積半径の微分の候補 -/
noncomputable def capNeckCapDeriv (l L x : ℝ) : ℝ :=
  if x ≤ π * l / 2 then cos (x / l)
  else if x ≤ π * l / 2 + L then 0
  else cos ((x - L) / l)

/-- つないだ関数は各点で円の方程式をみたす。仮定：`ℓ ≠ 0` -/
theorem capNeckCap_circle (l L x : ℝ) (hl : l ≠ 0) :
    capNeckCap l L x ^ 2 + l ^ 2 * capNeckCapDeriv l L x ^ 2 = l ^ 2 := by
  unfold capNeckCap capNeckCapDeriv
  by_cases h1 : x ≤ π * l / 2
  · rw [if_pos h1, if_pos h1]
    exact CFT.DS.ds_cap_on_circle l x
  · by_cases h2 : x ≤ π * l / 2 + L
    · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      ring
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      exact CFT.DS.ds_cap_on_circle l (x - L)

/-- 首の区間ではつないだ関数は定数 `ℓ` である -/
theorem capNeckCap_eq_neck {l L x : ℝ} (h1 : π * l / 2 ≤ x)
    (h2 : x ≤ π * l / 2 + L) (hl : l ≠ 0) :
    capNeckCap l L x = l := by
  unfold capNeckCap
  by_cases hx : x ≤ π * l / 2
  · rw [if_pos hx]
    have hteq : x = π * l / 2 := le_antisymm hx h1
    rw [hteq]
    have ha : π * l / 2 / l = π / 2 := by field_simp; ring
    rw [ha, sin_pi_div_two, mul_one]
  · rw [if_neg hx, if_pos h2]

/-- つないだ関数は接合でも微分でき、微分は `capNeckCapDeriv` である。
    首の長さ `L ≥ 0` は任意である。仮定：`0 < ℓ`、`0 ≤ L` -/
theorem capNeckCap_hasDeriv (l L x : ℝ) (hl : 0 < l) (hL : 0 ≤ L) :
    HasDerivAt (capNeckCap l L) (capNeckCapDeriv l L x) x := by
  have hl' : l ≠ 0 := hl.ne'
  have ha : π * l / 2 / l = π / 2 := by field_simp; ring
  have hx2 : (π * l / 2 + L - L) / l = π / 2 := by field_simp; ring
  by_cases hL0 : L = 0
  · -- 首の長さが零なら帽子そのものである
    subst hL0
    have hev : capNeckCap l 0 = fun t => l * sin (t / l) := by
      funext t
      unfold capNeckCap
      by_cases ht : t ≤ π * l / 2
      · rw [if_pos ht]
      · rw [if_neg ht, if_neg (by simpa using ht)]
        simp
    have hdev : capNeckCapDeriv l 0 x = cos (x / l) := by
      unfold capNeckCapDeriv
      by_cases ht : x ≤ π * l / 2
      · rw [if_pos ht]
      · rw [if_neg ht, if_neg (by simpa using ht)]
        simp
    rw [hev, hdev]
    exact CFT.DumbbellC1.cap_hasDeriv l x hl.ne'
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rcases lt_trichotomy x (π * l / 2) with hx | hx | hx
    · have hev : capNeckCap l L =ᶠ[𝓝 x] fun t => l * sin (t / l) := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        unfold capNeckCap
        rw [if_pos ht.le]
      have hd : capNeckCapDeriv l L x = cos (x / l) := by
        unfold capNeckCapDeriv
        rw [if_pos hx.le]
      rw [hd]
      exact (CFT.DumbbellC1.cap_hasDeriv l x hl.ne').congr_of_eventuallyEq hev
    · -- 左の接合 `x = πℓ/2`
      subst hx
      have hd : capNeckCapDeriv l L (π * l / 2) = 0 := by
        unfold capNeckCapDeriv
        rw [if_pos le_rfl, ha, cos_pi_div_two]
      rw [hd]
      have hleft : HasDerivWithinAt (capNeckCap l L) 0 (Iic (π * l / 2))
          (π * l / 2) := by
        have hev : capNeckCap l L =ᶠ[𝓝[Iic (π * l / 2)] (π * l / 2)]
            fun t => l * sin (t / l) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          unfold capNeckCap
          rw [if_pos (mem_Iic.mp ht)]
        have hcap : HasDerivAt (fun t => l * sin (t / l)) 0 (π * l / 2) := by
          have h := CFT.DumbbellC1.cap_hasDeriv l (π * l / 2) hl.ne'
          rw [ha, cos_pi_div_two] at h
          exact h
        exact hcap.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev
          (mem_Iic.mpr le_rfl)
      have hright : HasDerivWithinAt (capNeckCap l L) 0 (Ici (π * l / 2))
          (π * l / 2) := by
        have hev : capNeckCap l L =ᶠ[𝓝[Ici (π * l / 2)] (π * l / 2)]
            fun _ : ℝ => l := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds
              (Iio_mem_nhds (show π * l / 2 < π * l / 2 + L by linarith))]
            with t ht ht2
          exact capNeckCap_eq_neck ht ht2.le hl.ne'
        exact (hasDerivAt_const (π * l / 2) l).hasDerivWithinAt
          |>.congr_of_eventuallyEq_of_mem hev (mem_Ici.mpr le_rfl)
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt univ_mem
    · rcases lt_trichotomy x (π * l / 2 + L) with hx2' | hx2' | hx2'
      · -- 首の内部
        have hev : capNeckCap l L =ᶠ[𝓝 x] fun _ : ℝ => l := by
          filter_upwards [Ioo_mem_nhds hx hx2'] with t ht
          exact capNeckCap_eq_neck ht.1.le ht.2.le hl.ne'
        have hd : capNeckCapDeriv l L x = 0 := by
          unfold capNeckCapDeriv
          rw [if_neg (not_le.mpr hx), if_pos hx2'.le]
        rw [hd]
        exact (hasDerivAt_const x l).congr_of_eventuallyEq hev
      · -- 右の接合 `x = πℓ/2 + L`
        subst hx2'
        have hd : capNeckCapDeriv l L (π * l / 2 + L) = 0 := by
          unfold capNeckCapDeriv
          rw [if_neg (by linarith), if_pos le_rfl]
        rw [hd]
        have hleft : HasDerivWithinAt (capNeckCap l L) 0
            (Iic (π * l / 2 + L)) (π * l / 2 + L) := by
          have hev : capNeckCap l L =ᶠ[𝓝[Iic (π * l / 2 + L)] (π * l / 2 + L)]
              fun _ : ℝ => l := by
            filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds
                (Ioi_mem_nhds (show π * l / 2 < π * l / 2 + L by linarith))]
              with t ht ht2
            exact capNeckCap_eq_neck ht2.le (mem_Iic.mp ht) hl.ne'
          exact (hasDerivAt_const (π * l / 2 + L) l).hasDerivWithinAt
            |>.congr_of_eventuallyEq_of_mem hev (mem_Iic.mpr le_rfl)
        have hright : HasDerivWithinAt (capNeckCap l L) 0
            (Ici (π * l / 2 + L)) (π * l / 2 + L) := by
          have hev : capNeckCap l L =ᶠ[𝓝[Ici (π * l / 2 + L)] (π * l / 2 + L)]
              fun t => l * sin ((t - L) / l) := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            unfold capNeckCap
            by_cases hle : t ≤ π * l / 2 + L
            · have hteq : t = π * l / 2 + L := le_antisymm hle ht
              rw [if_neg (by rw [hteq]; linarith), if_pos hle, hteq, hx2,
                sin_pi_div_two, mul_one]
            · rw [if_neg (by linarith [not_le.mp hle]), if_neg hle]
          have hcap : HasDerivAt (fun t => l * sin ((t - L) / l)) 0
              (π * l / 2 + L) := by
            have h := (CFT.DumbbellC1.cap_family l L (π * l / 2 + L) hl.ne').1
            rw [hx2, cos_pi_div_two] at h
            exact h
          exact hcap.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev
            (mem_Ici.mpr le_rfl)
        have hunion := hleft.union hright
        rw [Iic_union_Ici] at hunion
        exact hunion.hasDerivAt univ_mem
      · -- 右の帽子
        have hev : capNeckCap l L =ᶠ[𝓝 x] fun t => l * sin ((t - L) / l) := by
          filter_upwards [Ioi_mem_nhds hx2'] with t ht
          unfold capNeckCap
          rw [if_neg (by have ht' : π * l / 2 + L < t := ht; linarith), if_neg (not_le.mpr ht)]
        have hd : capNeckCapDeriv l L x = cos ((x - L) / l) := by
          unfold capNeckCapDeriv
          rw [if_neg (by linarith), if_neg (not_le.mpr hx2')]
        rw [hd]
        exact (CFT.DumbbellC1.cap_family l L x hl.ne').1
          |>.congr_of_eventuallyEq hev

/-- つないだ関数の微分は連続である（`C¹`）。仮定：`0 < ℓ`、`0 ≤ L` -/
theorem capNeckCapDeriv_continuous (l L : ℝ) (hl : 0 < l) (hL : 0 ≤ L) :
    Continuous (capNeckCapDeriv l L) := by
  have hl' : l ≠ 0 := hl.ne'
  have ha : π * l / 2 / l = π / 2 := by field_simp; ring
  -- 帽子の側の微分の評価:接合からの距離で抑えられる
  have hest1 : ∀ t ≤ π * l / 2, |cos (t / l)| ≤ |t - π * l / 2| / |l| := by
    intro t _
    have hcos : cos (t / l) = sin ((π * l / 2 - t) / l) := by
      have e : (π * l / 2 - t) / l = π / 2 - t / l := by field_simp
      rw [e, sin_pi_div_two_sub]
    rw [hcos]
    calc |sin ((π * l / 2 - t) / l)| ≤ |(π * l / 2 - t) / l| := abs_sin_le_abs
      _ = |t - π * l / 2| / |l| := by rw [abs_div, abs_sub_comm]
  have hest3 : ∀ t, π * l / 2 + L ≤ t →
      |cos ((t - L) / l)| ≤ |t - (π * l / 2 + L)| / |l| := by
    intro t _
    have hcos : cos ((t - L) / l) = sin ((π * l / 2 + L - t) / l) := by
      have e : (π * l / 2 + L - t) / l = π / 2 - (t - L) / l := by
        field_simp
        ring
      rw [e, sin_pi_div_two_sub]
    rw [hcos]
    calc |sin ((π * l / 2 + L - t) / l)| ≤ |(π * l / 2 + L - t) / l| :=
        abs_sin_le_abs
      _ = |t - (π * l / 2 + L)| / |l| := by rw [abs_div, abs_sub_comm]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hL0 : L = 0
  · subst hL0
    have hev : (fun t => cos (t / l)) =ᶠ[𝓝 x] capNeckCapDeriv l 0 := by
      filter_upwards with t
      unfold capNeckCapDeriv
      by_cases ht : t ≤ π * l / 2
      · rw [if_pos ht]
      · rw [if_neg ht, if_neg (by simpa using ht)]
        simp
    exact (CFT.DumbbellC1.cos_hasDeriv l x hl.ne').continuousAt.congr hev
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    rcases lt_trichotomy x (π * l / 2) with hx | hx | hx
    · have hev : (fun t => cos (t / l)) =ᶠ[𝓝 x] capNeckCapDeriv l L := by
        filter_upwards [Iio_mem_nhds hx] with t ht
        unfold capNeckCapDeriv
        rw [if_pos ht.le]
      exact (CFT.DumbbellC1.cos_hasDeriv l x hl.ne').continuousAt.congr hev
    · subst hx
      have hd : capNeckCapDeriv l L (π * l / 2) = 0 := by
        unfold capNeckCapDeriv
        rw [if_pos le_rfl, ha, cos_pi_div_two]
      show Tendsto (capNeckCapDeriv l L) (𝓝 (π * l / 2))
        (𝓝 (capNeckCapDeriv l L (π * l / 2)))
      rw [hd]
      apply squeeze_zero_norm' (a := fun t => |t - π * l / 2| / |l|)
      · filter_upwards with t
        unfold capNeckCapDeriv
        by_cases h1 : t ≤ π * l / 2
        · rw [if_pos h1, Real.norm_eq_abs]
          exact hest1 t h1
        · by_cases h2 : t ≤ π * l / 2 + L
          · rw [if_neg h1, if_pos h2]
            simp only [norm_zero]
            exact div_nonneg (abs_nonneg _) (abs_nonneg _)
          · rw [if_neg h1, if_neg h2, Real.norm_eq_abs]
            refine le_trans (hest3 t (not_le.mp h2).le) ?_
            apply (div_le_div_right (abs_pos.mpr hl.ne')).mpr
            rw [abs_of_nonneg (by linarith [not_le.mp h2] : (0:ℝ) ≤ t - (π * l / 2 + L)),
              abs_of_nonneg (by linarith [not_le.mp h2] : (0:ℝ) ≤ t - π * l / 2)]
            linarith
      · have hg : ContinuousAt (fun t => |t - π * l / 2| / |l|) (π * l / 2) :=
          ((continuousAt_id.sub continuousAt_const).abs).div_const _
        have := hg.tendsto
        simpa using this
    · rcases lt_trichotomy x (π * l / 2 + L) with hx2' | hx2' | hx2'
      · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 x] capNeckCapDeriv l L := by
          filter_upwards [Ioo_mem_nhds hx hx2'] with t ht
          unfold capNeckCapDeriv
          rw [if_neg (not_le.mpr ht.1), if_pos ht.2.le]
        exact (hasDerivAt_const x (0 : ℝ)).continuousAt.congr hev
      · subst hx2'
        have hd : capNeckCapDeriv l L (π * l / 2 + L) = 0 := by
          unfold capNeckCapDeriv
          rw [if_neg (by linarith), if_pos le_rfl]
        show Tendsto (capNeckCapDeriv l L) (𝓝 (π * l / 2 + L))
          (𝓝 (capNeckCapDeriv l L (π * l / 2 + L)))
        rw [hd]
        apply squeeze_zero_norm' (a := fun t => |t - (π * l / 2 + L)| / |l|)
        · filter_upwards with t
          unfold capNeckCapDeriv
          by_cases h1 : t ≤ π * l / 2
          · rw [if_pos h1, Real.norm_eq_abs]
            refine le_trans (hest1 t h1) ?_
            apply (div_le_div_right (abs_pos.mpr hl.ne')).mpr
            rw [abs_of_nonpos (by linarith : t - π * l / 2 ≤ 0),
              abs_of_nonpos (by linarith : t - (π * l / 2 + L) ≤ 0)]
            linarith
          · by_cases h2 : t ≤ π * l / 2 + L
            · rw [if_neg h1, if_pos h2]
              simp only [norm_zero]
              exact div_nonneg (abs_nonneg _) (abs_nonneg _)
            · rw [if_neg h1, if_neg h2, Real.norm_eq_abs]
              exact hest3 t (not_le.mp h2).le
        · have hg : ContinuousAt (fun t => |t - (π * l / 2 + L)| / |l|)
              (π * l / 2 + L) :=
            ((continuousAt_id.sub continuousAt_const).abs).div_const _
          have := hg.tendsto
          simpa using this
      · have hev : (fun t => cos ((t - L) / l)) =ᶠ[𝓝 x]
            capNeckCapDeriv l L := by
          filter_upwards [Ioi_mem_nhds hx2'] with t ht
          unfold capNeckCapDeriv
          rw [if_neg (by have ht' : π * l / 2 + L < t := ht; linarith), if_neg (not_le.mpr ht)]
        have hcont3 : ContinuousAt (fun t => cos ((t - L) / l)) x :=
          (Real.continuous_cos.comp
            ((continuous_id.sub continuous_const).div_const l)).continuousAt
        exact hcont3.congr hev

/-! ### 接合での `C²` の不可能性 -/

/-- 正則な弧（左）と首（右）の接合では `r′` は微分できない:
    左の微分は `∓1/ℓ`、右の微分は `0` である。
    仮定：`0 < ℓ`、接合が区間の内部、左で正則、右で `r′ = 0`、
    接合で `r = ±ℓ` -/
theorem not_hasDerivAt_rp_of_neck_right {r rp : ℝ → ℝ} {l p x0 q : ℝ}
    (hl : 0 < l) (hp : p < x0) (hq : x0 < q)
    (hdr : ∀ y, HasDerivAt r (rp y) y) (hcont : Continuous rp)
    (hcirc : ∀ y, r y ^ 2 + l ^ 2 * rp y ^ 2 = l ^ 2)
    (hne : ∀ y ∈ Ioo p x0, rp y ≠ 0)
    (hzero : ∀ y ∈ Ioo x0 q, rp y = 0)
    (hx0val : r x0 = l ∨ r x0 = -l) :
    ¬ ∃ d, HasDerivAt rp d x0 := by
  obtain ⟨a, ha, -, -, hr_x0, hrp_x0⟩ :=
    regular_arc_endpoint_values hl hp hdr hcont hcirc hne
  have hrpx0 : rp x0 = 0 :=
    (CFT.DumbbellC1.rp_eq_zero_iff hl.ne' (hcirc x0)).mpr hx0val
  have hsin : sin ((x0 - a) / l) = 1 ∨ sin ((x0 - a) / l) = -1 := by
    rcases hx0val with h | h
    · left
      have h1 : l * sin ((x0 - a) / l) = l * 1 := by rw [← hr_x0, h, mul_one]
      exact mul_left_cancel₀ hl.ne' h1
    · right
      have h1 : l * sin ((x0 - a) / l) = l * (-1) := by rw [← hr_x0, h]; ring
      exact mul_left_cancel₀ hl.ne' h1
  rintro ⟨d, hd⟩
  have hleft : d = -sin ((x0 - a) / l) / l := by
    have hev : rp =ᶠ[𝓝[Iic x0] x0] fun t => cos ((t - a) / l) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with t ht htp
      rcases (mem_Iic.mp ht).eq_or_lt with h | h
      · rw [h]
        exact hrp_x0
      · exact (ha t ⟨htp, h⟩).2
    have h1 : HasDerivWithinAt (fun t => cos ((t - a) / l)) d (Iic x0) x0 :=
      hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev.symm
        (mem_Iic.mpr le_rfl)
    have h2 : HasDerivWithinAt (fun t => cos ((t - a) / l))
        (-sin ((x0 - a) / l) / l) (Iic x0) x0 := by
      have hbase : HasDerivAt (fun t => (t - a) / l) (1 / l) x0 :=
        ((hasDerivAt_id x0).sub_const a).div_const l
      have h := hbase.cos.hasDerivWithinAt (s := Iic x0)
      convert h using 1
      ring
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Iic _ _ (mem_Iic.mpr le_rfl))
      h1 h2
  have hright : d = 0 := by
    have hev : rp =ᶠ[𝓝[Ici x0] x0] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hq)] with t ht htq
      rcases (mem_Ici.mp ht).eq_or_lt with h | h
      · rw [← h]
        exact hrpx0
      · exact hzero t ⟨h, htq⟩
    have h1 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) d (Ici x0) x0 :=
      hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hev.symm
        (mem_Ici.mpr le_rfl)
    have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici x0) x0 :=
      (hasDerivAt_const x0 (0 : ℝ)).hasDerivWithinAt
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici _ _ (mem_Ici.mpr le_rfl))
      h1 h2
  rw [hright] at hleft
  rcases hsin with h | h <;> rw [h] at hleft
  · have : (-1 : ℝ) / l ≠ 0 := div_ne_zero (by norm_num) hl.ne'
    exact this hleft.symm
  · have : (-(-1 : ℝ)) / l ≠ 0 := div_ne_zero (by norm_num) hl.ne'
    exact this hleft.symm

end CFT.DumbbellC1Glue
