/-
  XIII.4-B の見出し：ダンベルの形の定理（`xiii4b_headline`）。

  * `DumbbellClock`・`DumbbellClockLift`・`DumbbellClockSequence`：r² + ℓ²r′² = ℓ² の C¹ 解の全体の分類。
  * `DumbbellClosedSlice`：両端で閉じた切り口は首の長さ L ≥ 0 ただ一つで決まる。
  ここでは、任意の首の長さの列の実現、閉じた切り口の存在、C² でないこと、ヌル方向の向きを加えてまとめる。
  範囲：
  * 時間対称・W = r′ のとき Misner–Sharp の質量が m = (r/2)(1 − W²) であること、共形平坦が 2mr = ℓ²(1 − W²)² であること（Weyl 曲率の
    成分の式）、N = 2mr − ℓ²(1 − W²)² の輸送の式は、入力として使う（`CFT.DS` の部品）。
  * 共形平坦の式（Weyl の成分）と輸送の式は、EYM の場の方程式を使ったもの。
  * (1) は 1 点での命題で、W² = 1 と r = 0 の点を除く。閉じた切り口では (6) がこの除外を外す。
-/
import CFT.Spherical.DumbbellClosedSlice
import CFT.Spherical.DumbbellShapeConstraintC1

open Real Set Filter Topology

namespace CFT.DumbbellClock

open CFT.DumbbellC1Seq CFT.DumbbellC1Glue

/-! ### 首の長さの列の実現 -/

/-- 首の長さの列 L から作る時刻の列（定義、b₀ = 0） -/
noncomputable def times (L : ℤ → ℝ) (k : ℤ) : ℝ :=
  k * π + ∑ i ∈ Finset.range k.toNat, L (i + 1) - ∑ i ∈ Finset.range (-k).toNat, L (-i)

theorem times_step (L : ℤ → ℝ) (k : ℤ) : times L k = times L (k - 1) + π + L k := by
  unfold times
  rcases lt_or_le 0 k with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
    have a : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have b : ((n : ℤ) + 1 - 1).toNat = n := by omega
    have c : (-((n : ℤ) + 1)).toNat = 0 := by omega
    have d : (-((n : ℤ) + 1 - 1)).toNat = 0 := by omega
    rw [a, b, c, d, Finset.sum_range_succ]
    push_cast
    ring
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    have a : (-(n : ℤ)).toNat = 0 := by omega
    have b : (-(n : ℤ) - 1).toNat = 0 := by omega
    have c : (-(-(n : ℤ))).toNat = n := by omega
    have d : (-(-(n : ℤ) - 1)).toNat = n + 1 := by omega
    rw [a, b, c, d, Finset.sum_range_succ]
    push_cast
    ring

/-- 種類：定理。任意の首の長さの列 L_k ≥ 0（k ∈ ℤ）は、許される列で実現される -/
theorem necks_realized {L : ℤ → ℝ} (h : ∀ k, 0 ≤ L k) :
    Adm (fun k => ((times L k : ℝ) : EReal)) ∧ ∀ k, times L k - (times L (k - 1) + π) = L k := by
  refine ⟨⟨fun k => ?_, ⟨0, EReal.coe_ne_bot _⟩, ⟨0, EReal.coe_ne_top _⟩⟩, fun k => by rw [times_step L k]; ring⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, times_step L (k + 1), add_sub_cancel_right]
  linarith [h (k + 1)]

/-! ### 閉じた切り口の存在と、C² でないこと -/

theorem slice_exists {l L : ℝ} (hl : 0 < l) (hL : 0 ≤ L) :
    IsClosedSlice l (π * l + L) (capNeckCap l L) (capNeckCapDeriv l L) ∧ IsCapNeckCap l L (capNeckCap l L) := by
  have pp := Real.pi_pos
  have pl : 0 < π * l := mul_pos pp hl
  have half : π * l / 2 / l = π / 2 := by
    field_simp
    ring
  have flip : ∀ x, sin ((x - L) / l) = sin ((π * l + L - x) / l) := fun x => by
    rw [← Real.sin_pi_sub]
    congr 1
    field_simp
    ring
  have form : IsCapNeckCap l L (capNeckCap l L) := by
    refine ⟨fun x hx => if_pos hx.2, fun x hx => ?_, fun x hx => ?_⟩
    · unfold capNeckCap
      by_cases k : x ≤ π * l / 2
      · rw [if_pos k, le_antisymm k hx.1, half, Real.sin_pi_div_two, mul_one]
      · rw [if_neg k, if_pos hx.2]
    · have top : x = π * l / 2 + L → l * sin ((π * l + L - x) / l) = l := fun e => by
        rw [e, show π * l + L - (π * l / 2 + L) = π * l / 2 by ring, half, Real.sin_pi_div_two, mul_one]
      unfold capNeckCap
      by_cases k : x ≤ π * l / 2
      · have L0 : L = 0 := by linarith [hx.1]
        have xe : x = π * l / 2 + L := by linarith [hx.1]
        rw [if_pos k, top xe, xe, L0, add_zero, half, Real.sin_pi_div_two, mul_one]
      · by_cases j : x ≤ π * l / 2 + L
        · rw [if_neg k, if_pos j, top (le_antisymm j hx.1)]
        · rw [if_neg k, if_neg j, flip]
  have sol := capNeckCap_solution hl hL
  refine ⟨⟨by linarith, fun x _ => (sol.1 x).hasDerivWithinAt, sol.2.1.continuousOn, fun x _ => sol.2.2 x, ?_, ?_, fun x hx => ?_⟩, form⟩
  · rw [form.1 0 ⟨le_rfl, by linarith⟩, zero_div, Real.sin_zero, mul_zero]
  · rw [form.2.2 _ ⟨by linarith, le_rfl⟩, sub_self, zero_div, Real.sin_zero, mul_zero]
  · rcases le_total x (π * l / 2) with k | k
    · rw [form.1 x ⟨hx.1.le, k⟩]
      refine mul_pos hl (Real.sin_pos_of_pos_of_lt_pi (div_pos hx.1 hl) ?_)
      rw [div_lt_iff₀ hl]
      linarith
    · rcases le_total x (π * l / 2 + L) with j | j
      · rw [form.2.1 x ⟨k, j⟩]
        exact hl
      · rw [form.2.2 x ⟨j, hx.2.le⟩]
        refine mul_pos hl (Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith [hx.2]) hl) ?_)
        rw [div_lt_iff₀ hl]
        linarith

/-- 種類：定理。首の長さが正なら、r′ は帽子と首のつなぎ目で微分できない（C¹ で C² でない） -/
theorem not_c2 {l S L : ℝ} {r rp : ℝ → ℝ} (hl : 0 < l) (h : IsClosedSlice l S r rp) (hL : 0 < L) (hS : S = π * l + L)
    (f : IsCapNeckCap l L r) : ¬DifferentiableAt ℝ rp (π * l / 2) := fun d => by
  have pl : 0 < π * l := mul_pos Real.pi_pos hl
  have half : π * l / 2 / l = π / 2 := by
    field_simp
    ring
  have at0 : rp (π * l / 2) = 0 := by
    have e := h.circle (π * l / 2) ⟨by linarith, by linarith⟩
    rw [f.2.1 _ ⟨le_rfl, by linarith⟩] at e
    have : rp (π * l / 2) ^ 2 = 0 := mul_left_cancel₀ (pow_ne_zero 2 hl.ne') (by linear_combination e)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have dl : ∀ x, HasDerivAt (fun x => l * sin (x / l)) (cos (x / l)) x := fun x => by
    refine ((((hasDerivAt_id x).div_const l).sin).const_mul l).congr_deriv ?_
    simp only [id_eq]
    field_simp
  have inn : ∀ x ∈ Ioo 0 S, HasDerivAt r (rp x) x := fun x hx =>
    (h.der x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have eL : ∀ x ∈ Ioo 0 (π * l / 2), rp x = cos (x / l) := fun x hx =>
    (inn x ⟨hx.1, by linarith [hx.2]⟩).unique ((dl x).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using f.1 y (Ioo_subset_Icc_self hy)))
  have eR : ∀ x ∈ Ioo (π * l / 2) (π * l / 2 + L), rp x = 0 := fun x hx =>
    (inn x ⟨by linarith [hx.1], by linarith [hx.2]⟩).unique ((hasDerivAt_const x l).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using f.2.1 y (Ioo_subset_Icc_self hy)))
  have D := d.hasDerivAt
  have c : HasDerivAt (fun x => cos (x / l)) (-1 / l) (π * l / 2) := by
    refine (((hasDerivAt_id (π * l / 2)).div_const l).cos).congr_deriv ?_
    simp only [id_eq]
    rw [half, Real.sin_pi_div_two]
    ring
  have a1 : HasDerivWithinAt rp (-1 / l) (Iio (π * l / 2)) (π * l / 2) :=
    c.hasDerivWithinAt.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhdsLT (by linarith : (0 : ℝ) < π * l / 2)] with y hy using eL y hy)
      (by rw [at0, half, Real.cos_pi_div_two])
  have a2 : HasDerivWithinAt rp 0 (Ioi (π * l / 2)) (π * l / 2) :=
    (hasDerivWithinAt_const (π * l / 2) (Ioi (π * l / 2)) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : π * l / 2 < π * l / 2 + L)] with y hy using eR y hy) at0
  have b1 := (uniqueDiffWithinAt_Iio (π * l / 2)).eq_deriv _ D.hasDerivWithinAt a1
  have b2 := (uniqueDiffWithinAt_Ioi (π * l / 2)).eq_deriv _ D.hasDerivWithinAt a2
  rw [b2] at b1
  have : -1 / l ≠ 0 := div_ne_zero (by norm_num) hl.ne'
  exact this b1.symm

/-! ### ヌル方向の向き -/

/-- 種類：公式。共形平坦（1 + 2r_ur_v/Ω = ℓ²(1 − W²)²/r²）のとき、輸送の式の右辺が 0 であること ⇔ 向き (r_u, W_u) の二次式が 0 -/
theorem direction_form {r ru rv Om W Wu l : ℝ} (hr : r ≠ 0) (hO : Om ≠ 0) (hl : l ≠ 0) (hu : ru ≠ 0)
    (flat : 1 + 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2) :
    2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r + 4 * l ^ 2 * W * Wu * (1 - W ^ 2) - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om = 0 ↔
      (r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r * Wu ^ 2 + 2 * W * (1 - W ^ 2) * (Wu * ru) + (1 - W ^ 2) ^ 2 / r * ru ^ 2 = 0 := by
  have q : (r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r = -r * (2 * ru * rv / Om) := by
    have : 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 - 1 := by linear_combination flat
    rw [this]
    field_simp
    ring
  have e : (2 * l ^ 2) * ((r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r * Wu ^ 2 + 2 * W * (1 - W ^ 2) * (Wu * ru) + (1 - W ^ 2) ^ 2 / r * ru ^ 2)
      = ru * (2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r + 4 * l ^ 2 * W * Wu * (1 - W ^ 2) - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om) := by
    rw [q]
    ring
  constructor
  · intro h
    rw [h, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  · intro h
    rw [h, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hu

theorem quad_dir {A B D : ℝ} (hD : D ≠ 0) : (∃ p s : ℝ, (p, s) ≠ (0, 0) ∧ A * s ^ 2 + B * (s * p) + D * p ^ 2 = 0) ↔ 0 ≤ B ^ 2 - 4 * D * A := by
  constructor
  · rintro ⟨p, s, n, e⟩
    have s0 : s ≠ 0 := fun h => by
      rw [h] at e
      have : D * p ^ 2 = 0 := by linear_combination e
      have p0 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hD)
      exact n (by rw [h, p0])
    have k : (B ^ 2 - 4 * D * A) * s ^ 2 = (2 * D * p + B * s) ^ 2 := by linear_combination -4 * D * e
    have sp : 0 < s ^ 2 := by positivity
    by_contra q
    have := mul_neg_of_neg_of_pos (not_le.mp q) sp
    rw [k] at this
    linarith [sq_nonneg (2 * D * p + B * s)]
  · intro h
    refine ⟨(-B + √(B ^ 2 - 4 * D * A)) / (2 * D), 1, fun q => one_ne_zero (Prod.mk.inj q).2, ?_⟩
    have q := Real.sq_sqrt h
    have hp : 2 * D * ((-B + √(B ^ 2 - 4 * D * A)) / (2 * D)) = -B + √(B ^ 2 - 4 * D * A) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hD)
    generalize (-B + √(B ^ 2 - 4 * D * A)) / (2 * D) = p at hp ⊢
    refine mul_left_cancel₀ (mul_ne_zero (four_ne_zero) hD) ?_
    linear_combination q + (2 * D * p + B + √(B ^ 2 - 4 * D * A)) * hp

/-- 種類：定理。0 < 1 − W² のとき、共形平坦な解の実のヌル方向の向き (r_u, W_u) ≠ 0 がある ⇔ r² + ℓ²W² ≤ ℓ² -/
theorem direction_iff_disc {r W l : ℝ} (hr : r ≠ 0) (hW : 0 < 1 - W ^ 2) :
    (∃ p s : ℝ, (p, s) ≠ (0, 0) ∧ (r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r * s ^ 2 + 2 * W * (1 - W ^ 2) * (s * p)
      + (1 - W ^ 2) ^ 2 / r * p ^ 2 = 0) ↔ r ^ 2 + l ^ 2 * W ^ 2 ≤ l ^ 2 := by
  rw [quad_dir (div_ne_zero (pow_ne_zero 2 hW.ne') hr)]
  exact CFT.DS.ds_slope_real r W l hr hW

/-- 種類：定理（解の片方向、首の点 r_u = 0 も含む）。共形平坦で輸送の式の右辺が 0 なら、0 でない向き (r_u, W_u) があるのは円板の中だけ -/
theorem disc_of_direction {r ru rv Om W Wu l : ℝ} (hr : r ≠ 0) (hO : Om ≠ 0) (hl : l ≠ 0) (hW : 0 < 1 - W ^ 2) (n : (ru, Wu) ≠ (0, 0))
    (flat : 1 + 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2)
    (h : 2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r + 4 * l ^ 2 * W * Wu * (1 - W ^ 2) - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om = 0) :
    r ^ 2 + l ^ 2 * W ^ 2 ≤ l ^ 2 := by
  refine (direction_iff_disc hr hW).mp ⟨ru, Wu, n, ?_⟩
  have q : (r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r = -r * (2 * ru * rv / Om) := by
    have : 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 - 1 := by linear_combination flat
    rw [this]
    field_simp
    ring
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl)) ?_
  rw [q]
  linear_combination ru * h

/-! ### θ の一意性 -/

/-- 種類：定理。同じ (r, r′) を与える二つの時計は 2π の整数倍だけ違う -/
theorem clock_unique {l : ℝ} (hl : 0 < l) {θ₁ θ₂ : ℝ → ℝ} (h1 : IsClock θ₁) (h2 : IsClock θ₂)
    (hr : ∀ x, l * cos (θ₁ (x / l)) = l * cos (θ₂ (x / l))) (hp : ∀ x, -sin (θ₁ (x / l)) = -sin (θ₂ (x / l))) :
    ∃ n : ℤ, ∀ x, θ₂ x = θ₁ x + n * (2 * π) := by
  have one : ∀ x, cos (θ₂ x - θ₁ x) = 1 := fun x => by
    have a := hr (x * l)
    have b := hp (x * l)
    rw [mul_div_cancel_right₀ x hl.ne'] at a b
    have a' := mul_left_cancel₀ hl.ne' a
    have b' := neg_injective b
    rw [Real.cos_sub, ← a', ← b']
    linear_combination Real.sin_sq_add_cos_sq (θ₁ x)
  have c : Continuous fun x => θ₂ x - θ₁ x := h2.continuous.sub h1.continuous
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (one 0)
  have key : ∀ x, ∀ m : ℤ, m * (2 * π) = θ₂ x - θ₁ x → m = n := fun x m hm => by
    have pp := Real.pi_pos
    by_contra ne
    rcases lt_or_gt_of_ne ne with k | k
    · have k' : (m : ℝ) + 1 ≤ n := by exact_mod_cast k
      have k'' := mul_le_mul_of_nonneg_right k' (by linarith : (0 : ℝ) ≤ 2 * π)
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := π + m * (2 * π)) c ⟨x, by linarith⟩
        ⟨0, by nlinarith⟩
      have := one t
      rw [show θ₂ t - θ₁ t = _ from ht, Real.cos_add_int_mul_two_pi, Real.cos_pi] at this
      linarith
    · have k' : (n : ℝ) + 1 ≤ m := by exact_mod_cast k
      have k'' := mul_le_mul_of_nonneg_right k' (by linarith : (0 : ℝ) ≤ 2 * π)
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := π + n * (2 * π)) c ⟨0, by linarith⟩
        ⟨x, by nlinarith⟩
      have := one t
      rw [show θ₂ t - θ₁ t = _ from ht, Real.cos_add_int_mul_two_pi, Real.cos_pi] at this
      linarith
  refine ⟨n, fun x => ?_⟩
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp (one x)
  rw [← key x m hm]
  linarith

/-! ### 共形平坦から円の方程式へ（閉じた切り口） -/

/-- 閉じた共形平坦な切り口（定義）：[0, S] の上の C¹ 級の面積半径で、両端で r = 0、内側で r > 0、W = r′ と質量 m = (r/2)(1 − r′²) について
    内側の各点で 2mr = ℓ²(1 − r′²)² -/
structure IsClosedFlatSlice (l S : ℝ) (r rp : ℝ → ℝ) : Prop where
  pos : 0 < S
  der : ∀ x ∈ Icc 0 S, HasDerivWithinAt r (rp x) (Icc 0 S) x
  cont : ContinuousOn rp (Icc 0 S)
  flat : ∀ x ∈ Ioo 0 S, 2 * (r x / 2 * (1 - rp x ^ 2)) * r x = l ^ 2 * (1 - rp x ^ 2) ^ 2
  left : r 0 = 0
  right : r S = 0
  inner : ∀ x ∈ Ioo 0 S, 0 < r x

/-- 種類：定理。閉じた共形平坦な切り口は円の方程式をみたす（W² ≠ 1 は仮定しない。W² ≡ 1 の枝は両端で r = 0 であることから落ちる） -/
theorem flat_slice {l S : ℝ} {r rp : ℝ → ℝ} (hl : 0 < l) (h : IsClosedFlatSlice l S r rp) : IsClosedSlice l S r rp := by
  have rc : ContinuousOn r (Icc 0 S) := fun x hx => (h.der x hx).continuousWithinAt
  obtain ⟨c, hc, ec⟩ := exists_hasDerivAt_eq_zero h.pos rc (h.left.trans h.right.symm) fun x hx =>
    (h.der x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  set q : ℝ → ℝ := fun x => l ^ 2 * (1 - rp x ^ 2) / r x ^ 2
  have r2 : ∀ x ∈ Ioo 0 S, r x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (h.inner x hx).ne'
  have qc : ContinuousOn q (Ioo 0 S) :=
    (continuousOn_const.mul (continuousOn_const.sub ((h.cont.mono Ioo_subset_Icc_self).pow 2))).div
      ((rc.mono Ioo_subset_Icc_self).pow 2) r2
  have two : ∀ x ∈ Ioo 0 S, q x = 0 ∨ q x = 1 := fun x hx => by
    have f := h.flat x hx
    have k : (1 - rp x ^ 2) * (r x ^ 2 - l ^ 2 * (1 - rp x ^ 2)) = 0 := by linear_combination f
    rcases mul_eq_zero.mp k with a | a
    · left
      show l ^ 2 * (1 - rp x ^ 2) / r x ^ 2 = 0
      rw [a, mul_zero, zero_div]
    · right
      show l ^ 2 * (1 - rp x ^ 2) / r x ^ 2 = 1
      rw [div_eq_one_iff_eq (r2 x hx)]
      linarith
  have qone : q c = 1 := (two c hc).resolve_left fun z => by
    have z' : l ^ 2 * (1 - rp c ^ 2) / r c ^ 2 = 0 := z
    rw [ec, div_eq_zero_iff] at z'
    rcases z' with z' | z'
    · have : l ^ 2 = 0 := by linear_combination z'
      exact pow_ne_zero 2 hl.ne' this
    · exact r2 c hc z'
  have all : ∀ x ∈ Ioo 0 S, q x = 1 := fun x hx => (two x hx).resolve_left fun z => by
    obtain ⟨t, ht, e⟩ := isPreconnected_Ioo.intermediate_value hx hc qc (show (1 / 2 : ℝ) ∈ Icc (q x) (q c) by
      rw [z, qone]
      constructor <;> norm_num)
    rcases two t ht with k | k <;> rw [k] at e <;> norm_num at e
  have ci : EqOn (fun x => r x ^ 2 + l ^ 2 * rp x ^ 2) (fun _ => l ^ 2) (Ioo 0 S) := fun x hx => by
    have a : l ^ 2 * (1 - rp x ^ 2) / r x ^ 2 = 1 := all x hx
    rw [div_eq_one_iff_eq (r2 x hx)] at a
    show r x ^ 2 + l ^ 2 * rp x ^ 2 = l ^ 2
    linear_combination -a
  have cl := ci.of_subset_closure ((rc.pow 2).add (continuousOn_const.mul (h.cont.pow 2))) continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo h.pos.ne).ge
  exact ⟨h.pos, h.der, h.cont, cl, h.left, h.right, h.inner⟩

/-! ### 見出し -/

/-- 種類：見出し（XIII.4-B、ダンベルの形の定理）。ℓ > 0。
    (1) r ≠ 0、W² ≠ 1、m = (r/2)(1 − W²)（時間対称・W = r′）のとき、共形平坦 2mr = ℓ²(1 − W²)² ⇔ r² + ℓ²W² = ℓ²。
    (2) (r, ℓW) の平面で、帽子の時空 r = ℓcos η sin χ、W = cos χ は円板 r² + ℓ²W² ≤ ℓ² の中にあり、円の上にあるのは sin η = 0（時間対称な瞬間）か
        sin χ = 0（極）のときだけ。
    (3) r² + ℓ²r′² = ℓ² の解は、2 回微分できる点で r′ = 0（首）か r″ = −r/ℓ²（帽子）。首 r = ℓ の各点には、そこで接する帽子がある。
        （包絡線：各点で族の一員に接する曲線、の意味で使う）
    (4) 全直線の C¹ 解はすべて r = ℓcos θ(x/ℓ)、r′ = −sin θ(x/ℓ)、θ は時計（速さ 1 で進み、πℤ の所でだけ止まれる）。
        同じ解を与える θ は 2π の整数倍だけ違う。定数解 r ≡ ±ℓ（全体が一つの首）を除き、
        全直線の解は r の符号が変わる（首は ℓ と −ℓ を交互にとる。この文は型にはない注）。
    (5) 時計 θ と、b_k + π ≤ b_{k+1} をみたす列 b : ℤ → [−∞, +∞]（全部が −∞ でも、全部が +∞ でもない。途中から ±∞ になるのは可で、
        端の半直線の首、−∞ の次が +∞ なら全直線の首にあたる）は、θ(x) ≤ kπ ⇔ x ≤ b_k で一対一。k 番目の首は [b_{k−1} + π, b_k]。長さの単位は ℓ（実際の長さは ℓ 倍）。
        両方向に無限に続くどんな首の長さの列 L_k ≥ 0（k ∈ ℤ）も実現される。
    (6) 両端で r = 0、内側で r > 0 の閉じた切り口：共形平坦（W = r′、m = (r/2)(1 − W²)、2mr = ℓ²(1 − W²)²）なら円の方程式をみたす
        （W² ≠ 1 は仮定しない）。それは首の長さ L ≥ 0（実際の長さ）ただ一つで決まり（帽子・首・帽子、全長 πℓ + L）、どの L ≥ 0 も実現される。
        L > 0 なら C¹ で C² でない（左のつなぎ目で r′ が微分できない）。S¹ × S² や半直線の切り口は含まない。
    (7) ヌル方向（u 方向）。Σ_u は N = 2mr − ℓ²(1 − W²)² の輸送の式 N_u − (r_u/r)N = Σ_u の右辺で、N ≡ 0 なら Σ_u = 0。
        共形平坦で r_u ≠ 0 のとき、Σ_u = 0 ⇔ 向き (r_u, W_u) の二次式が 0。0 < 1 − W² のとき、その二次式に 0 でない実の根がある ⇔ r² + ℓ²W² ≤ ℓ²。
        解については、Σ_u = 0 で (r_u, W_u) ≠ 0 なら円板の中（r_u = 0 も含む）。円の上では判別式が 0 で、根は重なる -/
theorem xiii4b_headline (l : ℝ) (hl : 0 < l) :
    (∀ r W m : ℝ, r ≠ 0 → 1 - W ^ 2 ≠ 0 → m = r / 2 * (1 - W ^ 2) →
      (2 * m * r = l ^ 2 * (1 - W ^ 2) ^ 2 ↔ r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2)) ∧
    (∀ η χ : ℝ, (l * cos η * sin χ) ^ 2 + l ^ 2 * cos χ ^ 2 ≤ l ^ 2 ∧
      ((l * cos η * sin χ) ^ 2 + l ^ 2 * cos χ ^ 2 = l ^ 2 ↔ sin η = 0 ∨ sin χ = 0)) ∧
    ((∀ (r r' : ℝ → ℝ) (x r'' : ℝ), (∀ y, r y ^ 2 + l ^ 2 * r' y ^ 2 = l ^ 2) → HasDerivAt r (r' x) x → HasDerivAt r' r'' x →
        r' x = 0 ∨ r'' = -(r x) / l ^ 2) ∧
      ∀ x : ℝ, ∃ a : ℝ, l * sin ((x - a) / l) = l ∧ HasDerivAt (fun y => l * sin ((y - a) / l)) 0 x) ∧
    ((∀ r rp : ℝ → ℝ, IsC1Solution l r rp ↔ ∃ θ, IsClock θ ∧ ∀ x, r x = l * cos (θ (x / l)) ∧ rp x = -sin (θ (x / l))) ∧
      ∀ θ₁ θ₂, IsClock θ₁ → IsClock θ₂ → (∀ x, l * cos (θ₁ (x / l)) = l * cos (θ₂ (x / l))) →
        (∀ x, -sin (θ₁ (x / l)) = -sin (θ₂ (x / l))) → ∃ n : ℤ, ∀ x, θ₂ x = θ₁ x + n * (2 * π)) ∧
    ((∀ θ, IsClock θ → ∃! b, Adm b ∧ Follows b θ) ∧ (∀ b, Adm b → ∃! θ, IsClock θ ∧ Follows b θ) ∧
      (∀ b θ, IsClock θ → Follows b θ → ∀ (k : ℤ) (x : ℝ),
        (θ x = k * π ↔ b (k - 1) + ((π : ℝ) : EReal) ≤ (x : EReal) ∧ (x : EReal) ≤ b k)) ∧
      ∀ L : ℤ → ℝ, (∀ k, 0 ≤ L k) → ∃ b : ℤ → ℝ, Adm (fun k => ((b k : ℝ) : EReal)) ∧ ∀ k, b k - (b (k - 1) + π) = L k) ∧
    ((∀ (S : ℝ) (r rp : ℝ → ℝ), IsClosedFlatSlice l S r rp → IsClosedSlice l S r rp) ∧
      (∀ (S : ℝ) (r rp : ℝ → ℝ), IsClosedSlice l S r rp → ∃! L, 0 ≤ L ∧ S = π * l + L ∧ IsCapNeckCap l L r) ∧
      (∀ L : ℝ, 0 ≤ L → ∃ r rp : ℝ → ℝ, IsClosedSlice l (π * l + L) r rp ∧ IsCapNeckCap l L r) ∧
      ∀ (S L : ℝ) (r rp : ℝ → ℝ), IsClosedSlice l S r rp → 0 < L → S = π * l + L → IsCapNeckCap l L r →
        ¬DifferentiableAt ℝ rp (π * l / 2)) ∧
    ((∀ r ru rv Om W Wu : ℝ, r ≠ 0 → Om ≠ 0 → ru ≠ 0 → 1 + 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 →
        (2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r + 4 * l ^ 2 * W * Wu * (1 - W ^ 2) - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om = 0 ↔
          (r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r * Wu ^ 2 + 2 * W * (1 - W ^ 2) * (Wu * ru) + (1 - W ^ 2) ^ 2 / r * ru ^ 2 = 0)) ∧
      (∀ r W : ℝ, r ≠ 0 → 0 < 1 - W ^ 2 →
        ((∃ p s : ℝ, (p, s) ≠ (0, 0) ∧ (r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r * s ^ 2 + 2 * W * (1 - W ^ 2) * (s * p)
          + (1 - W ^ 2) ^ 2 / r * p ^ 2 = 0) ↔ r ^ 2 + l ^ 2 * W ^ 2 ≤ l ^ 2)) ∧
      (∀ r ru rv Om W Wu : ℝ, r ≠ 0 → Om ≠ 0 → 0 < 1 - W ^ 2 → (ru, Wu) ≠ (0, 0) →
        1 + 2 * ru * rv / Om = l ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 2 →
        2 * ru * l ^ 2 * (1 - W ^ 2) ^ 2 / r + 4 * l ^ 2 * W * Wu * (1 - W ^ 2) - 4 * l ^ 2 * r * rv * Wu ^ 2 / Om = 0 →
        r ^ 2 + l ^ 2 * W ^ 2 ≤ l ^ 2) ∧
      ∀ r W : ℝ, r ≠ 0 → r ^ 2 + l ^ 2 * W ^ 2 = l ^ 2 →
        (2 * W * (1 - W ^ 2)) ^ 2 - 4 * ((1 - W ^ 2) ^ 2 / r) * ((r ^ 2 - l ^ 2 * (1 - W ^ 2) ^ 2) / r) = 0) := by
  refine ⟨fun r W m hr hW hm => ⟨CFT.DumbbellC1.circle_of_constraint_flat r W l m hr hW hm, CFT.DumbbellC1.flat_of_circle r W l m hm⟩,
    fun η χ => ?_, ⟨fun r r' x r'' h d d' => CFT.DS.ds_branch hl.ne' h d d', fun x => ⟨x - π * l / 2, ?_⟩⟩,
    ⟨fun r rp => solution_iff_clock hl, fun θ₁ θ₂ h1 h2 hr hp => clock_unique hl h1 h2 hr hp⟩,
    ⟨fun θ h => clock_to_seq h, fun b h => seq_to_clock h, fun b θ c f k x => neck_iff c f k x,
      fun L h => ⟨times L, necks_realized h⟩⟩,
    ⟨fun S r rp h => flat_slice hl h, fun S r rp h => closed_slice hl h, fun L h => ⟨_, _, slice_exists hl h⟩, fun S L r rp h hL hS f => not_c2 hl h hL hS f⟩,
    ⟨fun r ru rv Om W Wu hr hO hu f => direction_form hr hO hl.ne' hu f, fun r W hr hW => direction_iff_disc hr hW,
      fun r ru rv Om W Wu hr hO hW n f h => disc_of_direction hr hO hl.ne' hW n f h, fun r W hr e => ?_⟩⟩
  · have e := CFT.DS.ds_cap_disc l η χ
    have n : 0 ≤ l ^ 2 * sin η ^ 2 * sin χ ^ 2 := by positivity
    refine ⟨by linarith, ⟨fun q => ?_, fun q => ?_⟩⟩
    · have z : l ^ 2 * (sin η * sin χ) ^ 2 = 0 := by linear_combination e - q
      exact mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp z).resolve_left (by positivity)))
    · rw [e]
      rcases q with q | q <;> rw [q] <;> ring
  · have half : (x - (x - π * l / 2)) / l = π / 2 := by
      field_simp
      ring
    refine ⟨by rw [half, Real.sin_pi_div_two, mul_one], ?_⟩
    refine (((((hasDerivAt_id x).sub_const (x - π * l / 2)).div_const l).sin).const_mul l).congr_deriv ?_
    simp only [id_eq]
    rw [half, Real.cos_pi_div_two]
    ring
  · rw [CFT.DS.ds_slope_disc r W l hr, show l ^ 2 * (1 - W ^ 2) - r ^ 2 = 0 by linear_combination -e, mul_zero]

end CFT.DumbbellClock
