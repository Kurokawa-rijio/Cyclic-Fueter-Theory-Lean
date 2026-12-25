/-
  XIII.4-B の段 4：閉じた切り口。

  区間 [0, S] の上の円の方程式の C¹ 解で、両端で r = 0、内側で r > 0 のもの（閉じたダンベル）は、首の長さ L ≥ 0 ただ一つで決まる
  （`closed_slice`）：S = πℓ + L で、r は 帽子 ℓ sin(x/ℓ)、首 ℓ、帽子 ℓ sin((S − x)/ℓ)。
  端の外へは帽子をそのまま延ばして全直線の解にし、`solution_iff_clock` を使う。
-/
import CFT.Spherical.DumbbellClockSequence

open Real Set Filter Topology

namespace CFT.DumbbellClock

open CFT.DumbbellC1Seq

/-- 閉じた切り口（定義）：[0, S] の上の C¹ 解で、両端で r = 0、内側で r > 0 -/
structure IsClosedSlice (l S : ℝ) (r rp : ℝ → ℝ) : Prop where
  pos : 0 < S
  der : ∀ x ∈ Icc 0 S, HasDerivWithinAt r (rp x) (Icc 0 S) x
  cont : ContinuousOn rp (Icc 0 S)
  circle : ∀ x ∈ Icc 0 S, r x ^ 2 + l ^ 2 * rp x ^ 2 = l ^ 2
  left : r 0 = 0
  right : r S = 0
  inner : ∀ x ∈ Ioo 0 S, 0 < r x

variable {l S : ℝ} {r rp : ℝ → ℝ}

theorem end_sq (hl : 0 < l) (h : IsClosedSlice l S r rp) {x : ℝ} (hx : x ∈ Icc 0 S) (z : r x = 0) : rp x = 1 ∨ rp x = -1 := by
  have e := h.circle x hx
  rw [z] at e
  refine sq_eq_one_iff_of_side (mul_left_cancel₀ (pow_ne_zero 2 hl.ne') ?_)
  linear_combination e

theorem rp_left (hl : 0 < l) (h : IsClosedSlice l S r rp) : rp 0 = 1 := by
  refine (end_sq hl h ⟨le_rfl, h.pos.le⟩ h.left).resolve_right fun n => ?_
  have t := (hasDerivWithinAt_iff_tendsto_slope' (fun q : (0 : ℝ) ∈ Ioo 0 S => lt_irrefl _ q.1)).mp
    ((h.der 0 ⟨le_rfl, h.pos.le⟩).mono Ioo_subset_Icc_self)
  haveI := left_nhdsWithin_Ioo_neBot h.pos
  have g : 0 ≤ rp 0 := ge_of_tendsto t (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, h.left, sub_zero, sub_zero]
    exact div_nonneg (h.inner x hx).le hx.1.le)
  linarith

theorem rp_right (hl : 0 < l) (h : IsClosedSlice l S r rp) : rp S = -1 := by
  refine (end_sq hl h ⟨h.pos.le, le_rfl⟩ h.right).resolve_left fun n => ?_
  have t := (hasDerivWithinAt_iff_tendsto_slope' (fun q : S ∈ Ioo 0 S => lt_irrefl _ q.2)).mp
    ((h.der S ⟨h.pos.le, le_rfl⟩).mono Ioo_subset_Icc_self)
  haveI := right_nhdsWithin_Ioo_neBot h.pos
  have g : rp S ≤ 0 := le_of_tendsto t (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, h.right, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (h.inner x hx).le (by linarith [hx.2]))
  linarith

/-- 端の外へ延ばした解（定義） -/
noncomputable def ext (l S : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 0 then l * sin (x / l) else if x ≤ S then r x else l * sin ((S - x) / l)

noncomputable def extp (l S : ℝ) (rp : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then cos (x / l) else if x ≤ S then rp (max 0 (min x S)) else -cos ((S - x) / l)

theorem glue_at {f g : ℝ → ℝ} {a t : ℝ} (h1 : HasDerivWithinAt f a (Iic t) t) (h2 : HasDerivWithinAt g a (Ici t) t) (e : f t = g t) :
    HasDerivAt (fun x => if x ≤ t then f x else g x) a t := by
  have a1 : HasDerivWithinAt (fun x => if x ≤ t then f x else g x) a (Iic t) t :=
    h1.congr (fun x hx => if_pos hx) (if_pos le_rfl)
  have a2 : HasDerivWithinAt (fun x => if x ≤ t then f x else g x) a (Ici t) t :=
    h2.congr (fun x hx => by
      by_cases k : x ≤ t
      · have : x = t := le_antisymm k hx
        rw [if_pos k, this, e]
      · rw [if_neg k]) (by rw [if_pos le_rfl, e])
  have u := a1.union a2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at u

theorem ext_solution (hl : 0 < l) (h : IsClosedSlice l S r rp) : IsC1Solution l (ext l S r) (extp l S rp) := by
  have Sp := h.pos
  have r0 := rp_left hl h
  have rS := rp_right hl h
  have dl : ∀ x, HasDerivAt (fun x => l * sin (x / l)) (cos (x / l)) x := fun x => by
    refine ((((hasDerivAt_id x).div_const l).sin).const_mul l).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have dr : ∀ x, HasDerivAt (fun x => l * sin ((S - x) / l)) (-cos ((S - x) / l)) x := fun x => by
    refine ((((((hasDerivAt_id x).const_sub S).div_const l).sin)).const_mul l).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have clamp : ∀ x ∈ Icc 0 S, max 0 (min x S) = x := fun x hx => by rw [min_eq_left hx.2, max_eq_right hx.1]
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · rcases lt_trichotomy x 0 with k | k | k
    · have e : extp l S rp x = cos (x / l) := if_pos k.le
      rw [e]
      refine (dl x).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds k] with y hy using if_pos (le_of_lt hy)
    · subst k
      have e : extp l S rp 0 = 1 := by
        unfold extp
        rw [if_pos le_rfl, zero_div, Real.cos_zero]
      rw [e]
      refine glue_at ((dl 0).hasDerivWithinAt.congr_deriv (by rw [zero_div, Real.cos_zero])) ?_ (by
        rw [if_pos Sp.le, zero_div, Real.sin_zero, mul_zero, h.left])
      have n : Icc 0 S ∈ 𝓝[Ici 0] (0 : ℝ) := Icc_mem_nhdsWithin_Ici ⟨le_rfl, Sp⟩
      have d := (h.der 0 ⟨le_rfl, Sp.le⟩).mono_of_mem_nhdsWithin n
      rw [r0] at d
      refine d.congr_of_eventuallyEq ?_ (if_pos Sp.le)
      filter_upwards [n] with y hy using if_pos hy.2
    · have ev : ext l S r =ᶠ[𝓝 x] fun x => if x ≤ S then r x else l * sin ((S - x) / l) := by
        filter_upwards [lt_mem_nhds k] with y hy using if_neg (not_le.mpr hy)
      have e : extp l S rp x = if x ≤ S then rp (max 0 (min x S)) else -cos ((S - x) / l) := if_neg (not_le.mpr k)
      rw [e]
      refine HasDerivAt.congr_of_eventuallyEq ?_ ev
      rcases lt_trichotomy x S with j | j | j
      · rw [if_pos j.le, clamp x ⟨k.le, j.le⟩]
        refine ((h.der x ⟨k.le, j.le⟩).hasDerivAt (Icc_mem_nhds k j)).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds j] with y hy using if_pos (le_of_lt hy)
      · subst j
        rw [if_pos le_rfl, clamp x ⟨k.le, le_rfl⟩, rS]
        refine glue_at ?_ ((dr x).hasDerivWithinAt.congr_deriv (by rw [sub_self, zero_div, Real.cos_zero])) (by
          rw [sub_self, zero_div, Real.sin_zero, mul_zero, h.right])
        have d := (h.der x ⟨k.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Iic ⟨k, le_rfl⟩)
        rwa [rS] at d
      · rw [if_neg (not_le.mpr j)]
        refine (dr x).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds j] with y hy using if_neg (not_le.mpr hy)
  · refine Continuous.if_le (Real.continuous_cos.comp (continuous_id.div_const l)) (Continuous.if_le
      (h.cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) fun x =>
        ⟨le_max_left _ _, max_le Sp.le (min_le_right _ _)⟩)
      (Real.continuous_cos.comp ((continuous_const.sub continuous_id).div_const l)).neg continuous_id continuous_const fun x hx => ?_)
      continuous_id continuous_const fun x hx => ?_
    · have hx' : x = S := hx
      show rp (max 0 (min x S)) = -cos ((S - x) / l)
      rw [hx', clamp S ⟨Sp.le, le_rfl⟩, rS, sub_self, zero_div, Real.cos_zero]
    · have hx' : x = 0 := hx
      show cos (x / l) = if x ≤ S then rp (max 0 (min x S)) else -cos ((S - x) / l)
      rw [hx', if_pos Sp.le, clamp 0 ⟨le_rfl, Sp.le⟩, r0, zero_div, Real.cos_zero]
  · unfold ext extp
    by_cases k : x ≤ 0
    · rw [if_pos k, if_pos k]
      linear_combination l ^ 2 * Real.sin_sq_add_cos_sq (x / l)
    · rw [if_neg k, if_neg k]
      by_cases j : x ≤ S
      · have m : x ∈ Icc 0 S := ⟨(not_le.mp k).le, j⟩
        rw [if_pos j, if_pos j, clamp x m]
        exact h.circle x m
      · rw [if_neg j, if_neg j]
        linear_combination l ^ 2 * Real.sin_sq_add_cos_sq ((S - x) / l)

theorem ext_eq (h : IsClosedSlice l S r rp) {x : ℝ} (hx : x ∈ Icc 0 S) : ext l S r x = r x := by
  unfold ext
  by_cases k : x ≤ 0
  · have : x = 0 := le_antisymm k hx.1
    rw [if_pos k, this, zero_div, Real.sin_zero, mul_zero, h.left]
  · rw [if_neg k, if_pos hx.2]

/-- 帽子・首・帽子の形（定義） -/
def IsCapNeckCap (l L : ℝ) (r : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 (π * l / 2), r x = l * sin (x / l)) ∧ (∀ x ∈ Icc (π * l / 2) (π * l / 2 + L), r x = l) ∧
    ∀ x ∈ Icc (π * l / 2 + L) (π * l + L), r x = l * sin ((π * l + L - x) / l)

/-- 種類：定理（重）。閉じた切り口は、首の長さ L ≥ 0 ただ一つで決まる -/
theorem closed_slice (hl : 0 < l) (h : IsClosedSlice l S r rp) : ∃! L, 0 ≤ L ∧ S = π * l + L ∧ IsCapNeckCap l L r := by
  have pp := Real.pi_pos
  obtain ⟨θ, c, f⟩ := (solution_iff_clock hl).mp (ext_solution hl h)
  have Sp := h.pos
  set T := S / l
  have Tp : 0 < T := div_pos Sp hl
  have rr : ∀ x ∈ Icc 0 S, r x = l * cos (θ (x / l)) := fun x hx => (ext_eq h hx).symm.trans (f x).1
  have s0 : sin (θ 0) = -1 := by
    have a := (f 0).2
    unfold extp at a
    rw [if_pos le_rfl, zero_div, Real.cos_zero] at a
    linarith
  have sT : sin (θ T) = 1 := by
    have a := (f S).2
    unfold extp at a
    rw [if_neg (not_le.mpr Sp), if_pos le_rfl, min_self, max_eq_right Sp.le, rp_right hl h] at a
    linarith
  obtain ⟨m, hm⟩ := Real.sin_eq_neg_one_iff.mp s0
  obtain ⟨n, hn⟩ := Real.sin_eq_one_iff.mp sT
  have mT := c.1 0 T Tp.le
  have mn : n = m := by
    rcases lt_trichotomy n m with k | k | k
    · have a : (n : ℝ) + 1 ≤ m := by exact_mod_cast k
      nlinarith [mul_le_mul_of_nonneg_right a (by linarith : (0 : ℝ) ≤ 2 * π)]
    · exact k
    · exfalso
      have a : (m : ℝ) + 1 ≤ n := by exact_mod_cast k
      have a' := mul_le_mul_of_nonneg_right a (by linarith : (0 : ℝ) ≤ 2 * π)
      have v : π + m * (2 * π) ∈ Icc (θ 0) (θ T) := ⟨by linarith, by nlinarith⟩
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc Tp.le c.continuous.continuousOn v
      have cm : cos (θ t) = -1 := by
        rw [e, Real.cos_add_int_mul_two_pi, Real.cos_pi]
      have tI : t * l ∈ Icc 0 S := ⟨mul_nonneg ht.1 hl.le, by
        have := mul_le_mul_of_nonneg_right ht.2 hl.le
        rwa [div_mul_cancel₀ S hl.ne'] at this⟩
      have q := rr _ tI
      rw [mul_div_cancel_right₀ _ hl.ne', cm] at q
      rcases tI.1.eq_or_lt with z | z
      · rw [← z, h.left] at q
        linarith
      · rcases tI.2.eq_or_lt with y | y
        · rw [y, h.right] at q
          linarith
        · linarith [h.inner _ ⟨z, y⟩]
  subst mn
  set C := (n : ℝ) * (2 * π)
  have C2 : C = ((2 * n : ℤ) : ℝ) * π := by
    push_cast
    ring
  have C1 : C - π = ((2 * n - 1 : ℤ) : ℝ) * π := by
    push_cast
    ring
  have co : ∀ u, cos (C + u) = cos u := fun u => by
    rw [add_comm]
    exact Real.cos_add_int_mul_two_pi u n
  have L0 : 0 ≤ T - π := by linarith
  have first : ∀ t ∈ Icc 0 (π / 2), θ t = C - π / 2 + t := by
    have o : ∀ t, 0 ≤ t → t < π / 2 → θ t = C - π / 2 + t := fun t t0 t1 => by
      rcases t0.eq_or_lt with z | z
      · rw [← z, ← hm]
        ring
      · have a := (c.1 0 t t0).2
        have b := run c (k := 2 * n - 1) z (by rw [← C1]; linarith) (by rw [← C1]; linarith)
        linarith
    intro t ht
    rcases ht.2.lt_or_eq with k | k
    · exact o t ht.1 k
    · have a := (c.1 0 t ht.1).2
      refine le_antisymm (by linarith) (le_of_forall_pos_le_add fun e e0 => ?_)
      have b := o (max 0 (t - e)) (le_max_left _ _) (max_lt (by linarith) (by linarith))
      have d := (c.1 (max 0 (t - e)) t (max_le ht.1 (by linarith))).1
      linarith [le_max_right 0 (t - e)]
  have last : ∀ t ∈ Icc (T - π / 2) T, θ t = C + π / 2 - (T - t) := by
    have o : ∀ t, T - π / 2 < t → t ≤ T → θ t = C + π / 2 - (T - t) := fun t t0 t1 => by
      rcases t1.eq_or_lt with z | z
      · rw [z, ← hn]
        ring
      · have a := (c.1 t T t1).2
        have b := run c (k := 2 * n) z (by rw [← C2]; linarith) (by rw [← C2]; linarith)
        linarith
    intro t ht
    rcases ht.1.lt_or_eq with k | k
    · exact o t k ht.2
    · have a := (c.1 t T ht.2).2
      refine le_antisymm (le_of_forall_pos_le_add fun e e0 => ?_) (by linarith)
      have b := o (min T (t + e)) (lt_min (by linarith) (by linarith)) (min_le_left _ _)
      have d := (c.1 t (min T (t + e)) (le_min ht.2 (by linarith))).1
      linarith [min_le_right T (t + e)]
  have eT : S = T * l := (div_mul_cancel₀ S hl.ne').symm
  refine ⟨S - π * l, ⟨?_, by ring, ?_, ?_, ?_⟩, fun L' q => by linarith [q.2.1]⟩
  · have := mul_nonneg L0 hl.le
    rw [sub_mul, ← eT] at this
    exact this
  · intro x hx
    have x1 : x / l ≤ π / 2 := by
      rw [div_le_iff₀ hl]
      linarith [hx.2]
    have pS : π * l ≤ S := by
      have := mul_nonneg L0 hl.le
      rw [sub_mul, ← eT] at this
      linarith
    rw [rr x ⟨hx.1, by nlinarith [hx.2, mul_pos pp hl]⟩, first _ ⟨div_nonneg hx.1 hl.le, x1⟩,
      show C - π / 2 + x / l = C + (x / l - π / 2) by ring, co, Real.cos_sub_pi_div_two]
  · intro x hx
    have x1 : π / 2 ≤ x / l := by
      rw [le_div_iff₀ hl]
      linarith [hx.1]
    have x2 : x / l ≤ T - π / 2 := by
      rw [div_le_iff₀ hl, sub_mul, ← eT]
      linarith [hx.2]
    have a := (c.1 (π / 2) (x / l) x1).1
    have b := (c.1 (x / l) (T - π / 2) x2).1
    rw [first _ ⟨by linarith, le_rfl⟩] at a
    rw [last _ ⟨le_rfl, by linarith⟩] at b
    have e : θ (x / l) = C + 0 := by linarith
    rw [rr x ⟨by nlinarith [hx.1, mul_pos pp hl], by nlinarith [hx.2, mul_pos pp hl]⟩, e, co, Real.cos_zero, mul_one]
  · intro x hx
    have x1 : T - π / 2 ≤ x / l := by
      rw [le_div_iff₀ hl, sub_mul, ← eT]
      linarith [hx.1]
    have x2 : x / l ≤ T := div_le_div_of_nonneg_right (by linarith [hx.2]) hl.le
    have x0 : 0 ≤ x := by
      have : 0 ≤ x / l := by linarith
      rw [le_div_iff₀ hl, zero_mul] at this
      exact this
    rw [rr x ⟨x0, by linarith [hx.2]⟩, last _ ⟨x1, x2⟩, show C + π / 2 - (T - x / l) = C + (π / 2 - (T - x / l)) by ring, co,
      Real.cos_pi_div_two_sub]
    congr 2
    rw [div_sub_div_same]
    ring

end CFT.DumbbellClock
