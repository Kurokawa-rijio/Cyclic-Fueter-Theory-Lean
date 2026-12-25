/-
  XIII.4-B の段 1：円の方程式 r² + ℓ²r′² = ℓ² の C¹ 解を、角度 θ の「時計」で書く。

  時計（`IsClock`）：0 ≤ θ(y) − θ(x) ≤ y − x（x ≤ y）で、sin θ ≠ 0 の点では θ′ = 1。つまり速さ 1 で進み、πℤ の所でだけ止まれる。
  * `clock_solution`：θ が時計なら r = ℓcos θ(x/ℓ)、r′ = −sin θ(x/ℓ) は C¹ 解。止まっている間が首、進んでいる間が帽子の弧。
  * `next_run`・`prev_run`：C¹ 解の特異点 p（r′ = 0）から右（左）へたどると、ずっと首であるか、有限の長さの首のあとに
    長さちょうど πℓ の帽子の弧が続く。
  逆（すべての C¹ 解がこの形に書けること）は、この二つから次の段で示す。
-/
import CFT.Spherical.DumbbellC1SequenceReconstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Set Filter Topology

namespace CFT.DumbbellClock

open CFT.DumbbellC1Seq

/-- 時計（定義） -/
def IsClock (θ : ℝ → ℝ) : Prop :=
  (∀ x y, x ≤ y → 0 ≤ θ y - θ x ∧ θ y - θ x ≤ y - x) ∧ ∀ x, sin (θ x) ≠ 0 → HasDerivAt θ 1 x

theorem IsClock.abs_le {θ : ℝ → ℝ} (h : IsClock θ) (x y : ℝ) : |θ y - θ x| ≤ |y - x| := by
  rcases le_total x y with k | k
  · obtain ⟨a, b⟩ := h.1 x y k
    rwa [abs_of_nonneg a, abs_of_nonneg (by linarith)]
  · obtain ⟨a, b⟩ := h.1 y x k
    rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg a, abs_of_nonneg (by linarith)]
    exact b

theorem IsClock.continuous {θ : ℝ → ℝ} (h : IsClock θ) : Continuous θ :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact h.abs_le y x).continuous

/-- 種類：定理。時計のとき (cos θ)′ = −sin θ がすべての点で成り立つ（止まる点では両辺とも 0） -/
theorem clock_cos {θ : ℝ → ℝ} (h : IsClock θ) (x : ℝ) : HasDerivAt (fun x => cos (θ x)) (-sin (θ x)) x := by
  by_cases s : sin (θ x) = 0
  · rw [s, neg_zero, hasDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)).trans_isLittleO
      (Asymptotics.isLittleO_pow_sub_sub x one_lt_two)
    have c : cos (θ y) - cos (θ x) = cos (θ x) * (cos (θ y - θ x) - 1) := by
      have e := Real.cos_add (θ x) (θ y - θ x)
      rw [show θ x + (θ y - θ x) = θ y by ring, s, zero_mul, sub_zero] at e
      rw [e]
      ring
    have b := Real.one_sub_sq_div_two_le_cos (x := θ y - θ x)
    have u := Real.cos_le_one (θ y - θ x)
    have q : (θ y - θ x) ^ 2 ≤ (y - x) ^ 2 := sq_le_sq.mpr (h.abs_le x y)
    rw [smul_zero, sub_zero, c, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_abs,
      sq_abs, abs_of_nonpos (by linarith : cos (θ y - θ x) - 1 ≤ 0)]
    calc |cos (θ x)| * -(cos (θ y - θ x) - 1) ≤ 1 * -(cos (θ y - θ x) - 1) :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (by linarith)
      _ ≤ (y - x) ^ 2 := by nlinarith [sq_nonneg (θ y - θ x)]
  · exact (h.2 x s).cos.congr_deriv (mul_one _)

/-- 種類：定理。θ が時計なら r = ℓcos θ(x/ℓ)、r′ = −sin θ(x/ℓ) は円の方程式の C¹ 解 -/
theorem clock_solution {l : ℝ} (hl : 0 < l) {θ : ℝ → ℝ} (h : IsClock θ) :
    IsC1Solution l (fun x => l * cos (θ (x / l))) (fun x => -sin (θ (x / l))) := by
  refine ⟨fun y => ?_, (Real.continuous_sin.comp (h.continuous.comp (continuous_id.div_const l))).neg, fun y => ?_⟩
  · have d : HasDerivAt (fun x => x / l) (1 / l) y := (hasDerivAt_id y).div_const l
    refine (((clock_cos h (y / l)).comp y d).const_mul l).congr_deriv ?_
    field_simp
    ring
  · linear_combination l ^ 2 * Real.sin_sq_add_cos_sq (θ (y / l))

/-- 正則な点の成分は長さ πℓ -/
theorem comp_at {r rp : ℝ → ℝ} {l x : ℝ} (hl : 0 < l) (h : IsC1Solution l r rp) (hx : rp x ≠ 0) :
    ∃ p q, p < x ∧ x < q ∧ q - p = π * l ∧ IsRegularComponent rp p q := by
  obtain ⟨p, q, _, _, _, a, b, c, d, e, f, _⟩ := CFT.DumbbellC1Comp.regular_component_classification hl h.1 h.2.1 h.2.2 hx
  exact ⟨p, q, a, b, f, a.trans b, c, d, e⟩

/-- 種類：定理。特異点 p から右へ：ずっと首か、有限の首のあとに長さ πℓ の帽子の弧 -/
theorem next_run {r rp : ℝ → ℝ} {l p : ℝ} (hl : 0 < l) (h : IsC1Solution l r rp) (hp : rp p = 0) :
    (∀ y, p ≤ y → rp y = 0) ∨ ∃ b, p ≤ b ∧ (∀ y ∈ Icc p b, rp y = 0) ∧ IsRegularComponent rp b (b + π * l) := by
  by_cases all : ∀ y, p ≤ y → rp y = 0
  · exact Or.inl all
  right
  push_neg at all
  obtain ⟨y0, y0p, y0n⟩ := all
  have pl : 0 < π * l := mul_pos Real.pi_pos hl
  set A := {y | p ≤ y ∧ rp y ≠ 0}
  have ne : A.Nonempty := ⟨y0, y0p, y0n⟩
  have bd : BddBelow A := ⟨p, fun y hy => hy.1⟩
  set b := sInf A
  have pb : p ≤ b := le_csInf ne fun y hy => hy.1
  have before : ∀ y, p ≤ y → y < b → rp y = 0 := fun y h1 h2 => by
    by_contra n
    exact absurd (csInf_le bd (show y ∈ A from ⟨h1, n⟩)) (not_le.mpr h2)
  have hb : rp b = 0 := by
    rcases pb.eq_or_lt with e | lt
    · rw [← e]
      exact hp
    · have c : IsClosed {y | rp y = 0} := isClosed_eq h.2.1 continuous_const
      have s : Ico p b ⊆ {y | rp y = 0} := fun y hy => before y hy.1 hy.2
      have t := c.closure_subset_iff.mpr s
      rw [closure_Ico lt.ne] at t
      exact t ⟨pb, le_rfl⟩
  have gt : ∀ y ∈ A, b < y := fun y hy => lt_of_le_of_ne (csInf_le bd hy) fun e => hy.2 (by rw [← e]; exact hb)
  refine ⟨b, pb, fun y hy => ?_, ?_⟩
  · rcases hy.2.eq_or_lt with e | lt
    · rw [e]
      exact hb
    · exact before y hy.1 lt
  obtain ⟨y, yA, yl⟩ := exists_lt_of_csInf_lt ne (show sInf A < b + π * l by linarith)
  obtain ⟨P, Q, Py, yQ, len, cc⟩ := comp_at hl h yA.2
  have by' := gt y yA
  have bP : b ≤ P := by
    by_contra n
    exact cc.2.2.2 b ⟨not_le.mp n, by linarith⟩ hb
  have Pb : P = b := by
    by_contra n
    have lt : b < P := lt_of_le_of_ne bP (Ne.symm n)
    obtain ⟨z, zA, zl⟩ := exists_lt_of_csInf_lt ne lt
    obtain ⟨P', Q', P'z, zQ', len', cc'⟩ := comp_at hl h zA.2
    have bz := gt z zA
    have bP' : b ≤ P' := by
      by_contra n
      exact cc'.2.2.2 b ⟨not_le.mp n, by linarith⟩ hb
    have Q'P : Q' ≤ P := by
      by_contra n
      exact cc'.2.2.2 P ⟨by linarith, not_le.mp n⟩ cc.2.1
    linarith
  rw [show b + π * l = Q by linarith, ← Pb]
  exact cc

/-- 左右の反転は解を保つ -/
theorem reflect {r rp : ℝ → ℝ} {l : ℝ} (h : IsC1Solution l r rp) : IsC1Solution l (fun x => r (-x)) (fun x => -rp (-x)) := by
  refine ⟨fun y => ?_, (h.2.1.comp continuous_neg).neg, fun y => ?_⟩
  · refine ((h.1 (-y)).comp y (hasDerivAt_neg y)).congr_deriv ?_
    ring
  · have := h.2.2 (-y)
    linear_combination this

/-- 種類：定理。特異点 p から左へ：ずっと首か、有限の首の前に長さ πℓ の帽子の弧 -/
theorem prev_run {r rp : ℝ → ℝ} {l p : ℝ} (hl : 0 < l) (h : IsC1Solution l r rp) (hp : rp p = 0) :
    (∀ y, y ≤ p → rp y = 0) ∨ ∃ a, a ≤ p ∧ (∀ y ∈ Icc a p, rp y = 0) ∧ IsRegularComponent rp (a - π * l) a := by
  have hp' : -rp (- -p) = 0 := by rw [neg_neg, hp, neg_zero]
  rcases next_run hl (reflect h) hp' with k | ⟨b, pb, k, c⟩
  · left
    intro y hy
    have := k (-y) (by linarith)
    simpa using this
  · right
    refine ⟨-b, by linarith, fun y hy => ?_, ?_⟩
    · have := k (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simpa using this
    · obtain ⟨c1, c2, c3, c4⟩ := c
      refine ⟨by linarith, ?_, ?_, fun y hy => ?_⟩
      · have e : -(b + π * l) = -b - π * l := by ring
        simpa [e] using c3
      · simpa using c2
      · have := c4 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        simpa using this

end CFT.DumbbellClock
