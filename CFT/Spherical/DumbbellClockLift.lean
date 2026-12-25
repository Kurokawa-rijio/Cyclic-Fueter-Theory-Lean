/-
  XIII.4-B の段 2：円の方程式の C¹ 解は、すべて時計で書ける。

  θ(x) = θ₀ + ∫_p^x 1_{r′ ≠ 0} dt（特異点 p からの、正則な時間の長さ）とおく。首の上では θ も r も一定、帽子の弧の上では
  D = r cos θ − r′ sin θ の微分が 0。だから等式 r = cos θ、r′ = −sin θ は、`next_run`・`prev_run` に沿って 1 歩ずつ伝わる。
  * `solution_iff_clock`：(r, r′) が C¹ 解 ⇔ r = ℓcos θ(x/ℓ)、r′ = −sin θ(x/ℓ) となる時計 θ がある。
-/
import CFT.Spherical.DumbbellClock
import Mathlib.MeasureTheory.Integral.FundThmCalculus

open Real Set Filter Topology MeasureTheory

namespace CFT.DumbbellClock

open CFT.DumbbellC1Seq

/-- 正則な点の集合の指示関数（定義） -/
noncomputable def ind (rp : ℝ → ℝ) : ℝ → ℝ := {x | rp x ≠ 0}.indicator fun _ => 1

theorem reg_open {rp : ℝ → ℝ} (h : Continuous rp) : IsOpen {x | rp x ≠ 0} := isOpen_ne_fun h continuous_const

theorem ind_int {rp : ℝ → ℝ} (h : Continuous rp) (a b : ℝ) : IntervalIntegrable (ind rp) volume a b := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))).indicator (reg_open h).measurableSet

theorem ind_bounds (rp : ℝ → ℝ) (x : ℝ) : 0 ≤ ind rp x ∧ ind rp x ≤ 1 := by
  unfold ind
  by_cases k : x ∈ {x | rp x ≠ 0}
  · rw [indicator_of_mem k]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [indicator_of_not_mem k]
    exact ⟨le_rfl, zero_le_one⟩

/-- 角度（定義） -/
noncomputable def ang (rp : ℝ → ℝ) (c p x : ℝ) : ℝ := c + ∫ t in p..x, ind rp t

theorem ang_sub {rp : ℝ → ℝ} (h : Continuous rp) (c p x y : ℝ) : ang rp c p y - ang rp c p x = ∫ t in x..y, ind rp t := by
  unfold ang
  rw [← intervalIntegral.integral_interval_sub_left (ind_int h p y) (ind_int h p x)]
  ring

theorem ang_mono {rp : ℝ → ℝ} (h : Continuous rp) (c p x y : ℝ) (k : x ≤ y) :
    0 ≤ ang rp c p y - ang rp c p x ∧ ang rp c p y - ang rp c p x ≤ y - x := by
  rw [ang_sub h]
  constructor
  · exact intervalIntegral.integral_nonneg k fun t _ => (ind_bounds rp t).1
  · have m := intervalIntegral.integral_mono_on k (ind_int h x y) (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => (ind_bounds rp t).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one] at m

theorem ang_deriv {rp : ℝ → ℝ} (h : Continuous rp) (c p : ℝ) {x : ℝ} (hx : rp x ≠ 0) : HasDerivAt (ang rp c p) 1 x := by
  have e : ind rp =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(reg_open h).mem_nhds hx] with y hy using indicator_of_mem hy _
  have m : Measurable (ind rp) := measurable_const.indicator (reg_open h).measurableSet
  have d := (intervalIntegral.integral_hasDerivAt_right (ind_int h p x) m.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_const.congr e.symm)).const_add c
  rwa [e.eq_of_nhds] at d

/-- 等式の成り立つ点（定義） -/
def Fits (r rp θ : ℝ → ℝ) (x : ℝ) : Prop := r x = cos (θ x) ∧ rp x = -sin (θ x)

variable {r rp : ℝ → ℝ}

theorem fits_neck (h : IsC1Solution 1 r rp) (c p : ℝ) {a b : ℝ} (ab : a ≤ b) (z : ∀ y ∈ Icc a b, rp y = 0) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (f : Fits r rp (ang rp c p) x) : Fits r rp (ang rp c p) y := by
  obtain ⟨k, -, hk⟩ := CFT.DumbbellC1Comp.neck_gap one_pos ab h.1 h.2.2 (fun y hy => z y (Ioo_subset_Icc_self hy)) (z a ⟨le_rfl, ab⟩)
  have t : ang rp c p y = ang rp c p x := by
    have s := ang_sub h.2.1 c p x y
    have o : ∫ t in x..y, ind rp t = ∫ _ in x..y, (0 : ℝ) := intervalIntegral.integral_congr fun t ht =>
      indicator_of_not_mem (fun n : rp t ≠ 0 => n (z t (uIcc_subset_Icc hx hy ht))) _
    rw [o, intervalIntegral.integral_zero] at s
    linarith
  exact ⟨by rw [t, ← f.1, hk y hy, hk x hx], by rw [t, ← f.2, z y hy, z x hx]⟩

theorem fits_of_one {u v t : ℝ} (e : u ^ 2 + v ^ 2 = 1) (d : u * cos t - v * sin t = 1) : u = cos t ∧ v = -sin t := by
  have k : (u - cos t) ^ 2 + (v + sin t) ^ 2 = 0 := by linear_combination e - 2 * d + Real.sin_sq_add_cos_sq t
  have a : (u - cos t) ^ 2 = 0 := by nlinarith [sq_nonneg (u - cos t), sq_nonneg (v + sin t)]
  have b : (v + sin t) ^ 2 = 0 := by nlinarith [sq_nonneg (u - cos t), sq_nonneg (v + sin t)]
  exact ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.mp a], by linarith [pow_eq_zero_iff two_ne_zero |>.mp b]⟩

theorem fits_arc (h : IsC1Solution 1 r rp) (c p : ℝ) {P Q : ℝ} (k : IsRegularComponent rp P Q) {x y : ℝ}
    (hx : x ∈ Icc P Q) (hy : y ∈ Icc P Q) (f : Fits r rp (ang rp c p) x) : Fits r rp (ang rp c p) y := by
  have tc : Continuous (ang rp c p) := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rcases le_total x y with k | k
    · obtain ⟨a, b⟩ := ang_mono h.2.1 c p x y k
      rwa [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg a, abs_of_nonneg (by linarith)]
    · obtain ⟨a, b⟩ := ang_mono h.2.1 c p y x k
      rwa [abs_of_nonneg a, abs_of_nonneg (by linarith)]).continuous
  have rc : Continuous r := continuous_iff_continuousAt.mpr fun x => (h.1 x).continuousAt
  set D : ℝ → ℝ := fun x => r x * cos (ang rp c p x) - rp x * sin (ang rp c p x)
  have Dc : Continuous D := (rc.mul (Real.continuous_cos.comp tc)).sub (h.2.1.mul (Real.continuous_sin.comp tc))
  obtain ⟨a, -, -, -, g⟩ := component_length_flip_cap one_pos h k
  have Dd : ∀ z ∈ Ioo P Q, HasDerivAt D 0 z := fun z hz => by
    have t := ang_deriv h.2.1 c p (k.2.2.2 z hz)
    have q : HasDerivAt rp (-r z) z := by
      have w : HasDerivAt (fun y => cos ((y - a) / 1)) (-r z) z := by
        refine (((hasDerivAt_id z).sub_const a).div_const 1).cos.congr_deriv ?_
        rw [(g z hz).1]
        simp only [id_eq]
        ring
      refine w.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy using (g y hy).2
    refine (((h.1 z).mul t.cos).sub (q.mul t.sin)).congr_deriv ?_
    ring
  have key : ∀ x ∈ Icc P Q, ∀ y ∈ Icc P Q, x < y → D x = D y := fun x hx y hy xy => by
    obtain ⟨z, -, e⟩ := exists_hasDerivAt_eq_slope D (fun _ => 0) xy Dc.continuousOn fun z hz =>
      Dd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    rw [eq_div_iff (by linarith), zero_mul] at e
    linarith
  have eq : D x = D y := by
    rcases lt_trichotomy x y with l | l | l
    · exact key x hx y hy l
    · rw [l]
    · exact (key y hy x hx l).symm
  have o : D x = 1 := by
    show r x * cos (ang rp c p x) - rp x * sin (ang rp c p x) = 1
    rw [f.1, f.2]
    linear_combination Real.sin_sq_add_cos_sq (ang rp c p x)
  have n := h.2.2 y
  exact fits_of_one (by linear_combination n) (eq.symm.trans o)

theorem fits_right (h : IsC1Solution 1 r rp) (c p : ℝ) (n : ℕ) : ∀ q, rp q = 0 → Fits r rp (ang rp c p) q →
    ∀ y ∈ Icc q (q + n * π), Fits r rp (ang rp c p) y := by
  induction n with
  | zero =>
    intro q _ f y hy
    have : y = q := by
      have a := hy.1
      have b := hy.2
      rw [Nat.cast_zero, zero_mul, add_zero] at b
      linarith
    rwa [this]
  | succ n ih =>
    intro q hq f y hy
    have hy2 := hy.2
    push_cast at hy2
    rcases next_run one_pos h hq with a | ⟨b, qb, z, k⟩
    · exact fits_neck h c p hy.1 (fun t ht => a t ht.1) ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ f
    · have fb := fits_neck h c p qb z ⟨le_rfl, qb⟩ ⟨qb, le_rfl⟩ f
      rw [mul_one] at k
      have fe := fits_arc h c p k ⟨le_rfl, k.1.le⟩ ⟨k.1.le, le_rfl⟩ fb
      by_cases y1 : y ≤ b
      · exact fits_neck h c p qb z ⟨le_rfl, qb⟩ ⟨hy.1, y1⟩ f
      by_cases y2 : y ≤ b + π
      · exact fits_arc h c p k ⟨le_rfl, k.1.le⟩ ⟨(not_le.mp y1).le, y2⟩ fb
      · exact ih (b + π) k.2.2.1 fe y ⟨(not_le.mp y2).le, by nlinarith⟩

theorem fits_left (h : IsC1Solution 1 r rp) (c p : ℝ) (n : ℕ) : ∀ q, rp q = 0 → Fits r rp (ang rp c p) q →
    ∀ y ∈ Icc (q - n * π) q, Fits r rp (ang rp c p) y := by
  induction n with
  | zero =>
    intro q _ f y hy
    have : y = q := by
      have a := hy.1
      have b := hy.2
      rw [Nat.cast_zero, zero_mul, sub_zero] at a
      linarith
    rwa [this]
  | succ n ih =>
    intro q hq f y hy
    have hy1 := hy.1
    push_cast at hy1
    rcases prev_run one_pos h hq with a | ⟨b, bq, z, k⟩
    · exact fits_neck h c p hy.2 (fun t ht => a t ht.2) ⟨hy.2, le_rfl⟩ ⟨le_rfl, hy.2⟩ f
    · have fb := fits_neck h c p bq z ⟨bq, le_rfl⟩ ⟨le_rfl, bq⟩ f
      rw [mul_one] at k
      have fe := fits_arc h c p k ⟨k.1.le, le_rfl⟩ ⟨le_rfl, k.1.le⟩ fb
      by_cases y1 : b ≤ y
      · exact fits_neck h c p bq z ⟨bq, le_rfl⟩ ⟨y1, hy.2⟩ f
      by_cases y2 : b - π ≤ y
      · exact fits_arc h c p k ⟨k.1.le, le_rfl⟩ ⟨y2, (not_le.mp y1).le⟩ fb
      · exact ih (b - π) k.2.1 fe y ⟨by nlinarith, (not_le.mp y2).le⟩

theorem sq_eq_one_iff_of_side {u : ℝ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
  have k : (u - 1) * (u + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp k with a | a
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- 種類：定理（ℓ = 1）。C¹ 解はすべて時計で書ける -/
theorem lift_one (h : IsC1Solution 1 r rp) : ∃ θ, IsClock θ ∧ ∀ x, r x = cos (θ x) ∧ rp x = -sin (θ x) := by
  obtain ⟨p, -, hp⟩ := CFT.DumbbellC1Comp.exists_singular_right (x := 0) one_pos h.1 h.2.1 h.2.2
  have e := h.2.2 p
  rw [hp] at e
  obtain ⟨c, c1, c2⟩ : ∃ c, r p = cos c ∧ sin c = 0 := by
    rcases sq_eq_one_iff_of_side (by linear_combination e : r p ^ 2 = 1) with k | k
    · exact ⟨0, by rw [k, Real.cos_zero], Real.sin_zero⟩
    · exact ⟨π, by rw [k, Real.cos_pi], Real.sin_pi⟩
  have a0 : ang rp c p p = c := by
    unfold ang
    rw [intervalIntegral.integral_same, add_zero]
  have f0 : Fits r rp (ang rp c p) p := ⟨by rw [a0, c1], by rw [a0, c2, hp, neg_zero]⟩
  have f : ∀ x, Fits r rp (ang rp c p) x := fun x => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|x - p| / π)
    rw [div_le_iff₀ Real.pi_pos] at hn
    rcases le_total p x with k | k
    · exact fits_right h c p n p hp f0 x ⟨k, by linarith [le_abs_self (x - p)]⟩
    · exact fits_left h c p n p hp f0 x ⟨by linarith [neg_abs_le (x - p)], k⟩
  refine ⟨ang rp c p, ⟨ang_mono h.2.1 c p, fun x hx => ang_deriv h.2.1 c p ?_⟩, f⟩
  rw [(f x).2]
  exact neg_ne_zero.mpr hx

/-- 種類：定理（重）。(r, r′) が円の方程式の C¹ 解 ⇔ r = ℓcos θ(x/ℓ)、r′ = −sin θ(x/ℓ) となる時計 θ がある -/
theorem solution_iff_clock {l : ℝ} (hl : 0 < l) :
    IsC1Solution l r rp ↔ ∃ θ, IsClock θ ∧ ∀ x, r x = l * cos (θ (x / l)) ∧ rp x = -sin (θ (x / l)) := by
  constructor
  · intro h
    have s : IsC1Solution 1 (fun x => r (l * x) / l) (fun x => rp (l * x)) := by
      refine ⟨fun y => ?_, h.2.1.comp (continuous_const.mul continuous_id), fun y => ?_⟩
      · have d : HasDerivAt (fun x => l * x) l y := by simpa using (hasDerivAt_id y).const_mul l
        refine (((h.1 (l * y)).comp y d).div_const l).congr_deriv ?_
        field_simp
      · have := h.2.2 (l * y)
        field_simp
        linear_combination this
    obtain ⟨θ, c, f⟩ := lift_one s
    refine ⟨θ, c, fun x => ?_⟩
    obtain ⟨a, b⟩ := f (x / l)
    simp only [mul_div_cancel₀ x hl.ne'] at a b
    exact ⟨by rw [← a, mul_div_cancel₀ _ hl.ne'], b⟩
  · rintro ⟨θ, c, f⟩
    have e1 : r = fun x => l * cos (θ (x / l)) := funext fun x => (f x).1
    have e2 : rp = fun x => -sin (θ (x / l)) := funext fun x => (f x).2
    rw [e1, e2]
    exact clock_solution hl c

end CFT.DumbbellClock
