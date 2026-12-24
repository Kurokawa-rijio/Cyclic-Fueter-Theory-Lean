/-
  閉じ込めのポテンシャルの Green 関数。

  q は連続な偶関数で q(x) ≥ 1 + x²。v″ = q v の、x → +∞ で減衰する解 u と、その鏡像 u(−x)（x → −∞ で減衰）から
    G(x, y) = u(max(x, y)) u(−min(x, y))/W、W = Wronski の行列式 > 0。
  * G は対称、連続、正。
  * 評価：G(x, y)² ≤ 1/((1 + x²)(1 + (x − y)²))（`green_sq_le`）。だから G は L²(ℝ²) に入る。
-/
import CFT.Foundations.LinearOdeGlobal

set_option maxHeartbeats 2000000

open Set

namespace CFT.LinearOde

/-- 減衰する解の組（定義）：u″ = q u、ℝ 全体で u > 0、u′ ≤ 0、x ≥ 0 で u ≤ 1/cosh x -/
structure Dec (q u u' : ℝ → ℝ) : Prop where
  sol : IsSol q u u'
  pos : ∀ x, 0 < u x
  dneg : ∀ x, u' x ≤ 0
  bd : ∀ x, 0 ≤ x → u x ≤ 1 / Real.cosh x

/-- 鏡像も解（補題・軽） -/
theorem IsSol.reflect {q u u' : ℝ → ℝ} (h : IsSol q u u') (he : ∀ x, q (-x) = q x) :
    IsSol q (fun x => u (-x)) fun x => -u' (-x) := fun x => by
  have h1 := (h (-x)).1.comp x (hasDerivAt_neg' x)
  have h2 := ((h (-x)).2.comp x (hasDerivAt_neg' x)).neg
  refine ⟨h1.congr_deriv (by ring), h2.congr_deriv ?_⟩
  rw [he]
  ring

/-- 減衰する解の存在（定理・中）。仮定：q は連続な偶関数で q ≥ 1 -/
theorem exists_dec {q : ℝ → ℝ} (hq : Continuous q) (he : ∀ x, q (-x) = q x) (h1 : ∀ x, 1 ≤ q x) :
    ∃ u u', Dec q u u' := by
  obtain ⟨u, u', hs, h⟩ := recessive_solution hq (a := 0) fun x _ => h1 x
  have g := growth (hs.reflect he) (b := 0) (fun x _ => h1 x) (by
    show 0 < u (-0)
    rw [neg_zero]
    exact (h 0 le_rfl).1) (by
    show 0 ≤ -u' (-0)
    rw [neg_zero]
    exact neg_nonneg.2 (h 0 le_rfl).2.2)
  refine ⟨u, u', hs, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rcases le_total 0 x with hx | hx
    · exact (h x hx).1
    · have k : u (-0) * Real.cosh (-x - 0) ≤ u (- -x) := (g (-x) (neg_nonneg.2 hx)).1
      rw [neg_neg, neg_zero] at k
      exact (mul_pos (h 0 le_rfl).1 (Real.cosh_pos _)).trans_le k
  · rcases le_total 0 x with hx | hx
    · exact (h x hx).2.2
    · have k : 0 ≤ -u' (- -x) := (g (-x) (neg_nonneg.2 hx)).2
      rw [neg_neg] at k
      exact neg_nonneg.1 k
  · have k := (h x hx).2.1
    rwa [sub_zero] at k

variable {q u u' : ℝ → ℝ}

/-- 減衰の速さ（定理・重）：[x, ∞) で q ≥ m² なら u′(x) + m u(x) ≤ 0 -/
theorem Dec.rate (h : Dec q u u') {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hq : ∀ y, x ≤ y → m ^ 2 ≤ q y) :
    u' x + m * u x ≤ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨d, hd⟩ : ∃ d, d = u' x + m * u x := ⟨_, rfl⟩
  rw [← hd] at hn
  have de : ∀ y, HasDerivAt (fun y => Real.exp (-(m * (y - x)))) (Real.exp (-(m * (y - x))) * -m) y := fun y => by
    have h1 := (((hasDerivAt_id' y).sub_const x).const_mul m).neg.exp
    exact h1.congr_deriv (by ring)
  have hmono := mono_Ici (f := fun y => Real.exp (-(m * (y - x))) * (u' y + m * u y))
    (f' := fun y => Real.exp (-(m * (y - x))) * -m * (u' y + m * u y) + Real.exp (-(m * (y - x))) * (q y * u y + m * u' y))
    (b := x) (fun y _ => (de y).mul ((h.sol y).2.add ((h.sol y).1.const_mul m))) fun y hy => by
      have e : Real.exp (-(m * (y - x))) * -m * (u' y + m * u y) + Real.exp (-(m * (y - x))) * (q y * u y + m * u' y)
          = Real.exp (-(m * (y - x))) * ((q y - m ^ 2) * u y) := by ring
      beta_reduce
      rw [e]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.2 (hq y hy)) (h.pos y).le)
  obtain ⟨y, hy⟩ : ∃ y, y = max x (2 * m / d) := ⟨_, rfl⟩
  have h1 : x ≤ y := by rw [hy]; exact le_max_left _ _
  have h2 : 2 * m / d ≤ y := by rw [hy]; exact le_max_right _ _
  have k : Real.exp (-(m * (x - x))) * (u' x + m * u x) ≤ Real.exp (-(m * (y - x))) * (u' y + m * u y) :=
    hmono left_mem_Ici h1 h1
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, ← hd] at k
  have hp : 0 < u' y + m * u y := pos_of_mul_pos_of_pos_left (hn.trans_le k) (Real.exp_pos _).le
  have k2 : d ≤ m * u y := by
    have h3 : Real.exp (-(m * (y - x))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hm.le (sub_nonneg.2 h1)
    have h4 := mul_le_mul_of_nonneg_right h3 hp.le
    linarith [h.dneg y]
  have k3 : u y ≤ 2 / (y + 1) := by
    refine (h.bd y (hx.trans h1)).trans ?_
    have h5 : (y + 1) / 2 ≤ Real.cosh y := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp y, Real.exp_pos (-y)]
    have h6 : 0 < (y + 1) / 2 := by linarith [hx.trans h1]
    refine (one_div_le_one_div_of_le h6 h5).trans (le_of_eq ?_)
    rw [one_div_div]
  have hy0 : 0 < y + 1 := by linarith [hx.trans h1]
  have k4 := mul_le_mul_of_nonneg_left k3 hm.le
  have k5 : d ≤ m * (2 / (y + 1)) := k2.trans k4
  rw [mul_div_assoc', le_div_iff₀ hy0] at k5
  rw [div_le_iff₀ hn] at h2
  linarith

/-- 右へ行くと小さくなる（定理・中）：x ≤ y なら u(y)cosh(y − x) ≤ u(x) -/
theorem Dec.off (h : Dec q u u') (he : ∀ x, q (-x) = q x) (h1 : ∀ x, 1 ≤ q x) {x y : ℝ} (hxy : x ≤ y) :
    u y * Real.cosh (y - x) ≤ u x := by
  have g := (growth (h.sol.reflect he) (b := -y) (fun x _ => h1 x) (by
    show 0 < u (- -y)
    exact h.pos _) (by
    show 0 ≤ -u' (- -y)
    exact neg_nonneg.2 (h.dneg _)) (-x) (neg_le_neg hxy)).1
  have g' : u (- -y) * Real.cosh (-x - -y) ≤ u (- -x) := g
  rwa [neg_neg, neg_neg, show -x - -y = y - x by ring] at g'

/-- Wronski の行列式 W = −2u(0)u′(0)（定義） -/
def wr (u u' : ℝ → ℝ) : ℝ := -(2 * u 0 * u' 0)

theorem Dec.wr_eq (h : Dec q u u') (he : ∀ x, q (-x) = q x) (x : ℝ) :
    -(u x * u' (-x)) - u' x * u (-x) = wr u u' := by
  have k : u x * -u' (-x) - u' x * u (-x) = u 0 * -u' (-0) - u' 0 * u (-0) :=
    wronskian_const h.sol (h.sol.reflect he) x 0
  rw [neg_zero] at k
  unfold wr
  linear_combination k

theorem Dec.wr_pos (h : Dec q u u') (h1 : ∀ x, 1 ≤ q x) : 0 < wr u u' := by
  have k := h.rate (m := 1) (x := 0) one_pos le_rfl fun y _ => by rw [one_pow]; exact h1 y
  unfold wr
  nlinarith [h.pos 0, mul_pos (h.pos 0) (h.pos 0)]

/-- 対角の評価（定理・重）：u(x)u(−x) ≤ W/√(1 + x²) -/
theorem Dec.diag (h : Dec q u u') (he : ∀ x, q (-x) = q x) (hq : ∀ x, 1 + x ^ 2 ≤ q x) (x : ℝ) :
    √(1 + x ^ 2) * (u x * u (-x)) ≤ wr u u' := by
  have main : ∀ x, 0 ≤ x → √(1 + x ^ 2) * (u x * u (-x)) ≤ wr u u' := by
    intro x hx
    have hm : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have k := h.rate (m := √(1 + x ^ 2)) hm hx fun y hy => by
      rw [Real.sq_sqrt (by positivity)]
      exact (add_le_add_left (pow_le_pow_left hx hy 2) 1).trans (hq y)
    have k2 := mul_le_mul_of_nonneg_right k (h.pos (-x)).le
    have k3 : 0 ≤ -(u x * u' (-x)) := neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (h.pos x).le (h.dneg _))
    rw [← h.wr_eq he x]
    nlinarith
  rcases le_total 0 x with hx | hx
  · exact main x hx
  · have k := main (-x) (neg_nonneg.2 hx)
    rw [neg_neg, neg_sq, mul_comm (u (-x))] at k
    exact k

/-- Green 関数（定義） -/
noncomputable def green (u u' : ℝ → ℝ) (x y : ℝ) : ℝ := u (max x y) * u (-min x y) / wr u u'

theorem green_symm (u u' : ℝ → ℝ) (x y : ℝ) : green u u' x y = green u u' y x := by
  unfold green
  rw [max_comm, min_comm]

theorem green_cont (hu : Continuous u) : Continuous fun p : ℝ × ℝ => green u u' p.1 p.2 :=
  ((hu.comp (continuous_fst.max continuous_snd)).mul (hu.comp (continuous_fst.min continuous_snd).neg)).div_const _

theorem Dec.cont (h : Dec q u u') : Continuous u := continuous_iff_continuousAt.2 fun x => (h.sol x).1.continuousAt

theorem one_add_sq_le_cosh_sq (z : ℝ) : 1 + z ^ 2 ≤ Real.cosh z ^ 2 := by
  have h : z ^ 2 ≤ Real.sinh z ^ 2 := by
    rcases le_total 0 z with hz | hz
    · exact pow_le_pow_left hz (Real.self_le_sinh_iff.2 hz) 2
    · have := Real.sinh_le_self_iff.2 hz
      nlinarith
  linarith [Real.cosh_sq z]

/-- Green 関数の評価（定理・重）：0 < G(x, y) と G(x, y)² ≤ (1 + x²)⁻¹(1 + (y − x)²)⁻¹ -/
theorem green_sq_le (h : Dec q u u') (he : ∀ x, q (-x) = q x) (hq : ∀ x, 1 + x ^ 2 ≤ q x) (x y : ℝ) :
    0 < green u u' x y ∧ green u u' x y ^ 2 ≤ (1 + x ^ 2)⁻¹ * (1 + (y - x) ^ 2)⁻¹ := by
  have h1 : ∀ x, 1 ≤ q x := fun x => le_trans (by nlinarith [sq_nonneg x]) (hq x)
  have hW := h.wr_pos h1
  have hG : 0 < green u u' x y := div_pos (mul_pos (h.pos _) (h.pos _)) hW
  refine ⟨hG, ?_⟩
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have key : u (max x y) * u (-min x y) * Real.cosh (y - x) ≤ u x * u (-x) := by
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy, min_eq_left hxy]
      have k := mul_le_mul_of_nonneg_right (h.off he h1 hxy) (h.pos (-x)).le
      linarith
    · rw [max_eq_left hxy, min_eq_right hxy]
      have k := mul_le_mul_of_nonneg_left (h.off he h1 (neg_le_neg hxy)) (h.pos x).le
      rw [show -y - -x = -(y - x) by ring, Real.cosh_neg] at k
      linarith
  have k2 : √(1 + x ^ 2) * (green u u' x y * Real.cosh (y - x)) ≤ 1 := by
    have e : √(1 + x ^ 2) * (green u u' x y * Real.cosh (y - x))
        = √(1 + x ^ 2) * (u (max x y) * u (-min x y) * Real.cosh (y - x)) / wr u u' := by
      unfold green
      ring
    rw [e, div_le_one hW]
    exact (mul_le_mul_of_nonneg_left key hs.le).trans (h.diag he hq x)
  have k3 : (1 + x ^ 2) * (green u u' x y ^ 2 * Real.cosh (y - x) ^ 2) ≤ 1 := by
    have h0 : 0 ≤ √(1 + x ^ 2) * (green u u' x y * Real.cosh (y - x)) :=
      mul_nonneg hs.le (mul_nonneg hG.le (Real.cosh_pos _).le)
    have h2 := pow_le_one₀ (n := 2) h0 k2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h2
  have k4 : (1 + x ^ 2) * (green u u' x y ^ 2 * (1 + (y - x) ^ 2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (one_add_sq_le_cosh_sq _) (sq_nonneg _)) (by positivity)).trans k3
  rw [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
  linarith

end CFT.LinearOde
