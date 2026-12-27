/-
  二重井戸 −ψ″/(4K) + K(1 − x²)²ψ = Eψ の L² の解が E > ½ をみたすための、比較の関数 G による判定。

  a = 1/(2K) とおく。[0, X] の上で (1 − x²)² − G² + a(G′ − 1) ≥ 0、G(0) ≥ 0、G(X) ≤ X² − 1 となる G があれば、
  F = ψψ′ + 2KGψ²（x ≥ X では G を x² − 1 に取り替える）は E ≤ ½ のとき増加で、
      F′ = (ψ′ + 2KGψ)² + [4K²((1 − x²)² − G² + a(G′ − 1)) + 2K(1 − 2E)]ψ²。
  L² の解では F ≤ 0 でなければならず、左右の半直線を合わせると ψ = 0 になる（`no_low_level`）。遠方での減衰は仮定しない。
-/
import CFT.Foundations.ShootingLevel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter Topology MeasureTheory

namespace CFT.GroundBarrier

open CFT.LinearOde CFT.Shooting

/-- ψ″ = pE·ψ の係数（定義）：4K²(1 − x²)² − 4KE -/
def pE (K E x : ℝ) : ℝ := 4 * K ^ 2 * (1 - x ^ 2) ^ 2 - 4 * K * E

/-- 判定の量（定義）：(1 − x²)² − G² + a(G′ − 1) -/
def qG (a : ℝ) (G G1 : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x ^ 2) ^ 2 - G x ^ 2 + a * (G1 x - 1)

/-- L² の解では、遠方で「vw ≤ 0 なら p v² ≥ c > 0」とはなれない（補題・中） -/
theorem no_growth {p v w : ℝ → ℝ} (hs : IsSol p v w) (hi : Integrable fun x => v x * v x) {X c : ℝ} (hc : 0 < c)
    (hp : ∀ x, X ≤ x → 0 ≤ p x) (h : ∀ x, X ≤ x → v x * w x ≤ 0 → c ≤ p x * (v x * v x)) : False := by
  have dF : ∀ x, HasDerivAt (fun x => v x * w x) (w x * w x + v x * (p x * v x)) x := fun x => (hs x).1.mul (hs x).2
  have dU : ∀ x, HasDerivAt (fun x => v x * v x) (w x * v x + v x * w x) x := fun x => (hs x).1.mul (hs x).1
  by_cases hex : ∃ x1, X ≤ x1 ∧ 0 < v x1 * w x1
  · obtain ⟨x1, h1, h2⟩ := hex
    have a1 : ∀ x, x1 ≤ x → v x1 * w x1 ≤ v x * w x := fun x hx =>
      mono_Icc (a := x1) (b := x) (f := fun x => v x * w x) (f' := fun x => w x * w x + v x * (p x * v x)) (fun y _ => dF y)
        (fun y hy => by
          have := mul_nonneg (hp y (h1.trans hy.1)) (mul_self_nonneg (v y))
          have h3 := mul_self_nonneg (w y)
          beta_reduce
          linarith [show v y * (p y * v y) = p y * (v y * v y) by ring]) (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    have a2 : ∀ x, x1 ≤ x → v x1 * v x1 ≤ v x * v x := fun x hx =>
      mono_Icc (a := x1) (b := x) (f := fun x => v x * v x) (f' := fun x => w x * v x + v x * w x) (fun y _ => dU y)
        (fun y hy => by
          have := a1 y hy.1
          beta_reduce
          linarith [mul_comm (w y) (v y)]) (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx
    have a3 : 0 < v x1 * v x1 := mul_self_pos.2 fun e => by
      rw [e, zero_mul] at h2
      exact lt_irrefl _ h2
    have a4 : IntegrableOn (fun _ : ℝ => v x1 * v x1) (Ici x1) volume :=
      (hi.integrableOn (s := Ici x1)).mono' aestronglyMeasurable_const
        ((ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos a3]
          exact a2 x hx))
    rcases integrableOn_const.1 a4 with h5 | h5
    · exact a3.ne' h5
    · rw [Real.volume_Ici] at h5
      exact lt_irrefl _ h5
  · push_neg at hex
    set T := X + (1 - v X * w X) / c with hT
    have b0 : 0 ≤ 1 - v X * w X := by linarith [hex X le_rfl]
    have hXT : X ≤ T := by
      exact le_add_of_nonneg_right (div_nonneg b0 hc.le)
    have b1 := mono_Icc (a := X) (b := T) (f := fun x => v x * w x - c * x) (f' := fun x => w x * w x + v x * (p x * v x) - c * 1)
      (fun y _ => (dF y).sub ((hasDerivAt_id' y).const_mul c)) (fun y hy => by
        have h3 := h y hy.1 (hex y hy.1)
        have h4 := mul_self_nonneg (w y)
        beta_reduce
        linarith [show v y * (p y * v y) = p y * (v y * v y) by ring]) (left_mem_Icc.2 hXT) (right_mem_Icc.2 hXT) hXT
    have b2 : c * T = c * X + (1 - v X * w X) := by
      rw [hT, mul_add, mul_div_cancel₀ _ hc.ne']
    beta_reduce at b1
    linarith [hex T hXT]

/-- 半直線の上の判定（定理・中）：E ≤ ½ の L² の解は ψ(0)ψ′(0) ≤ 0 で、等号なら 0 の近くの右側で ψ = 0 -/
theorem half_line {K E a : ℝ} (hK : 0 < K) (ha : 2 * K * a = 1) (hE : E ≤ 1 / 2) {v w : ℝ → ℝ} (hs : IsSol (pE K E) v w)
    (hi : Integrable fun x => v x * v x) {X r : ℝ} (hX : 1 ≤ X) (hrX : r ≤ X) {G G1 : ℝ → ℝ}
    (dG : ∀ x, HasDerivAt G (G1 x) x) (G0 : 0 ≤ G 0) (GX : G X ≤ X ^ 2 - 1) (hq : ∀ x ∈ Icc 0 X, 0 ≤ qG a G G1 x)
    (hr : ∀ x ∈ Ioo 0 r, 0 < qG a G G1 x) :
    v 0 * w 0 ≤ 0 ∧ (0 ≤ v 0 * w 0 → ∀ x ∈ Ioo 0 r, v x = 0) := by
  have hX0 : 0 ≤ X := by linarith
  have key : ∀ (H H1 : ℝ → ℝ) (x : ℝ), w x * w x + v x * (pE K E x * v x) + ((2 * K * H1 x) * (v x * v x)
      + (2 * K * H x) * (w x * v x + v x * w x))
      = (w x + 2 * K * H x * v x) ^ 2 + (4 * K ^ 2 * qG a H H1 x + 2 * K * (1 - 2 * E)) * (v x * v x) := fun H H1 x => by
    unfold pE qG
    linear_combination (-(2 * K * (H1 x - 1) * (v x * v x))) * ha
  have dH : ∀ (H H1 : ℝ → ℝ), (∀ x, HasDerivAt H (H1 x) x) → ∀ x, HasDerivAt (fun x => v x * w x + 2 * K * H x * (v x * v x))
      ((w x + 2 * K * H x * v x) ^ 2 + (4 * K ^ 2 * qG a H H1 x + 2 * K * (1 - 2 * E)) * (v x * v x)) x := fun H H1 h x => by
    rw [← key H H1 x]
    exact ((hs x).1.mul (hs x).2).add (((h x).const_mul (2 * K)).mul ((hs x).1.mul (hs x).1))
  have hE2 : 0 ≤ 2 * K * (1 - 2 * E) := mul_nonneg (by linarith) (by linarith)
  have pos : ∀ (H H1 : ℝ → ℝ) (x : ℝ), 0 ≤ qG a H H1 x →
      0 ≤ (w x + 2 * K * H x * v x) ^ 2 + (4 * K ^ 2 * qG a H H1 x + 2 * K * (1 - 2 * E)) * (v x * v x) := fun H H1 x h =>
    add_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg (mul_nonneg (by positivity) h) hE2) (mul_self_nonneg _))
  have a0 : 0 < a := by
    by_contra hn
    have : 2 * K * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hn)
    linarith
  -- 外側：G = x² − 1
  have dB : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * x) x := fun x =>
    ((hasDerivAt_pow 2 x).sub_const 1).congr_deriv (by norm_num)
  have qB : ∀ x, X ≤ x → 0 ≤ qG a (fun x => x ^ 2 - 1) (fun x => 2 * x) x := fun x hx => by
    have : qG a (fun x => x ^ 2 - 1) (fun x => 2 * x) x = a * (2 * x - 1) := by unfold qG; ring
    rw [this]
    exact mul_nonneg a0.le (by linarith)
  have out : ∀ x, X ≤ x → v x * w x + 2 * K * (x ^ 2 - 1) * (v x * v x) ≤ 0 := by
    intro x0 hx0
    by_contra hn
    push_neg at hn
    set Y := max x0 (2 + 1 / K) with hY
    have iK : 0 < 1 / K := by positivity
    have y1 : ∀ x, Y ≤ x → 2 * K * (x ^ 2 - 1) ≤ pE K E x ∧ 0 ≤ 2 * K * (x ^ 2 - 1) := fun x hx => by
      have h1 : 2 + 1 / K ≤ x := (le_max_right _ _).trans hx
      have h2 : 1 + 1 / K ≤ x ^ 2 - 1 := by nlinarith
      have h3 : K * (1 + 1 / K) = K + 1 := by rw [mul_add, mul_one, mul_one_div_cancel hK.ne']
      have h4 : K + 1 ≤ K * (x ^ 2 - 1) := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hK.le
      have h5 : K * E ≤ K * (1 / 2) := mul_le_mul_of_nonneg_left hE hK.le
      refine ⟨?_, by linarith⟩
      have e : pE K E x = 4 * (K * (x ^ 2 - 1)) * (K * (x ^ 2 - 1)) - 4 * (K * E) := by unfold pE; ring
      have h6 : K * (x ^ 2 - 1) * 1 ≤ K * (x ^ 2 - 1) * (K * (x ^ 2 - 1)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [e]
      linarith
    refine no_growth hs hi hn (X := Y) (fun x hx => (y1 x hx).2.trans (y1 x hx).1) fun x hx hvw => ?_
    have hx1 : x0 ≤ x := (le_max_left _ _).trans hx
    have m := mono_Icc (a := x0) (b := x) (f := fun x => v x * w x + 2 * K * (x ^ 2 - 1) * (v x * v x))
      (fun y _ => dH (fun x => x ^ 2 - 1) (fun x => 2 * x) dB y) (fun y hy => pos (fun x => x ^ 2 - 1) (fun x => 2 * x) y (qB y (hx0.trans hy.1))) (left_mem_Icc.2 hx1) (right_mem_Icc.2 hx1) hx1
    beta_reduce at m
    have := mul_le_mul_of_nonneg_right (y1 x hx).1 (mul_self_nonneg (v x))
    linarith
  -- 内側
  have mI : MonotoneOn (fun x => v x * w x + 2 * K * G x * (v x * v x)) (Icc 0 X) :=
    mono_Icc (fun y _ => dH G G1 dG y) fun y hy => pos G G1 y (hq y hy)
  have inn : ∀ x ∈ Icc 0 X, v x * w x + 2 * K * G x * (v x * v x) ≤ 0 := fun x hx => by
    have h1 := mI hx (right_mem_Icc.2 hX0) hx.2
    have h2 := out X le_rfl
    have h3 : 2 * K * G X * (v X * v X) ≤ 2 * K * (X ^ 2 - 1) * (v X * v X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left GX (by linarith)) (mul_self_nonneg _)
    beta_reduce at h1
    linarith
  have z0 : 0 ≤ 2 * K * G 0 * (v 0 * v 0) := mul_nonneg (mul_nonneg (by linarith) G0) (mul_self_nonneg _)
  have i0 := inn 0 (left_mem_Icc.2 hX0)
  refine ⟨by linarith, fun h0 x hx => ?_⟩
  have zero : ∀ y ∈ Ioo 0 r, v y * w y + 2 * K * G y * (v y * v y) = 0 := fun y hy => by
    have hy' : y ∈ Icc 0 X := ⟨hy.1.le, hy.2.le.trans hrX⟩
    have h1 := mI (left_mem_Icc.2 hX0) hy' hy.1.le
    beta_reduce at h1
    exact le_antisymm (inn y hy') (by linarith)
  have ev : (fun x => v x * w x + 2 * K * G x * (v x * v x)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using zero y hy
  have d0 := (dH G G1 dG x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ev)
  have q0 := hr x hx
  have c0 : 0 < 4 * K ^ 2 * qG a G G1 x + 2 * K * (1 - 2 * E) := add_pos_of_pos_of_nonneg (mul_pos (by positivity) q0) hE2
  have s0 := sq_nonneg (w x + 2 * K * G x * v x)
  have t0 : (4 * K ^ 2 * qG a G G1 x + 2 * K * (1 - 2 * E)) * (v x * v x) ≤ 0 := by linarith
  have t1 : v x * v x ≤ 0 := by
    by_contra hn
    exact absurd t0 (not_le.2 (mul_pos c0 (not_le.1 hn)))
  exact mul_self_eq_zero.1 (le_antisymm t1 (mul_self_nonneg _))

theorem pE_cont (K E : ℝ) : Continuous (pE K E) := by
  unfold pE
  fun_prop

/-- 0 の右側の近くで 0 になる解は、x ≥ 0 で 0（補題・中） -/
theorem zero_right {q v w : ℝ → ℝ} (hq : Continuous q) (hs : IsSol q v w) {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ Ioo 0 r, v x = 0) :
    ∀ x, 0 ≤ x → v x = 0 := by
  have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hs x).1.continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.2 fun x => (hs x).2.continuousAt
  have hw : ∀ x ∈ Ioo 0 r, w x = 0 := fun x hx => by
    have ev : v =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h y hy
    exact (hs x).1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ev)
  have lim : ∀ f : ℝ → ℝ, Continuous f → (∀ x ∈ Ioo 0 r, f x = 0) → f 0 = 0 := fun f cf hf => by
    have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : f =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT_of_mem (left_mem_Ico.2 hr)] with y hy using hf y hy
    exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  have v0 := lim v cv h
  have w0 := lim w cw hw
  have hz : IsSol q (fun _ => 0) fun _ => 0 := fun x => ⟨hasDerivAt_const x 0, (hasDerivAt_const x (0 : ℝ)).congr_deriv (mul_zero _).symm⟩
  intro x hx
  obtain ⟨P, hP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn hq.continuousOn
  have c := sol_close hs hz v0 w0 (R := x) (P := P) (M := 0) (δ := 0) (fun y hy => hP y hy) (fun y _ => by simp) (fun y _ => by simp) x
    ⟨hx, le_rfl⟩
  simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at c
  have c1 : v x ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg (w x)]) (sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.1 c1

/-- 定理（重）：比較の関数 G があれば、E ≤ ½ の L² の解は 0 だけ -/
theorem no_low_level {K E a : ℝ} (hK : 0 < K) (ha : 2 * K * a = 1) (hE : E ≤ 1 / 2) {v w : ℝ → ℝ} (hs : IsSol (pE K E) v w)
    (hi : Integrable fun x => v x * v x) {X r : ℝ} (hX : 1 ≤ X) (hr0 : 0 < r) (hrX : r ≤ X) {G G1 : ℝ → ℝ}
    (dG : ∀ x, HasDerivAt G (G1 x) x) (G0 : 0 ≤ G 0) (GX : G X ≤ X ^ 2 - 1) (hq : ∀ x ∈ Icc 0 X, 0 ≤ qG a G G1 x)
    (hr : ∀ x ∈ Ioo 0 r, 0 < qG a G G1 x) : ∀ x, v x = 0 := by
  have hs' : IsSol (pE K E) (fun x => v (-x)) fun x => -w (-x) := fun x => by
    have h1 := (hs (-x)).1.comp x (hasDerivAt_neg' x)
    have h2 := ((hs (-x)).2.comp x (hasDerivAt_neg' x)).neg
    refine ⟨h1.congr_deriv (by ring), h2.congr_deriv ?_⟩
    rw [show pE K E (-x) = pE K E x by unfold pE; rw [neg_sq]]
    ring
  have hi' : Integrable fun x => v (-x) * v (-x) := hi.comp_neg
  obtain ⟨p1, p2⟩ := half_line hK ha hE hs hi hX hrX dG G0 GX hq hr
  obtain ⟨m1, m2⟩ := half_line hK ha hE hs' hi' hX hrX dG G0 GX hq hr
  simp only [neg_zero] at m1 m2
  have z1 := zero_right (pE_cont K E) hs hr0 (p2 (by linarith))
  have z2 := zero_right (pE_cont K E) hs' hr0 (m2 (by linarith))
  intro x
  rcases le_total 0 x with h | h
  · exact z1 x h
  · have := z2 (-x) (by linarith)
    rwa [neg_neg] at this

end CFT.GroundBarrier
