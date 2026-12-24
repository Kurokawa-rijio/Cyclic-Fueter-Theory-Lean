/-
  閉じ込めの演算子 −d²/dx² + q の逆 T（Green 関数の積分作用素）。q は連続な偶関数で q ≥ 1 + x²。

  * `gT` : L²(ℝ) → L²(ℝ)、(T f)(x) = ∫ G(x, y)f(y)dy。コンパクトで対称（`gT_compact`・`gT_symm`）。
  * g が C² 級でコンパクトな台をもつとき T(−g″ + qg) = g（`green_inverse`）。だから T は単射（`gT_injective`）。
  * T φ = μφ、μ ≠ 0 なら、φ はほとんど至る所 C² 級の F に等しく、−F″ + qF = F/μ（`eigen_regular`）。
-/
import CFT.Foundations.ConfiningGreen
import CFT.Foundations.HilbertSchmidtOp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.FundThmCalculus

set_option maxHeartbeats 3000000

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace CFT.LinearOde -- 再+++

/-- L²(ℝ; ℝ)（定義） -/
noncomputable abbrev L2R := Lp ℝ 2 (volume : Measure ℝ)

/-- 閉じ込めの条件（定義）：q は連続な偶関数で q ≥ 1 + x² -/
structure Conf (q : ℝ → ℝ) : Prop where
  cont : Continuous q
  even : ∀ x, q (-x) = q x
  ge : ∀ x, 1 + x ^ 2 ≤ q x

variable {q u u' : ℝ → ℝ}

/-- 補題（軽）：ℝ の内積は積 -/
theorem rin (a b : ℝ) : (inner a b : ℝ) = a * b := by
  first
    | rfl
    | exact mul_comm _ _
    | simp [mul_comm]

theorem Conf.one_le (hq : Conf q) (x : ℝ) : 1 ≤ q x := le_trans (by nlinarith [sq_nonneg x]) (hq.ge x)

theorem gr_cont (h : Dec q u u') (x : ℝ) : Continuous (green u u' x) :=
  (green_cont h.cont).comp (continuous_const.prod_mk continuous_id)

theorem lor_int (x : ℝ) : Integrable fun y : ℝ => (1 + (y - x) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_sub_right x

/-- 核 G(x, ·) は L² に入る（補題・中） -/
theorem gr_mem (hq : Conf q) (h : Dec q u u') (x : ℝ) : Memℒp (green u u' x) 2 (volume : Measure ℝ) := by
  refine (memℒp_two_iff_integrable_sq (gr_cont h x).aestronglyMeasurable).2 ?_
  refine ((lor_int x).const_mul (1 + x ^ 2)⁻¹).mono' ((gr_cont h x).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (green_sq_le h hq.even hq.ge x y).2

/-- L² の元としての核（定義） -/
noncomputable def gk (hq : Conf q) (h : Dec q u u') (x : ℝ) : L2R := (gr_mem hq h x).toLp _

theorem l2_norm_sq {f : ℝ → ℝ} (hf : Memℒp f 2 (volume : Measure ℝ)) : ‖hf.toLp f‖ ^ 2 = ∫ y, f y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy]
  show f y * f y = _
  ring

/-- ‖G(x, ·)‖² ≤ π/(1 + x²)（計算・中） -/
theorem gk_norm (hq : Conf q) (h : Dec q u u') (x : ℝ) : ‖gk hq h x‖ ^ 2 ≤ (1 + x ^ 2)⁻¹ * Real.pi := by
  unfold gk
  rw [l2_norm_sq]
  have e : ∫ y : ℝ, (1 + (y - x) ^ 2)⁻¹ = Real.pi := by
    rw [integral_sub_right_eq_self (fun y : ℝ => (1 + y ^ 2)⁻¹) x]
    exact integral_univ_inv_one_add_sq
  rw [← e, ← integral_mul_left]
  exact integral_mono (gr_mem hq h x).integrable_sq ((lor_int x).const_mul _) fun y => (green_sq_le h hq.even hq.ge x y).2

/-- x ↦ G(x, ·) は L² の中で連続（定理・重） -/
theorem gk_cont (hq : Conf q) (h : Dec q u u') : Continuous (gk hq h) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have key : Tendsto (fun x => ∫ y, (green u u' x y - green u u' x0 y) ^ 2) (𝓝 x0) (𝓝 (∫ _y : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 8 * (1 + (y - x0) ^ 2)⁻¹) ?_ ?_
      ((lor_int x0).const_mul 8) ?_
    · exact Eventually.of_forall fun x => (((gr_cont h x).sub (gr_cont h x0)).pow 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
      refine Eventually.of_forall fun y => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have b : ∀ x, green u u' x y ^ 2 ≤ (1 + (y - x) ^ 2)⁻¹ := fun x => by
        refine (green_sq_le h hq.even hq.ge x y).2.trans ?_
        have h1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        calc (1 + x ^ 2)⁻¹ * (1 + (y - x) ^ 2)⁻¹ ≤ 1 * (1 + (y - x) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := one_mul _
      have b1 : (1 + (y - x) ^ 2)⁻¹ ≤ 3 * (1 + (y - x0) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff (by positivity) (by positivity)]
        have hd : (x - x0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        nlinarith [sq_nonneg ((y - x) - (x - x0))]
      have b2 := b x
      have b3 := b x0
      nlinarith [sq_nonneg (green u u' x y + green u u' x0 y)]
    · refine Eventually.of_forall fun y => ?_
      have hc : Continuous fun x => (green u u' x y - green u u' x0 y) ^ 2 :=
        (((green_cont h.cont).comp (continuous_id.prod_mk continuous_const)).sub continuous_const).pow 2
      have h1 := hc.tendsto x0
      simpa using h1
  rw [integral_zero] at key
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ x, ‖gk hq h x - gk hq h x0‖ = √(∫ y, (green u u' x y - green u u' x0 y) ^ 2) := fun x => by
    unfold gk
    rw [← Memℒp.toLp_sub, ← Real.sqrt_sq (norm_nonneg _), l2_norm_sq]
    rfl
  simp_rw [e]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp key
  rw [Real.sqrt_zero] at h2
  exact h2

theorem gk_mem (hq : Conf q) (h : Dec q u u') : Memℒp (gk hq h) 2 (volume : Measure ℝ) := by
  refine (memℒp_two_iff_integrable_sq_norm (gk_cont hq h).aestronglyMeasurable).2 ?_
  refine (integrable_inv_one_add_sq.mul_const Real.pi).mono' ((gk_cont hq h).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact gk_norm hq h x

/-- T（定義）：(T f)(x) = ∫ G(x, y)f(y)dy -/
noncomputable def gT (hq : Conf q) (h : Dec q u u') : L2R →L[ℝ] L2R := CFT.HSOp.hsOp ((gk_mem hq h).toLp _)

/-- T はコンパクト（定理・重） -/
theorem gT_compact (hq : Conf q) (h : Dec q u u') : IsCompactOperator (gT hq h) := CFT.HSOp.hsOp_compact _

theorem inner_gk (hq : Conf q) (h : Dec q u u') (f : L2R) (x : ℝ) :
    inner f (gk hq h x) = ∫ y, green u u' x y * f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(gr_mem hq h x).coeFn_toLp] with y hy
  rw [rin, mul_comm]
  unfold gk
  rw [hy]

theorem gT_apply (hq : Conf q) (h : Dec q u u') (f : L2R) :
    ∀ᵐ x, gT hq h f x = ∫ y, green u u' x y * f y := by
  filter_upwards [CFT.HSOp.hsOp_apply ((gk_mem hq h).toLp _) f, (gk_mem hq h).coeFn_toLp] with x h1 h2
  unfold gT
  rw [h1, h2, inner_gk]

theorem gr_mul_int (hq : Conf q) (h : Dec q u u') (f : L2R) (x : ℝ) : Integrable fun y => green u u' x y * f y :=
  (L2.integrable_inner (𝕜 := ℝ) f (gk hq h x)).congr (by
    filter_upwards [(gr_mem hq h x).coeFn_toLp] with y hy
    rw [rin, mul_comm]
    unfold gk
    rw [hy])

/-- T は対称（定理・重）：Fubini の定理と G(x, y) = G(y, x) -/
theorem gT_symm (hq : Conf q) (h : Dec q u u') : (gT hq h : L2R →ₗ[ℝ] L2R).IsSymmetric := by
  intro f g
  have hG : ∀ x y, 0 ≤ green u u' x y := fun x y => (green_sq_le h hq.even hq.ge x y).1.le
  let Φ : ℝ → ℝ → ℝ := fun x y => green u u' x y * f y * g x
  have hm : AEStronglyMeasurable (Function.uncurry Φ) ((volume : Measure ℝ).prod volume) :=
    ((green_cont h.cont).aestronglyMeasurable.mul (Lp.stronglyMeasurable f).aestronglyMeasurable.snd).mul
      (Lp.stronglyMeasurable g).aestronglyMeasurable.fst
  have hi : Integrable (Function.uncurry Φ) ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun x => (gr_mul_int hq h f x).mul_const (g x), ?_⟩
    have h1 : Integrable fun x => gT hq h |f| x * |g| x := by
      refine (L2.integrable_inner (𝕜 := ℝ) |g| (gT hq h |f|)).congr (Eventually.of_forall fun x => ?_)
      exact (rin _ _).trans (mul_comm _ _)
    refine h1.congr ?_
    filter_upwards [gT_apply hq h |f|, Lp.coeFn_abs g] with x h2 h3
    rw [h2, h3, ← integral_mul_right]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs f] with y h4
    show _ = ‖green u u' x y * f y * g x‖
    rw [h4, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG x y)]
  show inner (gT hq h f) g = inner f (gT hq h g)
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, inner (gT hq h f x) (g x) = ∫ x, ∫ y, Φ x y := by
        refine integral_congr_ae ?_
        filter_upwards [gT_apply hq h f] with x hx
        rw [rin, hx, ← integral_mul_right]
    _ = ∫ y, ∫ x, Φ x y := integral_integral_swap hi
    _ = ∫ y, inner (f y) (gT hq h g y) := by
        refine integral_congr_ae ?_
        filter_upwards [gT_apply hq h g] with y hy
        rw [rin, hy, mul_comm (f y), ← integral_mul_right]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show green u u' x y * f y * g x = green u u' y x * g x * f y
        rw [green_symm]
        ring

/-! ### 逆であること、単射 -/

theorem green_left {x y : ℝ} (hxy : y ≤ x) : green u u' x y = u x * u (-y) / wr u u' := by
  unfold green
  rw [max_eq_left hxy, min_eq_right hxy]
theorem green_right {x y : ℝ} (hxy : x ≤ y) : green u u' x y = u y * u (-x) / wr u u' := by
  unfold green
  rw [max_eq_right hxy, min_eq_left hxy]

/-- 定理（重）：g が C² 級で [−R, R] の外で 0 なら ∫ G(x, y)(−g″ + qg)(y)dy = g(x) -/
theorem green_inverse (hq : Conf q) (h : Dec q u u') {g g1 g2 : ℝ → ℝ} (d1 : ∀ x, HasDerivAt g (g1 x) x)
    (d2 : ∀ x, HasDerivAt g1 (g2 x) x) (c2 : Continuous g2) {R : ℝ} (hR : ∀ x, R ≤ |x| → g x = 0 ∧ g1 x = 0 ∧ g2 x = 0)
    (x : ℝ) : ∫ y, green u u' x y * (-g2 y + q y * g y) = g x := by
  have hW := (h.wr_pos hq.one_le).ne'
  obtain ⟨S, hS⟩ : ∃ S, S = max |R| |x| + 1 := ⟨_, rfl⟩
  have hS1 : |R| < S := by rw [hS]; linarith [le_max_left |R| |x|]
  have hS2 : |x| < S := by rw [hS]; linarith [le_max_right |R| |x|]
  have hx := abs_lt.1 hS2
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  have z : ∀ y, S ≤ |y| → g y = 0 ∧ g1 y = 0 ∧ g2 y = 0 := fun y hy => hR y ((le_abs_self R).trans (hS1.le.trans hy))
  have hS0 : 0 < S := (abs_nonneg R).trans_lt hS1
  have zS := z S (le_abs_self S)
  have zS' := z (-S) (by rw [abs_neg]; exact le_abs_self S)
  have cu := h.cont
  have cF : Continuous fun y => -g2 y + q y * g y := c2.neg.add (hq.cont.mul cg)
  have e0 : ∫ y, green u u' x y * (-g2 y + q y * g y) = ∫ y in (-S)..S, green u u' x y * (-g2 y + q y * g y) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have : S ≤ |y| := by
      by_contra hn
      push_neg at hn
      exact hy ⟨(abs_lt.1 hn).1, (abs_lt.1 hn).2.le⟩
    obtain ⟨a, -, c⟩ := z y this
    rw [a, c]
    ring
  have hr := h.sol.reflect hq.even
  -- 左の部分
  have L : ∫ y in (-S)..x, green u u' x y * (-g2 y + q y * g y)
      = u x / wr u u' * (-u' (-x) * g x - u (-x) * g1 x) := by
    have hd : ∀ y ∈ uIcc (-S) x, HasDerivAt (fun y => -u' (-y) * g y - u (-y) * g1 y) (u (-y) * (-g2 y + q y * g y)) y :=
      fun y _ => (((hr y).2.mul (d1 y)).sub ((hr y).1.mul (d2 y))).congr_deriv (by ring)
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((cu.comp continuous_neg).mul cF).intervalIntegrable _ _)
    beta_reduce at k
    rw [zS'.1, zS'.2.1, mul_zero, mul_zero, sub_zero, sub_zero] at k
    rw [← k, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1.le] at hy
    show green u u' x y * _ = _
    rw [green_left hy.2]
    ring
  have Rr : ∫ y in x..S, green u u' x y * (-g2 y + q y * g y)
      = u (-x) / wr u u' * (-(u' x * g x - u x * g1 x)) := by
    have hd : ∀ y ∈ uIcc x S, HasDerivAt (fun y => u' y * g y - u y * g1 y) (u y * (-g2 y + q y * g y)) y :=
      fun y _ => (((h.sol y).2.mul (d1 y)).sub ((h.sol y).1.mul (d2 y))).congr_deriv (by ring)
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cu.mul cF).intervalIntegrable _ _)
    beta_reduce at k
    rw [zS.1, zS.2.1, mul_zero, mul_zero, sub_zero, zero_sub] at k
    rw [← k, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.2.le] at hy
    show green u u' x y * _ = _
    rw [green_right hy.1]
    ring
  have ci : ∀ a b, IntervalIntegrable (fun y => green u u' x y * (-g2 y + q y * g y)) volume a b := fun a b =>
    ((gr_cont h x).mul cF).intervalIntegrable _ _
  rw [e0, ← intervalIntegral.integral_add_adjacent_intervals (ci (-S) x) (ci x S), L, Rr]
  have w := h.wr_eq hq.even x
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW, ← w]
  ring

/-- T は単射（定理・重） -/
theorem gT_injective (hq : Conf q) (h : Dec q u u') {f : L2R} (hf : gT hq h f = 0) : f = 0 := by
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memℒp f).locallyIntegrable (by norm_num)) fun g hg hs => ?_
  have c1 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.1 hg 2
  have k1 := (contDiff_succ_iff_deriv (n := 1)).1 (by exact_mod_cast c1)
  have k2 := (contDiff_one_iff_deriv).1 k1.2.2
  have d1 : ∀ x, HasDerivAt g (deriv g x) x := fun x => (k1.1 x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x => (k2.1 x).hasDerivAt
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have z : ∀ x, |R| + 1 ≤ |x| → g x = 0 ∧ deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport g := fun hm => by
      have := hR hm
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith [le_abs_self R]
    have ev : g =ᶠ[𝓝 x] fun _ => 0 := not_mem_tsupport_iff_eventuallyEq.1 hx'
    have ev1 : deriv g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ev.eventuallyEq_nhds] with y hy
      rw [hy.deriv_eq, deriv_const]
    exact ⟨ev.self_of_nhds, ev1.self_of_nhds, by rw [ev1.deriv_eq, deriv_const]⟩
  have cF : Continuous fun y => -deriv (deriv g) y + q y * g y := k2.2.neg.add (hq.cont.mul hg.continuous)
  have hF : Memℒp (fun y => -deriv (deriv g) y + q y * g y) 2 (volume : Measure ℝ) := by
    refine cF.memℒp_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (|R| + 1)) fun x hx => ?_)
    rw [mem_closedBall_zero_iff, not_le, Real.norm_eq_abs] at hx
    obtain ⟨a, -, c⟩ := z x hx.le
    rw [a, c]
    ring
  have e : (inner f (gT hq h (hF.toLp _)) : ℝ) = 0 := by
    have s := gT_symm hq h f (hF.toLp _)
    have s' : inner (gT hq h f) (hF.toLp _) = (inner f (gT hq h (hF.toLp _)) : ℝ) := s
    rw [← s', hf, inner_zero_left]
  rw [L2.inner_def] at e
  rw [← e]
  refine integral_congr_ae ?_
  filter_upwards [gT_apply hq h (hF.toLp _)] with x hx
  rw [rin, hx, smul_eq_mul, mul_comm]
  congr 1
  rw [← green_inverse hq h d1 d2 k2.2 z x]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with y hy
  rw [hy]

/-! ### 固有関数の微分方程式 -/

theorem memℒp_left (hq : Conf q) (h : Dec q u u') (f : L2R) (x : ℝ) : IntegrableOn (fun y => u (-y) * f y) (Iic x) := by
  have hW := (h.wr_pos hq.one_le).ne'
  have k := ((gr_mul_int hq h f x).integrableOn (s := Iic x)).const_mul (wr u u' / u x)
  refine IntegrableOn.congr_fun k (fun y hy => ?_) measurableSet_Iic
  show wr u u' / u x * (green u u' x y * f y) = _
  rw [green_left hy]
  have := (h.pos x).ne'
  field_simp
  ring

theorem memℒp_right (hq : Conf q) (h : Dec q u u') (f : L2R) (x : ℝ) : IntegrableOn (fun y => u y * f y) (Ioi x) := by
  have hW := (h.wr_pos hq.one_le).ne'
  have k := ((gr_mul_int hq h f x).integrableOn (s := Ioi x)).const_mul (wr u u' / u (-x))
  refine IntegrableOn.congr_fun k (fun y hy => ?_) measurableSet_Ioi
  show wr u u' / u (-x) * (green u u' x y * f y) = _
  rw [green_right (le_of_lt hy)]
  have := (h.pos (-x)).ne'
  field_simp
  ring

/-- 固有関数の正則性（定理・重）：T φ = μφ、μ ≠ 0 なら、φ はほとんど至る所、ある F に等しく、
    F は 2 回微分できて F″ = (q − 1/μ)F -/
theorem eigen_regular (hq : Conf q) (h : Dec q u u') {φ : L2R} {m : ℝ} (hm : m ≠ 0) (he : gT hq h φ = m • φ) :
    ∃ F F' : ℝ → ℝ, IsSol (fun x => q x - 1 / m) F F' ∧ (φ : ℝ → ℝ) =ᵐ[volume] F := by
  have hW := (h.wr_pos hq.one_le).ne'
  let F : ℝ → ℝ := fun x => (1 / m) * ∫ y, green u u' x y * φ y
  have ae : (φ : ℝ → ℝ) =ᵐ[volume] F := by
    have h1 := Lp.coeFn_smul m φ
    rw [← he] at h1
    filter_upwards [h1, gT_apply hq h φ] with x h2 h3
    show φ x = (1 / m) * _
    rw [← h3, h2, Pi.smul_apply, smul_eq_mul]
    field_simp
  have cF : Continuous F := by
    have k : F = fun x => (1 / m) * (inner φ (gk hq h x) : ℝ) := funext fun x => by rw [inner_gk]
    rw [k]
    exact continuous_const.mul (continuous_const.inner (gk_cont hq h))
  -- φ を F に置き換える
  let P : ℝ → ℝ := fun x => ∫ y in Iic x, u (-y) * F y
  let Q : ℝ → ℝ := fun x => ∫ y in Ioi x, u y * F y
  have iP : ∀ x, IntegrableOn (fun y => u (-y) * F y) (Iic x) := fun x =>
    (memℒp_left hq h φ x).congr (ae_restrict_of_ae (by filter_upwards [ae] with y hy; rw [hy]))
  have iQ : ∀ x, IntegrableOn (fun y => u y * F y) (Ioi x) := fun x =>
    (memℒp_right hq h φ x).congr (ae_restrict_of_ae (by filter_upwards [ae] with y hy; rw [hy]))
  have cu := h.cont
  have cP : Continuous fun y => u (-y) * F y := (cu.comp continuous_neg).mul cF
  have cQ : Continuous fun y => u y * F y := cu.mul cF
  have dP : ∀ x, HasDerivAt P (u (-x) * F x) x := by
    intro x
    have e : P = fun x => P 0 + ∫ y in (0 : ℝ)..x, u (-y) * F y := funext fun x => by
      rw [← intervalIntegral.integral_Iic_sub_Iic (iP 0) (iP x)]
      show P x = P 0 + (P x - P 0)
      ring
    rw [e]
    exact ((cP.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
  have dQ : ∀ x, HasDerivAt Q (-(u x * F x)) x := by
    intro x
    have hI : ∀ x, (∫ y in (0 : ℝ)..x, u y * F y) = Q 0 - Q x := by
      intro x
      have k : ∀ a b, a ≤ b → ∫ y in a..b, u y * F y = Q a - Q b := by
        intro a b hab
        rw [intervalIntegral.integral_of_le hab]
        have s := setIntegral_union (μ := volume) (f := fun y => u y * F y) (Ioc_disjoint_Ioi le_rfl : Disjoint (Ioc a b) (Ioi b))
          measurableSet_Ioi ((iQ a).mono_set Ioc_subset_Ioi_self) (iQ b)
        rw [Ioc_union_Ioi_eq_Ioi hab] at s
        show _ = (∫ y in Ioi a, u y * F y) - ∫ y in Ioi b, u y * F y
        rw [s]
        ring
      rcases le_total 0 x with hx | hx
      · exact k 0 x hx
      · rw [intervalIntegral.integral_symm, k x 0 hx]
        ring
    have e : Q = fun x => Q 0 - ∫ y in (0 : ℝ)..x, u y * F y := funext fun x => by
      rw [hI]
      ring
    rw [e]
    exact ((cQ.integral_hasStrictDerivAt 0 x).hasDerivAt).const_sub _
  have eF : ∀ x, F x = (1 / m) * ((u x * P x + u (-x) * Q x) / wr u u') := by
    intro x
    show (1 / m) * _ = _
    congr 1
    have e1 : ∫ y, green u u' x y * φ y = ∫ y, green u u' x y * F y :=
      integral_congr_ae (by filter_upwards [ae] with y hy; rw [hy])
    have i1 : Integrable fun y => green u u' x y * F y :=
      (gr_mul_int hq h φ x).congr (by filter_upwards [ae] with y hy; rw [hy])
    rw [e1, ← intervalIntegral.integral_Iic_add_Ioi (b := x) i1.integrableOn i1.integrableOn, add_div]
    congr 1
    · rw [mul_comm (u x), mul_div_assoc, mul_comm, ← integral_mul_left]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      show green u u' x y * F y = u x / wr u u' * (u (-y) * F y)
      rw [green_left hy]
      ring
    · rw [mul_comm (u (-x)), mul_div_assoc, mul_comm, ← integral_mul_left]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      show green u u' x y * F y = u (-x) / wr u u' * (u y * F y)
      rw [green_right (le_of_lt hy)]
      ring
  have hr := h.sol.reflect hq.even
  refine ⟨F, fun x => (1 / m) * ((u' x * P x + -u' (-x) * Q x) / wr u u'), fun x => ⟨?_, ?_⟩, ae⟩
  · have d := ((((h.sol x).1.mul (dP x)).add ((hr x).1.mul (dQ x))).div_const (wr u u')).const_mul (1 / m)
    refine (d.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall eF)
    ring
  · have d := ((((h.sol x).2.mul (dP x)).add ((hr x).2.mul (dQ x))).div_const (wr u u')).const_mul (1 / m)
    refine d.congr_deriv ?_
    have w := h.wr_eq hq.even x
    have e : u' x * (u (-x) * F x) + -u' (-x) * -(u x * F x) = -(wr u u' * F x) := by
      rw [← w]
      ring
    have e2 : q x * u x * P x + u' x * (u (-x) * F x) + (q x * u (-x) * Q x + -u' (-x) * -(u x * F x))
        = q x * (u x * P x + u (-x) * Q x) - wr u u' * F x := by linear_combination e
    show (1 / m) * ((q x * u x * P x + u' x * (u (-x) * F x) + (q x * u (-x) * Q x + -u' (-x) * -(u x * F x))) / wr u u')
      = (q x - 1 / m) * F x
    rw [e2, sub_div, mul_div_cancel_left₀ _ hW, mul_sub, mul_div_assoc, ← mul_assoc, mul_comm (1 / m) (q x), mul_assoc, ← eF x]
    ring

end CFT.LinearOde
