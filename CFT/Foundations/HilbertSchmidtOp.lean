/-
  二乗可積分な核のつくる作用素はコンパクト。

  H は実 Hilbert 空間、k ∈ L²(μ; H)。作用素 (T_k f)(x) = ⟨f, k(x)⟩ は H から L²(μ; ℝ) への有界作用素で、
  ‖T_k‖ ≤ ‖k‖、T_k はコンパクト（`hsOp_compact`）。
  証明：k が定義関数 × 定ベクトルのとき階数 1。その和の極限で一般の k。
-/
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.L2Space

set_option maxHeartbeats 2000000

open MeasureTheory Set
open scoped ENNReal

namespace CFT.HSOp -- 再

variable {α H : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- T_k（定義）：(T_k f)(x) = ⟨f, k(x)⟩ -/
noncomputable def hsOp (k : Lp H 2 μ) : H →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (innerSL ℝ f).compLp k
      map_add' := fun f g => by
        show (innerSL ℝ (f + g)).compLp k = (innerSL ℝ f).compLp k + (innerSL ℝ g).compLp k
        rw [_root_.map_add, ContinuousLinearMap.add_compLp]
      map_smul' := fun c f => by
        have e : innerSL ℝ (c • f) = c • innerSL ℝ f := ContinuousLinearMap.ext fun x => real_inner_smul_left f x c
        show (innerSL ℝ (c • f)).compLp k = c • (innerSL ℝ f).compLp k
        rw [e, ContinuousLinearMap.smul_compLp] } ‖k‖ fun f => by
    refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
    rw [innerSL_apply_norm, mul_comm]

theorem hsOp_apply (k : Lp H 2 μ) (f : H) : ∀ᵐ x ∂μ, hsOp k f x = inner f (k x) :=
  ContinuousLinearMap.coeFn_compLp (innerSL ℝ f) k

theorem hsOp_norm (k : Lp H 2 μ) : ‖hsOp k‖ ≤ ‖k‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg k) _

theorem hsOp_add (k l : Lp H 2 μ) : hsOp (k + l) = hsOp k + hsOp l := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [hsOp_apply (k + l) f, hsOp_apply k f, hsOp_apply l f, Lp.coeFn_add k l,
    Lp.coeFn_add (hsOp k f) (hsOp l f)] with x h1 h2 h3 h4 h5
  rw [h1, h4, ContinuousLinearMap.add_apply, h5, Pi.add_apply, Pi.add_apply, h2, h3, inner_add_right]

theorem hsOp_sub (k l : Lp H 2 μ) : hsOp (k - l) = hsOp k - hsOp l := by
  have h := hsOp_add (k - l) l
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem hsOp_continuous : Continuous (hsOp : Lp H 2 μ → H →L[ℝ] Lp ℝ 2 μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun k l => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← hsOp_sub, NNReal.coe_one, one_mul]
  exact hsOp_norm _

/-- 補題（中）：ℝ への有界な線形汎関数はコンパクト -/
theorem functional_compact (φ : H →L[ℝ] ℝ) : IsCompactOperator φ := by
  refine ⟨Metric.closedBall 0 ‖φ‖, isCompact_closedBall _ _, ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : H) one_pos) fun x hx => ?_
  rw [mem_preimage, mem_closedBall_zero_iff]
  rw [mem_ball_zero_iff] at hx
  calc ‖φ x‖ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
    _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
    _ = _ := mul_one _

/-- 二乗可積分な核の作用素はコンパクト（定理・重） -/
theorem hsOp_compact [CompleteSpace H] (k : Lp H 2 μ) : IsCompactOperator (hsOp k) := by
  refine Lp.induction (p := 2) ENNReal.two_ne_top (fun k : Lp H 2 μ => IsCompactOperator (hsOp k)) ?_ ?_ ?_ k
  · intro c s hs hμs
    have e : ∀ f, hsOp ((Lp.simpleFunc.indicatorConst 2 hs hμs.ne c : Lp.simpleFunc H 2 μ) : Lp H 2 μ) f
        = (ContinuousLinearMap.toSpanSingleton ℝ (indicatorConstLp 2 hs hμs.ne (1 : ℝ))) (innerSL ℝ c f) := by
      intro f
      refine Lp.ext ?_
      rw [Lp.simpleFunc.coe_indicatorConst]
      filter_upwards [hsOp_apply (indicatorConstLp 2 hs hμs.ne c) f, indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℝ)),
        Lp.coeFn_smul (innerSL ℝ c f) (indicatorConstLp 2 hs hμs.ne (1 : ℝ))] with x h1 h2 h3 h4
      rw [h1, h2, ContinuousLinearMap.toSpanSingleton_apply, h4, Pi.smul_apply, h3, innerSL_apply]
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_one, real_inner_comm]
      · rw [indicator_of_not_mem hx, indicator_of_not_mem hx, smul_zero, inner_zero_right]
    have h := (functional_compact (innerSL ℝ c)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (indicatorConstLp 2 hs hμs.ne (1 : ℝ)))
    exact (funext e : (hsOp _ : H → Lp ℝ 2 μ) = _) ▸ h
  · intro f g hf hg _ hF hG
    rw [hsOp_add]
    exact hF.add hG
  · exact (isClosed_setOf_isCompactOperator (𝕜₁ := ℝ) (σ₁₂ := RingHom.id ℝ)).preimage hsOp_continuous

end CFT.HSOp
