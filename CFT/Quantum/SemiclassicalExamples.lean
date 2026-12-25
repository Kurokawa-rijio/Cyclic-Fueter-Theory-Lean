/-
  VI.8-A の補い：各点での流れの記号、一様な宇宙の流れの存在、解の族が空でないこと、因数分解。

  * `hat_flow_point`：q ∈ E と P が何であっても、(G∂_y∂_qb − ½(y·∇U)b)^(q, P) = i·Db̂(q, P)[q̇, Ṗ]、q̇ = −G P、Ṗ = ½dU(q)
  * `uniform_flow_exists`：一様な宇宙では、どの初期値からも、すべての時間の流れがある（f′² + (1 − f²)² が保存するから）
  * `uniform_family_exists`：一様な宇宙の Wheeler–DeWitt 方程式の、∬|Ψ_k|² = 1 の解の族がある
  * `uniform_factor`・`two_factor`：因数分解
-/
import CFT.Quantum.SemiclassicalFlow
import CFT.Foundations.OdeWellPosedness

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MeasureTheory Set Filter Topology Metric

namespace CFT.Semiclassical

/-! ### 1. 各点での流れの記号 -/

section Point

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ}

/-- b̂ の方向微分（補題・重）：Db̂(q, P)[v, p] = ∫ (∂_{(v,0)}b + i p(y) b)e^{iP(y)}dy -/
theorem hat_deriv {b : E × E → ℂ} (hb : Test O b) (q v : E) (P p : E →L[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => hat μ b (q + t • v) (P + t • p))
      (∫ y, (fderiv ℝ b (q, y) (v, 0) + b (q, y) * (Complex.I * (p y : ℂ))) * Complex.exp (Complex.I * P y) ∂μ) 0 := by
  have b1 : ContDiff ℝ 1 b := by exact_mod_cast hb.smooth 1
  have cb := b1.continuous_fderiv le_rfl
  have hKy : IsCompact (Prod.snd '' tsupport b) := hb.cpt.isCompact.image continuous_snd
  let F : ℝ → E → ℂ := fun t y => b (q + t • v, y) * Complex.exp (Complex.I * (P + t • p) y)
  let F' : ℝ → E → ℂ := fun t y => (fderiv ℝ b (q + t • v, y) (v, 0) + b (q + t • v, y) * (Complex.I * (p y : ℂ)))
    * Complex.exp (Complex.I * (P + t • p) y)
  have dF : ∀ t y, HasDerivAt (fun t => F t y) (F' t y) t := fun t y => by
    have h0 : HasDerivAt (fun t : ℝ => q + t • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add q
    have h1 : HasDerivAt (fun t : ℝ => ((q + t • v, y) : E × E)) (v, 0) t := h0.prod (hasDerivAt_const t y)
    have h2 := (b1.differentiable le_rfl (q + t • v, y)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => (P + t • p) y) (p y) t := by
      show HasDerivAt (fun t : ℝ => P y + t * p y) (p y) t
      simpa using ((hasDerivAt_id' t).mul_const (p y)).const_add (P y)
    have h4 := (h3.ofReal_comp.const_mul Complex.I).cexp
    refine (h2.mul h4).congr_deriv ?_
    show _ = (_ + _) * _
    simp only [Function.comp_apply]
    ring
  have hz : ∀ t y, y ∉ Prod.snd '' tsupport b → F' t y = 0 := fun t y hy => by
    have hn : ((q + t • v, y) : E × E) ∉ tsupport b := fun hh => hy ⟨_, hh, rfl⟩
    show (_ + _) * _ = _
    have z1 : fderiv ℝ b (q + t • v, y) = 0 := by
      rw [(not_mem_tsupport_iff_eventuallyEq.1 hn).fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    rw [z1, image_eq_zero_of_nmem_tsupport hn, ContinuousLinearMap.zero_apply, zero_mul, add_zero, zero_mul]
  obtain ⟨Mb, hMb, hbM⟩ := hb.bdd
  obtain ⟨Md, hMd⟩ : ∃ M, ∀ p, ‖fderiv ℝ b p‖ ≤ M := (hb.cpt.fderiv (𝕜 := ℝ)).exists_bound_of_continuous cb
  have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd (q, 0))
  obtain ⟨Ry, hRy⟩ := hKy.isBounded.subset_closedBall (0 : E)
  obtain ⟨C, hC⟩ : ∃ C, C = Md * ‖v‖ + Mb * (‖p‖ * |Ry|) := ⟨_, rfl⟩
  have hbound : ∀ y, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t y‖ ≤ (Prod.snd '' tsupport b).indicator (fun _ => C) y := by
    intro y t _
    by_cases hy : y ∈ Prod.snd '' tsupport b
    · rw [indicator_of_mem hy, hC]
      have hyR : ‖y‖ ≤ |Ry| := by
        have := hRy hy
        rw [mem_closedBall_zero_iff] at this
        exact this.trans (le_abs_self _)
      have ne : ‖Complex.exp (Complex.I * (P + t • p) y)‖ = 1 := by
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I _
      show ‖(_ + _) * _‖ ≤ _
      rw [norm_mul, ne, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine ((fderiv ℝ b (q + t • v, y)).le_opNorm _).trans ?_
        have : ‖((v, 0) : E × E)‖ = ‖v‖ := by
          rw [Prod.norm_def]
          simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (hMd _) (norm_nonneg _)
      · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact mul_le_mul (hbM _) ((p.le_opNorm y).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))) (norm_nonneg _) hMb.le
    · rw [hz t y hy, norm_zero, indicator_of_not_mem hy]
  have iF : ∀ t, Integrable (F t) μ := fun t => by
    have := hat_int (μ := μ) hb (q + t • v) (P + t • p) (continuous_const (y := (1 : ℂ)))
    simpa only [mul_one] using this
  have cF' : Continuous (F' 0) := by
    have k1 : Continuous fun y : E => ((q + (0 : ℝ) • v, y) : E × E) := continuous_const.prod_mk continuous_id
    exact (((cb.comp k1).clm_apply continuous_const).add (((hb.smooth 0).continuous.comp k1).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp p.continuous)))).mul (exp_cont _)
  have ic : Integrable ((Prod.snd '' tsupport b).indicator fun _ => C) μ :=
    (integrable_indicator_iff hKy.measurableSet).2 (integrableOn_const.2 (Or.inr hKy.measure_lt_top))
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := 0) one_pos
    (Eventually.of_forall fun t => (iF t).aestronglyMeasurable) (iF 0) cF'.aestronglyMeasurable
    (Eventually.of_forall fun y t ht => hbound y t ht) ic (Eventually.of_forall fun y t _ => dF t y)).2
  refine key.congr_deriv (integral_congr_ae (Eventually.of_forall fun y => ?_))
  show (fderiv ℝ b (q + (0 : ℝ) • v, y) (v, 0) + b (q + (0 : ℝ) • v, y) * _) * Complex.exp (Complex.I * (P + (0 : ℝ) • p) y) = _
  rw [zero_smul, zero_smul, add_zero, add_zero]

/-- 各点での流れの記号（定理・重）：どの (q, P) でも (G∂_y∂_qb − ½(y·∇U)b)^ = i·Db̂(q, P)[−G P, ½dU(q)]。
    [−G P, ½dU] は −h/2 の Hamilton ベクトル場。流れの存在は仮定しない -/
theorem hat_flow_point (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) (q : E) (P : E →L[ℝ] ℝ) :
    ∃ d : ℂ, HasDerivAt (fun t : ℝ => hat μ b (q + t • vel e G P) (P + t • ((1 / 2 : ℝ) • fderiv ℝ U q))) d 0 ∧
      hat μ (flowOp e G U b) q P = Complex.I * d := by
  refine ⟨_, hat_deriv hb q _ P _, ?_⟩
  exact hat_flow.hat_flow_value hO hU hb (fun _ => q) (fun _ => P) 0

end Point

/-! ### 2. 流れの存在 -/

/-- 有界で Lipschitz なベクトル場の、ℝ 全体の解（定理・重） -/
theorem global_bdd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {V : E → E} {K : NNReal} {C : ℝ}
    (hV : LipschitzWith K V) (hC : ∀ x, ‖V x‖ ≤ C) (x0 : E) : ∃ y : ℝ → E, y 0 = x0 ∧ ∀ t, HasDerivAt y (V (y t)) t := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x0)
  have loc : ∀ n : ℕ, ∃ y : ℝ → E, y 0 = x0 ∧ CFT.OdeWellPosedness.IsSolutionOn (fun _ => V) y (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine CFT.OdeWellPosedness.exists_solution_Icc_of_isPicardLindelof (L := K) (R := C * ((n : ℝ) + 1)) (C := C)
      { ht₀ := ⟨by linarith, by linarith⟩
        hR := by positivity
        lipschitz := fun t _ => hV.lipschitzOnWith
        cont := fun x _ => continuousOn_const
        norm_le := fun t _ x _ => hC x
        C_mul_le_R := by
          rw [sub_zero, zero_sub, neg_neg, max_self] }
  choose Y hY0 hY using loc
  have dY : ∀ (n : ℕ) t, t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) → HasDerivAt (Y n) (V (Y n t)) t := fun n t ht =>
    (hY n).hasDerivAt_of_mem_Ioo ht
  have ag : ∀ n m : ℕ, n ≤ m → EqOn (Y n) (Y m) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := fun n m hnm => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    have sub : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := Icc_subset_Icc (by linarith) (by linarith)
    have sub' : Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) ⊆ Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1) := Ioo_subset_Ioo (by linarith) (by linarith)
    exact ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0) (fun t _ => hV.lipschitzOnWith)
      ⟨by linarith, by linarith⟩ (hY n).continuousOn (dY n) (fun _ _ => mem_univ _) ((hY m).continuousOn.mono sub)
      (fun t ht => dY m t (sub' ht)) (fun _ _ => mem_univ _) (by rw [hY0, hY0])
  refine ⟨fun t => Y ⌈|t|⌉₊ t, hY0 _, fun t => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈|t|⌉₊ + 1 := ⟨_, rfl⟩
  have hMt : |t| + 1 ≤ M := by
    rw [hM]
    push_cast
    linarith [Nat.le_ceil |t|]
  have near : ∀ s ∈ ball t 1, Y ⌈|s|⌉₊ s = Y M s := fun s hs => by
    rw [mem_ball, Real.dist_eq] at hs
    have h1 : |s| ≤ M := by
      have : |s| ≤ |s - t| + |t| := by
        have := abs_add (s - t) t
        rwa [sub_add_cancel] at this
      linarith
    refine ag _ _ (Nat.ceil_le.2 h1) ?_
    have h2 := Nat.le_ceil |s|
    exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have h1 : HasDerivAt (Y M) (V (Y M t)) t := dY M t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h2 : (fun t => Y ⌈|t|⌉₊ t) =ᶠ[𝓝 t] Y M := by
    filter_upwards [ball_mem_nhds t one_pos] with s hs
    exact near s hs
  have h3 : Y ⌈|t|⌉₊ t = Y M t := near t (mem_ball_self one_pos)
  show HasDerivAt _ (V (Y ⌈|t|⌉₊ t)) t
  rw [h3]
  exact h1.congr_of_eventuallyEq h2

/-- [−R, R] への切り落とし（定義） -/
def cl (R x : ℝ) : ℝ := max (-R) (min x R)

theorem cl_eq {R x : ℝ} (h : |x| ≤ R) : cl R x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold cl
  rw [min_eq_left h2, max_eq_right h1]

theorem cl_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |cl R x| ≤ R := by
  unfold cl
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem cl_lip (R x y : ℝ) : |cl R x - cl R y| ≤ |x - y| := by
  unfold cl
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

/-- f″ = 2f(1 − f²) の ℝ 全体の解（定理・重）：どの初期値からもある -/
theorem quartic_flow (f0 p0 : ℝ) : ∃ f p : ℝ → ℝ, f 0 = f0 ∧ p 0 = p0 ∧
    ∀ t, HasDerivAt f (p t) t ∧ HasDerivAt p (2 * f t * (1 - f t ^ 2)) t := by
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = p0 ^ 2 + (1 - f0 ^ 2) ^ 2 := ⟨_, rfl⟩
  have hEp : 0 ≤ E0 := by rw [hE0]; positivity
  obtain ⟨R, hR⟩ : ∃ R, R = E0 + 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by linarith
  let V : ℝ × ℝ → ℝ × ℝ := fun z => (cl R z.2, 2 * cl R z.1 * (1 - cl R z.1 ^ 2))
  have hK0 : 0 ≤ 2 + 6 * R ^ 2 := by positivity
  have hV : LipschitzWith ⟨2 + 6 * R ^ 2, hK0⟩ V := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    show dist (V z) (V w) ≤ (2 + 6 * R ^ 2) * dist z w
    have d1 : |z.1 - w.1| ≤ dist z w := by
      rw [← Real.dist_eq]
      exact le_max_left _ _
    have d2 : |z.2 - w.2| ≤ dist z w := by
      rw [← Real.dist_eq]
      exact le_max_right _ _
    have hd : 0 ≤ dist z w := dist_nonneg
    refine max_le ?_ ?_
    · rw [Real.dist_eq]
      refine ((cl_lip R _ _).trans d2).trans ?_
      nlinarith [mul_nonneg (sq_nonneg R) hd]
    · rw [Real.dist_eq]
      show |2 * cl R z.1 * (1 - cl R z.1 ^ 2) - 2 * cl R w.1 * (1 - cl R w.1 ^ 2)| ≤ _
      have a1 := cl_abs hR0 z.1
      have a2 := cl_abs hR0 w.1
      have a3 := (cl_lip R z.1 w.1).trans d1
      generalize cl R z.1 = a at a1 a3 ⊢
      generalize cl R w.1 = b at a2 a3 ⊢
      have e : 2 * a * (1 - a ^ 2) - 2 * b * (1 - b ^ 2) = (a - b) * (2 - 2 * (a ^ 2 + a * b + b ^ 2)) := by ring
      rw [e, abs_mul, mul_comm]
      have s1 := sq_le_sq' (abs_le.1 a1).1 (abs_le.1 a1).2
      have s2 := sq_le_sq' (abs_le.1 a2).1 (abs_le.1 a2).2
      refine mul_le_mul ?_ a3 (abs_nonneg _) hK0
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have hB : ∀ z, ‖V z‖ ≤ R + 2 * R * (1 + R ^ 2) := fun z => by
    have a1 := cl_abs hR0 z.1
    have a2 := cl_abs hR0 z.2
    have c1 : 0 ≤ 2 * R * (1 + R ^ 2) := by positivity
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]
      show |cl R z.2| ≤ _
      linarith
    · rw [Real.norm_eq_abs]
      show |2 * cl R z.1 * (1 - cl R z.1 ^ 2)| ≤ _
      generalize cl R z.1 = a at a1 ⊢
      rw [abs_mul, abs_mul, abs_two]
      have s1 := sq_le_sq' (abs_le.1 a1).1 (abs_le.1 a1).2
      have b1 : |1 - a ^ 2| ≤ 1 + R ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg R]
      have b2 := mul_le_mul (mul_le_mul_of_nonneg_left a1 zero_le_two) b1 (abs_nonneg _) (by positivity)
      linarith
  obtain ⟨y, y0, hy⟩ := global_bdd hV hB (f0, p0)
  have d1 : ∀ t, HasDerivAt (fun t => (y t).1) (cl R (y t).2) t := fun t =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy t)
  have d2 : ∀ t, HasDerivAt (fun t => (y t).2) (2 * cl R (y t).1 * (1 - cl R (y t).1 ^ 2)) t := fun t =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hy t)
  have c1 : Continuous fun t => (y t).1 := continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt
  have c2 : Continuous fun t => (y t).2 := continuous_iff_continuousAt.2 fun t => (d2 t).continuousAt
  -- エネルギーが E0 の点では切り落としは効かない
  have small : ∀ f p : ℝ, p ^ 2 + (1 - f ^ 2) ^ 2 = E0 → |f| < R ∧ |p| < R := by
    intro f p h
    have h1 : p ^ 2 ≤ E0 := by nlinarith [sq_nonneg (1 - f ^ 2)]
    have h2 : (1 - f ^ 2) ^ 2 ≤ E0 := by nlinarith [sq_nonneg p]
    have h3 : f ^ 2 ≤ E0 + 2 := by nlinarith [sq_nonneg (f ^ 2 - 1 - 1 / 2)]
    constructor
    · refine abs_lt_of_sq_lt_sq ?_ hR0
      rw [hR]
      nlinarith
    · refine abs_lt_of_sq_lt_sq ?_ hR0
      rw [hR]
      nlinarith
  let A : Set ℝ := {t | (y t).2 ^ 2 + (1 - (y t).1 ^ 2) ^ 2 = E0}
  have hA : IsClopen A := by
    refine ⟨isClosed_eq ((c2.pow 2).add ((continuous_const.sub (c1.pow 2)).pow 2)) continuous_const, ?_⟩
    rw [Metric.isOpen_iff]
    intro t ht
    obtain ⟨s1, s2⟩ := small _ _ ht
    have ev : ∀ᶠ s in 𝓝 t, |(y s).1| < R ∧ |(y s).2| < R :=
      (c1.abs.continuousAt.eventually (gt_mem_nhds s1)).and (c2.abs.continuousAt.eventually (gt_mem_nhds s2))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 ev
    refine ⟨r, hr, fun s hs => ?_⟩
    have dE : ∀ x ∈ ball t r, HasDerivWithinAt (fun s => (y s).2 ^ 2 + (1 - (y s).1 ^ 2) ^ 2) 0 (ball t r) x := fun x hx => by
      obtain ⟨b1, b2⟩ := hb x hx
      have e1 := d1 x
      have e2 := d2 x
      rw [cl_eq b2.le] at e1
      rw [cl_eq b1.le] at e2
      have h := (e2.pow 2).add (((e1.pow 2).const_sub 1).pow 2)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      norm_num
      ring
    have k := (convex_ball t r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun s => (y s).2 ^ 2 + (1 - (y s).1 ^ 2) ^ 2)
      (fun x hx => (dE x hx).differentiableWithinAt) (fun x hx => by
        have h := (dE x hx).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hx)
        rw [h]
        ext
        simp) hs (mem_ball_self hr)
    show (y s).2 ^ 2 + (1 - (y s).1 ^ 2) ^ 2 = E0
    exact k.trans ht
  have hAu : A = univ := hA.eq_univ ⟨0, by
    show (y 0).2 ^ 2 + (1 - (y 0).1 ^ 2) ^ 2 = E0
    rw [y0, hE0]⟩
  refine ⟨fun t => (y t).1, fun t => (y t).2, congrArg Prod.fst y0, congrArg Prod.snd y0, fun t => ?_⟩
  have ht : t ∈ A := hAu ▸ mem_univ t
  obtain ⟨s1, s2⟩ := small _ _ ht
  have e1 := d1 t
  have e2 := d2 t
  rw [cl_eq s2.le] at e1
  rw [cl_eq s1.le] at e2
  exact ⟨e1, e2⟩

/-- 一様な宇宙の流れの存在（定理・重）：どの初期値 (q₀, P₀) からも、すべての時間の流れがある -/
theorem uniform_flow_exists (q0 : ℝ × ℝ) (P0 : ℝ × ℝ →L[ℝ] ℝ) : ∃ (q : ℝ → ℝ × ℝ) (P : ℝ → ℝ × ℝ →L[ℝ] ℝ),
    Flow e2 G2 U2 q P ∧ q 0 = q0 ∧ P 0 = P0 := by
  obtain ⟨f, p, hf0, hp0, h⟩ := quartic_flow q0.2 (P0 (0, 1))
  let a : ℝ := P0 (1, 0)
  let L1 := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨fun t => (q0.1 * Real.cos t - a * Real.sin t, f t), fun t => (q0.1 * Real.sin t + a * Real.cos t) • L1 + p t • L2, ⟨fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · have ev : vel e2 G2 ((q0.1 * Real.sin t + a * Real.cos t) • L1 + p t • L2) = (-(q0.1 * Real.sin t + a * Real.cos t), p t) := by
      unfold vel
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      show -(((1 : ℝ) * ((q0.1 * Real.sin t + a * Real.cos t) * 1 + p t * 0)) • ((1, 0) : ℝ × ℝ)
          + ((0 : ℝ) * ((q0.1 * Real.sin t + a * Real.cos t) * 0 + p t * 1)) • ((1, 0) : ℝ × ℝ)
        + (((0 : ℝ) * ((q0.1 * Real.sin t + a * Real.cos t) * 1 + p t * 0)) • ((0, 1) : ℝ × ℝ)
          + ((-1 : ℝ) * ((q0.1 * Real.sin t + a * Real.cos t) * 0 + p t * 1)) • ((0, 1) : ℝ × ℝ))) = _
      refine Prod.ext ?_ ?_ <;> simp
    rw [ev]
    refine HasDerivAt.prod ?_ (h t).1
    exact (((Real.hasDerivAt_cos t).const_mul q0.1).sub ((Real.hasDerivAt_sin t).const_mul a)).congr_deriv (by ring)
  · have dU : HasFDerivAt U2 ((2 * (q0.1 * Real.cos t - a * Real.sin t)) • L1 + (4 * f t * (1 - f t ^ 2)) • L2)
        (q0.1 * Real.cos t - a * Real.sin t, f t) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) L1 (q0.1 * Real.cos t - a * Real.sin t, f t) := hasFDerivAt_fst
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) L2 (q0.1 * Real.cos t - a * Real.sin t, f t) := hasFDerivAt_snd
      have h4 := (h2.mul h2).const_sub 1
      have h3 := (h1.mul h1).sub (h4.mul h4)
      have eU : U2 = fun q : ℝ × ℝ => q.1 * q.1 - (1 - q.2 * q.2) * (1 - q.2 * q.2) := funext fun q => by
        unfold U2
        ring
      rw [eU]
      refine h3.congr_fderiv ?_
      ext <;> simp [L1, L2] <;> ring
    rw [dU.fderiv]
    have d1 := (((Real.hasDerivAt_sin t).const_mul q0.1).add ((Real.hasDerivAt_cos t).const_mul a)).smul_const L1
    refine (d1.add ((h t).2.smul_const L2)).congr_deriv ?_
    ext <;> simp [L1, L2] <;> ring
  · refine Prod.ext ?_ hf0
    show q0.1 * Real.cos 0 - a * Real.sin 0 = q0.1
    rw [Real.cos_zero, Real.sin_zero]
    ring
  · show (q0.1 * Real.sin 0 + a * Real.cos 0) • L1 + p 0 • L2 = P0
    rw [Real.cos_zero, Real.sin_zero, hp0]
    ext <;> simp [L1, L2, a]

/-! ### 3. 解の族が空でないこと -/

theorem c2_of {D D1 D2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt D (D1 x) x) (h2 : ∀ x, HasDerivAt D1 (D2 x) x) (c : Continuous D2) :
    ContDiff ℝ 2 D := by
  have e1 : deriv D = D1 := funext fun x => (h1 x).deriv
  have e2 : deriv D1 = D2 := funext fun x => (h2 x).deriv
  have k1 : ContDiff ℝ 1 D1 := contDiff_one_iff_deriv.2 ⟨fun x => (h2 x).differentiableAt, by rw [e2]; exact c⟩
  have k2 : ContDiff ℝ (1 + 1) D := contDiff_succ_iff_deriv.2
    ⟨fun x => (h1 x).differentiableAt, fun h => absurd h WithTop.one_ne_top, by rw [e1]; exact k1⟩
  rwa [one_add_one_eq_two] at k2

/-- 補題（中）：y″ = p y の解がある区間で 0 なら、いたるところ 0 -/
theorem ode_zero {p D D1 : ℝ → ℝ} (hp : Continuous p) (h : CFT.LinearOde.IsSol p D D1) {a : ℝ}
    (h0 : ∀ᶠ x in 𝓝 a, D x = 0) (x : ℝ) : D x = 0 := by
  have da : D a = 0 := h0.self_of_nhds
  have d1a : D1 a = 0 := by
    have k : HasDerivAt D 0 a := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq h0
    exact (h a).1.unique k
  obtain ⟨r, r1, hr, ra, r1a⟩ := CFT.LinearOde.second_order_global hp a 1 0
  obtain ⟨s, s1, hs, sa, s1a⟩ := CFT.LinearOde.second_order_global hp a 0 1
  have W : ∀ x, r x * s1 x - r1 x * s x = 1 := fun x => by
    rw [CFT.LinearOde.wronskian_const hr hs x a, ra, r1a, sa, s1a]
    norm_num
  have k := CFT.LinearOde.cramer (F := D x) (F' := D1 x) (W x)
  rw [CFT.LinearOde.wronskian_const h hs x a, CFT.LinearOde.wronskian_const h hr x a, da, d1a] at k
  simpa using k

/-- 解の族の存在（定理・重）：0 < x < R、f ∈ ℝ の上で、ε_k → 0、∬|Ψ_k|² = 1 の、一様な宇宙の Wheeler–DeWitt 方程式の
    C² 級の解の族がある（XV.8 の固有関数と放物柱関数の積）。だから `uniform_time_emergence` の仮定は空でない -/
theorem uniform_family_exists {R : ℝ} (hR : 0 < R) : ∃ (ε : ℕ → ℝ) (Ψ : ℕ → ℝ × ℝ → ℂ),
    Family volume (Ioo 0 R ×ˢ univ) e2 G2 U2 ε Ψ ∧ ∀ k, ∫ q in Ioo 0 R ×ˢ univ, ‖Ψ k q‖ ^ 2 = 1 := by
  have hO : IsOpen (Ioo 0 R ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have one : ∀ ε : ℝ, 0 < ε → ∃ Ψ : ℝ × ℝ → ℂ, Sol (Ioo 0 R ×ˢ univ) e2 G2 U2 ε Ψ ∧
      IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (Ioo 0 R ×ˢ univ) ∧ ∫ q in Ioo 0 R ×ˢ univ, ‖Ψ q‖ ^ 2 = 1 := by
    intro ε hε
    obtain ⟨S, E, φ, φ', D, D', e0, hS, -, hφ, ho, -, hD, -, -, -⟩ := CFT.UniformStates.uniform_states hε
    obtain ⟨c, hc⟩ := hS.nonempty
    have h1 := (hφ ⟨c, hc⟩).1
    obtain ⟨h2, -, x1, -, hx1⟩ := hD ⟨c, hc⟩
    have hn := ho ⟨c, hc⟩ ⟨c, hc⟩
    rw [if_pos rfl] at hn
    generalize φ ⟨c, hc⟩ = φ at h1 hn
    generalize φ' ⟨c, hc⟩ = φ1 at h1
    generalize D ⟨c, hc⟩ = D at h2 hx1
    generalize D' ⟨c, hc⟩ = D1 at h2
    generalize E ⟨c, hc⟩ = E at h1 h2
    have cφ : Continuous φ := continuous_iff_continuousAt.2 fun f => (h1 f).1.continuousAt
    have cD : Continuous D := continuous_iff_continuousAt.2 fun x => (h2 x).1.continuousAt
    have cp : Continuous CFT.UniformStates.pot := by
      unfold CFT.UniformStates.pot
      fun_prop
    have Cφ : ContDiff ℝ 2 φ := c2_of (fun f => (h1 f).1) (fun f => (h1 f).2) (((cp.sub continuous_const).div_const _).mul cφ)
    have CD : ContDiff ℝ 2 D := c2_of (fun x => (h2 x).1) (fun x => (h2 x).2) ((((continuous_pow 2).sub continuous_const).div_const _).mul cD)
    have iφ : Integrable fun f => φ f ^ 2 := by
      by_contra hi
      have : ∫ f, φ f * φ f = 0 := integral_undef (by simpa only [sq] using hi)
      rw [this] at hn
      exact zero_ne_one hn
    have iD : IntegrableOn (fun x => D x ^ 2) (Ioo 0 R) := ((cD.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ x in Ioo 0 R, D x ^ 2 := ⟨_, rfl⟩
    have hI0 : 0 < I := by
      refine lt_of_le_of_ne (by rw [hI]; exact integral_nonneg fun x => sq_nonneg _) fun h0 => ?_
      rw [hI] at h0
      have z := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (D x)) iD).1 h0.symm
      have z2 : EqOn (fun x => D x ^ 2) (fun _ => 0) (Ioo 0 R) :=
        Measure.eqOn_open_of_ae_eq z isOpen_Ioo (cD.pow 2).continuousOn continuousOn_const
      have z3 : ∀ᶠ x in 𝓝 (R / 2), D x = 0 := by
        filter_upwards [Ioo_mem_nhds (show 0 < R / 2 by linarith) (show R / 2 < R by linarith)] with x hx
        exact pow_eq_zero_iff two_ne_zero |>.1 (z2 hx)
      exact hx1 (ode_zero (((continuous_pow 2).sub continuous_const).div_const _) h2 z3 x1)
    let N : ℝ := (√I)⁻¹
    have hN : N ^ 2 * I = 1 := by
      show ((√I)⁻¹) ^ 2 * I = 1
      rw [inv_pow, Real.sq_sqrt hI0.le, inv_mul_cancel₀ hI0.ne']
    have cΨ : ContDiff ℝ 2 fun q : ℝ × ℝ => ((N * D q.1 * φ q.2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (CD.comp contDiff_fst)).mul (Cφ.comp contDiff_snd))
    have en : ∀ q : ℝ × ℝ, ‖((N * D q.1 * φ q.2 : ℝ) : ℂ)‖ ^ 2 = (N ^ 2 * D q.1 ^ 2) * φ q.2 ^ 2 := fun q => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have er : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 R ×ˢ univ) = ((volume : Measure ℝ).restrict (Ioo 0 R)).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    refine ⟨fun q => ((N * D q.1 * φ q.2 : ℝ) : ℂ), (uniform_sol hO cΨ.contDiffOn).2 fun q _ => ?_, ?_, ?_⟩
    · have a1 : (deriv fun x => ((N * D x * φ q.2 : ℝ) : ℂ)) = fun x => ((N * D1 x * φ q.2 : ℝ) : ℂ) := funext fun x =>
        ((((h2 x).1.const_mul N).mul_const (φ q.2)).ofReal_comp).deriv
      have a2 := ((((h2 q.1).2.const_mul N).mul_const (φ q.2)).ofReal_comp).deriv
      have b1 : (deriv fun f => ((N * D q.1 * φ f : ℝ) : ℂ)) = fun f => ((N * D q.1 * φ1 f : ℝ) : ℂ) := funext fun f =>
        (((h1 f).1.const_mul (N * D q.1)).ofReal_comp).deriv
      have b2 := (((h1 q.2).2.const_mul (N * D q.1)).ofReal_comp).deriv
      show (ε : ℂ) ^ 2 * (deriv (deriv fun x => ((N * D x * φ q.2 : ℝ) : ℂ)) q.1 - deriv (deriv fun f => ((N * D q.1 * φ f : ℝ) : ℂ)) q.2)
        = _ * ((N * D q.1 * φ q.2 : ℝ) : ℂ)
      rw [a1, a2, b1, b2]
      have hε2 : ε ^ 2 ≠ 0 := by positivity
      have k : ε ^ 2 * (N * ((q.1 ^ 2 - E) / ε ^ 2 * D q.1) * φ q.2 - N * D q.1 * ((CFT.UniformStates.pot q.2 - E) / ε ^ 2 * φ q.2))
          = (q.1 ^ 2 - CFT.UniformStates.pot q.2) * (N * D q.1 * φ q.2) := by
        field_simp
        ring
      exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) k
    · show Integrable _ _
      rw [er]
      simp_rw [en]
      exact (iD.const_mul (N ^ 2)).prod_mul iφ
    · rw [er]
      simp_rw [en]
      rw [integral_prod_mul (fun x => N ^ 2 * D x ^ 2) (fun f => φ f ^ 2), integral_mul_left, ← hI, hN, one_mul]
      simpa only [sq] using hn
  choose! F hF1 hF2 hF3 using one
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine ⟨fun k => 1 / ((k : ℝ) + 1), fun k => F (1 / ((k : ℝ) + 1)),
    ⟨hpos, tendsto_one_div_add_atTop_nhds_zero_nat, fun k => hF1 _ (hpos k), fun K hK hKO => ⟨1, fun k => ?_⟩⟩, fun k => hF3 _ (hpos k)⟩
  exact (setIntegral_mono_set (hF2 _ (hpos k)) (Eventually.of_forall fun q => sq_nonneg _)
    (HasSubset.Subset.eventuallyLE hKO)).trans (hF3 _ (hpos k)).le

/-! ### 4. 因数分解 -/

/-- 一様な宇宙の因数分解（計算・中）：U = (x − 1 + f²)(x + 1 − f²)、拘束は
    (P_x − P_f)(P_x + P_f) = −(x − 1 + f²)(x + 1 − f²)。二つのエネルギー x′² + x²、f′² + (1 − f²)² は別々に保存する -/
theorem uniform_factor {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (h : Flow e2 G2 U2 q P) (η : ℝ) :
    U2 (q η) = ((q η).1 - 1 + (q η).2 ^ 2) * ((q η).1 + 1 - (q η).2 ^ 2) ∧
    (sym e2 G2 U2 (q η) (P η) = 0 ↔ (P η (1, 0) - P η (0, 1)) * (P η (1, 0) + P η (0, 1))
      = -(((q η).1 - 1 + (q η).2 ^ 2) * ((q η).1 + 1 - (q η).2 ^ 2))) ∧
    HasDerivAt (fun η => (P η (1, 0)) ^ 2 + (q η).1 ^ 2) 0 η ∧
    HasDerivAt (fun η => (P η (0, 1)) ^ 2 + (1 - (q η).2 ^ 2) ^ 2) 0 η := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := uniform_flow h η
  refine ⟨by unfold U2; ring, ?_, ?_, ?_⟩
  · rw [a5]
    constructor <;> intro k <;> linear_combination k
  · have k := (a3.pow 2).add (a1.pow 2)
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · norm_num
      ring
    · show (P t (1, 0)) ^ 2 + _ = (-(P t (1, 0))) ^ 2 + _
      rw [neg_sq]
  · have k := (a4.pow 2).add (((a2.pow 2).const_sub 1).pow 2)
    refine k.congr_deriv ?_
    norm_num
    ring

/-- 二点関数の恒等式の因数分解（計算・重）：ε²G(∂_y + s∂_q)(∂_y + s∂_q)ρ = 4s²U₊ρ、ε²G(∂_y − s∂_q)(∂_y − s∂_q)ρ = 4s²U₋ρ。
    恒等式 (i)(ii) はこの二つの和と差 -/
theorem two_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι] {O : Set E} {e : ι → E}
    {G : ι → ι → ℝ} {U : E → ℝ} {ε s : ℝ} {F g : E → ℂ} (hF : Sol O e G U ε F) (hg : Sol O e G U ε g) {p : E × E} (hp : p ∈ dom O s) :
    (ε : ℂ) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (s • e B, e B) (s • e A, e A) p = 4 * (s : ℂ) ^ 2 * U (pt s p) * two s F g p ∧
    (ε : ℂ) ^ 2 * ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (-(s • e B), e B) (-(s • e A), e A) p = 4 * (s : ℂ) ^ 2 * U (pt (-s) p) * two s F g p := by
  have a1 : ∀ v : E, pt s ((s • v, v) : E × E) = (2 * s) • v := fun v => by
    show s • v + s • v = _
    module
  have a2 : ∀ v : E, pt (-s) ((s • v, v) : E × E) = 0 := fun v => by
    show s • v + (-s) • v = _
    module
  have a3 : ∀ v : E, pt s ((-(s • v), v) : E × E) = 0 := fun v => by
    show -(s • v) + s • v = _
    module
  have a4 : ∀ v : E, pt (-s) ((-(s • v), v) : E × E) = (-(2 * s)) • v := fun v => by
    show -(s • v) + (-s) • v = _
    module
  have f1 := hF.eq _ hp.1
  have g1 := hg.eq _ hp.2
  constructor
  · have t : ∀ A B, two2 s F g (s • e B, e B) (s • e A, e A) p
        = 4 * (s : ℂ) ^ 2 * g (pt (-s) p) * fderiv ℝ (fderiv ℝ F) (pt s p) (e A) (e B) := fun A B => by
      unfold two2
      rw [a1, a1, a2, a2]
      simp only [_root_.map_smul, _root_.map_zero, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, Complex.real_smul]
      push_cast
      ring
    have ex : ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (s • e B, e B) (s • e A, e A) p
        = 4 * (s : ℂ) ^ 2 * g (pt (-s) p) * ∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ F) (pt s p) (e A) (e B) := by
      simp only [t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
    rw [ex]
    unfold two
    linear_combination (4 * (s : ℂ) ^ 2 * g (pt (-s) p)) * f1
  · have t : ∀ A B, two2 s F g (-(s • e B), e B) (-(s • e A), e A) p
        = 4 * (s : ℂ) ^ 2 * F (pt s p) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (e A) (e B) := fun A B => by
      unfold two2
      rw [a3, a3, a4, a4]
      simp only [_root_.map_smul, _root_.map_zero, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, Complex.real_smul]
      push_cast
      ring
    have ex : ∑ A, ∑ B, (G A B : ℂ) * two2 s F g (-(s • e B), e B) (-(s • e A), e A) p
        = 4 * (s : ℂ) ^ 2 * F (pt s p) * ∑ A, ∑ B, (G A B : ℂ) * fderiv ℝ (fderiv ℝ g) (pt (-s) p) (e A) (e B) := by
      simp only [t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
    rw [ex]
    unfold two
    linear_combination (4 * (s : ℂ) ^ 2 * F (pt s p)) * g1

end CFT.Semiclassical
