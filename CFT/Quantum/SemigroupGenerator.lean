/-
  縮小半群 W(t) と生成子（`Gen`）の一般の道具（VI.6 の Stone の定理の向き・無限小の交換関係で使う）。

  * `cs_int`・`cs_deriv`：x が定義域に入れば W(s)x = x − ∫₀^s W(r)y dr、s > 0 で微分可能
  * `gen_accretive`：Re⟨x, Ax⟩ ≥ 0
  * `intertwine_of_gen`：B が生成子を移せば B W(t) = W′(t) B（‖BW(t)x − W′(t)Bx‖² が増えないことから）
  * `adj_of_gen`：生成子が互いに随伴なら、半群も互いに随伴
  * `resL`：(A + 1)⁻¹
  * `Ug`：強連続な 1 径数ユニタリ群。微分・生成子の歪対称性
-/
import CFT.Quantum.AffineGenerators
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

section Semi

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {W : ℝ → H →L[ℂ] H} {W' : ℝ → H' →L[ℂ] H'}

theorem Gen.sub {x y x' y' : H} (a : Gen W x y) (b : Gen W x' y') : Gen W (x - x') (y - y') := by
  have k := a.add (b.smul (-1))
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at k

/-- 補題（中）：生成子は増大的（accretive） -/
theorem gen_accretive (hW : Cs W) {x y : H} (h : Gen W x y) : 0 ≤ (inner x y : ℂ).re := by
  have l : Tendsto (fun t : ℝ => (inner x (((t⁻¹ : ℝ) : ℂ) • (x - W t x)) : ℂ).re) (𝓝[>] 0) (𝓝 (inner x y : ℂ).re) :=
    (Complex.continuous_re.tendsto _).comp (Tendsto.inner tendsto_const_nhds h)
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) < t := ht
  have a : (inner x (W t x) : ℂ).re ≤ ‖x‖ * ‖x‖ :=
    (re_inner_le_norm (𝕜 := ℂ) x (W t x)).trans (mul_le_mul_of_nonneg_left (hW.le t t0.le x) (norm_nonneg _))
  have b : (inner x x : ℂ).re = ‖x‖ * ‖x‖ := inner_self_eq_norm_mul_norm (𝕜 := ℂ) x
  rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, Complex.sub_re]
  exact mul_nonneg (inv_pos.mpr t0).le (by linarith)

theorem cs_right (hW : Cs W) {x y : H} (h : Gen W x y) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r => W r x) (-(W s y)) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (not_mem_Ioi.2 le_rfl)]
  have m : Tendsto (fun r : ℝ => r - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have k : Tendsto (fun r : ℝ => r - s) (𝓝 s) (𝓝 (s - s)) := (continuous_id.sub continuous_const).tendsto s
      rw [sub_self] at k
      exact k.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 (mem_Ioi.1 hr)
  have k := (((W s).continuous.tendsto y).comp (h.comp m)).neg
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have r0 : (0 : ℝ) ≤ r - s := (sub_pos.2 (mem_Ioi.1 hr)).le
  show -(W s (((((r - s)⁻¹ : ℝ)) : ℂ) • (x - W (r - s) x))) = slope (fun r => W r x) s r
  rw [slope_def_module, ContinuousLinearMap.map_smul, map_sub, hW.add s (r - s) hs r0, add_sub_cancel, ← smul_neg, neg_sub]
  exact Complex.coe_smul _ _

theorem cs_abs (hW : Cs W) (y : H) : Continuous fun r => W |r| y :=
  (hW.cont y).comp_continuous continuous_abs fun r => abs_nonneg r

variable [CompleteSpace H]

/-- 補題（中）：積分した形 -/
theorem cs_int (hW : Cs W) {x y : H} (h : Gen W x y) {s : ℝ} (hs : 0 ≤ s) : W s x = x - ∫ r in (0 : ℝ)..s, W |r| y := by
  have k := intervalIntegral.integral_eq_sub_of_hasDeriv_right (a := 0) (b := s) (f := fun r => W r x) (f' := fun r => -(W |r| y))
    ((hW.cont x).mono (by rw [uIcc_of_le hs]; exact Icc_subset_Ici_self)) (fun r hr => by
      rw [min_eq_left hs] at hr
      beta_reduce
      rw [abs_of_pos hr.1]
      exact cs_right hW h hr.1.le) ((cs_abs hW y).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at k
  have k' : W s x - x = -∫ r in (0 : ℝ)..s, W |r| y := by
    rw [k]
    beta_reduce
    rw [hW.zero]
  rw [sub_eq_iff_eq_add'.1 k', sub_eq_add_neg]

theorem cs_deriv (hW : Cs W) {x y : H} (h : Gen W x y) {s : ℝ} (hs : 0 < s) : HasDerivAt (fun r => W r x) (-(W s y)) s := by
  have k := (((cs_abs hW y).integral_hasStrictDerivAt 0 s).hasDerivAt.const_sub x)
  beta_reduce at k
  rw [abs_of_pos hs] at k
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with r hr using cs_int hW h hr.le

/-- 補題（重）：B が生成子を移せば、B は半群を移す -/
theorem intertwine_of_gen [CompleteSpace H'] (hW : Cs W) (hW' : Cs W') (B : H →L[ℂ] H') (h : ∀ x y, Gen W x y → Gen W' (B x) (B y)) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    B (W t x) = W' t (B x) := by
  have dom : ∀ x y, Gen W x y → B (W t x) = W' t (B x) := fun x y g => by
    set d : ℝ → H' := fun s => B (W s x) - W' s (B x)
    have dc : ContinuousOn (fun s => ‖d s‖ ^ 2) (Ici 0) :=
      ((B.continuous.comp_continuousOn (hW.cont x)).sub (hW'.cont (B x))).norm.pow 2
    have dd : ∀ s, 0 < s → HasDerivAt (fun s => ‖d s‖ ^ 2) (2 * (inner (d s) (-(B (W s y)) - -(W' s (B y))) : ℂ).re) s := fun s hs => by
      have q1 : HasDerivAt (fun s => B (W s x)) (-(B (W s y))) s := by
        have q := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (cs_deriv hW g hs)
        refine q.congr_deriv ?_
        exact map_neg B _
      have q := q1.sub (cs_deriv hW' (h x y g) hs)
      have n : ∀ v : H', ‖v‖ ^ 2 = (inner v v : ℂ).re := fun v => (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
      have e := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (q.inner ℂ q))
      refine (e.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => n (d s))
      show (inner (d s) (-(B (W s y)) - -(W' s (B y))) + inner (-(B (W s y)) - -(W' s (B y))) (d s) : ℂ).re = _
      rw [Complex.add_re, ← inner_conj_symm (-(B (W s y)) - -(W' s (B y))) (d s), Complex.conj_re]
      ring
    have an : AntitoneOn (fun s => ‖d s‖ ^ 2) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) dc (fun s hs => ?_) fun s hs => ?_
      · rw [interior_Ici] at hs
        exact (dd s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        have s0 : (0 : ℝ) ≤ s := le_of_lt hs
        rw [(dd s hs).deriv]
        have g1 : Gen W' (d s) (B (W s y) - W' s (B y)) := (h _ _ (gen_inv hW g s0)).sub (gen_inv hW' (h x y g) s0)
        have k := gen_accretive hW' g1
        have e : -(B (W s y)) - -(W' s (B y)) = -(B (W s y) - W' s (B y)) := by abel
        rw [e, inner_neg_right, Complex.neg_re]
        linarith
    have z := an (left_mem_Ici (a := (0 : ℝ))) ht ht
    have d0 : d 0 = 0 := by
      show B (W 0 x) - W' 0 (B x) = 0
      rw [hW.zero, hW'.zero, sub_self]
    beta_reduce at z
    rw [d0, norm_zero, zero_pow two_ne_zero] at z
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm z (sq_nonneg _))))
  have e : (fun x => B (W t x)) = fun x => W' t (B x) := by
    refine Continuous.ext_on (gen_dense hW 1) (B.continuous.comp (W t).continuous) ((W' t).continuous.comp B.continuous) fun x hx => ?_
    obtain ⟨y, g⟩ := hx
    exact dom x y g
  exact congrFun e x

/-- 補題（重）：生成子が互いに随伴なら、半群も互いに随伴 -/
theorem adj_of_gen {W₂ : ℝ → H →L[ℂ] H} (hW : Cs W) (hW₂ : Cs W₂) (h : ∀ x y a b, Gen W x a → Gen W₂ y b → (inner a y : ℂ) = inner x b)
    {t : ℝ} (ht : 0 ≤ t) (x y : H) : (inner (W t x) y : ℂ) = inner x (W₂ t y) := by
  rcases ht.eq_or_lt with rfl | t0
  · rw [hW.zero, hW₂.zero]
  have dom : ∀ x a y b, Gen W x a → Gen W₂ y b → (inner (W t x) y : ℂ) = inner x (W₂ t y) := fun x a y b ga gb => by
    set f : ℝ → ℂ := fun s => inner (W s x) (W₂ (t - s) y)
    have fc : ContinuousOn f (Icc 0 t) :=
      ((hW.cont x).mono Icc_subset_Ici_self).inner ((hW₂.cont y).comp (continuous_const.sub continuous_id).continuousOn fun s hs => sub_nonneg.2 hs.2)
    have fd : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := fun s hs => by
      have q1 := cs_deriv hW ga hs.1
      have q2 : HasDerivAt (fun s => W₂ (t - s) y) (W₂ (t - s) b) s := by
        have q := (cs_deriv hW₂ gb (sub_pos.2 hs.2)).scomp s ((hasDerivAt_id' s).const_sub t)
        refine q.congr_deriv ?_
        rw [neg_one_smul, neg_neg]
      refine (q1.inner ℂ q2).congr_deriv ?_
      have k := h _ _ _ _ (gen_inv hW ga hs.1.le) (gen_inv hW₂ gb (sub_pos.2 hs.2).le)
      rw [inner_neg_left, k, add_neg_cancel]
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t0.le fc fd (intervalIntegrable_const (c := (0 : ℂ)))
    rw [intervalIntegral.integral_zero] at k
    have e0 : f 0 = inner x (W₂ t y) := by
      show (inner (W 0 x) (W₂ (t - 0) y) : ℂ) = _
      rw [hW.zero, sub_zero]
    have e1 : f t = inner (W t x) y := by
      show (inner (W t x) (W₂ (t - t) y) : ℂ) = _
      rw [sub_self, hW₂.zero]
    rw [← e0, ← e1]
    exact sub_eq_zero.1 k.symm
  have s1 : ∀ x a, Gen W x a → ∀ y, (inner (W t x) y : ℂ) = inner x (W₂ t y) := fun x a ga y =>
    congrFun (Continuous.ext_on (f := fun y => (inner (W t x) y : ℂ)) (g := fun y => (inner x (W₂ t y) : ℂ)) (gen_dense hW₂ 1)
      (continuous_const.inner continuous_id) (continuous_const.inner (W₂ t).continuous) fun y hy => by
        obtain ⟨b, gb⟩ := hy
        exact dom x a y b ga gb) y
  exact congrFun (Continuous.ext_on (f := fun x => (inner (W t x) y : ℂ)) (g := fun x => (inner x (W₂ t y) : ℂ)) (gen_dense hW 1)
      ((W t).continuous.inner continuous_const) (continuous_id.inner continuous_const) fun x hx => by
        obtain ⟨a, ga⟩ := hx
        exact s1 x a ga y) x

/-! ### (A + 1)⁻¹ -/

omit [CompleteSpace H] in
theorem gen_inj1 (hW : Cs W) {z x x' : H} (h : Gen W x (z - x)) (h' : Gen W x' (z - x')) : x = x' := by
  have k := gen_accretive hW (h.sub h')
  have e : z - x - (z - x') = -(x - x') := by abel
  rw [e, inner_neg_right, Complex.neg_re] at k
  have n : (inner (x - x') (x - x') : ℂ).re = ‖x - x'‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (x - x')
  rw [n] at k
  have z0 : ‖x - x'‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z0))

/-- (A + 1)⁻¹（定義） -/
noncomputable def resL (hW : Cs W) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun z => (gen_res hW z).choose
      map_add' := fun z z' => gen_inj1 hW (gen_res hW (z + z')).choose_spec (by
        have k := (gen_res hW z).choose_spec.add (gen_res hW z').choose_spec
        rwa [show z - (gen_res hW z).choose + (z' - (gen_res hW z').choose) = z + z' - ((gen_res hW z).choose + (gen_res hW z').choose) by abel] at k)
      map_smul' := fun c z => gen_inj1 hW (gen_res hW (c • z)).choose_spec (by
        have k := (gen_res hW z).choose_spec.smul c
        rwa [smul_sub] at k) }
    1 fun z => by
      rw [one_mul]
      have h := (gen_res hW z).choose_spec
      show ‖(gen_res hW z).choose‖ ≤ ‖z‖
      set g := (gen_res hW z).choose
      have k := gen_accretive hW h
      have n : (inner g g : ℂ).re = ‖g‖ * ‖g‖ := inner_self_eq_norm_mul_norm (𝕜 := ℂ) g
      have m : (inner g z : ℂ).re ≤ ‖g‖ * ‖z‖ := re_inner_le_norm (𝕜 := ℂ) g z
      rw [inner_sub_right, Complex.sub_re, n] at k
      by_contra q
      push_neg at q
      have g0 : 0 < ‖g‖ := (norm_nonneg z).trans_lt q
      nlinarith

theorem resL_gen (hW : Cs W) (z : H) : Gen W (resL hW z) (z - resL hW z) := (gen_res hW z).choose_spec

theorem resL_eq (hW : Cs W) {x y : H} (h : Gen W x y) : resL hW (x + y) = x :=
  gen_inj1 hW (z := x + y) (resL_gen hW _) (by rwa [add_sub_cancel_left])

theorem resL_le (hW : Cs W) (z : H) : ‖resL hW z‖ ≤ ‖z‖ := by
  have k := (resL hW).le_opNorm z
  have m : ‖resL hW‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact k.trans (mul_le_of_le_one_left (norm_nonneg _) m)

/-- 補題（中）：同じ生成子をもつ縮小半群は一致する -/
theorem semigroup_unique {W₂ : ℝ → H →L[ℂ] H} (hW : Cs W) (hW₂ : Cs W₂) (h : ∀ x y, Gen W x y → Gen W₂ x y) {t : ℝ} (ht : 0 ≤ t) : W t = W₂ t :=
  ContinuousLinearMap.ext fun x => intertwine_of_gen hW hW₂ (ContinuousLinearMap.id ℂ H) h ht x

end Semi

/-! ### 1 径数ユニタリ群 -/

/-- 強連続な 1 径数ユニタリ群（定義） -/
structure Ug {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (V : ℝ → H →L[ℂ] H) : Prop where
  zero : V 0 = 1
  add : ∀ u v, V (u + v) = V u * V v
  norm : ∀ u, ∀ x : H, ‖V u x‖ = ‖x‖
  cont : ∀ x : H, Continuous fun u => V u x

section Group

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : ℝ → H →L[ℂ] H} (hV : Ug V)
include hV

theorem ug_mul (u v : ℝ) (x : H) : V u (V v x) = V (u + v) x := by
  rw [hV.add]
  rfl
theorem ug_zero (x : H) : V 0 x = x := by
  rw [hV.zero]
  rfl
theorem ug_cs : Cs V where
  zero := ug_zero hV
  add := fun s t _ _ x => ug_mul hV s t x
  le := fun t _ x => (hV.norm t x).le
  cont := fun x => (hV.cont x).continuousOn
theorem ug_neg : Ug fun t => V (-t) where
  zero := by rw [neg_zero, hV.zero]
  add := fun u v => by rw [neg_add, hV.add]
  norm := fun u x => hV.norm _ x
  cont := fun x => (hV.cont x).comp continuous_neg
theorem ug_adj (u : ℝ) (x y : H) : (inner (V u x) y : ℂ) = inner x (V (-u) y) := by
  have iso : ∀ a b : H, (inner (V u a) (V u b) : ℂ) = inner a b := fun a b => (LinearIsometry.mk (V u : H →ₗ[ℂ] H) (hV.norm u)).inner_map_map a b
  have e : V u (V (-u) y) = y := by rw [ug_mul hV, add_neg_cancel, ug_zero hV]
  rw [← iso x, e]

/-- 定義域は V で不変（u の符号によらない） -/
theorem ug_gen_inv {x y : H} (h : Gen V x y) (u : ℝ) : Gen V (V u x) (V u y) := by
  refine (((V u).continuous.tendsto y).comp h).congr fun t => ?_
  show V u (((t⁻¹ : ℝ) : ℂ) • (x - V t x)) = _
  rw [ContinuousLinearMap.map_smul, map_sub, ug_mul hV, ug_mul hV, add_comm u t]

/-- 補題（中）：V(−t) の生成子は −1 倍 -/
theorem ug_gen_neg {x y : H} (h : Gen V x y) : Gen (fun t => V (-t)) x (-y) := by
  have c : Tendsto (fun t : ℝ => V (-t) y) (𝓝[>] 0) (𝓝 y) := by
    have k := ((hV.cont y).comp continuous_neg).tendsto 0
    simp only [Function.comp_apply, neg_zero, ug_zero hV] at k
    exact k.mono_left nhdsWithin_le_nhds
  have a : Tendsto (fun t : ℝ => V (-t) (((t⁻¹ : ℝ) : ℂ) • (x - V t x))) (𝓝[>] 0) (𝓝 y) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have s := (tendsto_iff_norm_sub_tendsto_zero.mp h).add (tendsto_iff_norm_sub_tendsto_zero.mp c)
    rw [add_zero] at s
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) s
    set q := ((t⁻¹ : ℝ) : ℂ) • (x - V t x)
    calc ‖V (-t) q - y‖ = ‖V (-t) (q - y) + (V (-t) y - y)‖ := by
          rw [map_sub]
          congr 1
          abel
      _ ≤ ‖V (-t) (q - y)‖ + ‖V (-t) y - y‖ := norm_add_le _ _
      _ = ‖q - y‖ + ‖V (-t) y - y‖ := by rw [hV.norm]
  refine a.neg.congr fun t => ?_
  show -(V (-t) (((t⁻¹ : ℝ) : ℂ) • (x - V t x))) = ((t⁻¹ : ℝ) : ℂ) • (x - V (-t) x)
  rw [ContinuousLinearMap.map_smul, map_sub, ug_mul hV, neg_add_cancel, ug_zero hV, ← smul_neg, neg_sub]

theorem ug_skew {x y a b : H} (h : Gen V x a) (k : Gen V y b) : (inner a y : ℂ) = -inner x b := by
  rw [← inner_neg_right]
  exact gen_adj (fun t _ x y => ug_adj hV t x y) h (ug_gen_neg hV k)

theorem ug_deriv [CompleteSpace H] {x y : H} (h : Gen V x y) (u : ℝ) : HasDerivAt (fun r => V r x) (-(V u y)) u := by
  have k := cs_deriv (ug_cs hV) (ug_gen_inv hV h (u - 1)) one_pos
  have q := HasDerivAt.comp_sub_const u (u - 1) (f := fun r => V r (V (u - 1) x)) (f' := -(V 1 (V (u - 1) y))) (by rwa [sub_sub_cancel])
  have e : (fun r => V (r - (u - 1)) (V (u - 1) x)) = fun r => V r x := funext fun r => by rw [ug_mul hV, sub_add_cancel]
  rw [e, ug_mul hV, add_sub_cancel] at q
  exact q

theorem ug_deriv_neg [CompleteSpace H] {x y : H} (h : Gen V x y) (u : ℝ) : HasDerivAt (fun r => V (-r) x) (V (-u) y) u := by
  have k := ug_deriv (ug_neg hV) (ug_gen_neg hV h) u
  rwa [map_neg, neg_neg] at k

end Group

end CFT.PhysInner
