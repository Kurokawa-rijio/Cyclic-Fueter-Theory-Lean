/-
  VI.6：D̂ の芯と、定義域の全体。

  1. ユニタリ群 V(t) の生成子の定義域に入り、V(t)（t ≥ 0）で不変で、直交するものが 0 だけの部分空間 𝒟 は、生成子の芯（`core_of_inv`）。
     証明：w ⟂ {y + x : x ∈ 𝒟、y = lim (x − V(t)x)/t} なら f(t) = ⟨w, V(t)x⟩ は f′ = f をみたし有界なので f = 0。だから w = 0。
     また ‖y + x‖² = ‖y‖² + ‖x‖²（生成子は歪対称）なので、y + x の近似は x と y の両方の近似になる。
  2. L²((K₀, ∞), dK) では、コンパクトな台をもつ C¹ 級の ψ の全体が D̂ の芯（`dhat_core`、グラフのノルムで稠密という形）。
     ħ ≠ 0 では D̂ は自己共役で閉なので、この全体への制限の閉包が D̂ になる。
  3. D̂ の定義域の全体（`dhat_domain`）：ψ の適当な代表が次をみたす ⇔ ψ が定義域に入る。φ ∈ L² があって、すべての K₁, K₂ > K₀ で
        √(K₂ − K₀)ψ(K₂) − √(K₁ − K₀)ψ(K₁) = ∫_{K₁}^{K₂} φ(K)/√(K − K₀) dK
     （(K − K₀)ψ′ + ½ψ = φ の積分した形）。そのとき D̂ψ = iħφ。
  見出しは `vi6_dhat_core`。ほとんどいたるところの微分の形との同値は `DilationDomain`（`intForm_iff`・`vi6_dhat_domain`）。
-/
import CFT.Quantum.AffineDilation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

set_option maxHeartbeats 1000000

section core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : Rep H}

/-- 補題（中）：t ≥ 0 での右微分 (d/dt)V(t)x = −V(t)y -/
theorem V_right_deriv {x y : H} (h : Gen R.V x y) (t : ℝ) : HasDerivWithinAt (fun s => R.V s x) (-(R.V t y)) (Ici t) t := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (not_mem_Ioi.2 le_rfl)]
  have s : Tendsto (fun u : ℝ => u - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Tendsto (fun u : ℝ => u - t) (𝓝 t) (𝓝 (t - t)) := (continuous_id.sub continuous_const).tendsto t
      rw [sub_self] at c
      exact c.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hu))
  refine ((((R.V t).continuous.tendsto y).comp (h.comp s)).neg).congr fun u => ?_
  show -(R.V t ((((u - t)⁻¹ : ℝ) : ℂ) • (x - R.V (u - t) x))) = (u - t)⁻¹ • (R.V u x - R.V t x)
  rw [ContinuousLinearMap.map_smul, map_sub, V_mul_apply, add_sub_cancel, ← smul_neg, neg_sub]
  exact Complex.coe_smul _ _

/-- 補題（中）：生成子は歪対称なので ‖y + x‖² = ‖y‖² + ‖x‖² -/
theorem gen_pyth [CompleteSpace H] {x y : H} (h : Gen R.V x y) : ‖y + x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
  have k : (inner y x : ℂ) = inner x (-y) := gen_adj (fun t _ x y => V_adj R t x y) h ((gen_V_neg R).mp h)
  have r : RCLike.re (inner y x : ℂ) = 0 := by
    have a := congrArg RCLike.re k
    rw [inner_neg_right, map_neg, inner_re_symm (𝕜 := ℂ) x y] at a
    linarith
  rw [norm_add_sq (𝕜 := ℂ), r]
  ring

/-- 定理（重）：定義域に入り、V(t) で不変で、直交するものが 0 だけの部分空間は、生成子の芯 -/
theorem core_of_inv [CompleteSpace H] (D : Submodule ℂ H) (hw : ∀ w : H, (∀ x ∈ D, (inner w x : ℂ) = 0) → w = 0)
    (inv : ∀ t, 0 ≤ t → ∀ x ∈ D, R.V t x ∈ D) (dom : ∀ x ∈ D, ∃ y, Gen R.V x y) {x y : H} (h : Gen R.V x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' ∈ D, ∃ y', Gen R.V x' y' ∧ ‖x' - x‖ < ε ∧ ‖y' - y‖ < ε := by
  let M : Submodule ℂ H :=
    { carrier := {z | ∃ x ∈ D, ∃ y, Gen R.V x y ∧ z = y + x}
      zero_mem' := ⟨0, D.zero_mem, 0, gen_zero _, (add_zero _).symm⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩
        exact ⟨x + x', D.add_mem hx hx', y + y', hy.add hy', by abel⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨c • x, D.smul_mem c hx, c • y, hy.smul c, smul_add _ _ _⟩ }
  have orth : Mᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro w hwM
    refine (Submodule.mem_bot ℂ).2 (hw w fun x hx => ?_)
    have o : ∀ z ∈ M, (inner w z : ℂ) = 0 := fun z hz => by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal M w).1 hwM z hz, map_zero]
    obtain ⟨y, hy⟩ := dom x hx
    -- f(t) = ⟨w, V(t)x⟩、f′ = f
    have d : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s : ℝ => ((rexp (-s) : ℝ) : ℂ) * inner w (R.V s x)) 0 (Ici t) t := fun t ht => by
      have d1 : HasDerivWithinAt (fun s : ℝ => (inner w (R.V s x) : ℂ)) (inner w (-(R.V t y))) (Ici t) t :=
        ((innerSL ℂ w).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t (V_right_deriv hy t)
      have d2 : HasDerivWithinAt (fun s : ℝ => ((rexp (-s) : ℝ) : ℂ)) ((rexp (-t) * -1 : ℝ) : ℂ) (Ici t) t :=
        (((hasDerivAt_neg' t).exp).ofReal_comp).hasDerivWithinAt
      refine (d2.mul d1).congr_deriv ?_
      have m : (inner w (R.V t y + R.V t x) : ℂ) = 0 := o _ ⟨_, inv t ht x hx, _, gen_inv (cs_V R) hy ht, rfl⟩
      rw [inner_add_right] at m
      rw [inner_neg_right]
      push_cast
      linear_combination (-(Complex.exp (-(t : ℂ)))) * m
    have c : ∀ T, 0 ≤ T → ((rexp (-T) : ℝ) : ℂ) * inner w (R.V T x) = inner w x := fun T hT => by
      have k := constant_of_has_deriv_right_zero (f := fun s : ℝ => ((rexp (-s) : ℝ) : ℂ) * inner w (R.V s x)) (a := 0) (b := T)
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).mul
          (continuous_const.inner (R.V_cont x))).continuousOn) (fun s hs => d s hs.1) T (right_mem_Icc.2 hT)
      beta_reduce at k
      rw [k, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, V_zero_apply]
    have b : ∀ T, 0 ≤ T → ‖(inner w x : ℂ)‖ ≤ rexp (-T) * (‖w‖ * ‖x‖) := fun T hT => by
      rw [← c T hT, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq ?_) (Real.exp_pos _).le
      rw [R.V_norm]
    have l : Tendsto (fun T : ℝ => rexp (-T) * (‖w‖ * ‖x‖)) atTop (𝓝 (0 * (‖w‖ * ‖x‖))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const _
    rw [zero_mul] at l
    refine norm_le_zero_iff.1 (ge_of_tendsto l ?_)
    filter_upwards [eventually_ge_atTop 0] with T hT using b T hT
  have dense : y + x ∈ M.topologicalClosure := by
    rw [Submodule.topologicalClosure_eq_top_iff.2 orth]
    exact Submodule.mem_top
  obtain ⟨z, ⟨x', hx', y', hy', rfl⟩, hz⟩ := Metric.mem_closure_iff.1 dense ε hε
  have g : Gen R.V (x' - x) (y' - y) := by
    have := hy'.add (h.smul (-1))
    rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have p := gen_pyth g
  have e : ‖y' - y + (x' - x)‖ < ε := by
    rw [show y' - y + (x' - x) = -(y + x - (y' + x')) by abel, norm_neg, ← dist_eq_norm]
    exact hz
  have e2 : ‖y' - y + (x' - x)‖ ^ 2 < ε ^ 2 := pow_lt_pow_left₀ e (norm_nonneg _) two_ne_zero
  refine ⟨x', hx', y', hy', lt_of_pow_lt_pow_left₀ 2 hε.le ?_, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  · nlinarith [sq_nonneg ‖y' - y‖]
  · nlinarith [sq_nonneg ‖x' - x‖]

end core

section model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : Rep H} {K0 : ℝ}

/-- コンパクトな台をもつ (K₀, ∞) の上の C¹ 級の関数に対応する元の全体（定義） -/
def smD (U : H ≃ₗᵢ[ℂ] HK K0) : Submodule ℂ H where
  carrier := {x | ∃ ψ : ℝ → ℂ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi K0 ∧ U x =ᵐ[volume.restrict (Ioi K0)] ψ}
  zero_mem' := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero,
    (closure_minimal (fun x hx => absurd rfl hx) isClosed_empty).trans (empty_subset _), by rw [map_zero]; exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro x y ⟨f, f1, f2, f3, f4⟩ ⟨g, g1, g2, g3, g4⟩
    refine ⟨f + g, f1.add g1, f2.add g2, (closure_mono (Function.support_add f g)).trans ?_, ?_⟩
    · rw [closure_union]
      exact union_subset f3 g3
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (U x) (U y), f4, g4] with K a b c
      rw [a, Pi.add_apply, b, c, Pi.add_apply]
  smul_mem' := by
    rintro c x ⟨f, f1, f2, f3, f4⟩
    refine ⟨fun K => c * f K, contDiff_const.mul f1, f2.mul_left, (closure_mono fun K hK => ?_).trans f3, ?_⟩
    · exact right_ne_zero_of_mul hK
    · rw [LinearIsometryEquiv.map_smul]
      filter_upwards [Lp.coeFn_smul c (U x), f4] with K a b
      rw [a, Pi.smul_apply, b, smul_eq_mul]

variable (U : H ≃ₗᵢ[ℂ] HK K0)
  (hV : ∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0)))
include hV

/-- 補題（中）：𝒟 の元の生成子の値は −((K − K₀)ψ′ + ½ψ) -/
theorem smD_gen {ψ : ℝ → ℂ} (h1 : ContDiff ℝ 1 ψ) (h2 : HasCompactSupport ψ) (h3 : tsupport ψ ⊆ Ioi K0) {x : H}
    (hx : U x =ᵐ[volume.restrict (Ioi K0)] ψ) : ∃ y, Gen R.V x y ∧ U y =ᵐ[volume.restrict (Ioi K0)] fun K => -dil K0 ψ K := by
  obtain ⟨m, e⟩ := dhat_formula U hV 1 h1 h2 h3 hx
  obtain ⟨y, hy⟩ := m
  refine ⟨y, hy, ?_⟩
  rw [dhat_eq R hy, LinearIsometryEquiv.map_smul] at e
  filter_upwards [e, Lp.coeFn_smul (-(Complex.I * ((1 : ℝ) : ℂ))) (U y)] with K a b
  rw [b, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, mul_one] at a
  refine mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) ?_
  rw [a]
  ring

/-- 補題（重）：𝒟 は V(t) で不変 -/
theorem smD_inv (t : ℝ) {x : H} (hx : x ∈ smD U) : R.V t x ∈ smD U := by
  obtain ⟨f, f1, f2, f3, f4⟩ := hx
  set A : ℝ ≃ₜ ℝ := ((Homeomorph.addRight (-K0)).trans (Homeomorph.mulLeft₀ (rexp t) (Real.exp_pos t).ne')).trans (Homeomorph.addLeft K0) with hA
  have eA : ∀ K, A K = K0 + rexp t * (K - K0) := fun K => rfl
  have c1 : ContDiff ℝ 1 fun K => f (K0 + rexp t * (K - K0)) := f1.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine ⟨fun K => ((rexp (t / 2) : ℝ) : ℂ) * f (K0 + rexp t * (K - K0)), contDiff_const.mul c1, HasCompactSupport.mul_left (f2.comp_homeomorph A), ?_, ?_⟩
  · intro K hK
    have k1 : K ∈ closure (A ⁻¹' Function.support f) := closure_mono (fun K hK => right_ne_zero_of_mul hK) hK
    have k2 : A K ∈ tsupport f := (A.continuous.closure_preimage_subset _) k1
    have k3 : K0 < A K := f3 k2
    rw [eA] at k3
    exact sub_pos.1 (pos_of_mul_pos_right (by linarith : 0 < rexp t * (K - K0)) (Real.exp_pos t).le)
  · refine (hV t x).trans ?_
    have h := ae_down f4
    refine ae_up ?_
    filter_upwards [ae_shift h t] with u hu
    have e : K0 + rexp t * (ee K0 u - K0) = ee K0 (u + t) := by unfold ee; rw [Real.exp_add]; ring
    rw [e, hu]

omit hV in
/-- 補題（重）：𝒟 に直交する元は 0 -/
theorem smD_orth {w : H} (h : ∀ x ∈ smD U, (inner w x : ℂ) = 0) : w = 0 := by
  have li : LocallyIntegrable (fun K => (starRingEnd ℂ) (U w K)) (volume.restrict (Ioi K0)) :=
    ((Lp.memℒp (U w)).of_le (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U w)))
      (Eventually.of_forall fun K => (RCLike.norm_conj (U w K)).le) : Memℒp (fun K => (starRingEnd ℂ) (U w K)) 2 _).locallyIntegrable one_le_two
  have z := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioi K0) (μ := volume.restrict (Ioi K0)) (li.locallyIntegrableOn _) fun g g1 g2 g3 => ?_
  · have z' : U w = 0 := by
      refine Lp.ext ?_
      filter_upwards [z, ae_restrict_mem measurableSet_Ioi, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi K0))] with K a b c
      rw [c]
      exact (map_eq_zero (starRingEnd ℂ)).1 (a b)
    exact U.map_eq_zero_iff.1 z'
  · have c1 : ContDiff ℝ 1 fun K => ((g K : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (g1.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
    have c2 : HasCompactSupport fun K => ((g K : ℝ) : ℂ) := g2.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    have c3 : tsupport (fun K => ((g K : ℝ) : ℂ)) ⊆ Ioi K0 := (closure_mono (show Function.support (fun K => ((g K : ℝ) : ℂ)) ⊆ Function.support g from
      fun K hK hz => hK (by show ((g K : ℝ) : ℂ) = 0; rw [hz, Complex.ofReal_zero]))).trans g3
    have m : Memℒp (fun K => ((g K : ℝ) : ℂ)) 2 (volume.restrict (Ioi K0)) := (c1.continuous.memℒp_of_hasCompactSupport c2).restrict _
    have hx : U (U.symm (m.toLp _)) =ᵐ[volume.restrict (Ioi K0)] fun K => ((g K : ℝ) : ℂ) := by rw [U.apply_symm_apply]; exact m.coeFn_toLp
    have o := h _ ⟨_, c1, c2, c3, hx⟩
    rw [← U.inner_map_map, L2.inner_def] at o
    rw [← o]
    refine integral_congr_ae ?_
    filter_upwards [hx] with K a
    rw [a, RCLike.inner_apply, Complex.real_smul, mul_comm]

/-- 定理（重）：コンパクトな台をもつ C¹ 級の ψ の全体は、生成子の芯 -/
theorem dhat_core {x y : H} (h : Gen R.V x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ x' ∈ smD U, ∃ y', Gen R.V x' y' ∧ ‖x' - x‖ < ε ∧ ‖y' - y‖ < ε :=
  core_of_inv (smD U) (fun _ hw => smD_orth U hw) (fun t _ _ hx => smD_inv U hV t hx)
    (fun _ ⟨_, f1, f2, f3, f4⟩ => (smD_gen U hV f1 f2 f3 f4).imp fun _ h => h.1) h hε

end model

/-! ### 定義域の全体 -/

section domain

/-- √(K − K₀)（定義） -/
noncomputable def wK (K0 K : ℝ) : ℝ := √(K - K0)

theorem wK_pos {K0 K : ℝ} (h : K ∈ Ioi K0) : 0 < wK K0 K := Real.sqrt_pos.2 (sub_pos.2 h)

theorem wK_ne {K0 K : ℝ} (h : K ∈ Ioi K0) : ((wK K0 K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (wK_pos h).ne'

theorem wK_cont (K0 : ℝ) : Continuous (wK K0) := Real.continuous_sqrt.comp (continuous_id.sub continuous_const)

theorem wK_sq {K0 K : ℝ} (h : K ∈ Ioi K0) : ((wK K0 K : ℝ) : ℂ) * ((wK K0 K : ℝ) : ℂ) = ((K - K0 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  exact congrArg _ (Real.mul_self_sqrt (sub_pos.2 h).le)

/-- (K − K₀)ψ′ + ½ψ = φ の積分した形（定義）：√(K₂ − K₀)ψ(K₂) − √(K₁ − K₀)ψ(K₁) = ∫_{K₁}^{K₂} φ/√(K − K₀) dK -/
def IntForm (K0 : ℝ) (ψ φ : ℝ → ℂ) : Prop :=
  ∀ K1 ∈ Ioi K0, ∀ K2 ∈ Ioi K0, ((wK K0 K2 : ℝ) : ℂ) * ψ K2 - ((wK K0 K1 : ℝ) : ℂ) * ψ K1 = ∫ K in K1..K2, φ K / ((wK K0 K : ℝ) : ℂ)

/-- 補題（重）：f ↦ ∫_{(a, b]} f/√(K − K₀) dK は、L²((K₀, ∞), dK) の一つの元との内積 -/
theorem int_functional {K0 a : ℝ} (ha : a ∈ Ioi K0) (b : ℝ) : ∃ e : HK K0, ∀ f : HK K0,
    IntegrableOn (fun K => f K / ((wK K0 K : ℝ) : ℂ)) (Ioc a b) volume ∧ ∫ K in Ioc a b, f K / ((wK K0 K : ℝ) : ℂ) = inner e f := by
  have ha' : K0 < a := ha
  have sub : Ioc a b ⊆ Ioi K0 := fun K hK => lt_trans ha' hK.1
  have mr : (volume.restrict (Ioi K0)).restrict (Ioc a b) = (volume : Measure ℝ).restrict (Ioc a b) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 sub]
  have m : Memℒp ((Ioc a b).indicator fun K => (((wK K0 K)⁻¹ : ℝ) : ℂ)) 2 (volume.restrict (Ioi K0)) := by
    have fin : (volume.restrict (Ioi K0)) (Ioc a b) ≠ ⊤ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne
    refine (memℒp_indicator_const 2 measurableSet_Ioc ((wK K0 a)⁻¹ : ℝ) (Or.inr fin)).mono' ?_ (Eventually.of_forall fun K => ?_)
    · exact ((Complex.measurable_ofReal.comp (wK_cont K0).measurable.inv).indicator measurableSet_Ioc).aestronglyMeasurable
    · by_cases hK : K ∈ Ioc a b
      · rw [indicator_of_mem hK, indicator_of_mem hK, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (wK_pos (sub hK))).le]
        exact inv_anti₀ (wK_pos ha) (Real.sqrt_le_sqrt (by linarith [hK.1]))
      · rw [indicator_of_not_mem hK, indicator_of_not_mem hK, norm_zero]
  refine ⟨m.toLp _, fun f => ?_⟩
  have e : (fun K => (inner (m.toLp _ K) (f K) : ℂ)) =ᵐ[volume.restrict (Ioi K0)] (Ioc a b).indicator fun K => f K / ((wK K0 K : ℝ) : ℂ) := by
    filter_upwards [m.coeFn_toLp] with K h
    rw [h]
    by_cases hK : K ∈ Ioc a b
    · rw [indicator_of_mem hK, indicator_of_mem hK, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
    · rw [indicator_of_not_mem hK, indicator_of_not_mem hK, inner_zero_left]
  have i := (L2.integrable_inner (𝕜 := ℂ) (m.toLp _) f).congr e
  rw [integrable_indicator_iff measurableSet_Ioc] at i
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn at i ⊢
    rwa [mr] at i
  · rw [L2.inner_def, integral_congr_ae e, integral_indicator measurableSet_Ioc, mr]

/-- 補題（重）：L² の元の、区間の積分は連続 -/
theorem int_tendsto {K0 K1 K2 : ℝ} (h1 : K1 ∈ Ioi K0) (h2 : K2 ∈ Ioi K0) {f : ℕ → HK K0} {g : HK K0} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => ∫ K in K1..K2, f n K / ((wK K0 K : ℝ) : ℂ)) atTop (𝓝 (∫ K in K1..K2, g K / ((wK K0 K : ℝ) : ℂ))) := by
  obtain ⟨e, he⟩ := int_functional h1 K2
  obtain ⟨e', he'⟩ := int_functional h2 K1
  have a : ∀ f : HK K0, ∫ K in K1..K2, f K / ((wK K0 K : ℝ) : ℂ) = inner e f - inner e' f := fun f => by
    unfold intervalIntegral
    rw [(he f).2, (he' f).2]
  simp only [a]
  exact (tendsto_const_nhds.inner h).sub (tendsto_const_nhds.inner h)

theorem int_ii {K0 K1 K2 : ℝ} (h1 : K1 ∈ Ioi K0) (h2 : K2 ∈ Ioi K0) (g : HK K0) :
    IntervalIntegrable (fun K => g K / ((wK K0 K : ℝ) : ℂ)) volume K1 K2 := by
  obtain ⟨_, he⟩ := int_functional h1 K2
  obtain ⟨_, he'⟩ := int_functional h2 K1
  exact ⟨(he g).1, (he' g).1⟩

theorem uIcc_sub {K0 K1 K2 : ℝ} (h1 : K1 ∈ Ioi K0) (h2 : K2 ∈ Ioi K0) : uIcc K1 K2 ⊆ Ioi K0 :=
  fun _ hK => lt_of_lt_of_le (lt_min h1 h2) hK.1

/-- 補題（中）：ほとんどいたるところ等しい関数の区間の積分 -/
theorem int_congr {K0 K1 K2 : ℝ} (h1 : K1 ∈ Ioi K0) (h2 : K2 ∈ Ioi K0) {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi K0)] g) :
    ∫ K in K1..K2, f K / ((wK K0 K : ℝ) : ℂ) = ∫ K in K1..K2, g K / ((wK K0 K : ℝ) : ℂ) := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 h] with K a hK
  rw [a (uIcc_sub h1 h2 (uIoc_subset_uIcc hK))]

/-- 補題（重）：C¹ 級の ψ では、積分した形は微積分の基本定理 -/
theorem smooth_form {K0 : ℝ} {ψ : ℝ → ℂ} (h : ContDiff ℝ 1 ψ) : IntForm K0 ψ (dil K0 ψ) := by
  intro K1 h1 K2 h2
  have d : ∀ K ∈ uIcc K1 K2, HasDerivAt (fun K => ((wK K0 K : ℝ) : ℂ) * ψ K) (dil K0 ψ K / ((wK K0 K : ℝ) : ℂ)) K := fun K hK => by
    have k := uIcc_sub h1 h2 hK
    have k0 : K - K0 ≠ 0 := (sub_pos.2 k).ne'
    have a : HasDerivAt (wK K0) (1 / (2 * √(K - K0))) K := by
      have := ((hasDerivAt_id' K).sub_const K0).sqrt k0
      exact this
    refine (a.ofReal_comp.mul (h.differentiable le_rfl K).hasDerivAt).congr_deriv ?_
    have w0 := wK_ne k
    rw [eq_div_iff w0]
    unfold dil
    rw [← wK_sq k]
    have e : ((1 / (2 * √(K - K0)) : ℝ) : ℂ) * ((wK K0 K : ℝ) : ℂ) = 1 / 2 := by
      show ((1 / (2 * wK K0 K) : ℝ) : ℂ) * ((wK K0 K : ℝ) : ℂ) = 1 / 2
      push_cast
      field_simp
      ring
    linear_combination ψ K * e
  have c : ContinuousOn (fun K => dil K0 ψ K / ((wK K0 K : ℝ) : ℂ)) (uIcc K1 K2) := by
    have c1 : Continuous (dil K0 ψ) := by
      have := h.continuous_deriv le_rfl
      have := h.continuous
      unfold dil
      fun_prop
    exact c1.continuousOn.div (Complex.continuous_ofReal.comp (wK_cont K0)).continuousOn fun K hK => wK_ne (uIcc_sub h1 h2 hK)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : Rep H} {K0 : ℝ} (U : H ≃ₗᵢ[ℂ] HK K0)
  (hV : ∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0)))
include hV

/-- 定理（重）：生成子の定義域の元は、積分した形をみたす代表をもつ（芯で近似する） -/
theorem gen_form {x y : H} (h : Gen R.V x y) : ∃ ψ : ℝ → ℂ, U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧ IntForm K0 ψ fun K => -(U y K) := by
  have ap : ∀ n : ℕ, ∃ x' y' : H, ∃ ψ : ℝ → ℂ, ContDiff ℝ 1 ψ ∧ U x' =ᵐ[volume.restrict (Ioi K0)] ψ ∧
      (U y' =ᵐ[volume.restrict (Ioi K0)] fun K => -dil K0 ψ K) ∧ ‖x' - x‖ < 1 / ((n : ℝ) + 1) ∧ ‖y' - y‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨x', ⟨ψ, f1, f2, f3, f4⟩, y', g, a, b⟩ := dhat_core U hV h (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨y'', g', e⟩ := smD_gen U hV f1 f2 f3 f4
    rw [g'.unique g] at e
    exact ⟨x', y', ψ, f1, f4, e, a, b⟩
  choose xs ys ψs s1 s2 s3 s4 s5 using ap
  have lim : ∀ {z : ℕ → H} {z0 : H}, (∀ n, ‖z n - z0‖ < 1 / ((n : ℝ) + 1)) → Tendsto (fun n => U (z n)) atTop (𝓝 (U z0)) := fun {z z0} hz => by
    refine (U.continuous.tendsto z0).comp (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hz n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ns, hns, ae⟩ := (tendstoInMeasure_of_tendsto_Lp (lim s4)).exists_seq_tendsto_ae
  have good : ∀ᵐ K ∂(volume.restrict (Ioi K0)), K ∈ Ioi K0 ∧ Tendsto (fun i => ψs (ns i) K) atTop (𝓝 (U x K)) := by
    filter_upwards [ae, ae_all_iff.2 s2, ae_restrict_mem measurableSet_Ioi] with K a b c
    exact ⟨c, a.congr fun i => b (ns i)⟩
  have ne : volume.restrict (Ioi K0) ≠ 0 := by
    intro e
    have := congrArg (fun μ : Measure ℝ => μ univ) e
    simp at this
  haveI : NeBot (MeasureTheory.ae (volume.restrict (Ioi K0))) := ae_neBot.2 ne
  obtain ⟨Ks, k0, k1⟩ := good.exists
  set g : ℝ → ℂ := fun K => -(U y K) with hg
  -- 近似の積分の収束
  have J : ∀ K ∈ Ioi K0, Tendsto (fun i => ∫ q in Ks..K, dil K0 (ψs (ns i)) q / ((wK K0 q : ℝ) : ℂ)) atTop (𝓝 (∫ q in Ks..K, g q / ((wK K0 q : ℝ) : ℂ))) :=
    fun K hK => by
      have a := (int_tendsto k0 hK (lim s5)).comp hns.tendsto_atTop
      have ng : ∀ f : ℝ → ℂ, ∫ q in Ks..K, -(f q) / ((wK K0 q : ℝ) : ℂ) = -∫ q in Ks..K, f q / ((wK K0 q : ℝ) : ℂ) := fun f => by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun q _ => neg_div _ _
      rw [hg, ng]
      refine a.neg.congr fun i => ?_
      show -∫ q in Ks..K, U (ys (ns i)) q / ((wK K0 q : ℝ) : ℂ) = _
      rw [int_congr k0 hK (s3 (ns i)), ng, neg_neg]
  refine ⟨fun K => (((wK K0 Ks : ℝ) : ℂ) * U x Ks + ∫ q in Ks..K, g q / ((wK K0 q : ℝ) : ℂ)) / ((wK K0 K : ℝ) : ℂ), ?_, ?_⟩
  · filter_upwards [good] with K hK
    rw [eq_div_iff (wK_ne hK.1), mul_comm]
    refine tendsto_nhds_unique (hK.2.const_mul ((wK K0 K : ℝ) : ℂ)) (((k1.const_mul ((wK K0 Ks : ℝ) : ℂ)).add (J K hK.1)).congr fun i => ?_)
    rw [← smooth_form (s1 (ns i)) Ks k0 K hK.1]
    ring
  · intro K1 h1 K2 h2
    have i1 : ∀ K ∈ Ioi K0, IntervalIntegrable (fun q => g q / ((wK K0 q : ℝ) : ℂ)) volume Ks K := fun K hK =>
      ((int_ii k0 hK (U y)).neg).congr (Eventually.of_forall fun q => (neg_div _ _).symm)
    beta_reduce
    rw [mul_div_cancel₀ _ (wK_ne h2), mul_div_cancel₀ _ (wK_ne h1), add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (i1 K2 h2) (i1 K1 h1)

/-- 定理（重）：積分した形をみたす L² の元は、生成子の定義域に入る。
    値域(A + 1) = H から同じ y + x をもつ定義域の元 x′ をとると、差 h は (√(K − K₀)h)′ = h/√(K − K₀)、だから h = c√(K − K₀) で、L² なので 0 -/
theorem gen_of_form {x y : H} {ψ : ℝ → ℂ} (hx : U x =ᵐ[volume.restrict (Ioi K0)] ψ) (hf : IntForm K0 ψ fun K => -(U y K)) : Gen R.V x y := by
  obtain ⟨x', y', g, e⟩ := gen_range (cs_V R) (y + x)
  obtain ⟨ψ', hx', hf'⟩ := gen_form U hV g
  have e1 : y' - y = x - x' := by
    rw [sub_eq_sub_iff_add_eq_add, e, add_comm]
  set z := U (x - x') with hz
  have z1 : z =ᵐ[volume.restrict (Ioi K0)] fun K => ψ K - ψ' K := by
    rw [hz, map_sub]
    filter_upwards [Lp.coeFn_sub (U x) (U x'), hx, hx'] with K a b c
    rw [a, Pi.sub_apply, b, c]
  have z2 : z =ᵐ[volume.restrict (Ioi K0)] fun K => -(U y K) - -(U y' K) := by
    rw [hz, ← e1, map_sub]
    filter_upwards [Lp.coeFn_sub (U y') (U y)] with K a
    rw [a, Pi.sub_apply]
    ring
  set m : ℝ → ℂ := fun K => ((wK K0 K : ℝ) : ℂ) * (ψ K - ψ' K) with hm
  -- m は m′ = m/(K − K₀) の積分した形をみたす
  have m1 : ∀ K1 ∈ Ioi K0, ∀ K2 ∈ Ioi K0, m K2 - m K1 = ∫ K in K1..K2, z K / ((wK K0 K : ℝ) : ℂ) := fun K1 h1 K2 h2 => by
    have i : ∀ u : H, IntervalIntegrable (fun q => -(U u q) / ((wK K0 q : ℝ) : ℂ)) volume K1 K2 := fun u =>
      ((int_ii h1 h2 (U u)).neg).congr (Eventually.of_forall fun q => (neg_div _ _).symm)
    rw [int_congr h1 h2 z2]
    have s : ∫ K in K1..K2, (-(U y K) - -(U y' K)) / ((wK K0 K : ℝ) : ℂ)
        = (∫ K in K1..K2, -(U y K) / ((wK K0 K : ℝ) : ℂ)) - ∫ K in K1..K2, -(U y' K) / ((wK K0 K : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_sub (i y) (i y')]
      exact intervalIntegral.integral_congr fun q _ => sub_div _ _ _
    rw [s]
    have a := hf K1 h1 K2 h2
    have b := hf' K1 h1 K2 h2
    beta_reduce at a b
    rw [← a, ← b, hm]
    ring
  have m2 : ∀ K1 ∈ Ioi K0, ∀ K2 ∈ Ioi K0, m K2 - m K1 = ∫ K in K1..K2, m K / ((K - K0 : ℝ) : ℂ) := fun K1 h1 K2 h2 => by
    rw [m1 K1 h1 K2 h2, int_congr h1 h2 z1]
    refine intervalIntegral.integral_congr fun q hq => ?_
    have k := uIcc_sub h1 h2 hq
    have w0 := wK_ne k
    show (ψ q - ψ' q) / ((wK K0 q : ℝ) : ℂ) = ((wK K0 q : ℝ) : ℂ) * (ψ q - ψ' q) / ((q - K0 : ℝ) : ℂ)
    rw [← wK_sq k, mul_div_mul_left _ _ w0]
  have mc : ∀ K ∈ Ioi K0, ContinuousAt m K := fun K hK => by
    have hK' : K0 < K := hK
    have a : (K0 + K) / 2 ∈ Ioi K0 := by show K0 < (K0 + K) / 2; linarith
    have b : K + 1 ∈ Ioi K0 := by show K0 < K + 1; linarith
    have c := intervalIntegral.continuousOn_primitive_interval' (int_ii a b z) left_mem_uIcc
    have nb : uIcc ((K0 + K) / 2) (K + 1) ∈ 𝓝 K := by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith)
    refine (continuousAt_const (y := m ((K0 + K) / 2)) |>.add (c.continuousAt nb)).congr ?_
    filter_upwards [Ioi_mem_nhds hK'] with t ht
    rw [← m1 _ a t ht]
    ring
  have kc : ∀ K : ℝ, K ∈ Ioi K0 → ((K - K0 : ℝ) : ℂ) ≠ 0 := fun K hK => Complex.ofReal_ne_zero.2 (sub_pos.2 (mem_Ioi.1 hK)).ne'
  have fc : ∀ K ∈ Ioi K0, ContinuousAt (fun K => m K / ((K - K0 : ℝ) : ℂ)) K := fun K hK =>
    (mc K hK).div (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt (kc K hK)
  have md : ∀ K ∈ Ioi K0, HasDerivAt m (m K / ((K - K0 : ℝ) : ℂ)) K := fun K hK => by
    have hK' : K0 < K := hK
    have a : (K0 + K) / 2 ∈ Ioi K0 := by show K0 < (K0 + K) / 2; linarith
    have ii : IntervalIntegrable (fun K => m K / ((K - K0 : ℝ) : ℂ)) volume ((K0 + K) / 2) K :=
      ContinuousOn.intervalIntegrable fun q hq => (fc q (uIcc_sub a hK hq)).continuousWithinAt
    have d := intervalIntegral.integral_hasDerivAt_right ii (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi fc K hK) (fc K hK)
    refine (d.const_add (m ((K0 + K) / 2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hK'] with t ht
    rw [← m2 _ a t ht]
    ring
  -- m/(K − K₀) は定数
  have nd : ∀ K ∈ Ioi K0, HasDerivAt (fun K => m K / ((K - K0 : ℝ) : ℂ)) 0 K := fun K hK => by
    have d2 : HasDerivAt (fun K : ℝ => ((K - K0 : ℝ) : ℂ)) ((1 : ℝ) : ℂ) K := ((hasDerivAt_id' K).sub_const K0).ofReal_comp
    refine ((md K hK).div d2 (kc K hK)).congr_deriv ?_
    rw [div_mul_cancel₀ _ (kc K hK), Complex.ofReal_one, mul_one, sub_self, zero_div]
  have const : ∀ K1 ∈ Ioi K0, ∀ K2, K1 ≤ K2 → m K2 / ((K2 - K0 : ℝ) : ℂ) = m K1 / ((K1 - K0 : ℝ) : ℂ) := fun K1 h1 K2 h12 => by
    have s : ∀ K ∈ Icc K1 K2, K ∈ Ioi K0 := fun K hK => lt_of_lt_of_le (mem_Ioi.1 h1) hK.1
    exact constant_of_has_deriv_right_zero (fun K hK => (nd K (s K hK)).continuousAt.continuousWithinAt)
      (fun K hK => (nd K (s K (Ico_subset_Icc_self hK))).hasDerivWithinAt) K2 (right_mem_Icc.2 h12)
  have k1 : K0 + 1 ∈ Ioi K0 := by show K0 < K0 + 1; linarith
  set c := m (K0 + 1) / ((K0 + 1 - K0 : ℝ) : ℂ) with hc
  have all : ∀ K ∈ Ioi K0, ψ K - ψ' K = c * ((wK K0 K : ℝ) : ℂ) := fun K hK => by
    have a : m K / ((K - K0 : ℝ) : ℂ) = c := by
      rcases le_total K (K0 + 1) with h | h
      · exact (const K hK _ h).symm
      · exact const _ k1 K h
    rw [div_eq_iff (kc K hK), ← wK_sq hK] at a
    refine mul_left_cancel₀ (wK_ne hK) ?_
    rw [show ((wK K0 K : ℝ) : ℂ) * (ψ K - ψ' K) = m K from rfl, a]
    ring
  -- L² なので c = 0
  have c0 : c = 0 := by
    by_contra hn
    have i : IntegrableOn (fun K => ‖z K‖ ^ 2) (Ioi (K0 + 1)) volume :=
      ((memℒp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memℒp z)).mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by linarith)) le_rfl)
    have j : IntegrableOn (fun _ : ℝ => ‖c‖ ^ 2) (Ioi (K0 + 1)) volume := by
      refine Integrable.mono' i aestronglyMeasurable_const ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 z1] with K a hK
      have hK1 : K0 + 1 < K := hK
      have hK0 : K ∈ Ioi K0 := by show K0 < K; linarith
      rw [a hK0, all K hK0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wK_pos hK0).le, Real.norm_of_nonneg (sq_nonneg _)]
      have w1 : 1 ≤ wK K0 K := Real.one_le_sqrt.2 (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) w1) 2
    rcases integrableOn_const.1 j with h | h
    · exact hn (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
    · rw [Real.volume_Ioi] at h
      exact lt_irrefl _ h
  have xx : x - x' = 0 := by
    refine U.map_eq_zero_iff.1 (Lp.ext ?_)
    filter_upwards [z1, ae_restrict_mem measurableSet_Ioi, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi K0))] with K a b d
    rw [d, a, all K b, c0, zero_mul]
    rfl
  have xe : x = x' := sub_eq_zero.1 xx
  have ye : y = y' := by
    rw [xx] at e1
    exact (sub_eq_zero.1 e1).symm
  rw [xe, ye]
  exact g

/-- 定理（重）：D̂ の定義域の全体と、その値 -/
theorem dhat_domain (hb : ℝ) (x : H) :
    (x ∈ (dhat R hb).domain ↔ ∃ ψ φ : ℝ → ℂ, U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧ Memℒp φ 2 (volume.restrict (Ioi K0)) ∧ IntForm K0 ψ φ) ∧
    ∀ (m : x ∈ (dhat R hb).domain) (ψ φ : ℝ → ℂ), U x =ᵐ[volume.restrict (Ioi K0)] ψ → Memℒp φ 2 (volume.restrict (Ioi K0)) → IntForm K0 ψ φ →
      U (dhat R hb ⟨x, m⟩) =ᵐ[volume.restrict (Ioi K0)] fun K => Complex.I * hb * φ K := by
  have back : ∀ ψ φ : ℝ → ℂ, U x =ᵐ[volume.restrict (Ioi K0)] ψ → Memℒp φ 2 (volume.restrict (Ioi K0)) → IntForm K0 ψ φ →
      ∃ y, Gen R.V x y ∧ U y =ᵐ[volume.restrict (Ioi K0)] fun K => -φ K := fun ψ φ h1 h2 h3 => by
    have a : U (U.symm (h2.neg.toLp _)) =ᵐ[volume.restrict (Ioi K0)] fun K => -φ K := by
      rw [U.apply_symm_apply]
      exact h2.neg.coeFn_toLp
    refine ⟨_, gen_of_form U hV h1 fun K1 k1 K2 k2 => ?_, a⟩
    rw [h3 K1 k1 K2 k2]
    refine int_congr k1 k2 ?_
    filter_upwards [a] with K h
    rw [h, neg_neg]
  refine ⟨⟨fun ⟨y, h⟩ => ?_, fun ⟨ψ, φ, h1, h2, h3⟩ => ?_⟩, fun m ψ φ h1 h2 h3 => ?_⟩
  · obtain ⟨ψ, h1, h2⟩ := gen_form U hV h
    exact ⟨ψ, _, h1, (Lp.memℒp (U y)).neg, h2⟩
  · obtain ⟨y, h, -⟩ := back ψ φ h1 h2 h3
    exact genP_mem h
  · obtain ⟨y, h, e⟩ := back ψ φ h1 h2 h3
    rw [dhat_eq R h, LinearIsometryEquiv.map_smul]
    filter_upwards [Lp.coeFn_smul (-(Complex.I * (hb : ℂ))) (U y), e] with K a b
    rw [a, Pi.smul_apply, b, smul_eq_mul]
    ring

end domain

/-- 見出し VI.6（組立て定理・重）：(P1)〜(P3) をみたす 0 でない表現の、L²((K₀, ∞), dK) の上の D̂。一つのユニタリ U のもとで
    (1) T(t) は e^{−t(K − K₀)} の掛け算、V(w)ψ(K) = e^{w/2}ψ(K₀ + e^w(K − K₀))
    (2) コンパクトな台をもつ (K₀, ∞) の上の C¹ 級の ψ の全体は D̂ の定義域に入り、D̂ψ = iħ((K − K₀)ψ′ + ½ψ)
    (3) その全体は D̂ の芯：定義域のどの元も、D̂ の値ごと、いくらでも近く近似できる（グラフのノルムで稠密。
        ħ ≠ 0 では D̂ は自己共役で閉なので、この全体への制限の閉包が D̂）
    (4) D̂ の定義域の全体：ψ が入る ⇔ φ ∈ L² があって、すべての K₁, K₂ > K₀ で
        √(K₂ − K₀)ψ(K₂) − √(K₁ − K₀)ψ(K₁) = ∫_{K₁}^{K₂} φ/√(K − K₀) dK（適当な代表 ψ について）。そのとき D̂ψ = iħφ -/
theorem vi6_dhat_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {R : Rep H}
    (ir : Irred R) (K0 : ℝ) : ∃ U : H ≃ₗᵢ[ℂ] HK K0,
      ((∀ t, 0 ≤ t → ∀ x, U (R.T t x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (-(t * (K - K0))) : ℝ) : ℂ) * U x K)
        ∧ ∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0)))
      ∧ (∀ (hb : ℝ) (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi K0 →
          ∃ (x : H) (m : x ∈ (dhat R hb).domain), U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧
            U (dhat R hb ⟨x, m⟩) =ᵐ[volume.restrict (Ioi K0)] fun K => Complex.I * hb * (((K - K0 : ℝ) : ℂ) * deriv ψ K + 1 / 2 * ψ K))
      ∧ (∀ (hb : ℝ) (x : (dhat R hb).domain) (ε : ℝ), 0 < ε → ∃ (x' : (dhat R hb).domain) (ψ : ℝ → ℂ), ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
          tsupport ψ ⊆ Ioi K0 ∧ U x' =ᵐ[volume.restrict (Ioi K0)] ψ ∧ ‖(x' : H) - x‖ < ε ∧ ‖dhat R hb x' - dhat R hb x‖ < ε)
      ∧ ∀ (hb : ℝ) (x : H),
          (x ∈ (dhat R hb).domain ↔ ∃ ψ φ : ℝ → ℂ, U x =ᵐ[volume.restrict (Ioi K0)] ψ ∧ Memℒp φ 2 (volume.restrict (Ioi K0)) ∧ IntForm K0 ψ φ) ∧
          ∀ (m : x ∈ (dhat R hb).domain) (ψ φ : ℝ → ℂ), U x =ᵐ[volume.restrict (Ioi K0)] ψ → Memℒp φ 2 (volume.restrict (Ioi K0)) →
            IntForm K0 ψ φ → U (dhat R hb ⟨x, m⟩) =ᵐ[volume.restrict (Ioi K0)] fun K => Complex.I * hb * φ K := by
  obtain ⟨U, a1, a2, -, -, a5⟩ := phys_model_dhat ir K0
  refine ⟨U, ⟨a1, a2⟩, a5, fun hb x ε hε => ?_, fun hb x => dhat_domain U a2 hb x⟩
  obtain ⟨y, hy⟩ := x.2
  have hp : 0 < |hb| + 1 := by positivity
  obtain ⟨x', ⟨ψ, f1, f2, f3, f4⟩, y', g, e1, e2⟩ := dhat_core U a2 hy (div_pos hε hp)
  refine ⟨⟨x', genP_mem g⟩, ψ, f1, f2, f3, f4, e1.trans_le (div_le_self hε.le (by linarith [abs_nonneg hb])), ?_⟩
  have d1 : dhat R hb ⟨x', genP_mem g⟩ = (-(Complex.I * hb)) • y' := dhat_eq R g _
  have d2 : dhat R hb x = (-(Complex.I * hb)) • y := dhat_eq R hy x.2
  rw [d1, d2, ← smul_sub, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have q : |hb| * ‖y' - y‖ ≤ |hb| * (ε / (|hb| + 1)) := mul_le_mul_of_nonneg_left e2.le (abs_nonneg _)
  refine q.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ hp]
  nlinarith

/-- 仮定をみたす例 -/
theorem vi6_dhat_core_nonempty : hyp% vi6_dhat_core :=
  ⟨L2R, inferInstance, inferInstance, inferInstance, inferInstance, S, S_irred, 0, trivial⟩

end CFT.PhysInner
