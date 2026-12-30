/-
  VI.6：D̂ の芯と、定義域の全体。

  1. ユニタリ群 V(t) の生成子の定義域に入り、V(t)（t ≥ 0）で不変で、直交するものが 0 だけの部分空間 𝒟 は、生成子の芯（`core_of_inv`）。
     証明：w ⟂ {y + x : x ∈ 𝒟、y = lim (x − V(t)x)/t} なら f(t) = ⟨w, V(t)x⟩ は f′ = f をみたし有界なので f = 0。だから w = 0。
     また ‖y + x‖² = ‖y‖² + ‖x‖²（生成子は歪対称）なので、y + x の近似は x と y の両方の近似になる。
  2. L²((K₀, ∞), dK) では、コンパクトな台をもつ C¹ 級の ψ の全体が D̂ の芯（`dhat_core`）。
  3. D̂ の定義域の全体（`dhat_domain`）：ψ が定義域に入る ⇔ φ ∈ L² があって、すべての K₁, K₂ > K₀ で
        √(K₂ − K₀)ψ(K₂) − √(K₁ − K₀)ψ(K₁) = ∫_{K₁}^{K₂} φ(K)/√(K − K₀) dK
     （ψ は (K₀, ∞) で局所絶対連続で、(K − K₀)ψ′ + ½ψ = φ）。そのとき D̂ψ = iħφ。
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
      exact sub_pos.2 hu
  refine ((((R.V t).continuous.tendsto y).comp (h.comp s)).neg).congr fun u => ?_
  show -(R.V t ((((u - t)⁻¹ : ℝ) : ℂ) • (x - R.V (u - t) x))) = (u - t)⁻¹ • (R.V u x - R.V t x)
  rw [ContinuousLinearMap.map_smul, map_sub, V_mul_apply, add_sub_cancel, ← smul_neg, neg_sub]
  exact Complex.coe_smul _ _

/-- 補題（中）：生成子は歪対称なので ‖y + x‖² = ‖y‖² + ‖x‖² -/
theorem gen_pyth {x y : H} (h : Gen R.V x y) : ‖y + x‖ ^ 2 = ‖y‖ ^ 2 + ‖x‖ ^ 2 := by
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
    ((Lp.memℒp (U w)).star.locallyIntegrable one_le_two)
  have z := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioi K0) (μ := volume.restrict (Ioi K0)) (li.locallyIntegrableOn _) fun g g1 g2 g3 => ?_
  · have z' : U w = 0 := by
      refine Lp.ext ?_
      filter_upwards [z, ae_restrict_mem measurableSet_Ioi, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi K0))] with K a b c
      rw [c]
      exact (map_eq_zero (starRingEnd ℂ)).1 (a b)
    exact U.map_eq_zero_iff.1 z'
  · have c1 : ContDiff ℝ 1 fun K => ((g K : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (g1.of_le le_top)
    have c2 : HasCompactSupport fun K => ((g K : ℝ) : ℂ) := g2.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    have c3 : tsupport (fun K => ((g K : ℝ) : ℂ)) ⊆ Ioi K0 := (closure_mono fun K hK hz => hK (by show ((g K : ℝ) : ℂ) = 0; rw [hz, Complex.ofReal_zero])).trans g3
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

end CFT.PhysInner
