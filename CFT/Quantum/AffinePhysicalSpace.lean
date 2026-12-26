/-
  VI.6 の段 7b：K の値で書いた物理的な状態の空間 L²((K₀, ∞), dK) と k̂、および L²(ℝ, du) の上の D̂。

  * `physU`：f(u) = e^{u/2}ψ(K₀ + e^u) は L²((K₀, ∞), dK) から L²(ℝ, du) へのユニタリ。
  * `phys_model`：(P1)〜(P3) をみたす 0 でない表現は、L²((K₀, ∞), dK) の上の
    T(t)ψ(K) = e^{−t(K − K₀)}ψ(K)、V(w)ψ(K) = e^{w/2}ψ(K₀ + e^w(K − K₀)) とユニタリ同値。
    k̂ は（定義域も込めて）K − K₀ の掛け算になる。内積は ∫ conj f·g dK。
  * `S_gen_iff`：S の k̂ は、定義域も込めて k = e^u の掛け算。
  * `S_gen_V`：コンパクト台の C¹ 級の f について S の V の生成子は −f′（D̂f = iħf′ は `AffineHeadline` の `S_dhat`）。`lc_deriv`：f′ は kψ′ + ½ψ に当たる。
-/
import CFT.Quantum.AffineGenerators
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Real Filter Topology

namespace CFT.PhysInner

/-! ### 座標 K = K₀ + e^u -/

/-- K = K₀ + e^u（定義） -/
noncomputable def ee (K0 u : ℝ) : ℝ := K0 + rexp u

theorem ee_mem (K0 u : ℝ) : ee K0 u ∈ Ioi K0 := lt_add_of_pos_right _ (Real.exp_pos u)

theorem ee_log (K0 u : ℝ) : Real.log (ee K0 u - K0) = u := by
  unfold ee
  rw [add_sub_cancel_left, Real.log_exp]

theorem log_ee {K0 K : ℝ} (h : K ∈ Ioi K0) : ee K0 (Real.log (K - K0)) = K := by
  unfold ee
  rw [Real.exp_log (sub_pos.mpr h)]
  ring

theorem ee_deriv (K0 u : ℝ) : HasDerivAt (ee K0) (rexp u) u := (Real.hasDerivAt_exp u).const_add K0

theorem ee_inj (K0 : ℝ) : Function.Injective (ee K0) := fun a b h => Real.exp_injective (add_left_cancel h)

theorem ee_cont (K0 : ℝ) : Continuous (ee K0) := continuous_const.add Real.continuous_exp

theorem ee_image (K0 : ℝ) : ee K0 '' univ = Ioi K0 := by
  ext K
  constructor
  · rintro ⟨u, -, rfl⟩
    exact ee_mem K0 u
  · intro h
    exact ⟨_, mem_univ _, log_ee h⟩

theorem ae_down {K0 : ℝ} {p : ℝ → Prop} (h : ∀ᵐ K ∂(volume.restrict (Ioi K0)), p K) : ∀ᵐ u : ℝ, p (ee K0 u) := by
  have h' := (ae_restrict_iff' measurableSet_Ioi).mp h
  rw [ae_iff] at h' ⊢
  have d : DifferentiableOn ℝ (fun K => Real.log (K - K0)) {K | ¬(K ∈ Ioi K0 → p K)} := fun K hK => by
    have k : K ∈ Ioi K0 := by
      by_contra n
      exact hK fun m => absurd m n
    exact ((differentiableAt_id.sub_const K0).log (sub_pos.mpr k).ne').differentiableWithinAt
  refine measure_mono_null (fun u hu => ?_) (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) d h')
  exact ⟨ee K0 u, fun k => hu (k (ee_mem K0 u)), ee_log K0 u⟩

theorem ae_up {K0 : ℝ} {p : ℝ → Prop} (h : ∀ᵐ u : ℝ, p (ee K0 u)) : ∀ᵐ K ∂(volume.restrict (Ioi K0)), p K := by
  refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
  rw [ae_iff] at h ⊢
  have d : DifferentiableOn ℝ (ee K0) {u | ¬p (ee K0 u)} := fun u _ => (ee_deriv K0 u).differentiableAt.differentiableWithinAt
  refine measure_mono_null (fun K hK => ?_) (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) d h)
  have k : K ∈ Ioi K0 := by
    by_contra n
    exact hK fun m => absurd m n
  refine ⟨Real.log (K - K0), fun q => hK fun _ => ?_, log_ee k⟩
  rw [log_ee k] at q
  exact q

/-- L²((K₀, ∞), dK)（定義）。K₀ = 8c²ℓ で `CFT.Phys.Hphys c l` -/
abbrev HK (K0 : ℝ) : Type := Lp ℂ 2 (volume.restrict (Ioi K0))

theorem norm_sq_gen {μ : Measure ℝ} (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  have h : (inner f f : ℂ) = (‖f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K f
  rw [L2.inner_def] at h
  have e : ∫ u, (inner (f u) (f u) : ℂ) ∂μ = ((∫ u, ‖f u‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (f := fun u => ‖f u‖ ^ 2) (μ := μ))
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show (inner (f u) (f u) : ℂ) = ((‖f u‖ ^ 2 : ℝ) : ℂ)
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [e] at h
  exact_mod_cast h.symm

/-- f(u) = e^{u/2}ψ(K₀ + e^u)（定義） -/
noncomputable def lK (K0 : ℝ) (ψ : ℝ → ℂ) (u : ℝ) : ℂ := ((rexp (u / 2) : ℝ) : ℂ) * ψ (ee K0 u)

theorem exp_half (u : ℝ) : rexp (u / 2) * rexp (u / 2) = rexp u := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem lK_sq (K0 : ℝ) (ψ : ℝ → ℂ) (u : ℝ) : ‖lK K0 ψ u‖ ^ 2 = |rexp u| • ‖ψ (ee K0 u)‖ ^ 2 := by
  unfold lK
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, abs_of_pos (Real.exp_pos u), smul_eq_mul, sq, exp_half]

theorem lK_int (K0 : ℝ) (ψ : ℝ → ℂ) :
    IntegrableOn (fun K => ‖ψ K‖ ^ 2) (Ioi K0) ↔ Integrable fun u => ‖lK K0 ψ u‖ ^ 2 := by
  rw [← ee_image K0, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (ee_deriv K0 u).hasDerivWithinAt) (ee_inj K0).injOn, integrableOn_univ]
  simp only [lK_sq]

theorem lK_integral (K0 : ℝ) (ψ : ℝ → ℂ) : ∫ K in Ioi K0, ‖ψ K‖ ^ 2 = ∫ u, ‖lK K0 ψ u‖ ^ 2 := by
  rw [← ee_image K0, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (ee_deriv K0 u).hasDerivWithinAt) (ee_inj K0).injOn, Measure.restrict_univ]
  simp only [lK_sq]

theorem lK_mem {K0 : ℝ} (ψ : HK K0) : Memℒp (lK K0 ψ) 2 volume := by
  have m : Measurable (lK K0 ψ) := (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_id.div_const 2))).mul
    ((Lp.stronglyMeasurable ψ).measurable.comp (ee_cont K0).measurable)
  refine (memℒp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr ((lK_int K0 ψ).mp ?_)
  exact (memℒp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memℒp ψ)

/-- L²((K₀, ∞), dK) → L²(ℝ, du)（定義） -/
noncomputable def physL (K0 : ℝ) : HK K0 →ₗᵢ[ℂ] L2R where
  toFun := fun ψ => (lK_mem ψ).toLp _
  map_add' := fun ψ χ => by
    refine Lp.ext ?_
    filter_upwards [(lK_mem (ψ + χ)).coeFn_toLp, (lK_mem ψ).coeFn_toLp, (lK_mem χ).coeFn_toLp,
      Lp.coeFn_add ((lK_mem ψ).toLp _) ((lK_mem χ).toLp _), ae_down (Lp.coeFn_add ψ χ)] with u h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3]
    unfold lK
    rw [h5, Pi.add_apply, mul_add]
  map_smul' := fun c ψ => by
    refine Lp.ext ?_
    filter_upwards [(lK_mem (c • ψ)).coeFn_toLp, (lK_mem ψ).coeFn_toLp,
      Lp.coeFn_smul c ((lK_mem ψ).toLp _), ae_down (Lp.coeFn_smul c ψ)] with u h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2]
    unfold lK
    rw [h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' := fun ψ => by
    have e : ‖((lK_mem ψ).toLp _ : L2R)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sq_gen, norm_sq_gen, lK_integral]
      refine integral_congr_ae ?_
      filter_upwards [(lK_mem ψ).coeFn_toLp] with u h
      rw [h]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e

theorem physL_coe {K0 : ℝ} (ψ : HK K0) : physL K0 ψ =ᵐ[volume] fun u => ((rexp (u / 2) : ℝ) : ℂ) * ψ (ee K0 u) := (lK_mem ψ).coeFn_toLp

theorem physL_surj (K0 : ℝ) : Function.Surjective (physL K0) := fun f => by
  set q : ℝ → ℂ := fun K => ((rexp (-(Real.log (K - K0) / 2)) : ℝ) : ℂ) * f (Real.log (K - K0))
  have lm : Measurable fun K : ℝ => Real.log (K - K0) := Real.measurable_log.comp (measurable_id.sub_const K0)
  have qm : Measurable q := (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (lm.div_const 2).neg)).mul
    ((Lp.stronglyMeasurable f).measurable.comp lm)
  have lq : ∀ u, lK K0 q u = f u := fun u => by
    show ((rexp (u / 2) : ℝ) : ℂ) * (((rexp (-(Real.log (ee K0 u - K0) / 2)) : ℝ) : ℂ) * f (Real.log (ee K0 u - K0))) = f u
    rw [ee_log, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  have qM : Memℒp q 2 (volume.restrict (Ioi K0)) := by
    refine (memℒp_two_iff_integrable_sq_norm qm.aestronglyMeasurable).mpr ((lK_int K0 q).mpr ?_)
    simp only [lq]
    exact (memℒp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memℒp f)
  refine ⟨qM.toLp q, Lp.ext ?_⟩
  filter_upwards [physL_coe (qM.toLp q), ae_down qM.coeFn_toLp] with u h1 h2
  rw [h1, h2]
  exact lq u

/-- 種類：定理（ユニタリ）。L²((K₀, ∞), dK) ≅ L²(ℝ, du)（定義） -/
noncomputable def physU (K0 : ℝ) : HK K0 ≃ₗᵢ[ℂ] L2R := LinearIsometryEquiv.ofSurjective (physL K0) (physL_surj K0)

theorem physU_coe {K0 : ℝ} (ψ : HK K0) : physU K0 ψ =ᵐ[volume] fun u => ((rexp (u / 2) : ℝ) : ℂ) * ψ (ee K0 u) := physL_coe ψ

/-! ### S の生成子 -/

/-- (1 − e^{−tk})/(tk)、k = e^u（定義） -/
noncomputable def dq (t : ℝ) : Sym :=
  ⟨fun u => (((1 - rexp (-(|t| * rexp u))) / (|t| * rexp u) : ℝ) : ℂ), by
    constructor
    · rcases eq_or_ne t 0 with rfl | ht
      · simp only [abs_zero, zero_mul, div_zero]
        exact continuous_const
      · have c : Continuous fun u => |t| * rexp u := continuous_const.mul Real.continuous_exp
        exact Complex.continuous_ofReal.comp ((continuous_const.sub (Real.continuous_exp.comp c.neg)).div c fun u =>
          (mul_pos (abs_pos.mpr ht) (Real.exp_pos u)).ne')
    · intro u
      have x0 : 0 ≤ |t| * rexp u := mul_nonneg (abs_nonneg t) (Real.exp_pos u).le
      have a : rexp (-(|t| * rexp u)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr x0)
      have b := Real.add_one_le_exp (-(|t| * rexp u))
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) x0)]
      exact div_le_one_of_le₀ (by linarith) x0⟩

/-- kf ∈ L² なら (f − T(t)f)/t → kf（t → 0+） -/
theorem S_generator {f g : L2R} (h : g =ᵐ[volume] fun u => ((rexp u : ℝ) : ℂ) * f u) : Gen S.T f g := by
  have l : Tendsto (fun t => mulL (dq t) g) (𝓝[>] 0) (𝓝 g) := by
    refine mulL_lim (n := fun _ => 1) (fun u => by rw [norm_one]) (Eventually.of_forall fun u => (one_mul _).symm) fun u => ?_
    have d : HasDerivAt (fun x : ℝ => -rexp (-x)) 1 0 := by
      have k := ((hasDerivAt_neg (0 : ℝ)).exp).neg
      simpa using k
    have q := d.tendsto_slope_zero_right
    have m : Tendsto (fun t : ℝ => t * rexp u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have c : Tendsto (fun t : ℝ => t * rexp u) (𝓝 0) (𝓝 (0 * rexp u)) := (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at c
        exact c.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos ht (Real.exp_pos u)
    have r := (Complex.continuous_ofReal.tendsto 1).comp (q.comp m)
    rw [Complex.ofReal_one] at r
    refine r.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show (((t * rexp u)⁻¹ • (-rexp (-(0 + t * rexp u)) - -rexp (-0)) : ℝ) : ℂ) = (((1 - rexp (-(|t| * rexp u))) / (|t| * rexp u) : ℝ) : ℂ)
    rw [abs_of_pos (show (0 : ℝ) < t from ht), zero_add, neg_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
    congr 2
    ring
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have t0 : (0 : ℝ) < t := ht
  refine Lp.ext ?_
  filter_upwards [mulL_coe (dq t) g, h, Lp.coeFn_smul ((t⁻¹ : ℝ) : ℂ) (f - S.T t f), Lp.coeFn_sub f (S.T t f), S_T t t0.le f] with u h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, h4, Pi.sub_apply, h5]
  show (((1 - rexp (-(|t| * rexp u))) / (|t| * rexp u) : ℝ) : ℂ) * (((rexp u : ℝ) : ℂ) * f u) = _
  have e0 : ((rexp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  have c0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t0.ne'
  rw [abs_of_pos t0, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp
  ring

/-- ke^{−k}、k = e^u（定義） -/
noncomputable def ke : Sym :=
  ⟨fun u => ((rexp u * rexp (-rexp u) : ℝ) : ℂ), by
    constructor
    · exact Complex.continuous_ofReal.comp (Real.continuous_exp.mul (Real.continuous_exp.comp Real.continuous_exp.neg))
    · intro u
      have e := Real.exp_pos u
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos e (Real.exp_pos _)).le, Real.exp_neg, ← div_eq_mul_inv]
      refine div_le_one_of_le₀ ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (rexp u)]⟩

/-- 種類：定理。S の k̂ は、定義域も込めて k = e^u の掛け算 -/
theorem S_gen_iff {f g : L2R} : Gen S.T f g ↔ g =ᵐ[volume] fun u => ((rexp u : ℝ) : ℂ) * f u := by
  refine ⟨fun h => ?_, S_generator⟩
  have a : Gen S.T (S.T 1 f) (S.T 1 g) := gen_inv (cs_T S) h zero_le_one
  have b : Gen S.T (S.T 1 f) (mulL ke f) := by
    refine S_generator ?_
    filter_upwards [mulL_coe ke f, S_T 1 zero_le_one f] with u h1 h2
    rw [h1, h2, one_mul, ← mul_assoc, ← Complex.ofReal_mul]
    rfl
  have c := a.unique b
  filter_upwards [S_T 1 zero_le_one g, mulL_coe ke f, (Lp.ext_iff.mp c)] with u h1 h2 h3
  rw [h1, h2, one_mul] at h3
  have e0 : ((rexp (-rexp u) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine mul_left_cancel₀ e0 (h3.trans ?_)
  show ((rexp u * rexp (-rexp u) : ℝ) : ℂ) * f u = _
  rw [Complex.ofReal_mul]
  ring

/-- (e^{u/2}ψ(K₀ + e^u))′ = e^{u/2}(kψ′ + ½ψ)、k = e^u -/
theorem lc_deriv {K0 : ℝ} {ψ : ℝ → ℂ} {ψ' : ℂ} {u : ℝ} (h : HasDerivAt ψ ψ' (ee K0 u)) :
    HasDerivAt (lK K0 ψ) (((rexp (u / 2) : ℝ) : ℂ) * (((rexp u : ℝ) : ℂ) * ψ' + 1 / 2 * ψ (ee K0 u))) u := by
  have a : HasDerivAt (fun u : ℝ => ((rexp (u / 2) : ℝ) : ℂ)) ((rexp (u / 2) * (1 / 2) : ℝ) : ℂ) u :=
    (((hasDerivAt_id u).div_const 2).exp).ofReal_comp
  have b : HasDerivAt (fun u => ψ (ee K0 u)) (rexp u • ψ') u := h.scomp u (ee_deriv K0 u)
  refine (a.mul b).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- 種類：定理。コンパクト台の C¹ 級の f について、S の V(w) の生成子は −f′、つまり D̂f = iħf′ -/
theorem S_gen_V {f : ℝ → ℂ} (h1 : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {F G : L2R} (hF : F =ᵐ[volume] f)
    (hG : G =ᵐ[volume] deriv f) : Gen S.V F (-G) := by
  have df : Differentiable ℝ f := h1.differentiable le_rfl
  have dc : Continuous (deriv f) := h1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous dc
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨M, hM⟩ := (IsCompact.isBounded hs).subset_closedBall (0 : ℝ)
  have out : ∀ u, M < |u| → f u = 0 := fun u hu => by
    refine image_eq_zero_of_nmem_tsupport fun m => ?_
    have := hM m
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  have dout : ∀ u, M < |u| → deriv f u = 0 := fun u hu => by
    by_contra n
    have := hM (support_deriv_subset (Function.mem_support.mpr n))
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  have mv : ∀ u t : ℝ, ‖f (u + t) - f u‖ ≤ C * |t| := fun u t => by
    have k := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := univ) (fun x _ => df x) (fun x _ => hC x) convex_univ
      (mem_univ u) (mem_univ (u + t))
    rwa [add_sub_cancel_left, Real.norm_eq_abs] at k
  set r : ℝ → ℝ → ℂ := fun t u => ((t⁻¹ : ℝ) : ℂ) * (f u - f (u + t)) + deriv f u
  have e : ∀ t, ‖((t⁻¹ : ℝ) : ℂ) • (F - S.V t F) - -G‖ ^ 2 = ∫ u, ‖r t u‖ ^ 2 := fun t => by
    rw [norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (((t⁻¹ : ℝ) : ℂ) • (F - S.V t F)) (-G), Lp.coeFn_smul ((t⁻¹ : ℝ) : ℂ) (F - S.V t F),
      Lp.coeFn_sub F (S.V t F), Lp.coeFn_neg G, S_V t F, hF, hG, ae_shift hF t] with u a1 a2 a3 a4 a5 a6 a7 a8
    show ‖(((t⁻¹ : ℝ) : ℂ) • (F - S.V t F) - -G : L2R) u‖ ^ 2 = _
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, Pi.sub_apply, a4, Pi.neg_apply, a5, a6, a7, a8, sub_neg_eq_add, smul_eq_mul]
  have rc : ∀ t, Continuous (r t) := fun t =>
    (continuous_const.mul (df.continuous.sub (df.continuous.comp (continuous_id.add continuous_const)))).add dc
  have lim : Tendsto (fun t => ∫ u, ‖r t u‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence ((Icc (-(M + 1)) (M + 1)).indicator fun _ => (2 * C) ^ 2)
      (Eventually.of_forall fun t => ((rc t).norm.pow 2).aestronglyMeasurable) ?_
      ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))) ?_
    · have n1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
      filter_upwards [self_mem_nhdsWithin, n1] with t ht t1
      have t0 : (0 : ℝ) < t := ht
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hu : u ∈ Icc (-(M + 1)) (M + 1)
      · rw [indicator_of_mem hu]
        have b : ‖r t u‖ ≤ 2 * C := by
          refine (norm_add_le _ _).trans ?_
          have b1 : ‖((t⁻¹ : ℝ) : ℂ) * (f u - f (u + t))‖ ≤ C := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr t0).le, norm_sub_rev, inv_mul_le_iff₀ t0, mul_comm]
            have := mv u t
            rwa [abs_of_pos t0] at this
          linarith [hC u]
        exact pow_le_pow_left₀ (norm_nonneg _) b 2
      · rw [indicator_of_not_mem hu]
        have w : M + 1 < |u| := by
          by_contra n
          push_neg at n
          exact hu (abs_le.mp n)
        have w' : M < |u + t| := by
          have := abs_sub_abs_le_abs_sub u (-t)
          rw [abs_neg, abs_of_pos t0, sub_neg_eq_add] at this
          linarith
        have z : r t u = 0 := by
          show ((t⁻¹ : ℝ) : ℂ) * (f u - f (u + t)) + deriv f u = 0
          rw [out u (by linarith), out _ w', dout u (by linarith), sub_zero, mul_zero, add_zero]
        rw [z, norm_zero, zero_pow two_ne_zero]
    · refine Eventually.of_forall fun u => ?_
      have k := (df u).hasDerivAt.tendsto_slope_zero_right
      have l : Tendsto (fun t => r t u) (𝓝[>] 0) (𝓝 (-deriv f u + deriv f u)) := by
        refine (k.neg.add_const (deriv f u)).congr fun t => ?_
        show -(t⁻¹ • (f (u + t) - f u)) + deriv f u = ((t⁻¹ : ℝ) : ℂ) * (f u - f (u + t)) + deriv f u
        rw [Complex.real_smul]
        ring
      rw [neg_add_cancel] at l
      have := l.norm.pow 2
      simpa using this
  rw [integral_zero] at lim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have s := (Real.continuous_sqrt.tendsto 0).comp lim
  rw [Real.sqrt_zero] at s
  refine s.congr fun t => ?_
  show Real.sqrt (∫ u, ‖r t u‖ ^ 2) = _
  rw [← e t, Real.sqrt_sq (norm_nonneg _)]

/-! ### 物理的な状態の空間での形 -/

/-- 種類：定理（重）。(P1)〜(P3) をみたす 0 でない表現は、L²((K₀, ∞), dK) の上の具体的な形とユニタリ同値 -/
theorem phys_model {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {R : Rep H}
    (ir : Irred R) (K0 : ℝ) : ∃ U : H ≃ₗᵢ[ℂ] HK K0,
      (∀ t, 0 ≤ t → ∀ x, U (R.T t x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (-(t * (K - K0))) : ℝ) : ℂ) * U x K)
      ∧ (∀ w x, U (R.V w x) =ᵐ[volume.restrict (Ioi K0)] fun K => ((rexp (w / 2) : ℝ) : ℂ) * U x (K0 + rexp w * (K - K0)))
      ∧ (∀ x y, Gen R.T x y ↔ U y =ᵐ[volume.restrict (Ioi K0)] fun K => ((K - K0 : ℝ) : ℂ) * U x K)
      ∧ ∀ x y, (inner x y : ℂ) = ∫ K in Ioi K0, (starRingEnd ℂ) (U x K) * U y K := by
  obtain ⟨A, aT, aV⟩ := classification ir
  set U : H ≃ₗᵢ[ℂ] HK K0 := A.trans (physU K0).symm
  have hU : ∀ x, physU K0 (U x) = A x := fun x => (physU K0).apply_symm_apply (A x)
  have hc : ∀ x, A x =ᵐ[volume] fun u => ((rexp (u / 2) : ℝ) : ℂ) * U x (ee K0 u) := fun x => by
    rw [← hU x]
    exact physU_coe (U x)
  have e0 : ∀ u : ℝ, ((rexp (u / 2) : ℝ) : ℂ) ≠ 0 := fun u => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have es : ∀ u, ee K0 u - K0 = rexp u := fun u => add_sub_cancel_left _ _
  refine ⟨U, fun t ht x => ae_up ?_, fun w x => ae_up ?_, fun x y => ?_, fun x y => ?_⟩
  · have k := hc (R.T t x)
    rw [aT t ht x] at k
    filter_upwards [k, S_T t ht (A x), hc x] with u h1 h2 h3
    refine mul_left_cancel₀ (e0 u) ?_
    rw [← h1, h2, h3, es]
    ring
  · have k := hc (R.V w x)
    rw [aV w x] at k
    filter_upwards [k, S_V w (A x), ae_shift (hc x) w] with u h1 h2 h3
    refine mul_left_cancel₀ (e0 u) ?_
    rw [← h1, h2, h3, es, show K0 + rexp w * rexp u = ee K0 (u + w) by unfold ee; rw [Real.exp_add, mul_comm], ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add, add_div]
  · have g : Gen R.T x y ↔ Gen S.T (A x) (A y) := by
      constructor
      · intro h
        refine ((A.continuous.tendsto y).comp h).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        show A (((t⁻¹ : ℝ) : ℂ) • (x - R.T t x)) = _
        rw [LinearIsometryEquiv.map_smul, map_sub, aT t (le_of_lt ht)]
      · intro h
        have h' := (A.symm.continuous.tendsto (A y)).comp h
        rw [A.symm_apply_apply] at h'
        refine h'.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        show A.symm (((t⁻¹ : ℝ) : ℂ) • (A x - S.T t (A x))) = _
        rw [← aT t (le_of_lt ht), ← map_sub, ← LinearIsometryEquiv.map_smul, A.symm_apply_apply]
    rw [g, S_gen_iff]
    constructor
    · intro h
      refine ae_up ?_
      filter_upwards [h, hc x, hc y] with u h1 h2 h3
      refine mul_left_cancel₀ (e0 u) ?_
      rw [← h3, h1, h2, es]
      ring
    · intro h
      filter_upwards [ae_down h, hc x, hc y] with u h1 h2 h3
      rw [h3, h1, h2, es]
      ring
  · rw [← U.inner_map_map x y, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun K => RCLike.inner_apply _ _)

end CFT.PhysInner
