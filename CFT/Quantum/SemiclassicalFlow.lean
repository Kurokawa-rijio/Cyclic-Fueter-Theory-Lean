/-
  VI.8-A（時間の出現）：極限の方程式と古典の流れ。

  相空間の点 (q, P)（P は余接ベクトル）での記号 b̂(q, P) = ∫ b(q, y)e^{iP(y)}dy について
    (G∂_y∂_yb − Ub)^ = −h b̂、 h = Σ G_AB P(e_A)P(e_B) + U（`hat_shell`）
    (G∂_y∂_qb − ½(y·∇U)b)^ = i·(d/dη)b̂(q(η), P(η))（`hat_flow`）
  ここで q′ = −Σ G_AB P(e_B)e_A、P′ = ½dU は −h/2 の Hamilton の流れ。
  極限が m(b) = ∫ b̂ dν の形なら、(i) は ∫ h b̂ dν = 0、(ii) は ∫ (d/dη)|₀ b̂∘Φ_η dν = 0 と同値（`measure_meaning`）。
  そのような正の測度 ν があること（Bochner の定理）と、そこから「ν は h = 0 の上にあり、流れで不変」を出すことは、ここには含まない。

  一様な宇宙：G = diag(1, −1)、U = x² − (1 − f²)² では x″ = −x、f″ = 2f(1 − f²)、x′² + x² = f′² + (1 − f²)²。
  拘束面 h = 0 の上の流れを dη/dt = N(q) で取り直した曲線は、−Nh/2 の流れの方程式をみたす（`lapse_reparam`）。
-/
import CFT.Quantum.SemiclassicalLimit
import CFT.Quantum.UniformActionWdw
import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000

open MeasureTheory Set Filter Topology Metric

namespace CFT.Semiclassical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι] {O : Set E} {e : ι → E} {G : ι → ι → ℝ} {U : E → ℝ}

/-- 主記号 h（定義） -/
def sym (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (q : E) (P : E →L[ℝ] ℝ) : ℝ := ∑ A, ∑ B, G A B * (P (e A) * P (e B)) + U q

/-- 速度 q′ = −Σ G_AB P(e_B)e_A（定義） -/
def vel (e : ι → E) (G : ι → ι → ℝ) (P : E →L[ℝ] ℝ) : E := -∑ A, ∑ B, (G A B * P (e B)) • e A

/-- −h/2 の Hamilton の流れ（定義）：q′ = −∂h/∂P/2、P′ = ∂h/∂q/2 -/
structure Flow (e : ι → E) (G : ι → ι → ℝ) (U : E → ℝ) (q : ℝ → E) (P : ℝ → E →L[ℝ] ℝ) : Prop where
  dq : ∀ η, HasDerivAt q (vel e G (P η)) η
  dP : ∀ η, HasDerivAt P ((1 / 2 : ℝ) • fderiv ℝ U (q η)) η

/-- 拘束は流れで保たれる（定理・中）。仮定：G は対称、U は微分できる -/
theorem flow_conserves (hG : ∀ A B, G A B = G B A) {q : ℝ → E} {P : ℝ → E →L[ℝ] ℝ} (h : Flow e G U q P)
    (hU : ∀ η, DifferentiableAt ℝ U (q η)) (η : ℝ) : HasDerivAt (fun η => sym e G U (q η) (P η)) 0 η := by
  have dp : ∀ A, HasDerivAt (fun η => P η (e A)) (1 / 2 * fderiv ℝ U (q η) (e A)) η := fun A => by
    have h1 := (h.dP η).clm_apply (hasDerivAt_const η (e A))
    simpa using h1
  have dU : HasDerivAt (fun η => U (q η)) (fderiv ℝ U (q η) (vel e G (P η))) η := (hU η).hasFDerivAt.comp_hasDerivAt η (h.dq η)
  have d := (HasDerivAt.sum fun A (_ : A ∈ Finset.univ) => HasDerivAt.sum fun B (_ : B ∈ Finset.univ) =>
    ((dp A).mul (dp B)).const_mul (G A B)).add dU
  have e0 : (∑ A, ∑ B, G A B * (1 / 2 * fderiv ℝ U (q η) (e A) * P η (e B) + P η (e A) * (1 / 2 * fderiv ℝ U (q η) (e B))))
      + fderiv ℝ U (q η) (vel e G (P η)) = 0 := by
    have s1 : ∑ A, ∑ B, G A B * (P η (e A) * (1 / 2 * fderiv ℝ U (q η) (e B)))
        = ∑ A, ∑ B, G A B * (1 / 2 * fderiv ℝ U (q η) (e A) * P η (e B)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by rw [hG]; ring
    have s2 : fderiv ℝ U (q η) (vel e G (P η)) = -∑ A, ∑ B, G A B * P η (e B) * fderiv ℝ U (q η) (e A) := by
      unfold vel
      simp only [_root_.map_neg, _root_.map_sum, _root_.map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [s1, s2, ← Finset.sum_add_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun B _ => by ring
  have d' := d.congr_deriv e0
  refine d'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show sym e G U (q t) (P t) = _
  unfold sym
  simp only [Pi.add_apply, Finset.sum_apply]

/-! ### 記号と試験関数 -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- 記号 b̂(q, P) = ∫ b(q, y)e^{iP(y)}dy（定義） -/
noncomputable def hat (μ : Measure E) (b : E × E → ℂ) (q : E) (P : E →L[ℝ] ℝ) : ℂ :=
  ∫ y, b (q, y) * Complex.exp (Complex.I * P y) ∂μ

theorem slice_cpt {b : E × E → ℂ} (hb : Test O b) (q : E) : HasCompactSupport fun y => b (q, y) := by
  refine HasCompactSupport.intro (hb.cpt.isCompact.image continuous_snd) fun y hy => ?_
  exact image_eq_zero_of_nmem_tsupport fun h => hy ⟨(q, y), h, rfl⟩

theorem exp_cont (P : E →L[ℝ] ℝ) : Continuous fun y => Complex.exp (Complex.I * P y) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp P.continuous))

theorem hat_int {b : E × E → ℂ} (hb : Test O b) (q : E) (P : E →L[ℝ] ℝ) {V : E → ℂ} (hV : Continuous V) :
    Integrable (fun y => b (q, y) * V y * Complex.exp (Complex.I * P y)) μ :=
  ((((hb.smooth 0).continuous.comp (continuous_const.prod_mk continuous_id)).mul hV).mul (exp_cont P)).integrable_of_hasCompactSupport
    ((slice_cpt hb q).mul_right.mul_right)

/-- 部分積分（補題・中）：(∂_{y_v}b)^ = −iP(v)b̂ -/
theorem hat_dy {b : E × E → ℂ} (hb : Test O b) (q v : E) (P : E →L[ℝ] ℝ) :
    hat μ (dd (0, v) b) q P = -(Complex.I * P v) * hat μ b q P := by
  have b1 : ContDiff ℝ 1 b := by exact_mod_cast hb.smooth 1
  have c1 : ContDiff ℝ 1 fun y => b (q, y) := b1.comp (contDiff_const.prod contDiff_id)
  have dc : ∀ y, fderiv ℝ (fun y => b (q, y)) y v = fderiv ℝ b (q, y) (0, v) := fun y => by
    have h1 : HasFDerivAt (fun y : E => ((q, y) : E × E)) ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) y :=
      (hasFDerivAt_const q y).prod (hasFDerivAt_id y)
    have h2 : HasFDerivAt (fun y => b (q, y)) ((fderiv ℝ b (q, y)).comp ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) y :=
      (b1.differentiable le_rfl (q, y)).hasFDerivAt.comp y h1
    rw [h2.fderiv]
    rfl
  let J : E →L[ℝ] ℂ := Complex.ofRealCLM.comp P
  have dR : ∀ y, HasFDerivAt (fun y => Complex.exp (Complex.I * P y)) (Complex.exp (Complex.I * P y) • (Complex.I • J)) y :=
    fun y => ((J.hasFDerivAt (x := y)).const_mul Complex.I).cexp
  have k := ibp (ν := μ) isOpen_univ c1 (slice_cpt hb q) (subset_univ _) (R := fun y => Complex.exp (Complex.I * P y))
    (R' := fun y => Complex.exp (Complex.I * P y) • (Complex.I • J)) (fun y _ => dR y)
    ((exp_cont P).smul continuous_const).continuousOn v
  have e1 : hat μ (dd (0, v) b) q P = ∫ y, fderiv ℝ (fun y => b (q, y)) y v * Complex.exp (Complex.I * P y) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun y => by
      show fderiv ℝ b (q, y) (0, v) * _ = fderiv ℝ (fun y => b (q, y)) y v * _
      rw [dc])
  rw [e1, ← neg_eq_iff_eq_neg.2 k]
  unfold hat
  rw [← integral_mul_left, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show -(b (q, y) * (Complex.exp (Complex.I * P y) * (Complex.I * (P v : ℂ)))) = _
  ring

theorem hat_add {a b : E × E → ℂ} (ha : Test O a) (hb : Test O b) (q : E) (P : E →L[ℝ] ℝ) :
    hat μ (fun p => a p + b p) q P = hat μ a q P + hat μ b q P := by
  have i1 := hat_int (μ := μ) ha q P (continuous_const (y := (1 : ℂ)))
  have i2 := hat_int (μ := μ) hb q P (continuous_const (y := (1 : ℂ)))
  simp only [mul_one] at i1 i2
  unfold hat
  rw [← integral_add i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)

theorem hat_quad {b : E × E → ℂ} (hb : Test O b) (z w : ι → E × E) (q : E) (P : E →L[ℝ] ℝ) :
    hat μ (quad G z w b) q P = ∑ A, ∑ B, (G A B : ℂ) * hat μ (dd (w B) (dd (z A) b)) q P := by
  have i1 : ∀ A B, Integrable (fun y => (G A B : ℂ) * (dd (w B) (dd (z A) b) (q, y) * Complex.exp (Complex.I * P y))) μ := fun A B => by
    have h := hat_int (μ := μ) ((hb.dd (z A)).dd (w B)) q P (continuous_const (y := (1 : ℂ)))
    simp only [mul_one] at h
    exact h.const_mul _
  unfold hat quad
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum _ fun A _ => integrable_finset_sum _ fun B _ => i1 A B]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_finset_sum _ fun B _ => i1 A B]
  exact Finset.sum_congr rfl fun B _ => integral_mul_left _ _

/-- 拘束の記号（定理・重）：(G∂_y∂_yb − Ub)^ = −h b̂ -/
theorem hat_shell (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) (q : E) (P : E →L[ℝ] ℝ) :
    hat μ (shellOp e G U b) q P = -(sym e G U q P : ℂ) * hat μ b q P := by
  have t2 : Test O fun p : E × E => b p * ((-U p.1 : ℝ) : ℂ) := hb.mul hO fun n =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn ((hU n).comp contDiff_fst.contDiffOn fun p hp => hp.1).neg
  have e1 : hat μ (shellOp e G U b) q P = _ := hat_add (quad_test hb _ _) t2 q P
  have e2 : hat μ (fun p : E × E => b p * ((-U p.1 : ℝ) : ℂ)) q P = ((-U q : ℝ) : ℂ) * hat μ b q P := by
    unfold hat
    rw [← integral_mul_left]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      show b (q, y) * ((-U q : ℝ) : ℂ) * _ = _
      ring)
  rw [e1, e2, hat_quad hb]
  have e3 : ∀ A B, (G A B : ℂ) * hat μ (dd (0, e B) (dd (0, e A) b)) q P = -((G A B : ℂ) * (P (e A) * P (e B))) * hat μ b q P := fun A B => by
    rw [hat_dy (hb.dd _), hat_dy hb]
    linear_combination ((G A B : ℂ) * P (e A) * P (e B) * hat μ b q P) * Complex.I_sq
  simp only [e3]
  unfold sym
  push_cast
  simp only [← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

/-- 流れの記号（定理・重）：(G∂_y∂_qb − ½(y·∇U)b)^ = i·(d/dη)b̂(q(η), P(η))。右辺は −h/2 の Hamilton の流れに沿う微分。 -/
theorem hat_flow (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) {q : ℝ → E}
    {P : ℝ → E →L[ℝ] ℝ} (h : Flow e G U q P) (η0 : ℝ) :
    ∃ d : ℂ, HasDerivAt (fun η => hat μ b (q η) (P η)) d η0 ∧ hat μ (flowOp e G U b) (q η0) (P η0) = Complex.I * d := by
  have b1 : ContDiff ℝ 1 b := by exact_mod_cast hb.smooth 1
  have cb := b1.continuous_fderiv le_rfl
  have cq : ∀ η, ContinuousAt q η := fun η => (h.dq η).continuousAt
  have cP : ∀ η, ContinuousAt P η := fun η => (h.dP η).continuousAt
  have hKy : IsCompact (Prod.snd '' tsupport b) := hb.cpt.isCompact.image continuous_snd
  -- 被積分関数の微分
  let F : ℝ → E → ℂ := fun η y => b (q η, y) * Complex.exp (Complex.I * P η y)
  let F' : ℝ → E → ℂ := fun η y => (fderiv ℝ b (q η, y) (vel e G (P η), 0)
    + b (q η, y) * (Complex.I * ((1 / 2 * fderiv ℝ U (q η) y : ℝ) : ℂ))) * Complex.exp (Complex.I * P η y)
  have dF : ∀ η y, HasDerivAt (fun η => F η y) (F' η y) η := fun η y => by
    have h1 : HasDerivAt (fun η => ((q η, y) : E × E)) (vel e G (P η), 0) η := (h.dq η).prod (hasDerivAt_const η y)
    have h2 := (b1.differentiable le_rfl (q η, y)).hasFDerivAt.comp_hasDerivAt η h1
    have h3 : HasDerivAt (fun η => P η y) (1 / 2 * fderiv ℝ U (q η) y) η := by
      have := (h.dP η).clm_apply (hasDerivAt_const η y)
      simpa using this
    have h4 := (h3.ofReal_comp.const_mul Complex.I).cexp
    refine (h2.mul h4).congr_deriv ?_
    show _ = (_ + _) * _
    simp only [Function.comp_apply]
    ring
  have hz : ∀ η y, y ∉ Prod.snd '' tsupport b → F' η y = 0 := fun η y hy => by
    have hn : ((q η, y) : E × E) ∉ tsupport b := fun hh => hy ⟨_, hh, rfl⟩
    show (_ + _) * _ = _
    have z1 : fderiv ℝ b (q η, y) = 0 := by
      rw [(not_mem_tsupport_iff_eventuallyEq.1 hn).fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    rw [z1, image_eq_zero_of_nmem_tsupport hn, ContinuousLinearMap.zero_apply, zero_mul, add_zero, zero_mul]
  -- 局所的に一様な上界
  obtain ⟨Mb, hMb, hbM⟩ := hb.bdd
  obtain ⟨Md, hMd⟩ : ∃ M, ∀ p, ‖fderiv ℝ b p‖ ≤ M :=
    (hb.cpt.fderiv (𝕜 := ℝ)).exists_bound_of_continuous cb
  have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd (q η0, 0))
  obtain ⟨Ry, hRy⟩ := hKy.isBounded.subset_closedBall (0 : E)
  have cvel : ContinuousAt (fun η => vel e G (P η)) η0 := by
    unfold vel
    refine ContinuousAt.neg (tendsto_finset_sum _ fun A _ => tendsto_finset_sum _ fun B _ => ?_)
    exact ((continuousAt_const.mul (((ContinuousLinearMap.apply ℝ ℝ (e B)).continuous.continuousAt).comp (cP η0))).smul continuousAt_const)
  -- P′ の値は連続とはかぎらないので、q(η₀) ∈ O のときだけ使う。O の外では b = 0
  by_cases hq0 : q η0 ∈ Prod.fst '' tsupport b
  · have hqO : q η0 ∈ O := by
      obtain ⟨p, hp, hpe⟩ := hq0
      rw [← hpe]
      exact (hb.sub hp).1
    have hU1 : ContDiffOn ℝ 1 U O := by exact_mod_cast hU 1
    have cDU : ContinuousAt (fun η => fderiv ℝ U (q η)) η0 :=
      ((hU1.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hqO)).comp (cq η0)
    have ev : ∀ᶠ η in 𝓝 η0, ‖vel e G (P η)‖ < ‖vel e G (P η0)‖ + 1 ∧ ‖fderiv ℝ U (q η)‖ < ‖fderiv ℝ U (q η0)‖ + 1 :=
      (cvel.norm.eventually (gt_mem_nhds (lt_add_one _))).and (cDU.norm.eventually (gt_mem_nhds (lt_add_one _)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ev
    obtain ⟨C, hC⟩ : ∃ C, C = Md * (‖vel e G (P η0)‖ + 1) + Mb * ((‖fderiv ℝ U (q η0)‖ + 1) * |Ry|) := ⟨_, rfl⟩
    have hbound : ∀ y, ∀ η ∈ ball η0 r, ‖F' η y‖ ≤ (Prod.snd '' tsupport b).indicator (fun _ => C) y := by
      intro y η hη
      by_cases hy : y ∈ Prod.snd '' tsupport b
      · rw [indicator_of_mem hy, hC]
        obtain ⟨n1, n2⟩ := hball η hη
        have hyR : ‖y‖ ≤ |Ry| := by
          have := hRy hy
          rw [mem_closedBall_zero_iff] at this
          exact this.trans (le_abs_self _)
        have ne : ‖Complex.exp (Complex.I * P η y)‖ = 1 := by
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I _
        show ‖(_ + _) * _‖ ≤ _
        rw [norm_mul, ne, mul_one]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine ((fderiv ℝ b (q η, y)).le_opNorm _).trans ?_
          have : ‖((vel e G (P η), 0) : E × E)‖ = ‖vel e G (P η)‖ := by
            rw [Prod.norm_def]
            simp
          rw [this]
          exact mul_le_mul (hMd _) n1.le (norm_nonneg _) hMd0
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have k1 : |fderiv ℝ U (q η) y| ≤ (‖fderiv ℝ U (q η0)‖ + 1) * |Ry| :=
            ((fderiv ℝ U (q η)).le_opNorm y).trans (mul_le_mul n2.le hyR (norm_nonneg _) (by positivity))
          have k2 : 1 / 2 * |fderiv ℝ U (q η) y| ≤ (‖fderiv ℝ U (q η0)‖ + 1) * |Ry| := by
            linarith [abs_nonneg (fderiv ℝ U (q η) y)]
          exact mul_le_mul (hbM _) k2 (by positivity) hMb.le
      · rw [hz η y hy, norm_zero, indicator_of_not_mem hy]
    have iF : ∀ η, Integrable (F η) μ := fun η => by
      have := hat_int (μ := μ) hb (q η) (P η) (continuous_const (y := (1 : ℂ)))
      simpa only [mul_one] using this
    have cF' : Continuous (F' η0) := by
      have k1 : Continuous fun y : E => ((q η0, y) : E × E) := continuous_const.prod_mk continuous_id
      exact (((cb.comp k1).clm_apply continuous_const).add (((hb.smooth 0).continuous.comp k1).mul
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (fderiv ℝ U (q η0)).continuous))))).mul (exp_cont _)
    have ic : Integrable ((Prod.snd '' tsupport b).indicator fun _ => C) μ :=
      (integrable_indicator_iff hKy.measurableSet).2 (integrableOn_const.2 (Or.inr hKy.measure_lt_top))
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := η0) hr
      (Eventually.of_forall fun η => (iF η).aestronglyMeasurable) (iF η0) cF'.aestronglyMeasurable
      (Eventually.of_forall fun y η hη => hbound y η hη) ic (Eventually.of_forall fun y η _ => dF η y)
    exact ⟨_, key.2, hat_flow_value hO hU hb q P η0⟩
  · -- b̂ は η₀ の近くで 0
    have hcl : IsClosed (Prod.fst '' tsupport b) := (hb.cpt.isCompact.image continuous_fst).isClosed
    have ev : ∀ᶠ η in 𝓝 η0, q η ∉ Prod.fst '' tsupport b := (cq η0).eventually (hcl.isOpen_compl.mem_nhds hq0)
    have z0 : ∀ {c : E × E → ℂ}, tsupport c ⊆ tsupport b → ∀ q P, q ∉ Prod.fst '' tsupport b → hat μ c q P = 0 := by
      intro c hc q P hq
      unfold hat
      rw [show (fun y => c (q, y) * Complex.exp (Complex.I * P y)) = fun _ => 0 from funext fun y => by
        rw [image_eq_zero_of_nmem_tsupport fun hh => hq ⟨(q, y), hc hh, rfl⟩, zero_mul], integral_zero]
    refine ⟨0, (hasDerivAt_const η0 (0 : ℂ)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [ev] with η hη
      exact z0 le_rfl _ _ hη
    · rw [mul_zero]
      refine z0 ?_ _ _ hq0
      refine (closure_mono (Function.support_add _ _)).trans ?_
      rw [closure_union]
      exact union_subset (quad_supp b _ _) (closure_mono (Function.support_mul_subset_left _ _))
where
  hat_flow_value (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {b : E × E → ℂ} (hb : Test O b) (q : ℝ → E)
      (P : ℝ → E →L[ℝ] ℝ) (η0 : ℝ) : hat μ (flowOp e G U b) (q η0) (P η0)
        = Complex.I * ∫ y, (fderiv ℝ b (q η0, y) (vel e G (P η0), 0)
          + b (q η0, y) * (Complex.I * ((1 / 2 * fderiv ℝ U (q η0) y : ℝ) : ℂ))) * Complex.exp (Complex.I * P η0 y) ∂μ := by
    have t2 : Test O fun p : E × E => b p * ((-(fderiv ℝ U p.1 p.2 / 2) : ℝ) : ℂ) := hb.mul hO fun n => by
      have h1 : ContDiffOn ℝ n (fderiv ℝ U) O := (hU (n + 1)).fderiv_of_isOpen hO (by norm_cast)
      have h2 : ContDiffOn ℝ n (fun p : E × E => fderiv ℝ U p.1 p.2) (O ×ˢ univ) :=
        (h1.comp contDiff_fst.contDiffOn fun p hp => hp.1).clm_apply contDiff_snd.contDiffOn
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (h2.div_const 2).neg
    have e1 : hat μ (flowOp e G U b) (q η0) (P η0) = _ := hat_add (quad_test hb _ _) t2 (q η0) (P η0)
    have i0 : ∀ v : E × E, Integrable (fun y => dd v b (q η0, y) * Complex.exp (Complex.I * P η0 y)) μ := fun v => by
      have := hat_int (μ := μ) (hb.dd v) (q η0) (P η0) (continuous_const (y := (1 : ℂ)))
      simpa only [mul_one] using this
    have i2 : Integrable (fun y => b (q η0, y) * (Complex.I * ((1 / 2 * fderiv ℝ U (q η0) y : ℝ) : ℂ)) * Complex.exp (Complex.I * P η0 y)) μ :=
      hat_int hb (q η0) (P η0) (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (fderiv ℝ U (q η0)).continuous)))
    have e3 : ∀ y, fderiv ℝ b (q η0, y) (vel e G (P η0), 0) = -∑ A, ∑ B, (G A B : ℂ) * P η0 (e B) * dd (e A, 0) b (q η0, y) := fun y => by
      have : ((vel e G (P η0), 0) : E × E) = -∑ A, ∑ B, (G A B * P η0 (e B)) • ((e A, 0) : E × E) := by
        unfold vel
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [this]
      simp only [_root_.map_neg, _root_.map_sum, _root_.map_smul, Complex.real_smul]
      push_cast
      rfl
    have e4 : (∫ y, (fderiv ℝ b (q η0, y) (vel e G (P η0), 0)
          + b (q η0, y) * (Complex.I * ((1 / 2 * fderiv ℝ U (q η0) y : ℝ) : ℂ))) * Complex.exp (Complex.I * P η0 y) ∂μ)
        = -∑ A, ∑ B, (G A B : ℂ) * P η0 (e B) * hat μ (dd (e A, 0) b) (q η0) (P η0)
          + ∫ y, b (q η0, y) * (Complex.I * ((1 / 2 * fderiv ℝ U (q η0) y : ℝ) : ℂ)) * Complex.exp (Complex.I * P η0 y) ∂μ := by
      have i3 : ∀ A B, Integrable (fun y => (G A B : ℂ) * P η0 (e B) * (dd (e A, 0) b (q η0, y) * Complex.exp (Complex.I * P η0 y))) μ :=
        fun A B => (i0 (e A, 0)).const_mul _
      have k1 : ∫ y, fderiv ℝ b (q η0, y) (vel e G (P η0), 0) * Complex.exp (Complex.I * P η0 y) ∂μ
          = -∑ A, ∑ B, (G A B : ℂ) * P η0 (e B) * hat μ (dd (e A, 0) b) (q η0) (P η0) := by
        simp only [e3, neg_mul, Finset.sum_mul, mul_assoc]
        simp only [mul_assoc] at i3
        rw [integral_neg, integral_finset_sum _ fun A _ => integrable_finset_sum _ fun B _ => i3 A B]
        congr 1
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [integral_finset_sum _ fun B _ => i3 A B]
        refine Finset.sum_congr rfl fun B _ => ?_
        unfold hat
        rw [integral_mul_left, integral_mul_left]
      have i4 : Integrable (fun y => fderiv ℝ b (q η0, y) (vel e G (P η0), 0) * Complex.exp (Complex.I * P η0 y)) μ :=
        i0 (vel e G (P η0), 0)
      rw [← k1, ← integral_add i4 i2]
      exact integral_congr_ae (Eventually.of_forall fun y => add_mul _ _ _)
    have e5 : hat μ (fun p : E × E => b p * ((-(fderiv ℝ U p.1 p.2 / 2) : ℝ) : ℂ)) (q η0) (P η0)
        = Complex.I * ∫ y, b (q η0, y) * (Complex.I * ((1 / 2 * fderiv ℝ U (q η0) y : ℝ) : ℂ)) * Complex.exp (Complex.I * P η0 y) ∂μ := by
      unfold hat
      rw [← integral_mul_left]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show b (q η0, y) * ((-(fderiv ℝ U (q η0) y / 2) : ℝ) : ℂ) * _ = _
      push_cast
      linear_combination (-(b (q η0, y) * (fderiv ℝ U (q η0) y : ℂ) / 2 * Complex.exp (Complex.I * P η0 y))) * Complex.I_sq
    rw [e1, e5, e4, hat_quad hb, mul_add]
    congr 1
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hat_dy (hb.dd _)]
    ring

/-- 半古典測度の意味（定理・重）：極限が m(b) = ∫ b̂ dν の形なら、(i) は ∫ h b̂ dν = 0、
    (ii) は、流れ Φ（−h/2 の Hamilton の流れ）に沿う微分の積分 ∫ (d/dη)|₀ b̂∘Φ_η dν = 0 -/
theorem measure_meaning (hO : IsOpen O) (hU : ∀ n : ℕ, ContDiffOn ℝ n U O) {X : Type} [MeasurableSpace X] {ν : Measure X}
    {Q : X → E} {R : X → E →L[ℝ] ℝ} {m : (E × E → ℂ) → ℂ} (hm : ∀ b, Test O b → m b = ∫ x, hat μ b (Q x) (R x) ∂ν)
    (Φq : X → ℝ → E) (ΦP : X → ℝ → E →L[ℝ] ℝ) (h0 : ∀ x, Φq x 0 = Q x ∧ ΦP x 0 = R x) (hΦ : ∀ x, Flow e G U (Φq x) (ΦP x))
    {b : E × E → ℂ} (hb : Test O b) :
    (m (shellOp e G U b) = 0 ↔ ∫ x, (sym e G U (Q x) (R x) : ℂ) * hat μ b (Q x) (R x) ∂ν = 0) ∧
    (m (flowOp e G U b) = 0 ↔ ∫ x, deriv (fun η => hat μ b (Φq x η) (ΦP x η)) 0 ∂ν = 0) := by
  constructor
  · rw [hm _ (shell_test hO hU hb)]
    simp only [hat_shell hO hU hb, neg_mul]
    rw [integral_neg, neg_eq_zero]
  · rw [hm _ (flow_test hO hU hb)]
    have k : ∀ x, hat μ (flowOp e G U b) (Q x) (R x) = Complex.I * deriv (fun η => hat μ b (Φq x η) (ΦP x η)) 0 := fun x => by
      obtain ⟨d, h1, h2⟩ := hat_flow (μ := μ) hO hU hb (hΦ x) 0
      rw [← (h0 x).1, ← (h0 x).2, h2, h1.deriv]
    simp only [k]
    rw [integral_mul_left, mul_eq_zero, or_iff_right Complex.I_ne_zero]

/-! ### 一様な宇宙 -/

/-- (x, f) の平面の基底（定義） -/
def e2 : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
/-- G = diag(1, −1)（定義） -/
def G2 : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, -1]]
/-- U = x² − (1 − f²)²（定義） -/
def U2 (q : ℝ × ℝ) : ℝ := q.1 ^ 2 - (1 - q.2 ^ 2) ^ 2

theorem G2_symm (A B : Fin 2) : G2 A B = G2 B A := by
  fin_cases A <;> fin_cases B <;> rfl

theorem U2_smooth (n : ℕ) (O : Set (ℝ × ℝ)) : ContDiffOn ℝ n U2 O := by
  unfold U2
  exact ((contDiff_fst.pow 2).sub ((contDiff_const.sub (contDiff_snd.pow 2)).pow 2)).contDiffOn

/-- 一様な宇宙の流れ（定理・重）：流れ (x, f, P) で x′ = −P_x、f′ = P_f、P_x′ = x、P_f′ = 2f(1 − f²)。
    だから x″ = −x、f″ = 2f(1 − f²)。拘束 h = 0 は x′² + x² = f′² + (1 − f²)² -/
theorem uniform_flow {q : ℝ → ℝ × ℝ} {P : ℝ → ℝ × ℝ →L[ℝ] ℝ} (h : Flow e2 G2 U2 q P) (η : ℝ) :
    HasDerivAt (fun η => (q η).1) (-(P η (1, 0))) η ∧ HasDerivAt (fun η => (q η).2) (P η (0, 1)) η ∧
    HasDerivAt (fun η => -(P η (1, 0))) (-(q η).1) η ∧
    HasDerivAt (fun η => P η (0, 1)) (2 * (q η).2 * (1 - (q η).2 ^ 2)) η ∧
    (sym e2 G2 U2 (q η) (P η) = 0 ↔ (-(P η (1, 0))) ^ 2 + (q η).1 ^ 2 = (P η (0, 1)) ^ 2 + (1 - (q η).2 ^ 2) ^ 2) := by
  have ev : vel e2 G2 (P η) = (-(P η (1, 0)), P η (0, 1)) := by
    unfold vel
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    show -(((1 : ℝ) * P η (1, 0)) • ((1, 0) : ℝ × ℝ) + ((0 : ℝ) * P η (0, 1)) • ((1, 0) : ℝ × ℝ)
      + (((0 : ℝ) * P η (1, 0)) • ((0, 1) : ℝ × ℝ) + ((-1 : ℝ) * P η (0, 1)) • ((0, 1) : ℝ × ℝ))) = _
    refine Prod.ext ?_ ?_ <;> simp
  have d := h.dq η
  rw [ev] at d
  have dU : HasFDerivAt U2 ((2 * (q η).1) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (4 * (q η).2 * (1 - (q η).2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q η) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (q η) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (q η) := hasFDerivAt_snd
    have h4 := (h2.mul h2).const_sub 1
    have h3 := (h1.mul h1).sub (h4.mul h4)
    have eU : U2 = fun q : ℝ × ℝ => q.1 * q.1 - (1 - q.2 * q.2) * (1 - q.2 * q.2) := funext fun q => by
      unfold U2
      ring
    rw [eU]
    refine h3.congr_fderiv ?_
    ext <;> simp <;> ring
  have dp : ∀ v, HasDerivAt (fun η => P η v) (1 / 2 * fderiv ℝ U2 (q η) v) η := fun v => by
    have h1 := (h.dP η).clm_apply (hasDerivAt_const η v)
    simpa using h1
  rw [dU.fderiv] at dp
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt η d, (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt η d,
    ((dp (1, 0)).neg).congr_deriv ?_, (dp (0, 1)).congr_deriv ?_, ?_⟩
  · show -(1 / 2 * (2 * (q η).1 * 1 + 4 * (q η).2 * (1 - (q η).2 ^ 2) * 0)) = _
    ring
  · show 1 / 2 * (2 * (q η).1 * 0 + 4 * (q η).2 * (1 - (q η).2 ^ 2) * 1) = _
    ring
  · have es : sym e2 G2 U2 (q η) (P η) = P η (1, 0) ^ 2 - P η (0, 1) ^ 2 + ((q η).1 ^ 2 - (1 - (q η).2 ^ 2) ^ 2) := by
      unfold sym
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      show (1 : ℝ) * (P η (1, 0) * P η (1, 0)) + 0 * (P η (1, 0) * P η (0, 1))
        + (0 * (P η (0, 1) * P η (1, 0)) + (-1 : ℝ) * (P η (0, 1) * P η (0, 1))) + U2 (q η) = _
      unfold U2
      ring
    rw [es]
    constructor <;> intro k <;> linarith

/-- lapse の取り直し（定理・中）：流れ (q, P) が拘束面 h = 0 にあり、N が q だけの微分できる関数のとき、dη/dt = N(q) で取り直した曲線は
    N·h の Hamilton の流れ（−Nh/2）に従う：q̇ = N·vel、Ṗ = ½(N dU + h dN + …) のうち dN に比例する項は h = 0 で消える。
    つまり N ≠ 0 なら軌道は同じで、パラメータだけが変わる。h ≠ 0 では成り立たない -/
theorem lapse_reparam {q : ℝ → E} {P : ℝ → E →L[ℝ] ℝ} (h : Flow e G U q P) (N : E → ℝ) (_hN : ∀ η, DifferentiableAt ℝ N (q η)) {τ : ℝ → ℝ}
    (hτ : ∀ t, HasDerivAt τ (N (q (τ t))) t) (h0 : ∀ η, sym e G U (q η) (P η) = 0) (t : ℝ) :
    HasDerivAt (fun t => q (τ t)) (N (q (τ t)) • vel e G (P (τ t))) t ∧
    HasDerivAt (fun t => P (τ t)) ((1 / 2 : ℝ) • (N (q (τ t)) • fderiv ℝ U (q (τ t))
      + sym e G U (q (τ t)) (P (τ t)) • fderiv ℝ N (q (τ t)))) t := by
  refine ⟨(h.dq (τ t)).scomp t (hτ t), ((h.dP (τ t)).scomp t (hτ t)).congr_deriv ?_⟩
  rw [h0, zero_smul, add_zero, smul_comm]

/-- 線に沿う 2 階の微分（補題・中）：∂²/∂x² と ∂²/∂f² は 2 階の Fréchet 微分の対角成分 -/
theorem slice_second {O : Set (ℝ × ℝ)} (hO : IsOpen O) {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiffOn ℝ 2 Ψ O) {q : ℝ × ℝ} (hq : q ∈ O) :
    deriv (deriv fun x => Ψ (x, q.2)) q.1 = fderiv ℝ (fderiv ℝ Ψ) q (1, 0) (1, 0) ∧
    deriv (deriv fun f => Ψ (q.1, f)) q.2 = fderiv ℝ (fderiv ℝ Ψ) q (0, 1) (0, 1) := by
  have c1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) O := hΨ.fderiv_of_isOpen hO (by norm_num)
  have d1 : ∀ p ∈ O, HasFDerivAt Ψ (fderiv ℝ Ψ p) p := fun p hp =>
    ((hΨ.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) q) q :=
    ((c1.differentiableOn le_rfl).differentiableAt (hO.mem_nhds hq)).hasFDerivAt
  constructor
  · have l : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x, q.2) : ℝ × ℝ)) (1, 0) x := fun x => (hasDerivAt_id' x).prod (hasDerivAt_const x q.2)
    have ev : (deriv fun x => Ψ (x, q.2)) =ᶠ[𝓝 q.1] fun x => fderiv ℝ Ψ (x, q.2) (1, 0) := by
      filter_upwards [(l q.1).continuousAt.eventually (hO.mem_nhds hq)] with x hx
      exact ((d1 _ hx).comp_hasDerivAt x (l x)).deriv
    rw [ev.deriv_eq]
    have h := (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x, q.2) : ℝ × ℝ)) q.1 d2 (l q.1)).clm_apply
      (hasDerivAt_const q.1 ((1, 0) : ℝ × ℝ))
    simpa using h.deriv
  · have l : ∀ f : ℝ, HasDerivAt (fun f : ℝ => ((q.1, f) : ℝ × ℝ)) (0, 1) f := fun f => (hasDerivAt_const f q.1).prod (hasDerivAt_id' f)
    have ev : (deriv fun f => Ψ (q.1, f)) =ᶠ[𝓝 q.2] fun f => fderiv ℝ Ψ (q.1, f) (0, 1) := by
      filter_upwards [(l q.2).continuousAt.eventually (hO.mem_nhds hq)] with f hf
      exact ((d1 _ hf).comp_hasDerivAt f (l f)).deriv
    rw [ev.deriv_eq]
    have h := (HasFDerivAt.comp_hasDerivAt (f := fun f : ℝ => ((q.1, f) : ℝ × ℝ)) q.2 d2 (l q.2)).clm_apply
      (hasDerivAt_const q.2 ((0, 1) : ℝ × ℝ))
    simpa using h.deriv

/-- 一様な宇宙の Wheeler–DeWitt 方程式（定理・中）：C² 級の Ψ について
    ε²(∂_x² − ∂_f²)Ψ = (x² − (1 − f²)²)Ψ（O の上）は、G = diag(1, −1)、U = x² − (1 − f²)² の `Sol` と同値。
    ε = ħg²/(6π²) と作用からの導出は `CFT.UniformEYM.uniform_action`・`wdw_from_action` -/
theorem uniform_sol {O : Set (ℝ × ℝ)} (hO : IsOpen O) {ε : ℝ} {Ψ : ℝ × ℝ → ℂ} (hΨ : ContDiffOn ℝ 2 Ψ O) :
    Sol O e2 G2 U2 ε Ψ ↔ ∀ q ∈ O, (ε : ℂ) ^ 2 * (deriv (deriv fun x => Ψ (x, q.2)) q.1 - deriv (deriv fun f => Ψ (q.1, f)) q.2)
      = ((q.1 ^ 2 - CFT.UniformStates.pot q.2 : ℝ) : ℂ) * Ψ q := by
  have k : ∀ q ∈ O, ∑ A, ∑ B, (G2 A B : ℂ) * fderiv ℝ (fderiv ℝ Ψ) q (e2 A) (e2 B)
      = deriv (deriv fun x => Ψ (x, q.2)) q.1 - deriv (deriv fun f => Ψ (q.1, f)) q.2 := fun q hq => by
    obtain ⟨a, b⟩ := slice_second hO hΨ hq
    rw [a, b, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    show ((1 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ Ψ) q (1, 0) (1, 0) + ((0 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ Ψ) q (1, 0) (0, 1)
      + (((0 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ Ψ) q (0, 1) (1, 0) + ((-1 : ℝ) : ℂ) * fderiv ℝ (fderiv ℝ Ψ) q (0, 1) (0, 1)) = _
    push_cast
    ring
  constructor
  · intro h q hq
    rw [← k q hq]
    exact h.eq q hq
  · intro h
    exact ⟨hΨ, fun q hq => by rw [k q hq]; exact h q hq⟩

/-- VI.8-A の一様な宇宙の形（組立て・重）：Wheeler–DeWitt 方程式の C² 級の解の族（ε_k → 0、局所的に L² 有界）には
    収束する部分列があり、どの極限も拘束面と流れの方程式をみたす。流れは `uniform_flow` の x″ = −x、f″ = 2f(1 − f²)。
    極限が 0 でないことは主張しない（VI.8-B） -/
theorem uniform_time_emergence {O : Set (ℝ × ℝ)} (hO : IsOpen O) {ε : ℕ → ℝ} (h0 : ∀ k, 0 < ε k) (hl : Tendsto ε atTop (𝓝 0))
    {Ψ : ℕ → ℝ × ℝ → ℂ} (hΨ : ∀ k, ContDiffOn ℝ 2 (Ψ k) O)
    (heq : ∀ k, ∀ q ∈ O, (ε k : ℂ) ^ 2 * (deriv (deriv fun x => Ψ k (x, q.2)) q.1 - deriv (deriv fun f => Ψ k (q.1, f)) q.2)
      = ((q.1 ^ 2 - CFT.UniformStates.pot q.2 : ℝ) : ℂ) * Ψ k q)
    (hb : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ k, ∫ q in K, ‖Ψ k q‖ ^ 2 ≤ B) :
    (∃ (φ : ℕ → ℕ) (m : ((ℝ × ℝ) × (ℝ × ℝ) → ℂ) → ℂ), StrictMono φ ∧
      ∀ b, Test O b → Tendsto (fun k => wig volume (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) ∧
    ∀ (φ : ℕ → ℕ) (m : ((ℝ × ℝ) × (ℝ × ℝ) → ℂ) → ℂ), StrictMono φ →
      (∀ b, Test O b → Tendsto (fun k => wig volume (ε (φ k) / 2) (Ψ (φ k)) b) atTop (𝓝 (m b))) →
      ∀ b, Test O b → m (shellOp e2 G2 U2 b) = 0 ∧ m (flowOp e2 G2 U2 b) = 0 := by
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact time_emergence hO G2_symm (fun n => U2_smooth n O)
    ⟨h0, hl, fun k => (uniform_sol hO (hΨ k)).2 (heq k), hb⟩

end CFT.Semiclassical
