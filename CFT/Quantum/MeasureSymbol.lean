/-
  半古典極限の測度表示：試験関数の Fourier 変換（VI.8）。

  （1）試験関数は `Sb`（有界、Lipschitz、y の台が有界）で、q の台は O の中のコンパクト集合（`test_sb`・`qs`）
  （2）b̂(q, P) は連続で、|b̂| ≤ C/|P|（`bT_cont`・`bT_decay`）
  （3）W_ε(b) = ∫Wy（切り取った波動関数で、ε が小さいとき、`wig_Wy`）
-/
import CFT.Quantum.MeasureCut
import CFT.Quantum.SemiclassicalFlow

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric CFT.Husimi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {O : Set E} {b : E × E → ℂ}

/-- q の台（定義） -/
def qs (b : E × E → ℂ) : Set E := Prod.fst '' tsupport b

theorem qs_cpt (h : Test O b) : IsCompact (qs b) := h.cpt.isCompact.image continuous_fst
theorem qs_sub (h : Test O b) : qs b ⊆ O := by rintro _ ⟨p, hp, rfl⟩; exact (h.sub hp).1
theorem qs_zero {q : E} (hq : q ∉ qs b) (y : E) : b (q, y) = 0 := image_eq_zero_of_nmem_tsupport fun h => hq ⟨_, h, rfl⟩

/-- 定理（中） -/
theorem test_sb (h : Test O b) : ∃ M L Y Q : ℝ, Sb b M L Y ∧ ∀ q y, Q < ‖q‖ → b (q, y) = 0 := by
  have c1 : ContDiff ℝ 1 b := by exact_mod_cast h.smooth 1
  obtain ⟨M, hM⟩ := h.cpt.exists_bound_of_continuous c1.continuous
  obtain ⟨L, hL⟩ := c1.lipschitzWith_of_hasCompactSupport h.cpt le_rfl
  obtain ⟨Y, hY⟩ := h.cpt.isCompact.exists_bound_of_continuousOn (f := fun p : E × E => p) continuousOn_id
  have z : ∀ q y, max Y 0 < ‖(q, y)‖ → b (q, y) = 0 := fun q y hq => image_eq_zero_of_nmem_tsupport fun hp => absurd (hY _ hp) (not_le.2 ((le_max_left _ _).trans_lt hq))
  refine ⟨M, L, max Y 0, max Y 0, ⟨c1.continuous, (norm_nonneg _).trans (hM 0), L.2, le_max_right _ _, hM, fun p p' => ?_, fun q y hy => z q y (hy.trans_le (le_max_right _ _))⟩,
    fun q y hq => z q y (hq.trans_le (le_max_left _ _))⟩
  simpa only [dist_eq_norm] using hL.dist_le_mul p p'

/-- 運動量 P に対応する線形形式（定義） -/
noncomputable def dl (P : Vn E) : E →L[ℝ] ℝ := (innerSL ℝ P).comp (Te E : E →L[ℝ] Vn E)

theorem dl_cont : Continuous (dl : Vn E → E →L[ℝ] ℝ) := by
  have h : Continuous fun P : Vn E => innerSL ℝ P := (innerSL ℝ).continuous
  exact h.clm_comp continuous_const

/-- 補題（中）：bT と hat は同じ -/
theorem bT_hat (b : E × E → ℂ) (q : E) (P : Vn E) : bT μ b q P = hat μ b q (dl P) := by
  unfold bT hat
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show b (q, y) * ex P y = b (q, y) * Complex.exp (Complex.I * dl P y)
  unfold ex
  rw [mul_comm Complex.I]
  rfl

theorem bT_zero {q : E} (hq : q ∉ qs b) (P : Vn E) : bT μ b q P = 0 := by
  unfold bT
  simp only [qs_zero hq, zero_mul, integral_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- 補題（中）：積の連続 -/
theorem ker_cont {V : Type} [TopologicalSpace V] {k : V → E → ℂ} (ck : Continuous fun p : V × E => k p.1 p.2) (cb : Continuous b) :
    Continuous fun z : (E × V) × E => b (z.1.1, z.2) * k z.1.2 z.2 := by
  have c0 : Continuous fun z : (E × V) × E => (z.1.2, z.2) := by fun_prop
  have c3 : Continuous fun z : (E × V) × E => (z.1.1, z.2) := by fun_prop
  exact (cb.comp c3).mul (ck.comp c0)

/-- 補題（中）：一般の核での連続 -/
theorem par_cont {V : Type} [TopologicalSpace V] [FirstCountableTopology V] [LocallyCompactSpace V] {k : V → E → ℂ} (ck : Continuous fun p : V × E => k p.1 p.2) (cb : Continuous b) (Y : ℝ) :
    Continuous fun p : E × V => ∫ y in closedBall 0 Y, b (p.1, y) * k p.2 y ∂μ :=
  continuous_parametric_integral_of_continuous (f := fun (p : E × V) (y : E) => b (p.1, y) * k p.2 y) (ker_cont ck cb) (isCompact_closedBall _ _)

/-- 定理（中）：連続 -/
theorem bT_cont {M L Y : ℝ} (hb : Sb b M L Y) : Continuous fun p : E × Vn E => bT μ b p.1 p.2 := by
  have e : (fun p : E × Vn E => bT μ b p.1 p.2) = fun p => ∫ y in closedBall 0 Y, b (p.1, y) * ex p.2 y ∂μ := by
    funext p
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [hb.s _ _ (not_le.1 fun h => hy (mem_closedBall_zero_iff.2 h)), zero_mul]
  rw [e]
  exact par_cont ex_cont hb.c Y

/-- 補題（中）：有界 -/
theorem bT_bd {M L Y : ℝ} (hb : Sb b M L Y) (q : E) (P : Vn E) : ‖bT μ b q P‖ ≤ M * mb μ Y := by
  have i := (ib_int (μ := μ) Y 0)
  unfold bT
  refine (norm_integral_le_of_norm_le (i.1.const_mul M) (Eventually.of_forall fun y => ?_)).trans (le_of_eq (by rw [integral_mul_left, i.2]))
  rw [norm_mul, ex_norm, mul_one]
  show _ ≤ M * ib Y (y + 0)
  rw [add_zero]
  rcases le_or_lt ‖y‖ Y with h | h
  · rw [ib_mem h, mul_one]; exact hb.bd _
  · rw [hb.s _ _ h, norm_zero, ib_nmem h, mul_zero]

/-- 定理（重・主）：|P| についての減衰 -/
theorem bT_decay (h : Test O b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q (P : Vn E), ‖P‖ * ‖bT μ b q P‖ ≤ C := by
  -- 座標ごとの微分
  set bs := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hv : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ q (P : Vn E), ‖bT μ (dd (0, (Te E).symm (bs i)) b) q P‖ ≤ C := fun i => by
    obtain ⟨M, L, Y, Q, hb, -⟩ := test_sb (h.dd (0, (Te E).symm (bs i)))
    exact ⟨_, mul_nonneg hb.M0 ENNReal.toReal_nonneg, bT_bd hb⟩
  choose C C0 hC using hv
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => C0 i, fun q P => ?_⟩
  have e : ∀ i, |P i| * ‖bT μ b q P‖ = ‖bT μ (dd (0, (Te E).symm (bs i)) b) q P‖ := fun i => by
    rw [bT_hat, bT_hat, hat_dy h, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 2
    show P i = inner P (Te E ((Te E).symm (bs i)))
    rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]
    exact bs.repr_apply_apply P i
  have n : ‖P‖ ≤ ∑ i, |P i| := by
    have : P = ∑ i, P i • bs i := by
      conv_lhs => rw [← bs.sum_repr P]
      rfl
    calc ‖P‖ = ‖∑ i, P i • bs i‖ := by rw [← this]
      _ ≤ ∑ i, ‖P i • bs i‖ := norm_sum_le _ _
      _ = ∑ i, |P i| := Finset.sum_congr rfl fun i _ => by rw [norm_smul, bs.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right n (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [e i]; exact hC i q P

/-- 定理（重・主）：W_ε(b) を切り取った波動関数で書く -/
theorem wig_Wy (h : Test O b) {M L Y : ℝ} (hb : Sb b M L Y) {θ : E → ℝ} {δ : ℝ} (hθ : Cut O (qs b) θ δ) (hO : IsOpen O) {Ψ : E → ℂ} (hΨ : ContinuousOn Ψ O) {e : ℝ} (he : 0 < e)
    (hδ : e / 2 * Y ≤ δ) : wig μ (e / 2) Ψ b = ∫ y, Wy μ e b (cutF θ Ψ) y ∂μ := by
  have cc := cutF_cc hθ hO hΨ
  have cF := cc.c
  have cb := hb.c
  set F := cutF θ Ψ
  have c1 : Continuous fun p : E × E => b p * (F (p.1 + (e / 2) • p.2) * (starRingEnd ℂ) (F (p.1 + (-(e / 2)) • p.2))) :=
    cb.mul ((cF.comp (by fun_prop)).mul (Complex.continuous_conj.comp (cF.comp (by fun_prop))))
  have i1 : Integrable (fun p : E × E => b p * (F (p.1 + (e / 2) • p.2) * (starRingEnd ℂ) (F (p.1 + (-(e / 2)) • p.2)))) (μ.prod μ) := c1.integrable_of_hasCompactSupport h.cpt.mul_right
  have e1 : wig μ (e / 2) Ψ b = ∫ p : E × E, b p * (F (p.1 + (e / 2) • p.2) * (starRingEnd ℂ) (F (p.1 + (-(e / 2)) • p.2))) ∂(μ.prod μ) := by
    unfold wig two pt
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show b p * (Ψ (p.1 + (e / 2) • p.2) * (starRingEnd ℂ) (Ψ (p.1 + (-(e / 2)) • p.2))) = _
    by_cases hq : p.1 ∈ qs b
    · rcases le_or_lt ‖p.2‖ Y with hy | hy
      · have k : ∀ c : ℝ, |c| = e / 2 → ‖p.1 + c • p.2 - p.1‖ ≤ δ := fun c hc => by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hc]
          exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans hδ
        rw [← (cut_eq (Ψ := Ψ) hθ hq (k (e / 2) (abs_of_pos (by positivity)))).1, ← (cut_eq (Ψ := Ψ) hθ hq (k (-(e / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]))).1]
      · have z : b p = 0 := hb.s p.1 p.2 hy
        simp only [z, zero_mul]
    · have z : b p = 0 := qs_zero hq p.2
      simp only [z, zero_mul]
  rw [e1, integral_prod_symm _ i1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ∫ q, b (q, y) * (F (q + (e / 2) • y) * (starRingEnd ℂ) (F (q + (-(e / 2)) • y))) ∂μ = _
  rw [← integral_add_right_eq_self (fun q => b (q, y) * (F (q + (e / 2) • y) * (starRingEnd ℂ) (F (q + (-(e / 2)) • y)))) ((e / 2) • y)]
  unfold Wy
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show b (z + (e / 2) • y, y) * (F (z + (e / 2) • y + (e / 2) • y) * (starRingEnd ℂ) (F (z + (e / 2) • y + (-(e / 2)) • y))) = _
  rw [neg_smul, add_neg_cancel_right, add_assoc, ← add_smul, add_halves]

end CFT.Semiclassical
