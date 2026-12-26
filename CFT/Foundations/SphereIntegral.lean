/-
  球面の上の部分積分（VII.4 の道具）。

  ⟨F⟩ = ∫_{S^{N−1}} F dσ（dσ は Lebesgue 測度から決まる球面の測度 `toSphere`）。
  定理：0 次同次の滑らかな F について ∫ d_jF dσ = (N − 1)∫ u_j F dσ（`int_d`）。
  出し方：g(|x|²)F(x) を全空間で微分して積分すると 0。極座標で分けると ∫ d_jF = κ∫ u_jF（κ は F によらない）。
  F = u_j を代入して足すと κ = N − 1。
-/
import CFT.Foundations.SphereCalculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace CFT.SphereCalc

open Finset MeasureTheory Metric Set

variable {N : ℕ}

/-- 球面の測度 dσ -/
noncomputable def sg (N : ℕ) : Measure (sphere (0 : Eu N) 1) := (volume : Measure (Eu N)).toSphere

instance : IsFiniteMeasure (sg N) := inferInstanceAs (IsFiniteMeasure (volume : Measure (Eu N)).toSphere)

theorem sph_ne (w : sphere (0 : Eu N) 1) : (w : Eu N) ≠ 0 := ne_of_mem_sphere w.2 one_ne_zero

theorem sph_norm (w : sphere (0 : Eu N) 1) : ‖(w : Eu N)‖ = 1 := by simpa using w.2

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem Sm.contOn {F : Eu N → S} (h : Sm F) : Continuous fun w : sphere (0 : Eu N) 1 => F w :=
  continuous_iff_continuousAt.mpr fun w =>
    ContinuousAt.comp (f := fun w : sphere (0 : Eu N) 1 => (w : Eu N)) (h.diff (sph_ne w)).continuousAt continuous_subtype_val.continuousAt

theorem Sm.int {F : Eu N → S} (h : Sm F) : Integrable (fun w : sphere (0 : Eu N) 1 => F w) (sg N) :=
  h.contOn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- 補題（中）：極座標。∫_E a(|x|)P(x) dx = (∫ a(r) r^{N−1}dr)(∫ P dσ)（P は 0 次同次） -/
theorem polar [Nontrivial (Eu N)] (a : ℝ → ℝ) {P : Eu N → ℝ} (hP : Sm P) :
    ∫ x : Eu N, a ‖x‖ * P x = (∫ r : Ioi (0 : ℝ), a r ∂Measure.volumeIoiPow (Module.finrank ℝ (Eu N) - 1)) * ∫ w, P w ∂sg N := by
  have h1 : ∫ x : Eu N, a ‖x‖ * P x = ∫ x : ({(0)}ᶜ : Set (Eu N)), a ‖x.1‖ * P x.1 ∂((volume : Measure (Eu N)).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl fun x : Eu N ↦ a ‖x‖ * P x, restrict_compl_singleton]
  have h2 := (volume : Measure (Eu N)).measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _) (fun p : sphere (0 : Eu N) 1 × Ioi (0 : ℝ) => P p.1 * a p.2)
  rw [h1, mul_comm (∫ r : Ioi (0 : ℝ), a r ∂_)]
  refine Eq.trans ?_ (h2.trans (integral_prod_mul (fun w : sphere (0 : Eu N) 1 => P w) fun r : Ioi (0 : ℝ) => a r))
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : (x : Eu N) ≠ 0 := x.2
  show a ‖x.1‖ * P x.1 = P (‖x.1‖⁻¹ • x.1) * a ‖x.1‖
  rw [hP.homog _ (inv_pos.mpr (norm_pos_iff.mpr hx)), mul_comm]

/-- 動径の切り取り g(|x|²)（1 ≤ |x|² ≤ … の近くにだけ値をもつ、滑らかで 0 以上） -/
theorem exists_cut : ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ s, 0 ≤ g s) ∧ 0 < g 2 ∧ ∀ s, s ∉ Ioo (1 : ℝ) 3 → g s = 0 := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b, b.contDiff, fun s => b.nonneg, b.pos_of_mem_ball (by simp [b]), fun s hs => b.zero_of_le_dist ?_⟩
  show (1 : ℝ) ≤ dist s 2
  rw [Real.dist_eq]
  by_contra h
  have := abs_lt.mp (not_le.mp h)
  exact hs ⟨by linarith, by linarith⟩

/-- 補題（中）：切り取った関数は全空間で C¹ 級で、台はコンパクト -/
theorem cut_props {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h0 : ∀ s, s ∉ Ioo (1 : ℝ) 3 → g s = 0) {F : Eu N → ℝ} (hF : Sm F) :
    ContDiff ℝ 1 (fun x : Eu N => g (‖x‖ ^ 2) * F x) ∧ HasCompactSupport (fun x : Eu N => g (‖x‖ ^ 2) * F x) := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Eu N) one_pos] with y hy
      rw [h0 _ fun h => ?_, zero_mul]
      have : ‖y‖ < 1 := by simpa using hy
      nlinarith [h.1, norm_nonneg y]
    · exact ((hg.contDiffAt).comp x (contDiff_norm_sq ℝ).contDiffAt).mul (hF.smooth x hx 1)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Eu N) 2) fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine hx ?_
    show g (‖x‖ ^ 2) * F x = 0
    rw [h0 _ fun h' => ?_, zero_mul]
    nlinarith [h'.2, not_le.mp h]

/-- 補題（中）：∫_E ∂_v Φ = 0（Φ は C¹ 級で台がコンパクト） -/
theorem int_deriv_zero {Φ : Eu N → ℝ} (h1 : ContDiff ℝ 1 Φ) (h2 : HasCompactSupport Φ) (v : Eu N) :
    ∫ x, fderiv ℝ Φ x v = 0 := by
  have hc : Continuous fun x => fderiv ℝ Φ x v := (h1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hi : Integrable fun x => fderiv ℝ Φ x v :=
    hc.integrable_of_hasCompactSupport (h2.fderiv_apply ℝ v)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Eu N))) (𝕜 := ℝ) (f := fun _ => 1) (g := Φ) (v := v)
    (by simp) (by simpa using hi) (by simpa using h1.continuous.integrable_of_hasCompactSupport h2)
    (differentiable_const 1) (h1.differentiable le_rfl)
  simpa using this

/-- 補題（中）：動径の関数 a が 1/2 ≤ r ≤ 2 の外で 0 なら、a(|x|)P(x) は連続で台がコンパクト -/
theorem radial_cut {a : ℝ → ℝ} (ha : ∀ r, 0 < r → ContinuousAt a r) (h0 : ∀ r, r < 1 / 2 ∨ 2 < r → a r = 0) {P : Eu N → ℝ}
    (hP : Sm P) : Continuous (fun x : Eu N => a ‖x‖ * P x) ∧ HasCompactSupport (fun x : Eu N => a ‖x‖ * P x) := by
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Eu N) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      rw [h0 _ (Or.inl (by simpa using hy)), zero_mul]
    · exact (ContinuousAt.comp (f := fun x : Eu N => ‖x‖) (ha _ (norm_pos_iff.mpr hx)) continuous_norm.continuousAt).mul
        (hP.diff hx).continuousAt
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Eu N) 2) fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (by show a ‖x‖ * P x = 0; rw [h0 _ (Or.inr (not_le.mp h)), zero_mul])

/-- 補題（中）：∫ d_jF dσ = κ∫ u_jF dσ。κ は F にも j にもよらない -/
theorem int_d_aux [Nontrivial (Eu N)] : ∃ κ : ℝ, ∀ (F : Eu N → ℝ) (j : Fin N), Sm F →
    ∫ w, d j F w ∂sg N = κ * ∫ w, u j w * F w ∂sg N := by
  obtain ⟨g, hg, hg0, hg2, hz⟩ := exists_cut
  have hsq : ∀ r : ℝ, r < 1 / 2 ∨ 2 < r → 0 < r → r ^ 2 ∉ Icc (1 : ℝ) 3 := fun r h hr h' => by
    rcases h with h | h <;> nlinarith [h'.1, h'.2]
  have dz : ∀ s, s ∉ Icc (1 : ℝ) 3 → deriv g s = 0 := fun s hs => by
    have h1 : g =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with y hy
      exact hz y fun h => hy ⟨h.1.le, h.2.le⟩
    rw [h1.deriv_eq, deriv_const]
  let a1 : ℝ → ℝ := fun r => if 0 < r then deriv g (r ^ 2) * (2 * r) else 0
  let a2 : ℝ → ℝ := fun r => if 0 < r then g (r ^ 2) * r⁻¹ else 0
  have z1 : ∀ r, r < 1 / 2 ∨ 2 < r → a1 r = 0 := fun r h => by
    by_cases hr : 0 < r
    · simp only [a1, if_pos hr, dz _ (hsq r h hr), zero_mul]
    · simp only [a1, if_neg hr]
  have z2 : ∀ r, r < 1 / 2 ∨ 2 < r → a2 r = 0 := fun r h => by
    by_cases hr : 0 < r
    · simp only [a2, if_pos hr, hz _ fun h' => hsq r h hr ⟨h'.1.le, h'.2.le⟩, zero_mul]
    · simp only [a2, if_neg hr]
  have c1 : ∀ r, 0 < r → ContinuousAt a1 r := fun r hr => by
    have h : ContinuousAt (fun r : ℝ => deriv g (r ^ 2) * (2 * r)) r :=
      (((hg.continuous_deriv le_rfl).comp (continuous_pow 2)).mul (continuous_const.mul continuous_id)).continuousAt
    exact h.congr ((lt_mem_nhds hr).mono fun y hy => (if_pos hy).symm)
  have c2 : ∀ r, 0 < r → ContinuousAt a2 r := fun r hr => by
    have h : ContinuousAt (fun r : ℝ => g (r ^ 2) * r⁻¹) r :=
      (hg.continuous.comp (continuous_pow 2)).continuousAt.mul (continuousAt_inv₀ hr.ne')
    exact h.congr ((lt_mem_nhds hr).mono fun y hy => (if_pos hy).symm)
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ r : Ioi (0 : ℝ), a1 r ∂Measure.volumeIoiPow (Module.finrank ℝ (Eu N) - 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ r : Ioi (0 : ℝ), a2 r ∂Measure.volumeIoiPow (Module.finrank ℝ (Eu N) - 1) := ⟨_, rfl⟩
  have key : ∀ (F : Eu N → ℝ) (j : Fin N), Sm F → A * ∫ w, u j w * F w ∂sg N + C * ∫ w, d j F w ∂sg N = 0 := fun F j hF => by
    obtain ⟨k1, k2⟩ := cut_props hg hz hF
    have e := int_deriv_zero k1 k2 (eb j)
    have p : ∀ x : Eu N, x ≠ 0 → fderiv ℝ (fun x : Eu N => g (‖x‖ ^ 2) * F x) x (eb j)
        = a1 ‖x‖ * (u j x * F x) + a2 ‖x‖ * d j F x := fun x hx => by
      have hn := norm_ne_zero_iff.mpr hx
      have h1 : HasFDerivAt (fun x : Eu N => g (‖x‖ ^ 2)) (deriv g (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
        HasDerivAt.comp_hasFDerivAt x ((hg.differentiable le_rfl) _).hasDerivAt (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      rw [(h1.mul (hF.diff hx).hasFDerivAt).fderiv]
      have h2 : (2 • innerSL ℝ x) (eb j : Eu N) = 2 * x j := by
        rw [two_nsmul, ContinuousLinearMap.add_apply, innerSL_apply, inner_eb]
        ring
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, h2]
      simp only [a1, a2, if_pos (norm_pos_iff.mpr hx), u, d, smul_eq_mul]
      field_simp
      ring
    have q1 := radial_cut c1 z1 ((Sm.u j).mul hF)
    have q2 := radial_cut c2 z2 (hF.d j)
    have hae : (fun x : Eu N => fderiv ℝ (fun x : Eu N => g (‖x‖ ^ 2) * F x) x (eb j))
        =ᵐ[volume] fun x => a1 ‖x‖ * (u j x * F x) + a2 ‖x‖ * d j F x :=
      Filter.mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton (0 : Eu N))) fun x hx => p x hx
    rw [integral_congr_ae hae, integral_add (q1.1.integrable_of_hasCompactSupport q1.2)
      (q2.1.integrable_of_hasCompactSupport q2.2), polar a1 ((Sm.u j).mul hF), polar a2 (hF.d j), ← hA, ← hC] at e
    exact e
  have hC0 : C ≠ 0 := fun h => by
    have q := radial_cut (N := N) c2 z2 (Sm.const (1 : ℝ))
    have e := polar (N := N) a2 (Sm.const (1 : ℝ))
    rw [← hC, h, zero_mul] at e
    obtain ⟨v, hv⟩ := exists_ne (0 : Eu N)
    have hpos : 0 < ∫ x : Eu N, a2 ‖x‖ * 1 := by
      refine q.1.integral_pos_of_hasCompactSupport_nonneg_nonzero q.2 (fun x => ?_) (x := (√2 * ‖v‖⁻¹) • v) ?_
      · show 0 ≤ a2 ‖x‖ * 1
        rw [mul_one]
        simp only [a2]
        split_ifs with hr
        · exact mul_nonneg (hg0 _) (inv_nonneg.mpr hr.le)
        · exact le_rfl
      · have hn : ‖(√2 * ‖v‖⁻¹) • v‖ = √2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]
        have h2 : (0 : ℝ) < √2 := by positivity
        show a2 ‖(√2 * ‖v‖⁻¹) • v‖ * 1 ≠ 0
        rw [hn, mul_one]
        simp only [a2, if_pos h2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        positivity
    exact hpos.ne' e
  refine ⟨-A / C, fun F j hF => ?_⟩
  have := key F j hF
  field_simp
  linarith

/-- 球面の体積 -/
noncomputable def vol0 (N : ℕ) : ℝ := ∫ _w, (1 : ℝ) ∂sg N

theorem vol0_pos [Nontrivial (Eu N)] : 0 < vol0 N := by
  have h : 0 < (sg N) univ := by
    unfold sg
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_pos (by exact_mod_cast Module.finrank_pos.ne') (measure_ball_pos _ _ one_pos).ne'
  unfold vol0
  rw [integral_const, smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- 定理（中・主）：球面の上の部分積分 ∫ d_jF dσ = (N − 1)∫ u_jF dσ -/
theorem int_d [Nontrivial (Eu N)] {F : Eu N → ℝ} (hF : Sm F) (j : Fin N) :
    ∫ w, d j F w ∂sg N = ((N : ℝ) - 1) * ∫ w, u j w * F w ∂sg N := by
  obtain ⟨κ, hκ⟩ := int_d_aux (N := N)
  have h1 : ∑ k : Fin N, ∫ w, d k (u k) w ∂sg N = ((N : ℝ) - 1) * vol0 N := by
    rw [← integral_finset_sum _ fun k _ => ((Sm.u k).d k).int]
    unfold vol0
    rw [← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show ∑ k : Fin N, d k (u k) (w : Eu N) = ((N : ℝ) - 1) * 1
    simp only [d_u _ _ (sph_ne w), if_true, sum_sub_distrib, sum_u_sq (sph_ne w)]
    simp
  have h2 : ∑ k : Fin N, κ * ∫ w, u k w * u k w ∂sg N = κ * vol0 N := by
    rw [← mul_sum, ← integral_finset_sum _ fun k _ => ((Sm.u k).mul (Sm.u k)).int]
    unfold vol0
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => sum_u_sq (sph_ne w))
  have h3 : κ = (N : ℝ) - 1 := by
    have : κ * vol0 N = ((N : ℝ) - 1) * vol0 N := by
      rw [← h1, ← h2]
      exact sum_congr rfl fun k _ => (hκ _ k (Sm.u k)).symm
    exact mul_right_cancel₀ vol0_pos.ne' this
  rw [hκ F j hF, h3]

end CFT.SphereCalc
