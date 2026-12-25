import CFT.Foundations.HypothesisType
import CFT.Foundations.TrigFunctionField
import CFT.Quantum.ConformalTraceKey
import CFT.Quantum.ConstantAreaData
import CFT.Quantum.ReducedNeckAssembly
import CFT.Quantum.SuperpositionNoGo
import CFT.Spherical.XV27Headline

/-!
# 台帳の「完」の定理の仮定をみたす例（最後の分：首の厳密解と、面積一定の切り口）
-/

namespace CFT.NonemptyHandF

set_option maxHeartbeats 0

/-! ### 1. 微分の体の中の首：五つの式 -/

section TrigNeck

variable (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K]

open CFT.TrigField in
theorem neckH : CFT.S2.Hα (d K 0) (d K 1) (co K 0) 1 0 1 = 0 ∧ CFT.S2.Mα (d K 0) (d K 1) (co K 0) 1 0 1 = 0 ∧
    CFT.S2.ePα (d K 0) (d K 1) (co K 0) 1 0 1 = 0 ∧ CFT.S2.eKxα (d K 0) (d K 1) (co K 0) 1 0 1 = 0 ∧
    CFT.S2.eKTα (d K 0) (d K 1) (co K 0) 1 0 1 = 0 := by
  haveI := charZeroK K
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hc := co_ne K 0
  have hA : d K 0 (co K 0) = -si K 0 := by rw [d_co]; simp
  have hS : d K 0 (si K 0) = co K 0 := by rw [d_si]; simp
  have hi : d K 0 (co K 0)⁻¹ = si K 0 * (co K 0)⁻¹ ^ 2 := by
    rw [Derivation.leibniz_inv, hA, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CFT.S2.Hα, CFT.S2.Mα, CFT.S2.ePα, CFT.S2.eKxα, CFT.S2.eKTα, CFT.Propagation.Hc, CFT.Propagation.Mc,
      CFT.Propagation.Dx, hA, hS, hi, Derivation.leibniz, h2]
  field_simp <;> ring

end TrigNeck

/-- E_j の有理関数の体（定義） -/
abbrev K := FractionRing CFT.TrigField.P

/-! ### 2. 一変数の関数の偏微分 -/

theorem pE_fst {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (h : HasDerivAt g g' p.1) :
    CFT.DAlembert.pE (fun q => g q.1) p = g' := by
  have := h.comp_hasFDerivAt p hasFDerivAt_fst
  unfold CFT.DAlembert.pE
  rw [show (fun q : ℝ × ℝ => g q.1) = g ∘ Prod.fst from rfl, this.fderiv]; simp
theorem pC_fst {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (h : HasDerivAt g g' p.1) :
    CFT.DAlembert.pC (fun q => g q.1) p = 0 := by
  have := h.comp_hasFDerivAt p hasFDerivAt_fst
  unfold CFT.DAlembert.pC
  rw [show (fun q : ℝ × ℝ => g q.1) = g ∘ Prod.fst from rfl, this.fderiv]; simp
theorem pC_snd {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (h : HasDerivAt g g' p.2) :
    CFT.DAlembert.pC (fun q => g q.2) p = g' := by
  have := h.comp_hasFDerivAt p hasFDerivAt_snd
  unfold CFT.DAlembert.pC
  rw [show (fun q : ℝ × ℝ => g q.2) = g ∘ Prod.snd from rfl, this.fderiv]; simp
theorem pE_snd {g : ℝ → ℝ} {g' : ℝ} {p : ℝ × ℝ} (h : HasDerivAt g g' p.2) :
    CFT.DAlembert.pE (fun q => g q.2) p = 0 := by
  have := h.comp_hasFDerivAt p hasFDerivAt_snd
  unfold CFT.DAlembert.pE
  rw [show (fun q : ℝ × ℝ => g q.2) = g ∘ Prod.snd from rfl, this.fderiv]; simp
theorem pEc (c : ℝ) : CFT.DAlembert.pE (fun _ => c) = fun _ => 0 := by funext p; simp [CFT.DAlembert.pE]
theorem pCc (c : ℝ) : CFT.DAlembert.pC (fun _ => c) = fun _ => 0 := by funext p; simp [CFT.DAlembert.pC]
theorem KTc (c : ℝ) : CFT.ReducedAction.KTf (fun _ => c) = fun _ => 0 := by
  funext p; simp [CFT.ReducedAction.KTf, pEc]
theorem Dgc (A : ℝ × ℝ → ℝ) (c : ℝ) : CFT.ReducedAction.Dg A (fun _ => c) = fun _ => 0 := by
  funext p; simp [CFT.ReducedAction.Dg, pCc]

/-! ### 3. 首 A = cos t、R = 1、W = 0 は五つの式をみたす -/

noncomputable def cA (p : ℝ × ℝ) : ℝ := Real.cos p.1
theorem cA_c2 : ContDiff ℝ 2 cA := Real.contDiff_cos.comp contDiff_fst
theorem cA_pos {p : ℝ × ℝ} (h : p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) : 0 < cA p :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1.1, Real.pi_gt_three], by linarith [h.1.2, Real.pi_gt_three]⟩
theorem cA_K : CFT.ReducedAction.Kxf cA = fun q => Real.sin q.1 * (Real.cos q.1)⁻¹ := by
  funext p
  have : CFT.DAlembert.pE cA p = -Real.sin p.1 := pE_fst (Real.hasDerivAt_cos p.1)
  unfold CFT.ReducedAction.Kxf
  rw [this]; unfold cA; ring
theorem neck_alpha {p : ℝ × ℝ} (h : p ∈ Set.Ioo (-1 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) :
    CFT.ReducedAction.AlphaEqs 1 cA (fun _ => 1) (fun _ => 0) p := by
  have hc : Real.cos p.1 ≠ 0 := (cA_pos h).ne'
  have hK : CFT.DAlembert.pE (fun q : ℝ × ℝ => Real.sin q.1 * (Real.cos q.1)⁻¹) p
      = Real.cos p.1 * (Real.cos p.1)⁻¹ + Real.sin p.1 * (-(-Real.sin p.1) / Real.cos p.1 ^ 2) :=
    pE_fst ((Real.hasDerivAt_sin p.1).mul ((Real.hasDerivAt_cos p.1).inv hc))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [CFT.ReducedAction.aH, KTc, Dgc, pEc]
  · simp [CFT.ReducedAction.aM, KTc, Dgc, pEc]
  · simp [CFT.ReducedAction.aP, pEc, pCc]
  · unfold CFT.ReducedAction.aX
    rw [cA_K, hK]
    simp only [KTc, Dgc, pEc]
    field_simp <;> ring
  · simp [CFT.ReducedAction.aT, KTc, Dgc, pEc]

/-! ### 4. 面積一定の切り口：R = 27/28 − (448/2187) t²、W = 1/2 + (4/9) x -/

noncomputable def sR (p : ℝ × ℝ) : ℝ := 27 / 28 - 448 / 2187 * p.1 ^ 2
noncomputable def sW (p : ℝ × ℝ) : ℝ := 1 / 2 + 4 / 9 * p.2
theorem sR_c2 : ContDiff ℝ 2 sR := contDiff_const.sub (contDiff_const.mul (contDiff_fst.pow 2))
theorem sW_c2 : ContDiff ℝ 2 sW := contDiff_const.add (contDiff_const.mul contDiff_snd)
theorem gR (t : ℝ) : HasDerivAt (fun t : ℝ => 27 / 28 - 448 / 2187 * t ^ 2) (-(896 / 2187 * t)) t :=
  (((hasDerivAt_pow 2 t).const_mul (448 / 2187)).const_sub (27 / 28)).congr_deriv (by norm_num; ring)
theorem gW (t : ℝ) : HasDerivAt (fun t : ℝ => 1 / 2 + 4 / 9 * t) (4 / 9) t :=
  (((hasDerivAt_id' t).const_mul (4 / 9)).const_add (1 / 2)).congr_deriv (by norm_num)
theorem sR_E (p : ℝ × ℝ) : CFT.DAlembert.pE sR p = -(896 / 2187 * p.1) := pE_fst (gR p.1)
theorem sR_C : CFT.DAlembert.pC sR = fun _ => 0 := funext fun p => pC_fst (gR p.1)
theorem sW_C (p : ℝ × ℝ) : CFT.DAlembert.pC sW p = 4 / 9 := pC_snd (gW p.2)
theorem sW_E (p : ℝ × ℝ) : CFT.DAlembert.pE sW p = 0 := pE_snd (gW p.2)
theorem sR_D : CFT.ReducedAction.Dg (fun _ => 1) sR = fun _ => 0 := by
  funext p; simp [CFT.ReducedAction.Dg, sR_C]
theorem sR_KE : CFT.DAlembert.pE (CFT.ReducedAction.KTf sR) (0, 0) = 896 / 2187 * (28 / 27) := by
  have e : CFT.ReducedAction.KTf sR = fun q => 896 / 2187 * q.1 * (27 / 28 - 448 / 2187 * q.1 ^ 2)⁻¹ := by
    funext p; unfold CFT.ReducedAction.KTf; rw [sR_E]; unfold sR; ring
  have h0 : (27 / 28 - 448 / 2187 * (0 : ℝ) ^ 2) ≠ 0 := by norm_num
  rw [e]
  refine (pE_fst (p := (0, 0)) (((hasDerivAt_id' (0 : ℝ)).const_mul (896 / 2187)).mul ((gR 0).inv h0))).trans ?_
  norm_num
theorem s_aT : CFT.ReducedAction.aT 1 (fun _ => 1) sR sW (0, 0) = 0 := by
  unfold CFT.ReducedAction.aT
  rw [sR_KE, sR_D, Dgc]
  have h1 : CFT.ReducedAction.KTf sR (0, 0) = 0 := by unfold CFT.ReducedAction.KTf; rw [sR_E]; simp
  rw [h1]
  norm_num [sR, sW]
theorem s_aH : CFT.ReducedAction.aH 1 (fun _ => 1) sR sW (0, 0) = 0 := by
  unfold CFT.ReducedAction.aH
  have h1 : CFT.ReducedAction.KTf sR (0, 0) = 0 := by unfold CFT.ReducedAction.KTf; rw [sR_E]; simp
  have h2 : CFT.ReducedAction.Dg (fun _ => 1) sW (0, 0) = 4 / 9 := by
    unfold CFT.ReducedAction.Dg; rw [sW_C]; norm_num
  rw [sR_D, Dgc, h1, h2, sW_E]
  norm_num [sR, sW]

/-! ### 5. 二重の零座標の首：r = 1、Ω = 2/(1 + uv)²、W = 0、Dirac 場 0 -/

def Ue : Set (ℝ × ℝ) := Set.Ioo 0 2 ×ˢ Set.Ioo 0 2
theorem Ue_open : IsOpen Ue := isOpen_Ioo.prod isOpen_Ioo
theorem e_mem : ((1, 1) : ℝ × ℝ) ∈ Ue := ⟨by norm_num, by norm_num⟩
theorem e_rect : Set.Icc (1 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 1 ⊆ Ue := fun p h =>
  ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
noncomputable def ew (q : ℝ × ℝ) : ℝ := Real.log 2 - 2 * Real.log (1 + q.1 * q.2)
theorem Ue_pos {q : ℝ × ℝ} (h : q ∈ Ue) : 0 < 1 + q.1 * q.2 := by
  have := mul_pos h.1.1 h.2.1; linarith
theorem ew_c2 : ContDiffOn ℝ 2 ew Ue :=
  contDiffOn_const.sub (contDiffOn_const.mul
    ((contDiff_const.add (contDiff_fst.mul contDiff_snd)).contDiffOn.log fun _ h => (Ue_pos h).ne'))
theorem uv_fd (q : ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ => 1 + q.1 * q.2)
    (q.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
  (hasFDerivAt_fst.mul hasFDerivAt_snd).const_add 1
theorem ew_du {q : ℝ × ℝ} (h : q ∈ Ue) : CFT.EYMD.du ew q = -2 * q.2 * (1 + q.1 * q.2)⁻¹ := by
  have := (((uv_fd q).log (Ue_pos h).ne').const_mul 2).const_sub (Real.log 2)
  unfold CFT.EYMD.du
  rw [show ew = fun q => Real.log 2 - 2 * Real.log (1 + q.1 * q.2) from rfl, this.fderiv]
  simp; ring
theorem ew_dvdu {q : ℝ × ℝ} (h : q ∈ Ue) : CFT.EYMD.dv (CFT.EYMD.du ew) q = -2 / (1 + q.1 * q.2) ^ 2 := by
  have hp := (Ue_pos h).ne'
  have e : CFT.EYMD.du ew =ᶠ[nhds q] fun q => -2 * q.2 * (1 + q.1 * q.2)⁻¹ :=
    Filter.eventually_of_mem (Ue_open.mem_nhds h) fun _ h' => ew_du h'
  have k := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (-2)
  have m := k.mul ((hasDerivAt_inv hp).comp_hasFDerivAt q (uv_fd q))
  unfold CFT.EYMD.dv
  rw [e.fderiv_eq]
  have m' : HasFDerivAt (fun q : ℝ × ℝ => -2 * q.2 * (1 + q.1 * q.2)⁻¹) _ q := m
  rw [m'.fderiv]
  simp
  field_simp <;> ring
theorem ew_Om {q : ℝ × ℝ} (h : q ∈ Ue) : CFT.EYMD.Om ew q = 2 / (1 + q.1 * q.2) ^ 2 := by
  have hp := Ue_pos h
  unfold CFT.EYMD.Om ew
  rw [Real.exp_sub, Real.exp_log two_pos, two_mul, Real.exp_add, Real.exp_log hp, sq]
theorem e_du (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) : CFT.EYMD.du (fun _ => c) = fun _ => 0 := by
  funext p; simp [CFT.EYMD.du]
theorem e_dv (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) : CFT.EYMD.dv (fun _ => c) = fun _ => 0 := by
  funext p; simp [CFT.EYMD.dv]
theorem e_evol (q : ℝ × ℝ) (h : q ∈ Ue) :
    CFT.EYMD.Evol2 1 (fun _ => 1) ew (fun _ => 0) (fun _ => 0) (fun _ => 0) q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [e_dv]
  · simp [e_du]
  · simp [e_du, e_dv, CFT.EYMD.BB]
  · simp [e_du, e_dv, CFT.EYMD.BB]
  · rw [ew_dvdu h, ew_Om h]
    simp [e_du, e_dv, CFT.EYMD.BB]
    try ring
theorem e_Cuu (p : ℝ × ℝ) : CFT.EYMD.Cuu 1 (fun _ => 1) ew (fun _ => 0) (fun _ => 0) p = 0 := by
  simp [CFT.EYMD.Cuu, e_du, CFT.EYMD.tauU]
theorem e_Cvv (p : ℝ × ℝ) : CFT.EYMD.Cvv 1 (fun _ => 1) ew (fun _ => 0) (fun _ => 0) p = 0 := by
  simp [CFT.EYMD.Cvv, e_dv, CFT.EYMD.tauV]
theorem eG : (1 : ℝ) ^ 2 = 4 * Real.pi * (1 / (4 * Real.pi)) / 1 ^ 2 := by
  have := Real.pi_ne_zero
  field_simp
theorem eC : 16 * √2 * Real.pi * (1 / (4 * Real.pi)) * √(1 / (4 * √2)) ^ 2 = 1 := by
  have := Real.pi_ne_zero
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [Real.sq_sqrt (by positivity)]
  field_simp <;> ring

/-! ### 6. 跡 0 の応力：Ω = (cos η)/2 + 1/sin χ は帯の全体で 0 でなく、スカラー曲率が 0 -/

noncomputable def sO : ℝ × ℝ → ℝ := CFT.Superposition.supO (1 / 2) 1
theorem sO_ne (p : ℝ × ℝ) (h : p ∈ CFT.DAlembert.strip) : sO p ≠ 0 := by
  have hs : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have h1 : 1 ≤ 1 / Real.sin p.2 := (one_le_div hs).mpr (Real.sin_le_one _)
  have h2 := Real.neg_one_le_cos p.1
  have : 0 < sO p := by unfold sO CFT.Superposition.supO; linarith
  exact this.ne'
theorem sO_traceless : CFT.TraceKey.EinsteinTraceless 1 sO (CFT.TraceKey.ricOmega sO) := by
  rintro ⟨η, χ⟩ h θ hθ i j
  have hz : CFT.TraceKey.scalOmega sO (η, χ) θ = 0 :=
    (CFT.TraceKey.scalar_zero_iff_box sO η χ θ h.1 h.2 hθ (sO_ne _ h)).2
      ((CFT.Superposition.xiv8_superposition_headline (1 / 2) 1 1 (by norm_num) one_ne_zero one_ne_zero).1 η χ θ h.1 h.2 hθ)
  have hz' : ∑ k, ∑ l, CFT.TraceKey.gInv (sO (η, χ)) (Real.sin (η, χ).2) (Real.sin θ) k l * CFT.TraceKey.ricOmega sO (η, χ) θ k l = 0 := hz
  rw [hz, hz']; ring

/-! ### 例 -/

theorem nv_ReducedNeckAssembly_alpha_first_variation_boundary : hyp% CFT.ReducedNeckAssembly.alpha_first_variation_boundary := by
  nonvac_split
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, map_zero _, map_zero _,
      Derivation.map_one_eq_zero _, Derivation.map_one_eq_zero _, one_ne_zero, neckH K, CFT.TrigField.d K 2, fun f => CFT.TrigField.d_comm K 2 0 f,
      fun f => CFT.TrigField.d_comm K 2 1 f, Derivation.map_one_eq_zero _, trivial⟩
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, map_zero _, map_zero _,
      Derivation.map_one_eq_zero _, Derivation.map_one_eq_zero _, one_ne_zero, neckH K, CFT.TrigField.d K 2, fun f => CFT.TrigField.d_comm K 2 0 f,
      fun f => CFT.TrigField.d_comm K 2 1 f, Derivation.map_one_eq_zero _, 0, 0, trivial⟩
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, map_zero _, map_zero _,
      Derivation.map_one_eq_zero _, Derivation.map_one_eq_zero _, one_ne_zero, neckH K, CFT.TrigField.d K 2, fun f => CFT.TrigField.d_comm K 2 0 f,
      fun f => CFT.TrigField.d_comm K 2 1 f, Derivation.map_one_eq_zero _, 0, 0, trivial⟩

theorem nv_ConstantArea_constant_area_only_neck : hyp% CFT.ConstantArea.constant_area_only_neck := by
  exact ⟨Set.Ioo (-1) 1 ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ, 1, 1, one_ne_zero, one_pos, cA, fun _ => 0, cA_c2.contDiffOn,
    contDiffOn_const, fun p h => cA_pos h, fun p h => neck_alpha h, (0, 0), ⟨by norm_num, Set.mem_univ _⟩, trivial⟩

theorem nv_ConstantArea_area_starts_shrinking : hyp% CFT.ConstantArea.area_starts_shrinking := by
  exact ⟨Set.univ, isOpen_univ, 1, 27 / 28, 0, 0, one_ne_zero, fun _ => 1, sR, sW, contDiffOn_const, sR_c2.contDiffOn, sW_c2.contDiffOn,
    Set.mem_univ _, one_pos, by norm_num, Filter.Eventually.of_forall fun y => by simp [sR],
    Filter.Eventually.of_forall fun y => by rw [sR_E]; simp, by simp [CFT.DAlembert.pE], sW_E _, s_aH, s_aT,
    by rw [sW_C]; norm_num, trivial⟩

theorem nv_EYMD_xv27_headline : hyp% CFT.EYMD.xv27_headline := by
  nonvac_split
  · exact ⟨Ue, Ue_open, 1 / (4 * Real.pi), 1, √(1 / (4 * √2)), 1, by positivity, one_ne_zero, eG, eC, fun _ => 1, ew, fun _ => 0, fun _ => 0, fun _ => 0,
      contDiffOn_const, ew_c2, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, fun _ => 1, e_mem, CFT.HypothesisType.sin_one_pos.ne', trivial⟩
  · exact ⟨Ue, Ue_open, 1 / (4 * Real.pi), 1, √(1 / (4 * √2)), 1, by positivity, one_ne_zero, eG, eC, fun _ => 1, ew, fun _ => 0, fun _ => 0, fun _ => 0,
      contDiffOn_const, ew_c2, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, (1, 1), trivial⟩
  · exact ⟨Ue, Ue_open, 1 / (4 * Real.pi), 1, √(1 / (4 * √2)), 1, by positivity, one_ne_zero, eG, eC, fun _ => 1, ew, fun _ => 0, fun _ => 0, fun _ => 0,
      contDiffOn_const, ew_c2, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, e_evol, (1, 1), e_mem, trivial⟩
  · exact ⟨Ue, Ue_open, 1 / (4 * Real.pi), 1, √(1 / (4 * √2)), 1, by positivity, one_ne_zero, eG, eC, fun _ => 1, ew, fun _ => 0, fun _ => 0, fun _ => 0,
      contDiffOn_const, ew_c2, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, e_evol, 1, 1, 1, 1, e_rect, fun u _ => e_Cuu _, fun v _ => e_Cvv _, (1, 1), ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, trivial⟩
  · exact ⟨Ue, Ue_open, 1 / (4 * Real.pi), 1, √(1 / (4 * √2)), 1, by positivity, one_ne_zero, eG, eC, fun _ => 1, ew, fun _ => 0, fun _ => 0, fun _ => 0,
      contDiffOn_const, ew_c2, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, e_evol, 1, 1, 1, 1, e_rect, fun u _ => e_Cuu _, fun v _ => e_Cvv _, (1, 1), ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, fun _ => 1, rfl, CFT.HypothesisType.sin_one_pos.ne', trivial⟩

theorem nv_TraceKey_trace_equation : hyp% CFT.TraceKey.trace_equation := by
  exact ⟨1, sO, CFT.TraceKey.ricOmega sO, sO_ne, sO_traceless, 0, 1, 1, one_pos, CFT.HypothesisType.one_lt_pi,
    CFT.HypothesisType.sin_one_pos.ne', trivial⟩

end CFT.NonemptyHandF
