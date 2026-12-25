import CFT.Foundations.HypothesisType
import CFT.Foundations.TrigFunctionField
import CFT.Junction.IsraelJunctionFromCurvature
import CFT.Junction.IsraelTimelikeObstructionAssembly
import CFT.Quantum.AreaRadiusDAlembert
import CFT.Quantum.CapOrbitGroup
import CFT.Quantum.CapOrbitSolutions
import CFT.Quantum.CapPhaseGauge
import CFT.Quantum.CapQuantumStates
import CFT.Quantum.ConformalKillingAnsatzNecessity
import CFT.Quantum.ConformalTraceKey
import CFT.Quantum.ConstraintAlgebra
import CFT.Quantum.ConstraintUniqueness
import CFT.Quantum.LorentzFrameDirac
import CFT.Quantum.NeckUniqueOnStrip
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Quantum.OscillatorSl2
import CFT.Quantum.ResidualGauge
import CFT.Quantum.S3DiracHeadline
import CFT.Quantum.S3DiracSquare
import CFT.Quantum.SuperpositionNoGo
import CFT.Quantum.TwistDiracAction
import CFT.Quantum.TwistDiracAssembly
import CFT.Quantum.TwistDiracLevels
import CFT.Quantum.TwistDiracSpacetime
import CFT.Quantum.TwoQuantumNumbers
import CFT.Quantum.TwoQuantumNumbersFull
import CFT.Spherical.ClaimAssemblyXV19To28
import CFT.Spherical.EYMDReduction
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.SemiclassicalThroatAssembly
import CFT.Unification.XV15BirkhoffRNAssembly

/-!
# 台帳の「完」の定理の仮定をみたす例（XI〜XV の厳密解を使うもの、と I〜V の残り）
-/

namespace CFT.NonemptyHandE

set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 400000

/-! ### 共通の部品 -/

/-- E_j の有理関数の体（定義） -/
abbrev K := FractionRing CFT.TrigField.P

theorem neck_sphN : CFT.S4.SphN (CFT.TrigField.d K) (CFT.TrigField.co K 0) 1 (CFT.TrigField.si K 2) (CFT.TrigField.co K 2) := by
  constructor
  case hO => exact CFT.TrigField.co_ne K 0
  case hr => exact one_ne_zero
  case hs => exact CFT.TrigField.si_ne K 2
  case comm => exact CFT.TrigField.d_comm K
  all_goals simp [CFT.TrigField.d_co, CFT.TrigField.d_si, Derivation.leibniz]

/-! 主系列の重さ 0 のベクトルと、離散系列の最低の重さのベクトル -/
theorem ps_ne : (Finsupp.single 0 1 : ℤ →₀ ℂ) ≠ 0 := by
  rw [Ne, Finsupp.single_eq_zero]; exact one_ne_zero
theorem ps_H : CFT.TwoN.pH 0 (Finsupp.single 0 1) = (0 : ℂ) • (Finsupp.single 0 1 : ℤ →₀ ℂ) := by
  rw [CFT.TwoN.pH, CFT.TwoN.sh_single]; simp
theorem ps_H' : CFT.TwoN.pH 0 (Finsupp.single 0 1) = ((0 : ℝ) : ℂ) • (Finsupp.single 0 1 : ℤ →₀ ℂ) := by
  rw [ps_H, Complex.ofReal_zero]
theorem lv_ne : (Finsupp.single 0 1 : ℕ →₀ ℂ) ≠ 0 := by
  rw [Ne, Finsupp.single_eq_zero]; exact one_ne_zero
theorem lv_F : CFT.TwoN.Osc.lF (Finsupp.single 0 1) = 0 := by
  rw [CFT.TwoN.Osc.lF, CFT.TwoN.sh_single]; simp [CFT.TwoN.Osc.be]
theorem lv_H' : CFT.TwoN.Osc.lH (Finsupp.single 0 1) = ((1 / 4 : ℝ) : ℂ) • (Finsupp.single 0 1 : ℕ →₀ ℂ) := by
  rw [CFT.TwoN.Osc.lH, CFT.TwoN.sh_single, Finsupp.smul_single, smul_eq_mul]
  congr 1; push_cast; ring
theorem lv_H : CFT.TwoN.Osc.lH (Finsupp.single 0 1) = (1 / 4 : ℂ) • (Finsupp.single 0 1 : ℕ →₀ ℂ) := by
  rw [lv_H']; push_cast; rfl

/-! 首の静的な揺らぎ u₁ = e^{−s/2} cos(√3 s/2) -/
noncomputable def d1 (s : ℝ) : ℝ := -(1 / 2) * CFT.TwoN.u1 s - CFT.TwoN.om * CFT.TwoN.u2 s
noncomputable def d2 (s : ℝ) : ℝ := -(1 / 2) * d1 s - CFT.TwoN.om * (-(1 / 2) * CFT.TwoN.u2 s + CFT.TwoN.om * CFT.TwoN.u1 s)
theorem d1_h (s : ℝ) : HasDerivAt CFT.TwoN.u1 (d1 s) s := (CFT.TwoN.u_deriv s).1
theorem d2_h (s : ℝ) : HasDerivAt d1 (d2 s) s :=
  ((CFT.TwoN.u_deriv s).1.const_mul _).sub ((CFT.TwoN.u_deriv s).2.const_mul _)
theorem d_eq (s : ℝ) : d2 s + d1 s + CFT.TwoN.u1 s = 0 := by
  unfold d2 d1
  linear_combination -CFT.TwoN.u1 s * CFT.TwoN.om_sq
theorem u1_0 : CFT.TwoN.u1 0 ≠ 0 := by simp [CFT.TwoN.u1]
theorem u1_cas : CFT.TwoN.cas CFT.TwoN.eP CFT.TwoN.eD CFT.TwoN.eK (CFT.TwoN.lift1 CFT.TwoN.u1 fun k => (CFT.TwoN.u_smooth k).1)
    = -CFT.TwoN.lift1 CFT.TwoN.u1 fun k => (CFT.TwoN.u_smooth k).1 :=
  (CFT.TwoN.static_weight.2.2.2 _ _).2 ⟨1, 0, fun s => by ring⟩

theorem r_inj (i j : Fin 4) (h : i ≠ j) : (i : ℝ) + 1 ≠ (j : ℝ) + 1 := fun h' =>
  h (Fin.ext (by exact_mod_cast add_right_cancel h'))

/-! 足し合わせ Ω = cos η + 1/sin χ の範囲 -/
def U0 : Set (ℝ × ℝ) := Set.Ioo (-1) 1 ×ˢ Set.Ioo 1 2
theorem U0_open : IsOpen U0 := isOpen_Ioo.prod isOpen_Ioo
theorem U0_mem : ((1 / 2, 3 / 2) : ℝ × ℝ) ∈ U0 := ⟨by norm_num, by norm_num⟩
theorem U0_sub : U0 ⊆ CFT.DAlembert.strip := fun p h =>
  ⟨by linarith [h.2.1], by linarith [h.2.2, Real.pi_gt_three]⟩
theorem U0_ne (p : ℝ × ℝ) (h : p ∈ U0) : CFT.Superposition.supO 1 1 p ≠ 0 := by
  have h1 : 0 < Real.cos p.1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [h.1.1, Real.pi_gt_three], by linarith [h.1.2, Real.pi_gt_three]⟩
  have h2 : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi (U0_sub h).1 (U0_sub h).2
  unfold CFT.Superposition.supO
  positivity
theorem cos_th : Real.cos (3 / 2) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'

/-! 首 Ω = 1/sin χ -/
theorem sin_ne (p : ℝ × ℝ) (h : p ∈ CFT.DAlembert.strip) : Real.sin p.2 ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
theorem neckO_c2 : ContDiffOn ℝ 2 (CFT.NeckIsometry.neckO 1) CFT.DAlembert.strip :=
  contDiffOn_const.div (Real.contDiff_sin.comp contDiff_snd).contDiffOn sin_ne
theorem neckO_ne (p : ℝ × ℝ) (h : p ∈ CFT.DAlembert.strip) : CFT.NeckIsometry.neckO 1 p ≠ 0 :=
  div_ne_zero one_ne_zero (sin_ne p h)
theorem neck_area (p : ℝ × ℝ) (h : p ∈ CFT.DAlembert.strip) : CFT.TraceKey.areaR (CFT.NeckIsometry.neckO 1) p = 1 :=
  div_mul_cancel₀ _ (sin_ne p h)
theorem wave_const {f : ℝ × ℝ → ℝ} {c : ℝ} (h : ∀ q ∈ CFT.DAlembert.strip, f q = c) (p : ℝ × ℝ)
    (hp : p ∈ CFT.DAlembert.strip) : CFT.DAlembert.pEE f p = CFT.DAlembert.pCC f p := by
  have h1 : ∀ q ∈ CFT.DAlembert.strip, fderiv ℝ f q = 0 := fun q hq => by
    have e : f =ᶠ[nhds q] fun _ => c := Filter.eventually_of_mem (CFT.DAlembert.isOpen_strip.mem_nhds hq) h
    rw [e.fderiv_eq, fderiv_const_apply]
  have h2 : fderiv ℝ (fderiv ℝ f) p = 0 := by
    have e : fderiv ℝ f =ᶠ[nhds p] fun _ => 0 := Filter.eventually_of_mem (CFT.DAlembert.isOpen_strip.mem_nhds hp) h1
    rw [e.fderiv_eq, fderiv_const_apply]
  unfold CFT.DAlembert.pEE CFT.DAlembert.pCC
  rw [h2]; rfl

/-! 帽子 Ω = cos η、W = cos χ -/
noncomputable def capO (q : ℝ × ℝ) : ℝ := 1 * Real.cos q.1
noncomputable def capW' (q : ℝ × ℝ) : ℝ := Real.cos q.2
theorem capO_c2 : ContDiffOn ℝ 2 capO CFT.CapLinear.capDom :=
  (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst)).contDiffOn
theorem capW_c2 : ContDiffOn ℝ 2 capW' CFT.CapLinear.capDom := (Real.contDiff_cos.comp contDiff_snd).contDiffOn
theorem capDom_open : IsOpen CFT.CapLinear.capDom :=
  ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
theorem orb_ne : CFT.NeckIsometry.orbO 1 CFT.NeckIsometry.e0 CFT.NeckIsometry.e2 (0, 1) ≠ 0 := by
  rw [(CFT.NeckIsometry.cap_eq 1 0 1).1]; simp
noncomputable def xi0 (i : Fin 4) (p : CFT.Residual.E4) : ℝ :=
  ![CFT.NeckIsometry.spanA 1 0 0 (p 0) (p 1), CFT.NeckIsometry.spanB 0 0 (p 0) (p 1), 0 * Real.cos (p 3) + 0 * Real.sin (p 3),
    0 + Real.cos (p 2) * (Real.sin (p 2))⁻¹ * (-(0 * Real.sin (p 3)) + 0 * Real.cos (p 3))] i
theorem xi0_std : CFT.Residual.IsStandard xi0 1 0 0 0 0 0 := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
theorem dom0 : (![0, 1, 1, 0] : CFT.Residual.E4) ∈ CFT.Residual.dom :=
  ⟨⟨one_pos, CFT.HypothesisType.one_lt_pi⟩, ⟨one_pos, CFT.HypothesisType.one_lt_pi⟩⟩

/-! 正準形式：場 1 + x と、両端で 0 になる x(1 − x) -/
def zz : CFT.Canon.Fld := fun _ x => 1 + x
def nz (x : ℝ) : ℝ := x * (1 - x)
theorem zz_good : CFT.Canon.Good 0 1 zz :=
  ⟨fun _ => contDiff_const.add contDiff_id, fun x h => by have := h.1; show 1 + x ≠ 0; linarith,
    fun x h => by have := h.1; show 1 + x ≠ 0; linarith⟩
theorem zz_d : deriv (zz 1) (1 / 2) ≠ 0 := by
  have : HasDerivAt (zz 1) 1 (1 / 2) := (hasDerivAt_id' (1 / 2 : ℝ)).const_add 1
  rw [this.deriv]; exact one_ne_zero
theorem nzc : CFT.Canon.C3 nz := contDiff_id.mul (contDiff_const.sub contDiff_id)
theorem c0 : CFT.Canon.C3 fun _ => 0 := contDiff_const
theorem nz2 : CFT.Canon.C3 fun x => nz x / 2 := nzc.div_const 2
theorem nz3 (s : ℝ) : CFT.Canon.C3 fun x => s * nz x / 2 := (contDiff_const.mul nzc).div_const 2
theorem nz0 : nz 0 = 0 ∧ nz 1 = 0 := ⟨by simp [nz], by simp [nz]⟩

theorem capMode : ∃ u v : ℝ → ℂ, CFT.TwistDirac.CapSol (√3) u v ∧ CFT.TwistDirac.PoleZero u ∧ CFT.TwistDirac.PoleZero v ∧
    ∃ χ ∈ Set.Ioo 0 Real.pi, u χ ≠ 0 ∨ v χ ≠ 0 :=
  (CFT.TwistDirac.cap_levels_iff (√3)).2 ⟨2, by norm_num, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

theorem mF : ContDiffOn ℝ 2 (CFT.CapLinear.modeF 1 1 1) CFT.CapLinear.capDom := by
  obtain ⟨h1, -, -⟩ := CFT.CapLinear.mode_partials 1 1 1
  exact h1.contDiffOn
theorem mW : ContDiffOn ℝ 2 (CFT.CapLinear.modeW 1 1) CFT.CapLinear.capDom := by
  obtain ⟨-, h2, -⟩ := CFT.CapLinear.mode_partials 1 1 1
  exact h2.contDiffOn
theorem cdom : ((0, 1) : ℝ × ℝ) ∈ CFT.CapLinear.capDom :=
  ⟨⟨by linarith [Real.pi_pos], by positivity⟩, one_pos, CFT.HypothesisType.one_lt_pi⟩

/-- 帽子の角 χ = 2 arctan s（定義） -/
noncomputable def capPf (s : ℝ) : ℝ := 2 * Real.arctan s
theorem capI {s : ℝ} (hs : 0 < s) : capPf s ∈ Set.Ioo 0 Real.pi := by
  have h1 : 0 < Real.arctan s := by
    have := Real.arctan_strictMono hs
    rwa [Real.arctan_zero] at this
  have h2 := Real.arctan_lt_pi_div_two s
  exact ⟨by unfold capPf; linarith, by unfold capPf; linarith⟩
theorem capR {s : ℝ} (hs : 0 < s) : Real.sin (capPf s) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (capI hs).1 (capI hs).2).ne'
theorem capP {s : ℝ} (hs : 0 < s) : HasDerivAt capPf (Real.sin (capPf s) / s) s := by
  have h : Real.sin (capPf s) / s = 2 * (1 / (1 + s ^ 2)) := by
    have hp : 0 < 1 + s ^ 2 := by positivity
    have hq : √(1 + s ^ 2) * √(1 + s ^ 2) = 1 + s ^ 2 := Real.mul_self_sqrt hp.le
    have hr := (Real.sqrt_pos.mpr hp).ne'
    unfold capPf
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    rw [show 2 * (s / √(1 + s ^ 2)) * (1 / √(1 + s ^ 2)) = 2 * s / (√(1 + s ^ 2) * √(1 + s ^ 2)) by field_simp, hq]
    field_simp <;> ring
  rw [h]
  exact (Real.hasDerivAt_arctan s).const_mul 2
theorem capS (ρ : ℝ) (h : ρ ∈ Set.Ioo 0 Real.pi) : ∃ s, 0 < s ∧ capPf s = ρ := by
  refine ⟨Real.tan (ρ / 2), Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.1]) (by linarith [h.2]), ?_⟩
  unfold capPf
  rw [Real.arctan_tan (by linarith [h.1, Real.pi_pos]) (by linarith [h.2])]; ring
theorem nrp : 0 < CFT.TwistDirac.nr ![1, 0, 0] := by
  unfold CFT.TwistDirac.nr
  exact Real.sqrt_pos.mpr (by norm_num [CFT.FrameDirac.rr])

/-! ### 例 -/

theorem nv_TwoN_xiv7_headline : hyp% CFT.TwoN.xiv7_headline := by
  nonvac_split
  · exact ⟨(ℤ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.pH 0, CFT.TwoN.pE 0 CFT.TwoN.om, CFT.TwoN.pF 0 CFT.TwoN.om,
      CFT.TwoN.principal_shift_unitary 0 CFT.TwoN.om, trivial⟩
  · exact ⟨(ℕ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.Osc.lH, CFT.TwoN.Osc.lE, CFT.TwoN.Osc.lF, CFT.TwoN.Osc.level_unitary, Finsupp.single 0 1, 1 / 4, lv_ne, lv_F, lv_H, trivial⟩
  · exact ⟨(ℤ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.pH 0, CFT.TwoN.pE 0 CFT.TwoN.om, CFT.TwoN.pF 0 CFT.TwoN.om,
      CFT.TwoN.principal_shift_unitary 0 CFT.TwoN.om, Finsupp.single 0 1, 0, ps_ne, ps_H, CFT.TwoN.principal_shift_minusOne 0 _, 0, trivial⟩
  · exact ⟨CFT.TwoN.u1, d1, d2, fun k => (CFT.TwoN.u_smooth k).1, d1_h, d2_h, ⟨0, u1_0⟩, u1_cas, trivial⟩

theorem nv_TwoN_xiv7_full : hyp% CFT.TwoN.xiv7_full := by
  nonvac_split
  · exact ⟨1, one_pos, (ℤ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.pH 0, CFT.TwoN.pE 0 CFT.TwoN.om, CFT.TwoN.pF 0 CFT.TwoN.om,
      CFT.TwoN.principal_shift_unitary 0 CFT.TwoN.om, Finsupp.single 0 1, 0, ps_ne, ps_H', CFT.TwoN.principal_shift_minusOne 0 _, trivial⟩

theorem nv_TwoN_Osc_flip_unitary : hyp% CFT.TwoN.Osc.flip_unitary := by
  exact ⟨(ℤ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.pH 0, CFT.TwoN.pE 0 CFT.TwoN.om, CFT.TwoN.pF 0 CFT.TwoN.om,
      CFT.TwoN.principal_shift_unitary 0 CFT.TwoN.om, trivial⟩

theorem nv_TwoN_minusOne_principal : hyp% CFT.TwoN.minusOne_principal := by
  exact ⟨(ℤ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.pH 0, CFT.TwoN.pE 0 CFT.TwoN.om, CFT.TwoN.pF 0 CFT.TwoN.om,
      CFT.TwoN.principal_shift_unitary 0 CFT.TwoN.om, Finsupp.single 0 1, ps_ne, 0, ps_H', CFT.TwoN.principal_shift_minusOne 0 _, trivial⟩

theorem nv_TwoN_lowest_weight : hyp% CFT.TwoN.lowest_weight := by
  exact ⟨(ℕ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.Osc.lH, CFT.TwoN.Osc.lE, CFT.TwoN.Osc.lF, CFT.TwoN.Osc.level_unitary, Finsupp.single 0 1, lv_ne, 1 / 4, lv_F, lv_H, trivial⟩

theorem nv_TwoN_levels : hyp% CFT.TwoN.levels := by
  exact ⟨(ℕ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.Osc.lH, CFT.TwoN.Osc.lE, CFT.TwoN.Osc.lF, CFT.TwoN.Osc.level_unitary, Finsupp.single 0 1, 1 / 4, lv_F, lv_H', 0, trivial⟩

theorem nv_TwoN_minusOne_two_sided : hyp% CFT.TwoN.minusOne_two_sided := by
  exact ⟨(ℤ →₀ ℂ), inferInstance, inferInstance, CFT.TwoN.fip, CFT.TwoN.pH 0, CFT.TwoN.pE 0 CFT.TwoN.om, CFT.TwoN.pF 0 CFT.TwoN.om,
      CFT.TwoN.principal_shift_unitary 0 CFT.TwoN.om, Finsupp.single 0 1, ps_ne, 0, ps_H, CFT.TwoN.principal_shift_minusOne 0 _, 0, trivial⟩

theorem nv_TwoN_static_nodes : hyp% CFT.TwoN.static_nodes := by
  exact ⟨CFT.TwoN.u1, d1, d2, d1_h, d2_h, d_eq, ⟨0, u1_0⟩, trivial⟩

/-- 4 番目の仮定（W の方程式）を外した残りをみたす例 -/
theorem nv_OQ_oq_no_superposition : hypExcept% CFT.OQ.oq_no_superposition 4 := by
  exact ⟨1, 1, 1, 1, fun i => (((i : ℝ) + 1) ^ 2 - 2) / 2, fun i => (i : ℝ) + 1, one_ne_zero, r_inj, fun i => by ring, trivial⟩

/-- 13 番目の仮定（uv 成分の式）を外した残りをみたす例 -/
theorem nv_SemiclassicalThroat_no_superposition_pointwise : hypExcept% CFT.SemiclassicalThroat.no_superposition_pointwise 13 := by
  refine ⟨1, 1, 1, 1, 1, fun i => (((i : ℝ) + 1) ^ 2 - 2) / 2, fun _ => 1, fun i => -((i : ℝ) + 1),
    fun i => √((i : ℝ) + 2), fun i => -1 / (2 * √((i : ℝ) + 2) * ((i : ℝ) + 1)),
    fun i => (4 + 2 * ((((i : ℝ) + 1) ^ 2 - 2) / 2)) / (4 * √((i : ℝ) + 2) * ((i : ℝ) + 1)), one_ne_zero, one_ne_zero, by norm_num,
    one_ne_zero, one_ne_zero, one_ne_zero, fun _ => one_ne_zero, fun i j h h' => r_inj i j h (neg_injective h'),
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, trivial⟩ <;>
  · have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have h1 : √((i : ℝ) + 2) ^ 2 = (i : ℝ) + 2 := Real.sq_sqrt (by linarith)
    have h2 : √((i : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have h3 : (i : ℝ) + 1 ≠ 0 := by linarith
    beta_reduce
    rw [h1]
    first
      | ring1
      | (field_simp; ring1)
      | (field_simp; done)

theorem nv_Superposition_no_superposition : hyp% CFT.Superposition.no_superposition := by
  exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, ⟨_, U0_mem⟩, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, trivial⟩

/-- 8 番目の仮定（Einstein–YM の方程式）を外した残りをみたす例 -/
theorem nv_Superposition_forced_relations : hypExcept% CFT.Superposition.forced_relations 8 := by
  exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, 1 / 2, 3 / 2, U0_mem, CFT.HypothesisType.sin_half_pos.ne', cos_th, trivial⟩

/-- 8 番目の仮定を外した残りをみたす例。枝 (2) では Einstein–YM の方程式、枝 (3) では Ω ≠ 0 が外れる。
    枝ごとに見た形は `CFT.NonemptySuperposition.superposition_nonempty` -/
theorem nv_Superposition_xiv8_superposition_headline : hypExcept% CFT.Superposition.xiv8_superposition_headline 8 := by
  nonvac_split
  · exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, 1 / 2, 3 / 2, U0_mem, trivial⟩
  · exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, U0_sub, fun _ _ => differentiableAt_const _, U0_ne, 1 / 2, 3 / 2, U0_mem, CFT.HypothesisType.sin_half_pos.ne', cos_th, trivial⟩
  · exact ⟨1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, fun _ => 0, U0, U0_open, ⟨_, U0_mem⟩, U0_sub, fun _ _ => differentiableAt_const _, trivial⟩

theorem nv_TraceKey_xv2_area_radius_headline : hyp% CFT.TraceKey.xv2_area_radius_headline := by
  nonvac_split
  · exact ⟨CFT.NeckIsometry.neckO 1, neckO_c2, neckO_ne, fun p hp => wave_const (c := 1) (fun q hq => neck_area q hq) p hp, trivial⟩

theorem nv_TraceKey_xv2_area_radius_at : hyp% CFT.TraceKey.xv2_area_radius_at := by
  nonvac_split
  · exact ⟨CFT.NeckIsometry.neckO 1, neckO_c2, fun p hp => wave_const (c := 1) (fun q hq => neck_area q hq) p hp, trivial⟩

theorem nv_DAlembert_dalembert_general : hyp% CFT.DAlembert.dalembert_general := by
  exact ⟨fun _ => 1, contDiffOn_const, fun p hp => wave_const (c := 1) (fun _ _ => rfl) p hp, trivial⟩

theorem nv_DAlembert_dalembert_pole_iff : hyp% CFT.DAlembert.dalembert_pole_iff := by
  exact ⟨fun _ => 1, contDiffOn_const, fun p hp => wave_const (c := 1) (fun _ _ => rfl) p hp, trivial⟩

theorem nv_Residual_xv6_headline : hyp% CFT.Residual.xv6_headline := by
  nonvac_split
  · exact ⟨1, one_ne_zero, xi0, 1, 0, 0, 0, 0, 0, xi0_std, fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, ![0, 1, 1, 0], dom0, 0, 0, trivial⟩
  · exact ⟨1, one_ne_zero, xi0, 1, 0, 0, 0, 0, 0, xi0_std, fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, ![0, 1, 1, 0], dom0, 0, 0, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 0, 0, by intro η χ _ _; simp [CFT.NeckIsometry.spanA, CFT.NeckIsometry.spanB], trivial⟩
  · exact ⟨1, one_ne_zero, _, inferInstance, inferInstance, LieHom.id, fun x => ⟨x, rfl⟩, fun c h y => by
      rw [show c = 0 from h, zero_lie], trivial⟩
  · exact ⟨1, one_ne_zero, CFT.CapLinear.capDom, capDom_open, CFT.Residual.capDom_sub, capO, capW', capW', capO_c2, (CFT.Residual.cap_solves one_ne_zero).2, capW_c2, capW_c2,
      (CFT.Residual.cap_solves one_ne_zero).1, trivial⟩
  · exact ⟨1, one_ne_zero, CFT.CapLinear.capDom, capDom_open, CFT.Residual.capDom_sub, capO, capW', capW', capO_c2, (CFT.Residual.cap_solves one_ne_zero).2, capW_c2, capW_c2,
      (CFT.Residual.cap_solves one_ne_zero).1, (CFT.Residual.cap_solves one_ne_zero).1, (0, 1), cdom, trivial⟩
  · exact ⟨1, one_ne_zero, CFT.CapLinear.capDom, capDom_open, CFT.Residual.capDom_sub, capO, capW', capW', capO_c2, (CFT.Residual.cap_solves one_ne_zero).2, capW_c2, capW_c2,
      (CFT.Residual.cap_solves one_ne_zero).1, (CFT.Residual.cap_solves one_ne_zero).1, {(0, 1)}, isPreconnected_singleton, Set.singleton_subset_iff.mpr cdom, fun p hp => by
      rw [Set.mem_singleton_iff.mp hp]; exact CFT.HypothesisType.cos_one_pos.ne', trivial⟩

theorem nv_ConformalKilling_conformal_killing_ansatz_necessity_assembly : hyp% CFT.ConformalKilling.conformal_killing_ansatz_necessity_assembly := by
  nonvac_split
  · refine ⟨fun _ _ θ _ => θ, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun h => ?_, trivial⟩
    have := h (fun η _ _ _ => η) (by intros; rfl) 0 0 1 0
    simp [CFT.ConformalKilling.actionOn4] at this
  · exact ⟨fun _ _ _ _ => 1, fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0, by constructor <;> intros <;> first | exact continuous_const | (simp; done) | (simp; exact continuous_const),
      ⟨by intros; simp [CFT.ConformalKilling.actionOn4], by intros; simp [CFT.ConformalKilling.actionOn4]⟩, trivial⟩

theorem nv_NeckIsometry_xv7_headline_strip : hyp% CFT.NeckIsometry.xv7_headline_strip := by
  nonvac_split
  · exact ⟨1, one_pos, 0, 0, 0, by intro η χ _ _; simp [CFT.NeckInvariant.deltaOmega, CFT.NeckIsometry.spanA, CFT.NeckIsometry.spanB],
      by intro η χ _ _; simp [CFT.NeckInvariant.deltaW, CFT.NeckIsometry.spanA, CFT.NeckIsometry.spanB], trivial⟩
  · exact ⟨1, one_pos, CFT.NeckIsometry.e0, CFT.NeckIsometry.e2, CFT.NeckIsometry.CapOrbit.cap, 0, 1, one_pos, CFT.HypothesisType.one_lt_pi, 1, CFT.HypothesisType.sin_one_pos.ne', orb_ne, trivial⟩
  · exact ⟨1, one_pos, CFT.NeckIsometry.e0, CFT.NeckIsometry.e2, CFT.NeckIsometry.CapOrbit.cap, 0, 1, one_pos, CFT.HypothesisType.one_lt_pi, trivial⟩

theorem nv_NeckIsometry_xv7_headline : hyp% CFT.NeckIsometry.xv7_headline := by
  nonvac_split
  · exact ⟨1, one_ne_zero, 0, 0, 0, by intro η χ _ _; simp [CFT.NeckInvariant.deltaOmega, CFT.NeckIsometry.spanA, CFT.NeckIsometry.spanB],
      by intro η χ _ _; simp [CFT.NeckInvariant.deltaW, CFT.NeckIsometry.spanA, CFT.NeckIsometry.spanB], trivial⟩
  · exact ⟨1, one_ne_zero, CFT.NeckIsometry.e0, CFT.NeckIsometry.e2, CFT.NeckIsometry.CapOrbit.cap, 0, 1, one_pos, CFT.HypothesisType.one_lt_pi, 1, CFT.HypothesisType.sin_one_pos.ne', orb_ne, trivial⟩
  · exact ⟨1, one_ne_zero, CFT.NeckIsometry.e0, CFT.NeckIsometry.e2, CFT.NeckIsometry.CapOrbit.cap, 0, 1, one_pos, CFT.HypothesisType.one_lt_pi, trivial⟩

theorem nv_NeckIsometry_orbit_eym : hyp% CFT.NeckIsometry.orbit_eym := by
  nonvac_split
  · exact ⟨1, CFT.NeckIsometry.e0, CFT.NeckIsometry.e2, CFT.NeckIsometry.ortho_cap, 0, 1, one_pos, CFT.HypothesisType.one_lt_pi, 1, CFT.HypothesisType.sin_one_pos.ne', orb_ne, trivial⟩
  · exact ⟨1, CFT.NeckIsometry.e0, CFT.NeckIsometry.e2, CFT.NeckIsometry.ortho_cap, 0, 1, one_pos, CFT.HypothesisType.one_lt_pi, trivial⟩

theorem nv_CapPhase_solutions_isotropic : hyp% CFT.CapPhase.solutions_isotropic := by
  exact ⟨1, one_ne_zero, CFT.CapLinear.modeF 1 1 1, CFT.CapLinear.modeW 1 1, CFT.CapLinear.modeF 1 1 1, CFT.CapLinear.modeW 1 1, mF, mW, mF, mW, (CFT.CapLinear.x11_headline 1 one_ne_zero).1 1 1 1, (CFT.CapLinear.x11_headline 1 one_ne_zero).1 1 1 1, 0, by linarith [Real.pi_pos], by positivity, trivial⟩

theorem nv_CapPhase_gauge_lagrangian : hyp% CFT.CapPhase.gauge_lagrangian := by
  nonvac_split
  · exact ⟨1, 0, one_ne_zero, by simp, 0, 0, 0, by funext i; fin_cases i <;> (simp [CFT.CapPhase.gv]; try rfl), trivial⟩
  · exact ⟨1, 0, one_ne_zero, by simp, 0, fun B => by rw [CFT.CapPhase.om6_eq]; simp, trivial⟩

theorem nv_Canon_xv12_headline : hyp% CFT.Canon.xv12_headline := by
  nonvac_split
  · exact ⟨1, one_ne_zero, Set.univ, isOpen_univ, √(4 * Real.pi), (Real.sqrt_pos.mpr (by positivity)).ne', by
      rw [Real.sq_sqrt (by positivity), one_pow, div_self (by positivity)], fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, (0, 0), Set.mem_univ _, one_pos, one_pos, one_pos, 0, le_rfl, Real.pi_pos.le, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, nz, nz, nzc, nzc, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, CFT.Canon.Con 1 0 1 nz (fun _ => 0) nz, CFT.Canon.cG 1 nz (fun _ => 0) nz zz, CFT.Canon.cG 1 nz (fun _ => 0) nz zz, CFT.Canon.con_grad 1 zero_le_one zz_good nzc c0 nzc, CFT.Canon.con_grad 1 zero_le_one zz_good nzc c0 nzc, 0, 1 / 2, by norm_num, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, nz, nz, nz, nz, nzc, nzc, nzc, nzc, nz0, nz0, nz0, nz0, CFT.Canon.cG 1 nz (fun _ => 0) nz zz, CFT.Canon.cG 1 nz (fun _ => 0) nz zz, CFT.Canon.con_grad 1 zero_le_one zz_good nzc c0 nzc, CFT.Canon.con_grad 1 zero_le_one zz_good nzc c0 nzc, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, 1 / 2, by norm_num, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, 1 / 2, by norm_num, zz_d, trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, 1 / 2, by norm_num, by norm_num [zz], trivial⟩
  · exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, trivial⟩

theorem nv_Canon_chiral_algebra : hyp% CFT.Canon.chiral_algebra := by
  exact ⟨1, one_ne_zero, 0, 1, zero_le_one, zz, zz_good, 1, by norm_num, nz, nz, nzc, nzc, nz0, nz0, _, _, _, CFT.Canon.con_grad 1 zero_le_one zz_good c0 nz2 (nz3 1), CFT.Canon.con_grad 1 zero_le_one zz_good c0 nz2 (nz3 1), CFT.Canon.con_grad 1 zero_le_one zz_good c0 nz2 (nz3 (-1)), trivial⟩

theorem nv_Canon_riccati_form : hyp% CFT.Canon.riccati_form := by
  exact ⟨1, one_ne_zero, 0, 1, zz, zz_good, 1 / 2, by norm_num, 1, by norm_num, trivial⟩

theorem nv_XV15Assembly_xv15_slice_mass_const_F : hyp% CFT.XV15Assembly.xv15_slice_mass_const_F := by
  have hs : ∀ x : ℝ, 0 < √(1 + x ^ 2) := fun x => Real.sqrt_pos.mpr (by positivity)
  have h2 : ∀ x : ℝ, 1 + x ^ 2 = √(1 + x ^ 2) ^ 2 := fun x => (Real.sq_sqrt (by positivity)).symm
  nonvac_split
  all_goals
    refine ⟨fun _ => 1 / 2, fun x => 1 + x ^ 2, fun x => 2 * x, fun _ => 2, fun x => 2 * √(1 + x ^ 2), fun x => 2 * x / √(1 + x ^ 2),
      fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, 1, fun x => by positivity,
      fun x => mul_ne_zero two_ne_zero (hs x).ne', fun _ => by norm_num, fun _ => rfl, fun _ => rfl, fun x => ?_, fun _ => by norm_num,
      differentiable_const _, fun x => ?_, fun x => ?_, ?_⟩
    · have h := hs x; have hh := h2 x
      beta_reduce
      generalize √(1 + x ^ 2) = s at *
      rw [hh]; field_simp <;> ring
    · have h := hs x; have hh := h2 x
      beta_reduce
      generalize √(1 + x ^ 2) = s at *
      have e : (0 : ℝ) ^ 2 / (2 * (1 + x ^ 2)) + (1 + x ^ 2) / 2 * (1 - (2 * x) ^ 2 / (2 * s) ^ 2) = (s ^ 2 - x ^ 2) / 2 := by
        rw [hh]; field_simp <;> ring
      rw [e, ← hh]; ring
    · have h := hs x; have hh := h2 x
      rw [deriv_const]
      beta_reduce
      generalize √(1 + x ^ 2) = s at *
      rw [hh]; field_simp <;> ring
    · first | trivial | exact ⟨1, trivial⟩ | exact ⟨1, 0, trivial⟩

theorem nv_S3Op_xv20_headline : hyp% CFT.S3Op.xv20_headline := by
  nonvac_split
  · exact ⟨fun _ => 0, ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩, 0, 0, ⟨1, by simp⟩, trivial⟩
  · exact ⟨CFT.S3Op.zf, CFT.S3Op.zf_sm, CFT.S3Op.lap_zf.1, CFT.S3Op.lap_zf.2, trivial⟩

theorem nv_S3Op_dirac_half_sq : hyp% CFT.S3Op.dirac_half_sq := by
  exact ⟨fun _ => 0, ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩, ⟨1, by simp⟩, trivial⟩

theorem nv_LorentzDirac_ldirac_conformal : hyp% CFT.LorentzDirac.ldirac_conformal := by
  exact ⟨ℝ, ℝ, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => 1,
    fun _ => by norm_num, fun _ _ => 1, fun _ _ => ContinuousLinearMap.id ℝ ℝ, fun _ => LinearMap.id, 0, fun _ => 1, fun _ => 1, 0,
    fun a b v => by simp [CFT.FrameDirac.dl, Subsingleton.elim a b]; ring, fun k a => by simp [CFT.FrameDirac.dl, Subsingleton.elim k a],
    fun _ => differentiableAt_const _, differentiableAt_const _, one_pos, differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_action_density_4d : hyp% CFT.TwistDirac.action_density_4d := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ => 0, 0, ![1, 0, 0], div_ne_zero (capR nrp) nrp.ne', CFT.TwistDirac.cf_diff nrp (capP nrp) (Real.hasDerivAt_sin _), differentiableAt_const _, one_pos, differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_static_conformal : hyp% CFT.TwistDirac.static_conformal := by
  exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ => 0, 0, ![1, 0, 0], div_ne_zero (capR nrp) nrp.ne', CFT.TwistDirac.cf_diff nrp (capP nrp) (Real.hasDerivAt_sin _), differentiableAt_const _, one_pos, differentiableAt_const _, trivial⟩

theorem nv_TwistDirac_xv21_assembly : hyp% CFT.TwistDirac.xv21_assembly := by
  obtain ⟨u, v, k1, k2, k3, k4⟩ := capMode
  nonvac_split
  · exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, 0, ![1, 0, 0], _, nrp, capR nrp, capP nrp,
    Real.hasDerivAt_sin _, differentiableAt_const _, one_pos, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, trivial⟩
  · exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ => 1, 1, _, 0, 0, 0, 0, one_pos, capR one_pos, capP one_pos, Real.hasDerivAt_sin _, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩
  · exact ⟨√3, u, v, k1, k2, k3, k4, trivial⟩
  · exact ⟨1, by norm_num, Real.pi / 2, ⟨le_rfl, by linarith⟩, trivial⟩
  · exact ⟨1, by norm_num, Real.pi / 2 + 1 + 1 / 2, ⟨by linarith, by linarith [Real.pi_gt_three]⟩, trivial⟩

theorem nv_TwistDirac_xv21_headline : hyp% CFT.TwistDirac.xv21_headline := by
  obtain ⟨u, v, k1, k2, k3, k4⟩ := capMode
  nonvac_split
  · exact ⟨Real.sin, capPf, Real.cos, fun _ _ => 1, fun _ _ => 1, 0, ![1, 0, 0], _, 0, 0, 0, 0, nrp, capR nrp, capP nrp, Real.hasDerivAt_sin _, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩
  · exact ⟨Real.sin, capPf, Real.cos, fun _ => 1, fun _ => 1, ![1, 0, 0], _, 0, 0, 0, 0, nrp, capR nrp, capP nrp, Real.hasDerivAt_sin _, hasDerivAt_const _ _, hasDerivAt_const _ _, trivial⟩
  · exact ⟨√3, u, v, k1, k2, k3, k4, trivial⟩
  · exact ⟨1, by norm_num, Real.pi / 2, ⟨le_rfl, by linarith⟩, trivial⟩
  · exact ⟨1, by norm_num, Real.pi / 2 + 1 + 1 / 2, ⟨by linarith, by linarith [Real.pi_gt_three]⟩, trivial⟩

theorem nv_TwistDirac_cap_mode_unique : hyp% CFT.TwistDirac.cap_mode_unique := by
  obtain ⟨u, v, k1, k2, k3, k4⟩ := capMode
  exact ⟨√3, u, v, k1, k2, k3, k4, trivial⟩

theorem nv_ClaimAssemblyXV19_xv27_dirac_constraint_propagation : hyp% CFT.ClaimAssemblyXV19.xv27_dirac_constraint_propagation := by
  exact ⟨1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_EYMD_reduction_iff : hyp% CFT.EYMD.reduction_iff := by
  exact ⟨Set.univ, isOpen_univ, 1, 1, √(1 / (16 * √2 * Real.pi)), √(4 * Real.pi), one_ne_zero, one_ne_zero,
    by rw [Real.sq_sqrt (by positivity)]; ring, by rw [Real.sq_sqrt (by positivity)]; field_simp, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, contDiffOn_const,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, fun _ _ => one_ne_zero, fun _ => 1, Set.mem_univ _,
    CFT.HypothesisType.sin_one_pos.ne', trivial⟩

theorem nv_S4J_gauss_tube : hyp% CFT.S4J.gauss_tube := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 1, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, CFT.TrigField.neck_sphD K, trivial⟩

theorem nv_IsraelAssembly_gauss_shellfree_gnn_eq : hyp% CFT.IsraelAssembly.gauss_shellfree_gnn_eq := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 1, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, CFT.TrigField.neck_sphD K, CFT.TrigField.neck_sphD K, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem nv_S5_goursat_W : hyp% CFT.S5.goursat_W := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, neck_sphN, by simp, by simp,
    by rw [CFT.S5.ymN_02 _ _ _ _ _ _ neck_sphN (by simp) (by simp)]; simp, trivial⟩

end CFT.NonemptyHandE
