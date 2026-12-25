import CFT.Foundations.HypothesisType
import CFT.Foundations.TrigFunctionField
import CFT.Quantum.NeckExactAssembly
import CFT.Quantum.NullSplitDecomposition
import CFT.Quantum.QuantumStressJTZeroModeClassification
import CFT.Quantum.QuarticMaxwellBlackHole
import CFT.Quantum.RotatingNeckGeometry
import CFT.Quantum.RotatingNeckHeadline
import CFT.Quantum.RotatingNeckKerrNewman
import CFT.Spherical.GoursatEvolutionConstraints
import CFT.Spherical.MinMassFromConstraints
import CFT.Spherical.PoleNoPhaseSwitch
import CFT.Unification.PatiSalamEmbeddingNeckBridges
import CFT.Unification.SelfDualPhaseClassification

/-!
# 台帳の本文に名前のある定理の仮定をみたす例（首の厳密解・2+2 分解・Kerr–Newman の首・最小の質量、手で作るもの）
-/

namespace CFT.NonemptyTextHandC

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 400000

/-! ### 部品 -/

/-! 三角関数の体。∂₁ を i 倍して、静的な首の N = cosh(x) を cos で書く -/
section Trig1
variable (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K]

noncomputable def vI (j : Fin 4) : ℂ := if j = 1 then Complex.I else 1
noncomputable def dp (j : Fin 4) : Derivation ℤ K K := CFT.TrigField.cst K (vI j) • CFT.TrigField.d K j
theorem dp_a (j : Fin 4) (x : K) : (dp K) j x = CFT.TrigField.cst K (vI j) * CFT.TrigField.d K j x := by
  first
  | rfl
  | (show (CFT.TrigField.cst K (vI j) • CFT.TrigField.d K j) x = _; rw [Derivation.smul_apply, smul_eq_mul])
theorem dp_comm (i j : Fin 4) (f : K) : (dp K) i ((dp K) j f) = (dp K) j ((dp K) i f) := by
  simp only [(dp_a K), Derivation.leibniz, CFT.TrigField.d_cst K, smul_eq_mul, mul_zero, add_zero]
  rw [CFT.TrigField.d_comm K i j f]
  ring
theorem v1 : vI 1 = Complex.I := by simp [vI]
theorem v0 : vI 0 = 1 := by simp [vI]
theorem v2 : vI 2 = 1 := by simp [vI]
theorem v3 : vI 3 = 1 := by simp [vI]
theorem Nxx : (dp K) 1 ((dp K) 1 (CFT.TrigField.co K 1)) = CFT.TrigField.co K 1 * (1 : K)⁻¹ ^ 2 := by
  have hI : CFT.TrigField.cst K Complex.I * CFT.TrigField.cst K Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have h1 : CFT.TrigField.d K 1 (CFT.TrigField.co K 1) = -CFT.TrigField.si K 1 := by simp [CFT.TrigField.d_co]
  have h2 : CFT.TrigField.d K 1 (CFT.TrigField.si K 1) = CFT.TrigField.co K 1 := by simp [CFT.TrigField.d_si]
  simp only [(dp_a K), v1, Derivation.leibniz, CFT.TrigField.d_cst K, smul_eq_mul, mul_zero, add_zero, h1, map_neg, h2]
  rw [inv_one]
  linear_combination (-CFT.TrigField.co K 1) * hI
theorem sphS : CFT.S4.SphD (dp K) (CFT.TrigField.co K 1) 1 1 (CFT.TrigField.si K 2) (CFT.TrigField.co K 2) := by
  constructor
  case hN => exact CFT.TrigField.co_ne K 1
  case hA => exact one_ne_zero
  case hR => exact one_ne_zero
  case hs => exact CFT.TrigField.si_ne K 2
  case comm => exact (dp_comm K)
  all_goals simp [(dp_a K), v0, v1, v2, v3, CFT.TrigField.d_co, CFT.TrigField.d_si]

theorem exS (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K] : hyp% CFT.NeckExactAssembly.neck_ricci_eigenvalues :=
  ⟨K, inferInstance, CFT.TrigField.charZeroK K, dp K, CFT.TrigField.co K 1, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, sphS K,
    by simp [dp_a K, CFT.TrigField.d_co], Nxx K, by simp, by simp, trivial⟩
end Trig1

/-! 2+2 分解 -/
theorem pos1 : CFT.NullSplit.Pos2 ![![1, 0], ![0, 1]] :=
  (CFT.NullSplit.pos2_iff _).2 ⟨rfl, one_pos, by show (0 : ℝ) < 1 * 1 - 0 * 0; norm_num⟩
noncomputable def g0 : Fin 4 → Fin 4 → ℝ := CFT.NullSplit.splitMetric 0 1 ![1, 0] ![0, 1] ![![1, 0], ![0, 1]]
theorem dn0 : CFT.NullSplit.DoubleNull g0 :=
  (CFT.NullSplit.split_iff g0 _ pos1).1 ⟨(0, 1, ![1, 0], ![0, 1], ![![1, 0], ![0, 1]]), one_pos, pos1, rfl, rfl⟩
theorem posq : CFT.NullSplit.Pos2 ![![2, 1], ![1, 1]] :=
  (CFT.NullSplit.pos2_iff _).2 ⟨rfl, two_pos, by show (0 : ℝ) < 2 * 1 - 1 * 1; norm_num⟩
theorem detq : CFT.NullSplit.det2 ![![2, 1], ![1, 1]] = CFT.NullSplit.det2 ![![1, 0], ![0, (1 : ℝ) ^ 2]] := by
  show (2 : ℝ) * 1 - 1 * 1 = 1 * 1 ^ 2 - 0 * 0
  norm_num

theorem qL : CFT.Charge.Q 1 (1 / 2) CFT.Charge.nuL = 0 := by
  show ((1 : ℚ) + 1) / 4 + 1 * ((1 - 1) / 4) + 1 / 2 * (-(1 + 1 + 1) / 3) = 0
  norm_num
theorem qc : CFT.Charge.Q 1 (1 / 2) CFT.Charge.nuc = 0 := by
  show ((-1 : ℚ) + 1) / 4 + 1 * ((-1 - 1) / 4) + 1 / 2 * (-(-1 + -1 + -1) / 3) = 0
  norm_num

/-! Kerr–Newman の地平線の近く：a = Q = 1 -/
theorem kn1 : 0 < CFT.RotatingNeck.knR 1 1 := Real.sqrt_pos.2 (by norm_num)
noncomputable def x1 : Fin 4 → ℝ := ![0, 1, 1, 0]
theorem x1r : x1 1 ≠ 0 := by show (1 : ℝ) ≠ 0; exact one_ne_zero
theorem x1s : Real.sin (x1 2) ≠ 0 := by show Real.sin 1 ≠ 0; exact CFT.HypothesisType.sin_one_pos.ne'

theorem eym1 : 16 * Real.pi * (1 / (4 * Real.pi)) * (1 / (2 * 1 ^ 2 * 1 ^ 4)) = 2 / (1 : ℝ) ^ 2 := by
  have := Real.pi_ne_zero
  rw [show 16 * Real.pi * (1 / (4 * Real.pi)) = 4 by field_simp <;> ring]
  norm_num

/-! 首の二重光的な計量 Ω² = 2/sin²(u − v)（Liouville の解）、r = ℓ = 1、W = 0 -/
section Trig2
variable (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K]
noncomputable def S : K := CFT.TrigField.si K 0 * CFT.TrigField.co K 1 - CFT.TrigField.co K 0 * CFT.TrigField.si K 1
noncomputable def C : K := CFT.TrigField.co K 0 * CFT.TrigField.co K 1 + CFT.TrigField.si K 0 * CFT.TrigField.si K 1
noncomputable def T : K := (S K)⁻¹
noncomputable def Om : K := (T K) * (T K) + (T K) * (T K)
theorem c00 : CFT.TrigField.d K 0 (CFT.TrigField.co K 0) = -CFT.TrigField.si K 0 := by simp [CFT.TrigField.d_co]
theorem c01 : CFT.TrigField.d K 0 (CFT.TrigField.co K 1) = 0 := by simp [CFT.TrigField.d_co]
theorem c10 : CFT.TrigField.d K 1 (CFT.TrigField.co K 0) = 0 := by simp [CFT.TrigField.d_co]
theorem c11 : CFT.TrigField.d K 1 (CFT.TrigField.co K 1) = -CFT.TrigField.si K 1 := by simp [CFT.TrigField.d_co]
theorem s00 : CFT.TrigField.d K 0 (CFT.TrigField.si K 0) = CFT.TrigField.co K 0 := by simp [CFT.TrigField.d_si]
theorem s01 : CFT.TrigField.d K 0 (CFT.TrigField.si K 1) = 0 := by simp [CFT.TrigField.d_si]
theorem s10 : CFT.TrigField.d K 1 (CFT.TrigField.si K 0) = 0 := by simp [CFT.TrigField.d_si]
theorem s11 : CFT.TrigField.d K 1 (CFT.TrigField.si K 1) = CFT.TrigField.co K 1 := by simp [CFT.TrigField.d_si]
theorem dS0 : CFT.TrigField.d K 0 (S K) = (C K) := by
  unfold S C
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, (c00 K), (c01 K), (s00 K), (s01 K)]; ring
theorem dS1 : CFT.TrigField.d K 1 (S K) = -(C K) := by
  unfold S C
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, (c10 K), (c11 K), (s10 K), (s11 K)]; ring
theorem dC0 : CFT.TrigField.d K 0 (C K) = -(S K) := by
  unfold S C
  simp only [map_add, Derivation.leibniz, smul_eq_mul, (c00 K), (c01 K), (s00 K), (s01 K)]; ring
theorem dS2 : CFT.TrigField.d K 2 (S K) = 0 := by
  unfold S; simp [Derivation.leibniz, CFT.TrigField.d_co, CFT.TrigField.d_si]
theorem dS3 : CFT.TrigField.d K 3 (S K) = 0 := by
  unfold S; simp [Derivation.leibniz, CFT.TrigField.d_co, CFT.TrigField.d_si]
theorem SC : (S K) ^ 2 + (C K) ^ 2 = 1 := by
  have h0 := CFT.TrigField.si_sq_add_co_sq K 0
  have h1 := CFT.TrigField.si_sq_add_co_sq K 1
  unfold S C
  linear_combination (CFT.TrigField.si K 1 ^ 2 + CFT.TrigField.co K 1 ^ 2) * h0 + h1
theorem S_ne : (S K) ≠ 0 := by
  intro h
  have h1 := (dS0 K)
  rw [h, map_zero] at h1
  have h2 := (SC K)
  rw [h, ← h1] at h2
  norm_num at h2
theorem TS : (T K) * (S K) = 1 := inv_mul_cancel₀ (S_ne K)
theorem Om_ne : (Om K) ≠ 0 := by
  have hT : (T K) ≠ 0 := inv_ne_zero (S_ne K)
  haveI := CFT.TrigField.charZeroK K
  have e : (Om K) = 2 * ((T K) * (T K)) := by unfold Om; ring
  rw [e]
  exact mul_ne_zero two_ne_zero (mul_ne_zero hT hT)
theorem dT (j : Fin 4) : CFT.TrigField.d K j (T K) = -((T K) ^ 2 * CFT.TrigField.d K j (S K)) := by
  unfold T
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
theorem dO0 : CFT.TrigField.d K 0 (Om K) = -((T K) * (T K) * (T K) * (C K) + (T K) * (T K) * (T K) * (C K) + (T K) * (T K) * (T K) * (C K) + (T K) * (T K) * (T K) * (C K)) := by
  unfold Om
  simp only [map_add, Derivation.leibniz, smul_eq_mul, (dT K), (dS0 K)]; ring
theorem dO1 : CFT.TrigField.d K 1 (Om K) = (T K) * (T K) * (T K) * (C K) + (T K) * (T K) * (T K) * (C K) + (T K) * (T K) * (T K) * (C K) + (T K) * (T K) * (T K) * (C K) := by
  unfold Om
  simp only [map_add, Derivation.leibniz, smul_eq_mul, (dT K), (dS1 K)]; ring
theorem dO01 : CFT.TrigField.d K 0 (CFT.TrigField.d K 1 (Om K)) = -(12 * (T K) ^ 4 * (C K) ^ 2) - 4 * (T K) ^ 3 * (S K) := by
  rw [(dO1 K)]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, (dT K), (dS0 K), (dC0 K)]; ring
theorem dOO : CFT.TrigField.d K 0 (Om K) * CFT.TrigField.d K 1 (Om K) * (Om K)⁻¹ = -(8 * (T K) ^ 4 * (C K) ^ 2) := by
  rw [mul_inv_eq_iff_eq_mul₀ (Om_ne K), (dO0 K), (dO1 K)]
  unfold Om
  ring
theorem liou : CFT.TrigField.d K 0 (CFT.TrigField.d K 1 (Om K))
    = CFT.TrigField.d K 0 (Om K) * CFT.TrigField.d K 1 (Om K) * (Om K)⁻¹
      - 2 * (Om K) * CFT.TrigField.d K 0 (CFT.TrigField.d K 1 (1 : K)) * (1 : K)⁻¹
      - (Om K) ^ 2 * (1 : K) ^ 2 * (1 - (0 : K) ^ 2) ^ 2 * (1 : K)⁻¹ ^ 4 := by
  rw [(dOO K), (dO01 K), Derivation.map_one_eq_zero, map_zero, inv_one]
  unfold Om
  linear_combination (-4 * (T K) ^ 4) * (SC K) + 4 * (T K) ^ 3 * (S K) * (TS K)
theorem sphL : CFT.S4.SphN (CFT.TrigField.d K) (Om K) 1 (CFT.TrigField.si K 2) (CFT.TrigField.co K 2) := by
  constructor
  case hO => exact (Om_ne K)
  case hr => exact one_ne_zero
  case hs => exact CFT.TrigField.si_ne K 2
  case comm => exact CFT.TrigField.d_comm K
  case O2 => unfold Om; simp only [map_add, Derivation.leibniz, smul_eq_mul, (dT K), (dS2 K)]; ring
  case O3 => unfold Om; simp only [map_add, Derivation.leibniz, smul_eq_mul, (dT K), (dS3 K)]; ring
  all_goals simp [CFT.TrigField.d_co, CFT.TrigField.d_si]


theorem exL (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K] : hyp% CFT.S5.constraint_prop_u :=
  ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, Om K, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, sphL K,
    fun _ => by simp, by simp, liou K, by simp, trivial⟩
end Trig2

/-! ### 例 -/

theorem nv_NeckExactAssembly_neck_ricci_eigenvalues : hyp% CFT.NeckExactAssembly.neck_ricci_eigenvalues := exS (FractionRing CFT.TrigField.P)

theorem nv_NullSplit_split_existsUnique : hyp% CFT.NullSplit.split_existsUnique := by
  nonvac_split
  · exact ⟨g0, ![![1, 0], ![0, 1]], pos1, dn0, trivial⟩

theorem nv_NullSplit_split_iff : hyp% CFT.NullSplit.split_iff := by
  nonvac_split
  · exact ⟨g0, ![![1, 0], ![0, 1]], pos1, trivial⟩

theorem nv_NullSplit_split_shape : hyp% CFT.NullSplit.split_shape := by
  nonvac_split
  · exact ⟨1, one_ne_zero, ![![2, 1], ![1, 1]], posq, detq, trivial⟩

theorem nv_PatiSalamEmbeddingNeck_vii8_pati_salam_generation_assembly : hyp% CFT.PatiSalamEmbeddingNeck.vii8_pati_salam_generation_assembly := by
  nonvac_split
  · exact ⟨0, by norm_num, 1, by rw [mul_one, one_mul], 1, 1 / 2, CFT.Charge.Q 1 (1 / 2), fun _ => rfl, ⟨qL, qc⟩, 0, 4, Or.inl ⟨by decide, by decide⟩, trivial⟩
  · exact ⟨0, by norm_num, 1, by rw [mul_one, one_mul], 1, 1 / 2, CFT.Charge.Q 1 (1 / 2), fun _ => rfl, ⟨qL, qc⟩, trivial⟩
  · exact ⟨0, by norm_num, 1, by rw [mul_one, one_mul], 1, 1 / 2, CFT.Charge.Q 1 (1 / 2), fun _ => rfl, ⟨qL, qc⟩, 0, trivial⟩

theorem nv_PolePhase_no_phase_switch_at_pole : hypExcept% CFT.PolePhase.no_phase_switch_at_pole 9 := by
  exact ⟨1, -1, 0, 1, one_ne_zero, by norm_num, by norm_num, Real.sin, Real.cos, fun s => -Real.sin s, fun s => -Real.cos s,
    fun s _ => Real.hasDerivAt_sin s, fun s _ => (Real.hasDerivAt_sin s).neg, Real.continuous_cos.continuousAt,
    Real.continuous_cos.neg.continuousAt, fun s _ => by beta_reduce; ring, by simp, trivial⟩

theorem nv_QuantumStressJTZeroMode_vii7_chirality_sign_classification : hyp% CFT.QuantumStressJTZeroMode.vii7_chirality_sign_classification := by
  nonvac_split
  · exact ⟨-1, by norm_num, 0, trivial⟩

theorem nv_QuantumStressJTZeroMode_vii7_half_charge_of_identification : hyp% CFT.QuantumStressJTZeroMode.vii7_half_charge_of_identification := by
  nonvac_split
  · exact ⟨1, _, fun _ => Iff.rfl, trivial⟩

theorem nv_QuantumStressJTZeroMode_vii7_negative_half_charge_of_identification : hyp% CFT.QuantumStressJTZeroMode.vii7_negative_half_charge_of_identification := by
  nonvac_split
  · exact ⟨1, _, fun _ => Iff.rfl, trivial⟩

theorem nv_QuarticMaxwell_inner_extremal_heavier : hyp% CFT.QuarticMaxwell.inner_extremal_heavier := by
  nonvac_split
  · exact ⟨√6, 1, 1, one_pos, Real.sqrt_pos.2 (by norm_num), one_pos, by norm_num, by rw [Real.sq_sqrt (by norm_num)]; norm_num, trivial⟩

theorem nv_RotatingNeck_kn_einstein_tensor : hyp% CFT.RotatingNeck.kn_einstein_tensor := by
  nonvac_split
  · exact ⟨1, 1, kn1, x1, x1r, x1s, 0, 0, trivial⟩

theorem nv_RotatingNeck_kn_limit : hyp% CFT.RotatingNeck.kn_limit := by
  nonvac_split
  · exact ⟨1, 1, kn1, x1, x1r, 0, 0, trivial⟩

theorem nv_RotatingNeck_kn_maxwell : hyp% CFT.RotatingNeck.kn_maxwell := by
  nonvac_split
  · exact ⟨1, 1, kn1, x1, x1r, x1s, 0, trivial⟩

theorem nv_RotatingNeck_sec_area : hyp% CFT.RotatingNeck.sec_area := by
  nonvac_split
  · exact ⟨1, 1, kn1, 0, 0, trivial⟩

theorem nv_RotatingNeck_sec_gauss_const_iff : hyp% CFT.RotatingNeck.sec_gauss_const_iff := by
  nonvac_split
  · exact ⟨1, 1, kn1, trivial⟩

theorem nv_RotatingNeck_xv24_headline : hyp% CFT.RotatingNeck.xv24_headline := by
  nonvac_split
  · exact ⟨g0, ![![1, 0], ![0, 1]], pos1, trivial⟩
  · exact ⟨g0, ![![1, 0], ![0, 1]], pos1, dn0, trivial⟩
  · exact ⟨1, ![![2, 1], ![1, 1]], one_ne_zero, posq, detq, trivial⟩
  · refine ⟨1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0, 0, 0, contDiff_const, contDiff_const,
      contDiff_const, contDiff_const, fun _ => one_pos, one_ne_zero, fun _ _ => rfl, ?_, trivial⟩
    exact ((CFT.RotatingNeck.xv24_headline.2.2.2.1 1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => 0) 0 0 contDiff_const contDiff_const contDiff_const contDiff_const (fun _ => one_pos) one_ne_zero
      (fun _ _ => rfl)).1).2 (by simp [CFT.NullSplit.pd])

theorem nv_S3M_min_mass_from_constraints : hyp% CFT.S3M.min_mass_from_constraints := by
  nonvac_split
  · exact ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0,
    fun _ => 1 * (1 - 0 ^ 2 + 1 ^ 2 * 0 ^ 2), 0, 1, 1 / (4 * Real.pi), 1, 1, by positivity, one_pos, one_pos, rfl, eym1, fun _ => rfl,
    fun _ _ => one_ne_zero, fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _,
    fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, by norm_num, 0,
    ⟨le_rfl, zero_le_one⟩, trivial⟩

theorem nv_S5_constraint_prop_u : hyp% CFT.S5.constraint_prop_u := exL (FractionRing CFT.TrigField.P)

theorem nv_SelfDualPhaseClassification_xi6_temperature_transition_complete : hyp% CFT.SelfDualPhaseClassification.xi6_temperature_transition_complete := by
  nonvac_split
  · exact ⟨1, 4, 1, one_pos, by norm_num, one_pos, by norm_num, trivial⟩
  · exact ⟨2, 1, 1, by norm_num, one_pos, one_pos, by norm_num, trivial⟩

theorem nv_SelfDualPhaseClassification_xi6_temperature_two_radii : hyp% CFT.SelfDualPhaseClassification.xi6_temperature_two_radii := by
  nonvac_split
  · exact ⟨1, 2, 1, one_pos, by norm_num, one_pos, by norm_num, by norm_num, trivial⟩

end CFT.NonemptyTextHandC
