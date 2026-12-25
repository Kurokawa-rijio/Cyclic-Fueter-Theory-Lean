import CFT.Foundations.HypothesisType
import CFT.Foundations.TrigFunctionField
import CFT.Quantum.EllipsoidCliffordExistence
import CFT.Quantum.EllipsoidGaussEquation
import CFT.Quantum.EllipsoidMasslessModes
import CFT.Quantum.MonopoleZeroModeComplete
import CFT.Quantum.MonopoleZeroModeHeadline
import CFT.Quantum.OddDiracIndexMonopoleZeroMode
import CFT.Quantum.WDWTwoBranches
import CFT.Spherical.UltrastaticSphereNoGo
import CFT.Spherical.UltrastaticSphereSmooth
import CFT.Unification.ClaimAssemblyVIIVIII
import CFT.Unification.EllipsoidSymmetryAlgebra
import CFT.Unification.GaugeStandardEmbedding
import CFT.Unification.HyperchargeCommutantAssembly
import CFT.Unification.HyperchargeObstructionAssembly
import CFT.Unification.PatiSalamChargeUnique
import CFT.Unification.PatiSalamGeneration
import CFT.Unification.S9ToPatiSalam
import CFT.Unification.SpinorSixteen
import CFT.Unification.StringAttractorDilaton

/-!
# 台帳の「完」の定理の仮定をみたす例（VI〜VIII、手で選んだ値）

「存在しない」ことを述べる定理では、矛盾を導く仮定を一つだけ外す（`hypExcept%`）。
-/

namespace CFT.NonemptyHandB

set_option maxHeartbeats 0

/-! ### 共通の部品 -/

/-- E_j の有理関数の体（定義） -/
abbrev K := FractionRing CFT.TrigField.P

theorem s3_sphD : CFT.S4.SphD (CFT.TrigField.d K) 1 1 (1 * CFT.TrigField.si K 1) (CFT.TrigField.si K 2) (CFT.TrigField.co K 2) := by
  constructor
  case hN => exact one_ne_zero
  case hA => exact one_ne_zero
  case hR => exact mul_ne_zero one_ne_zero (CFT.TrigField.si_ne K 1)
  case hs => exact CFT.TrigField.si_ne K 2
  case comm => exact CFT.TrigField.d_comm K
  all_goals simp [CFT.TrigField.d_co, CFT.TrigField.d_si, Derivation.leibniz]

theorem Q1 : CFT.WKB.Q (1 / 2) 1 3 1 = 1 := by norm_num [CFT.WKB.Q]
theorem Qpos : 0 < CFT.WKB.Q (1 / 2) 1 3 1 := by rw [Q1]; exact one_pos
theorem sQ : √(CFT.WKB.Q (1 / 2) 1 3 1) ≠ 0 := (Real.sqrt_pos.mpr Qpos).ne'
theorem dQ : HasDerivAt (fun y => √(CFT.WKB.Q (1 / 2) 1 3 y))
    ((3 - 8 * (1 / 2) ^ 2 * 1) / (2 * √(CFT.WKB.Q (1 / 2) 1 3 1))) 1 :=
  (CFT.WKB.hasDerivAt_Q (1 / 2) 1 3 1).sqrt Qpos.ne'

theorem Lm0 : CFT.VIIComm.Lm 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.VIIComm.Lm]
theorem rm1 : (CFT.VIIComm.Rm 0 1 0 0).transpose = -CFT.VIIComm.Rm 0 1 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.VIIComm.Rm]
theorem rm2 : CFT.VIIComm.Rm 0 1 0 0 * CFT.VIIComm.Lm 0 1 0 0 = CFT.VIIComm.Lm 0 1 0 0 * CFT.VIIComm.Rm 0 1 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.VIIComm.Lm, CFT.VIIComm.Rm, Matrix.mul_apply, Fin.sum_univ_four]
theorem rm3 : CFT.VIIComm.Rm 0 1 0 0 * CFT.VIIComm.Lm 0 0 1 0 = CFT.VIIComm.Lm 0 0 1 0 * CFT.VIIComm.Rm 0 1 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CFT.VIIComm.Lm, CFT.VIIComm.Rm, Matrix.mul_apply, Fin.sum_univ_four]

/-- Pauli 行列（定義） -/
def pauli : Fin (2 * 1 + 1) → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
theorem pauli_sq (i) : pauli i * pauli i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauli]
theorem pauli_anti (i j) (h : i ≠ j) : pauli i * pauli j = -pauli j * pauli i := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli])

theorem sgn0 : CFT.MonopoleDirac.sgn 0 = 1 := rfl

/-- 重みが全部 1/2 のスピノル（定義） -/
def e0 : CFT.Spinor16.S → ℂ := Pi.single (false, false, false, false, false) 1
noncomputable def w0 (k : Fin 5) : ℂ := ((CFT.Spinor16.ew k (false, false, false, false, false) : ℤ) : ℂ) / 2
theorem e0_ne : e0 ≠ 0 := by
  intro h
  simpa [e0] using congrFun h (false, false, false, false, false)
theorem e0_mem : e0 ∈ CFT.Spinor16.sixteen := by
  rw [CFT.Spinor16.mem_sixteen]
  intro s hs
  have : s ≠ (false, false, false, false, false) := by rintro rfl; simp [CFT.Spinor16.odd] at hs
  simp [e0, this]
theorem e0_wt (k : Fin 5) : CFT.Spinor16.op (CFT.Spinor16.Jp k) e0 = w0 k • e0 := by
  ext s
  rw [CFT.Spinor16.cartan_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : s = (false, false, false, false, false)
  · rw [h]; rfl
  · simp [e0, h]

theorem isEll_id : CFT.EllipsoidDirac.IsEll (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) 1 :=
  ⟨one_pos, fun _ _ => rfl, fun v => by rw [one_mul]; exact (real_inner_self_eq_norm_sq v).ge⟩
theorem single_ne : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single 0 1) ≠ 0 := by
  intro h
  simpa using congrArg norm h

/-! ### 例 -/

/-- 8 番目の仮定（Einstein–YM の式）を外した残りをみたす例 -/
theorem nv_VIStatic_static_S3_YM_impossible : hypExcept% CFT.VIStatic.static_S3_YM_impossible 8 := by
  exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 1, CFT.TrigField.si K 1, CFT.TrigField.co K 1,
    CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, s3_sphD, by simp, by simp [CFT.TrigField.d_si], by simp [CFT.TrigField.d_si],
    by simp [CFT.TrigField.d_co], CFT.TrigField.si_sq_add_co_sq K 1, 0, trivial⟩

/-- 2 番目の仮定（Einstein–YM の式）を外した残りをみたす例 -/
theorem nv_SmoothBridge_static_S3_YM_impossible_smooth : hypExcept% CFT.SmoothBridge.static_S3_YM_impossible_smooth 2 := by
  exact ⟨1, one_ne_zero, 0, 0, trivial⟩

theorem nv_WKB2_wdw_exact_of : hyp% CFT.WKB2.wdw_exact_of := by
  have hs : HasDerivAt (fun y : ℝ => 1 + 1 / 2 * (y - 1)) (1 / 2) 1 := by
    exact ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (1 / 2)).const_add 1).congr_deriv (by norm_num)
  have hA : HasDerivAt (fun y : ℝ => 1 - 1 / 2 * (y - 1)) (-(1 / 2)) 1 := by
    exact ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (1 / 2)).const_sub 1).congr_deriv (by norm_num)
  exact ⟨1 / 2, 1, 1, fun y => 1 - 1 / 2 * (y - 1), fun y => 1 + 1 / 2 * (y - 1), 1, by norm_num, by norm_num,
    3, 1, 1, 1, 1 / 2, -(1 / 2), by norm_num, by norm_num [CFT.WKB.Q], by norm_num, by norm_num, hs, hA, by norm_num,
    by norm_num, _, _, CFT.WKB.hasDerivAt_Psia_a _ _ _ _ _, CFT.WKB.hasDerivAt_Psia_b _ _ _ _ _ _ _ hA hs, trivial⟩

theorem nv_WKB2_wdw_exact_neg : hyp% CFT.WKB2.wdw_exact_neg := by
  refine ⟨1 / 2, 1, 1, 1, by norm_num, by norm_num, 3, 1, 1, Qpos, _, _, CFT.WKB.hasDerivAt_Psia_a _ _ _ _ _,
    CFT.WKB.hasDerivAt_Psia_b _ _ _ _ _ _ _ (dQ.neg.inv (neg_ne_zero.mpr sQ)) (dQ.neg), trivial⟩

theorem nv_WKB2_wdw_exact_LB : hyp% CFT.WKB2.wdw_exact_LB := by
  refine ⟨1 / 2, 1, 1, 1, by norm_num, by norm_num, 3, 1, 1, by norm_num, Qpos, _, _, CFT.WKB.hasDerivAt_Psia_a _ _ _ _ _,
    CFT.WKB.hasDerivAt_Psia_b _ _ _ _ _ _ _ ((Real.hasDerivAt_sqrt one_ne_zero).div dQ sQ) (dQ), trivial⟩

theorem nv_WKB2_wdw_exact_LB_neg : hyp% CFT.WKB2.wdw_exact_LB_neg := by
  refine ⟨1 / 2, 1, 1, 1, by norm_num, by norm_num, 3, 1, 1, by norm_num, Qpos, _, _, CFT.WKB.hasDerivAt_Psia_a _ _ _ _ _,
    CFT.WKB.hasDerivAt_Psia_b _ _ _ _ _ _ _ ((Real.hasDerivAt_sqrt one_ne_zero).div dQ.neg (neg_ne_zero.mpr sQ)) (dQ.neg), trivial⟩

theorem nv_HyperchargeObstructionAssembly_hypercharge_left_obstruction : hyp% CFT.HyperchargeObstructionAssembly.hypercharge_left_obstruction := by
  exact ⟨0, 0, 0, by rw [Lm0]; simp, by rw [Lm0]; simp, trivial⟩

theorem nv_HyperchargeCommutantAssembly_hypercharge_obstruction_so4 : hyp% CFT.HyperchargeCommutantAssembly.hypercharge_obstruction_so4 := by
  nonvac_split
  · exact ⟨CFT.VIIComm.Rm 0 1 0 0, CFT.VIIComm.Rm 0 1 0 0, rfl, rm1, rm2, rm3, 0, 0, 0, by rw [Lm0]; simp, by rw [Lm0]; simp, _, rfl, trivial⟩
  · exact ⟨CFT.VIIComm.Rm 0 1 0 0, CFT.VIIComm.Rm 0 1 0 0, rfl, rm1, rm2, rm3, 0, 0, 0, by rw [Lm0]; simp, by rw [Lm0]; simp, _, rfl, 1, 0, 0, trivial⟩

theorem nv_OddIndexMonopole_vii6_odd_dirac_index_zero : hyp% CFT.OddIndexMonopole.vii6_odd_dirac_index_zero := by
  nonvac_split
  · exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, inferInstance, 1, pauli, pauli_anti, pauli_sq, ℝ, ℝ, inferInstance,
      inferInstance, inferInstance, inferInstance, 0, 0, trivial⟩
  · exact ⟨Matrix (Fin 2) (Fin 2) ℂ, inferInstance, inferInstance, inferInstance, 1, pauli, pauli_anti, pauli_sq, ℝ, ℝ, inferInstance,
      inferInstance, inferInstance, inferInstance, 0, trivial⟩

theorem nv_AssemblyVIIVIII_zero_modes_integer_charge : hyp% CFT.AssemblyVIIVIII.zero_modes_integer_charge := by
  nonvac_split
  · exact ⟨1, 0, by simp, 1, by norm_num, CFT.HypothesisType.one_lt_pi, trivial⟩
  · exact ⟨1, 0, by simp, trivial⟩

theorem nv_MonopoleDirac_vii7_headline : hyp% CFT.MonopoleDirac.vii7_headline := by
  nonvac_split
  · exact ⟨1 / 2, 1, by norm_num, 1, Or.inl rfl, 0, 1, 0, trivial⟩
  · exact ⟨1 / 2, 1, by norm_num, 0, Submodule.zero_mem _, (1, 0), trivial⟩

theorem nv_MonopoleDirac_zeroModes_eq_span : hyp% CFT.MonopoleDirac.zeroModes_eq_span := by
  exact ⟨0, 1 / 2, 1, by rw [sgn0]; norm_num, trivial⟩

theorem nv_MonopoleDirac_vii7_modes_regular : hyp% CFT.MonopoleDirac.vii7_modes_regular := by
  nonvac_split
  · exact ⟨0, 1 / 2, 0, 0, by rw [sgn0]; norm_num, 0, (1, 0), ⟨one_pos, CFT.HypothesisType.one_lt_pi⟩, trivial⟩
  · exact ⟨0, 1 / 2, 0, 0, by rw [sgn0]; norm_num, (1, 0), ⟨one_pos, CFT.HypothesisType.one_lt_pi⟩, trivial⟩

theorem nv_SO10_ellipsoid_breaks : hyp% CFT.SO10.ellipsoid_breaks := by
  exact ⟨2, ![1, 2], 1, by simp, 0, 1, by simp, trivial⟩

theorem nv_AssemblyVIIVIII_ellipsoid_cross_block_zero : hyp% CFT.AssemblyVIIVIII.ellipsoid_cross_block_zero := by
  exact ⟨2, by norm_num, 1, by simp, 0, 4, Or.inl ⟨by decide, by decide⟩, trivial⟩

theorem nv_PatiSalamGeneration_vii8_headline : hyp% CFT.PatiSalamGeneration.vii8_headline := by
  nonvac_split
  · exact ⟨2, by norm_num, by norm_num, id, trivial⟩
  · exact ⟨2, by norm_num, by norm_num, 0, 0, Submodule.zero_mem _, trivial⟩
  · exact ⟨2, by norm_num, by norm_num, e0, e0_mem, e0_ne, w0, e0_wt, trivial⟩
  · exact ⟨2, by norm_num, by norm_num, 0, zero_mem _, trivial⟩

theorem nv_PatiSalamGeneration_charge_generator_unique : hyp% CFT.PatiSalamGeneration.charge_generator_unique := by
  nonvac_split
  · exact ⟨2, by norm_num, by norm_num, 0, zero_mem _, trivial⟩

theorem nv_PatiSalamGeneration_BL_unique : hyp% CFT.PatiSalamGeneration.BL_unique := by
  exact ⟨CFT.PatiSalamGeneration.blMat, CFT.PatiSalamGeneration.blMat_mem,
    (CFT.PatiSalamGeneration.color_centralizer CFT.PatiSalamGeneration.blMat_mem).2 ⟨1, (one_smul ℝ _).symm⟩, by
      rw [CFT.PatiSalamGeneration.blMat_33]; apply Complex.ext <;> simp, trivial⟩

theorem nv_EllipsoidSymmetry_sphere_isometry_iff : hyp% CFT.EllipsoidSymmetry.sphere_isometry_iff := by
  exact ⟨Fin 3, inferInstance, inferInstance, id, trivial⟩

theorem nv_Spinor16_weight_spaces : hyp% CFT.Spinor16.weight_spaces := by
  exact ⟨e0, e0_ne, w0, e0_wt, trivial⟩

theorem nv_FixGauge_ellipsoid_II_pos : hyp% CFT.FixGauge.ellipsoid_II_pos := by
  exact ⟨1, fun _ => 1, fun _ => 1, 1, by norm_num, by norm_num, fun h => by simpa using congrFun h 0, trivial⟩

theorem nv_FixGauge_no_massless_internal : hyp% CFT.FixGauge.no_massless_internal := by
  exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_AssemblyVIIVIII_convex_no_massless_internal : hyp% CFT.AssemblyVIIVIII.convex_no_massless_internal := by
  exact ⟨2, fun _ => 1, by norm_num, by norm_num, 0, 0, 0, by norm_num, by norm_num, by simp, by norm_num, trivial⟩

theorem nv_EllipsoidDirac_vii8c_headline : hyp% CFT.EllipsoidDirac.vii8c_headline := by
  obtain ⟨d, i1, i2, γ, hγ⟩ := CFT.EllipsoidDirac.exists_cliff 3
  exact ⟨EuclideanSpace ℝ d, inferInstance, inferInstance, 2, le_rfl, fun _ => 1, by norm_num, γ, hγ, fun _ => 0,
    fun _ _ => contDiffAt_const, fun x _ => by simp [CFT.EllipsoidDirac.dirac, CFT.EllipsoidDirac.snabla],
    EuclideanSpace.single 0 1, by simp [CFT.EllipsoidDirac.ellC, EuclideanSpace.single_apply], trivial⟩

theorem nv_EllipsoidDirac_vii8c_S9 : hyp% CFT.EllipsoidDirac.vii8c_S9 := by
  nonvac_split
  · exact ⟨fun _ => 1, by norm_num, EuclideanSpace.single 0 1, by simp [CFT.EllipsoidDirac.ellC, EuclideanSpace.single_apply],
    trivial⟩

theorem nv_EllipsoidDirac_lichnerowicz_bochner : hyp% CFT.EllipsoidDirac.lichnerowicz_bochner := by
  obtain ⟨d, i1, i2, γ, hγ⟩ := CFT.EllipsoidDirac.exists_cliff 3
  exact ⟨EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ d, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)), γ, EuclideanSpace.single 0 1, 1, isEll_id, hγ, single_ne, fun _ => 0, contDiffAt_const, trivial⟩

theorem nv_EllipsoidDirac_gauss_equation : hyp% CFT.EllipsoidDirac.gauss_equation := by
  exact ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1, single_ne,
    fun _ => EuclideanSpace.single 1 1, fun _ => EuclideanSpace.single 2 1, fun _ => 0, differentiableAt_const _,
    differentiableAt_const _, contDiffAt_const, by simp [CFT.EllipsoidDirac.nu, inner_smul_left],
    by simp [CFT.EllipsoidDirac.nu, inner_smul_left], by simp, trivial⟩

theorem nv_EllipsoidDirac_scal_eq : hyp% CFT.EllipsoidDirac.scal_eq := by
  exact ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single 0 1, 1, inferInstance, isEll_id,
    single_ne, trivial⟩

theorem nv_StringAttractor_string_attractor : hyp% CFT.StringAttractor.string_attractor := by
  exact ⟨1, 1, 2, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

/-- 6 番目の仮定（ディラトンの式）を外した残りをみたす例 -/
theorem nv_StringAttractor_no_attractor_magnetic : hypExcept% CFT.StringAttractor.no_attractor_magnetic 6 := by
  exact ⟨1, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem nv_AssemblyVIIVIII_attractor_entropy_veff : hyp% CFT.AssemblyVIIVIII.attractor_entropy_veff := by
  nonvac_split
  · exact ⟨1, 1, 2, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩
  · exact ⟨1, 1, 2, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, by norm_num, trivial⟩

theorem nv_AssemblyVIIVIII_witten_wzw_level_quarter : hyp% CFT.AssemblyVIIVIII.witten_wzw_level_quarter := by
  have hp := Real.pi_ne_zero
  exact ⟨1 / 4 * (1 ^ 2 / (4 * Real.pi)) * 4, 1, 1 / 4, 1, 4, by norm_num, by norm_num, rfl, by norm_num, by field_simp <;> ring, trivial⟩

end CFT.NonemptyHandB
