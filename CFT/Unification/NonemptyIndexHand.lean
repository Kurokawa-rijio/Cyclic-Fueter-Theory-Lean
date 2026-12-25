import CFT.Foundations.OdeWellPosedness
import CFT.Foundations.QuaternionBasics
import CFT.Foundations.RealFormsQuantumMetric
import CFT.Geometry.PeriodicEigenCodazziAssembly
import CFT.Quantum.DiracEigenvalueIdentification
import CFT.Quantum.NumericCertificationAssembly
import CFT.Quantum.OmegaQuantumGeometry
import CFT.Quantum.ReducedVariationConverse
import CFT.Quantum.SphericalReductionDerivation
import CFT.Spherical.OmegaCloseItems
import CFT.Spherical.XV25XV26ValidRange
import CFT.Unification.AttractorHawkingPageCore
import CFT.Unification.BlockOrthogonalEquivariance
import CFT.Unification.BridgeCommonClock
import CFT.Unification.CapLinearGaugeClassification
import CFT.Unification.NonemptyHandA
import CFT.Unification.NonemptyHandF
import CFT.Unification.NonemptyHandG
import CFT.Unification.RepresentationIrreducibility
import CFT.Unification.WgcCasimirDiracBridges

/-!
# 索引（`CFT/Index.lean`）にだけ名前が出る定理の、仮定をみたす例（手で作るもの）

例を作らないもの：`CFT.RemainingSteps.xv26_phase_portrait_assembly` の周期解の枝（半軌道の存在を仮定する旧い組立て。周期解の
存在は `CFT.ConstantArea.periodic_profile` で証明した）、`CFT.SphericalReductionDerivation.spherical_reduction_derivation`
（微分作用素が実数の上に作用する旧い形。IX.10 の代表は `CFT.ReducedAction.ix10_headline`）。
-/

open Real

namespace CFT.NonemptyIndexHand

open CFT.NonemptyHandA CFT.NonemptyHandF

set_option maxHeartbeats 0

theorem dcos1 (x : ℝ) : HasDerivAt (fun x => -sin x) (-((((0 : ℕ) : ℝ) ^ 2 + 4 * ((0 : ℕ) : ℝ) + 1) * cos x)) x :=
  (hasDerivAt_sin x).neg.congr_deriv (by simp)

/-! 任意の値をとる変分：e^{ix_j} の有理関数の体の微分の一次結合 -/
section Rich
variable (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K]

noncomputable def c (j : Fin 4) : K := CFT.TrigField.cst K Complex.I * CFT.TrigField.E K j
theorem c_ne (j : Fin 4) : c K j ≠ 0 :=
  mul_ne_zero ((map_ne_zero (CFT.TrigField.cst K)).mpr Complex.I_ne_zero) (CFT.TrigField.E_ne K j)
theorem dE (j k : Fin 4) : CFT.TrigField.d K j (CFT.TrigField.E K k) = if k = j then c K k else 0 := CFT.TrigField.d_E K j k
noncomputable def dl (u : Fin 4 → K) : Derivation ℤ K K :=
  (u 0 * (c K 0)⁻¹) • CFT.TrigField.d K 0 + (u 1 * (c K 1)⁻¹) • CFT.TrigField.d K 1
    + (u 2 * (c K 2)⁻¹) • CFT.TrigField.d K 2 + (u 3 * (c K 3)⁻¹) • CFT.TrigField.d K 3
theorem dl_a (u : Fin 4 → K) (x : K) : dl K u x = u 0 * (c K 0)⁻¹ * CFT.TrigField.d K 0 x + u 1 * (c K 1)⁻¹ * CFT.TrigField.d K 1 x
    + u 2 * (c K 2)⁻¹ * CFT.TrigField.d K 2 x + u 3 * (c K 3)⁻¹ * CFT.TrigField.d K 3 x := rfl
theorem v0 (u : Fin 4 → K) : dl K u (CFT.TrigField.E K 0) = u 0 := by
  rw [dl_a, dE, dE, dE, dE]; simp [c_ne K 0]
theorem v1 (u : Fin 4 → K) : dl K u (CFT.TrigField.E K 1) = u 1 := by
  rw [dl_a, dE, dE, dE, dE]; simp [c_ne K 1]
theorem v2 (u : Fin 4 → K) : dl K u (CFT.TrigField.E K 2) = u 2 := by
  rw [dl_a, dE, dE, dE, dE]; simp [c_ne K 2]
theorem v3 (u : Fin 4 → K) : dl K u (CFT.TrigField.E K 3) = u 3 := by
  rw [dl_a, dE, dE, dE, dE]; simp [c_ne K 3]
theorem exR (K : Type) [Field K] [Algebra CFT.TrigField.P K] [IsFractionRing CFT.TrigField.P K] :
    hyp% CFT.SphericalReductionDerivation.first_variation_boundary_iff_el_reduced :=
  ⟨K, inferInstance, CFT.TrigField.charZeroK K, fun _ => 0, CFT.TrigField.E K 0, CFT.TrigField.E K 1, CFT.TrigField.E K 2,
    CFT.TrigField.E K 3, 1, CFT.TrigField.E_ne K 0, CFT.TrigField.E_ne K 1, CFT.TrigField.E_ne K 2, fun _ => rfl, rfl, rfl,
    fun a b c d => ⟨dl K ![a, b, c, d], fun _ => by simp, fun _ => by simp, Derivation.map_one_eq_zero _, v0 K _, v1 K _, v2 K _, v3 K _⟩,
    trivial⟩
end Rich

/-! ### 例 -/

theorem nv_AlphaCompleteB_quantum_metric : hyp% CFT.AlphaCompleteB.quantum_metric :=
  ⟨1, 1, fun _ => 0, by simp, 0, 0, trivial⟩
theorem nv_AlphaI_dirac_sq : hyp% CFT.AlphaI.dirac_sq :=
  ⟨Matrix (Fin 4) (Fin 4) ℂ, inferInstance, inferInstance, gB, g1, g2, g3, 1, 1, 0, 0, bb, b11, b22, b33, b1b, b2b, b3b, b21, b31, b32,
    trivial⟩
theorem nv_AttractorHawkingPageCore_xi2_extremal_attractor_headline :
    hyp% CFT.AttractorHawkingPageCore.xi2_extremal_attractor_headline := by
  have h6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nonvac_split
  · exact ⟨0, √6, 1, 1, one_pos, Real.sqrt_pos.mpr (by norm_num), by rw [h6]; norm_num, by norm_num, trivial⟩
  · exact ⟨0, √2, 1 / 5, 1, one_pos, Real.sqrt_pos.mpr (by norm_num), by rw [h2]; norm_num, by norm_num, by norm_num, trivial⟩
theorem nv_BlockOrthogonal_orth_centralizer_eq : hyp% CFT.BlockOrthogonal.orth_centralizer_eq :=
  ⟨Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, 0, zero_ne_one, trivial⟩
theorem nv_BridgeClock_neck_centre_clock : hyp% CFT.BridgeClock.neck_centre_clock :=
  ⟨1, 0, 0, 0, one_ne_zero, by simp, by simp, by simp, trivial⟩
theorem nv_BridgeClock_static_clock : hyp% CFT.BridgeClock.static_clock :=
  ⟨0, 1, 0, 0, π / 2, by simp, by simp, trivial⟩
theorem nv_CapLinearGauge_cap_linear_classification : hyp% CFT.CapLinearGauge.cap_linear_classification :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 1, 0, 0, 0, CFT.HypothesisType.cos_one_pos.ne',
    CFT.HypothesisType.sin_one_pos.ne', fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => hasDerivAt_const _ _, fun _ _ _ _ _ => by simp, by simp [CFT.RR.LinSol], by simp, trivial⟩
theorem nv_DiracEigenId_vii7_integer_charge_of_identification : hyp% CFT.DiracEigenId.vii7_integer_charge_of_identification :=
  ⟨1, fun _ => _, fun _ => Iff.rfl, trivial⟩
theorem nv_NumericCertification_headline_cap_testfield_spectrum :
    hyp% CFT.NumericCertification.headline_cap_testfield_spectrum := by
  nonvac_split
  · exact ⟨0, 1, 0, 0, 1, 0, 0, cos, fun x => -sin x, by norm_num, one_ne_zero, by norm_num, hasDerivAt_cos, dcos1, trivial⟩
  · exact ⟨0, 1, 0, 0, 1, 0, 0, cos, fun x => -sin x, by norm_num, one_ne_zero, by norm_num, hasDerivAt_cos, dcos1, 0, trivial⟩
  · exact ⟨0, 1, 0, 0, 1, 0, 0, cos, fun x => -sin x, by norm_num, one_ne_zero, by norm_num, hasDerivAt_cos, dcos1, rfl, 0, trivial⟩
theorem nv_OC_oc_focus : hyp% CFT.OC.oc_focus :=
  ⟨1, π / 2, 0, π / 2, π / 2, by simp, by simp, by simp, trivial⟩
theorem nv_OQ_oq_quantized_scale : hyp% CFT.OQ.oq_quantized_scale := by
  have hp := Real.pi_ne_zero
  have h6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨3 * π / 2, √6 * π, 1, 0, by positivity, by positivity, ?_, ?_, trivial⟩
  · rw [Nat.cast_zero, zero_add]; field_simp <;> ring
  · rw [Nat.cast_zero, zero_add, mul_pow, h6]; field_simp <;> ring
theorem nv_OdeWellPosedness_IsSolutionOn_exists_extension : hyp% CFT.OdeWellPosedness.IsSolutionOn.exists_extension :=
  ⟨ℝ, inferInstance, inferInstance, fun _ _ => 0, fun _ => 0, 0, 1, 1, zero_le_one, zero_le_one,
    fun _ _ => hasDerivWithinAt_const _ _ _, ⟨fun _ => 0, rfl, fun _ _ => hasDerivWithinAt_const _ _ _⟩, trivial⟩
theorem nv_ReducedVariationConverse_alpha_imp_three_faces : hyp% CFT.ReducedVariationConverse.alpha_imp_three_faces := by
  nonvac_split
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, dz K 2, dz K 3, d1z K 0, d1z K 1, one_ne_zero, neckH K, trivial⟩
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, dz K 2, dz K 3, d1z K 0, d1z K 1, one_ne_zero, neckH K, 0, 0, trivial⟩
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, dz K 2, dz K 3, d1z K 0, d1z K 1, one_ne_zero, neckH K, 0, 0, trivial⟩
  · exact ⟨K, inferInstance, CFT.TrigField.charZeroK K, CFT.TrigField.d K, 0, CFT.TrigField.co K 0, 1, CFT.TrigField.si K 2, CFT.TrigField.co K 2, 1, CFT.TrigField.neck_sphD K, dz K 2, dz K 3, d1z K 0, d1z K 1, one_ne_zero, neckH K, CFT.TrigField.d K 2, fun f => CFT.TrigField.d_comm K 2 0 f, fun f => CFT.TrigField.d_comm K 2 1 f, d1z K 2, trivial⟩
theorem nv_RepresentationIrreducibility_equivariant_eq_zero_or_bijective :
    hyp% CFT.RepresentationIrreducibility.equivariant_eq_zero_or_bijective :=
  ⟨Unit, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => LinearMap.id, fun _ => LinearMap.id,
    fun U _ => eq_bot_or_eq_top U, fun U _ => eq_bot_or_eq_top U, LinearMap.id, fun _ _ => rfl, trivial⟩
theorem nv_SphericalReductionDerivation_first_variation_boundary_iff_el_reduced :
    hyp% CFT.SphericalReductionDerivation.first_variation_boundary_iff_el_reduced := exR (FractionRing CFT.TrigField.P)
theorem nv_WgcCasimirDirac_xiv7_casimir_ranges_meet_only_at_boundary :
    hyp% CFT.WgcCasimirDirac.xiv7_casimir_ranges_meet_only_at_boundary := ⟨1 / 2, 0, by norm_num, trivial⟩
theorem nv_XV2526_xv26_headline_assembly : hyp% CFT.XV2526.xv26_headline_assembly := by
  nonvac_split
  · exact ⟨1, 1, one_pos, one_pos, fun _ => 0, 1, one_pos, differentiable_const _, fun _ => by simp [CFT.XV2526.rhs26],
      fun _ => rfl, trivial⟩

end CFT.NonemptyIndexHand
