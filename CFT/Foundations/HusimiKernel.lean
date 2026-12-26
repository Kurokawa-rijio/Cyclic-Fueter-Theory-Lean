/-
  波束で見た位相空間の密度の Fourier 変換（VI.8 の測度表示の道具）。

  D(P) = |∫φ(z)e^{−i⟪P, Tz⟫/ε}dz|² ≥ 0、A(w) = ∫φ(z + εw)conjφ(z)dz、G(v) = e^{−|Tv|²/4s} として
    ∫e^{i⟪P, Ty⟫}e^{−s|P|²}D(P)dP = (π/s)^{n/2}ε^n∫G(v)A(y − v)dv（`husimi`）。
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

namespace CFT.Husimi

open MeasureTheory Complex Function Module
open scoped RealInnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- 運動量の空間（定義） -/
abbrev Vn (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := EuclideanSpace ℝ (Fin (finrank ℝ E))
/-- E と運動量の空間の対応（定義） -/
noncomputable def Te (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : E ≃L[ℝ] Vn E := toEuclidean

/-- 位相 e^{i⟪P, Tw⟫}（定義） -/
noncomputable def ex (P : Vn E) (w : E) : ℂ := cexp ((⟪P, Te E w⟫ : ℝ) * I)

theorem ex_norm (P : Vn E) (w : E) : ‖ex P w‖ = 1 := by unfold ex; rw [Complex.norm_eq_abs, abs_exp_ofReal_mul_I]
theorem ex_add (P : Vn E) (w w' : E) : ex P (w + w') = ex P w * ex P w' := by
  unfold ex; rw [map_add, inner_add_right, ← Complex.exp_add]; congr 1; push_cast; ring
theorem ex_conj (P : Vn E) (w : E) : conj (ex P w) = ex P (-w) := by
  unfold ex; rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_neg, inner_neg_right]; congr 1; push_cast; ring
theorem ex_cont : Continuous fun p : Vn E × E => ex p.1 p.2 := by
  unfold ex
  exact Complex.continuous_exp.comp ((continuous_ofReal.comp (continuous_fst.inner ((Te E).continuous.comp continuous_snd))).mul continuous_const)

/-- Gauss 関数（定義） -/
noncomputable def Gs (s : ℝ) (v : E) : ℝ := Real.exp (-(‖Te E v‖ ^ 2 / (4 * s)))

/-- 補題（中）：P についての Gauss 積分 -/
theorem gaussP {s : ℝ} (hs : 0 < s) (w : E) :
    ∫ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P w = (((Real.pi / s) ^ ((finrank ℝ E : ℝ) / 2) * Gs s w : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Vn E) (b := (s : ℂ)) (by rwa [ofReal_re]) I (Te E w)
  have e : ∀ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P w = cexp (-(s : ℂ) * ‖P‖ ^ 2 + I * ⟪Te E w, P⟫) := fun P => by
    unfold ex
    rw [ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), h, finrank_euclideanSpace, Fintype.card_fin]
  unfold Gs
  rw [ofReal_mul, ofReal_exp, ofReal_cpow (by positivity)]
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  congr 2
  · push_cast; rfl
  · push_cast; rfl
  · rw [I_sq]
    push_cast
    field_simp

/-- 自己相関（定義） -/
noncomputable def Ac (μ : Measure E) (ε : ℝ) (φ : E → ℂ) (w : E) : ℂ := ∫ z, φ (z + ε • w) * conj (φ z) ∂μ
/-- 波束との重なり（定義） -/
noncomputable def ov (μ : Measure E) (ε : ℝ) (φ : E → ℂ) (P : Vn E) : ℂ := ∫ z, φ z * ex P (-(ε⁻¹ • z)) ∂μ

theorem Gs_int {s : ℝ} (hs : 0 < s) : Integrable (Gs s : E → ℝ) μ := by
  have h : Integrable fun P : Vn E => Real.exp (-(1 / (4 * s)) * ‖P‖ ^ 2) := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vn E) (b := ((1 / (4 * s) : ℝ) : ℂ)) (by rw [ofReal_re]; positivity) 0 0).norm
    refine this.congr (Filter.Eventually.of_forall fun P => ?_)
    show ‖cexp (-((1 / (4 * s) : ℝ) : ℂ) * ‖P‖ ^ 2 + 0 * _)‖ = _
    rw [zero_mul, add_zero, show -((1 / (4 * s) : ℝ) : ℂ) * (‖P‖ : ℂ) ^ 2 = ((-(1 / (4 * s)) * ‖P‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, norm_real,
      Real.norm_eq_abs, _root_.abs_of_pos (Real.exp_pos _)]
  -- 体積の測度を T で引き戻す
  have hm : (Measure.map (Te E) μ).IsAddHaarMeasure := (Te E).isAddHaarMeasure_map μ
  have hc : ∃ c : NNReal, Measure.map (Te E) μ = c • (volume : Measure (Vn E)) := ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  obtain ⟨c, hc⟩ := hc
  have h2 : Integrable (fun P : Vn E => Real.exp (-(1 / (4 * s)) * ‖P‖ ^ 2)) (Measure.map (Te E) μ) := by rw [hc]; exact h.smul_measure_nnreal
  have h3 := (integrable_map_measure h2.aestronglyMeasurable (Te E).continuous.aemeasurable).1 h2
  refine h3.congr (Filter.Eventually.of_forall fun v => ?_)
  show Real.exp (-(1 / (4 * s)) * ‖Te E v‖ ^ 2) = Gs s v
  unfold Gs
  congr 1
  ring

/-- 補題（軽）：Gauss 関数は可積分 -/
theorem gP_int {s : ℝ} (hs : 0 < s) : Integrable fun P : Vn E => Real.exp (-s * ‖P‖ ^ 2) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vn E) (b := (s : ℂ)) (by rwa [ofReal_re]) 0 0).norm
  refine this.congr (Filter.Eventually.of_forall fun P => ?_)
  show ‖cexp (-(s : ℂ) * ‖P‖ ^ 2 + 0 * _)‖ = _
  rw [zero_mul, add_zero, show -(s : ℂ) * (‖P‖ : ℂ) ^ 2 = ((-s * ‖P‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, norm_real, Real.norm_eq_abs, _root_.abs_of_pos (Real.exp_pos _)]

section joint
attribute [local irreducible] ex

/-- 補題（中）：P と p の両方についての可積分性 -/
theorem joint_int {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] {m : Measure α} [SFinite m] {g : Vn E → ℝ}
    (gP : Integrable fun P => Real.exp (g P)) (cg : Continuous g) {W : α → ℂ} (mW : StronglyMeasurable W) (iW : Integrable (fun p => ‖W p‖) m) {L : α → E} (cL : Continuous L) :
    Integrable (uncurry fun (P : Vn E) (p : α) => ((Real.exp (g P) : ℝ) : ℂ) * (W p * ex P (L p))) (volume.prod m) := by
  have c1 : Continuous fun z : Vn E × α => ((Real.exp (g z.1) : ℝ) : ℂ) := continuous_ofReal.comp (Real.continuous_exp.comp (cg.comp continuous_fst))
  have c0 : Continuous fun z : Vn E × α => (z.1, L z.2) := continuous_fst.prod_mk (cL.comp continuous_snd)
  have c2 : Continuous fun z : Vn E × α => ex z.1 (L z.2) := ex_cont.comp c0
  have m2 : StronglyMeasurable fun z : Vn E × α => W z.2 := mW.comp_measurable measurable_snd
  have mm : StronglyMeasurable fun z : Vn E × α => ((Real.exp (g z.1) : ℝ) : ℂ) * (W z.2 * ex z.1 (L z.2)) := c1.stronglyMeasurable.mul (m2.mul c2.stronglyMeasurable)
  refine Integrable.mono' (gP.prod_mul iW) mm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  show ‖((Real.exp (g z.1) : ℝ) : ℂ) * (W z.2 * ex z.1 (L z.2))‖ ≤ Real.exp (g z.1) * ‖W z.2‖
  rw [norm_mul, norm_mul, ex_norm, mul_one, norm_real, Real.norm_eq_abs, _root_.abs_of_pos (Real.exp_pos _)]

end joint

/-- 定理（重）：P の積分を先に行う -/
theorem husimi1 {ε s : ℝ} (hs : 0 < s) {φ : E → ℂ} (hφ : Integrable φ μ) (hm : StronglyMeasurable φ) (y : E) :
    ∫ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P y * (ov μ ε φ P * conj (ov μ ε φ P))
      = (((Real.pi / s) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ p : E × E, φ p.1 * conj (φ p.2) * (Gs s (y - ε⁻¹ • (p.1 - p.2)) : ℂ) ∂(μ.prod μ) := by
  have gP := gP_int (E := E) hs
  -- 二重積分にする
  have e1 : ∀ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P y * (ov μ ε φ P * conj (ov μ ε φ P))
      = ∫ p : E × E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * (φ p.1 * conj (φ p.2) * ex P (y - ε⁻¹ • (p.1 - p.2))) ∂(μ.prod μ) := fun P => by
    have c : conj (ov μ ε φ P) = ∫ z, conj (φ z) * ex P (ε⁻¹ • z) ∂μ := by
      unfold ov
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      show conj (φ z * ex P (-(ε⁻¹ • z))) = _
      rw [map_mul, ex_conj, neg_neg]
    rw [c, integral_mul_left]
    unfold ov
    rw [← integral_prod_mul, mul_assoc, ← integral_mul_left]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show ex P y * (φ p.1 * ex P (-(ε⁻¹ • p.1)) * (conj (φ p.2) * ex P (ε⁻¹ • p.2))) = φ p.1 * conj (φ p.2) * ex P (y - ε⁻¹ • (p.1 - p.2))
    rw [show y - ε⁻¹ • (p.1 - p.2) = y + (-(ε⁻¹ • p.1) + ε⁻¹ • p.2) by rw [smul_sub]; abel, ex_add, ex_add]
    ring
  have iφ2 : Integrable (fun p : E × E => ‖φ p.1‖ * ‖φ p.2‖) (μ.prod μ) := hφ.norm.prod_mul hφ.norm
  have mφ2 : StronglyMeasurable fun p : E × E => φ p.1 * conj (φ p.2) := (hm.comp_measurable measurable_fst).mul (continuous_conj.comp_stronglyMeasurable (hm.comp_measurable measurable_snd))
  have hi : Integrable (uncurry fun (P : Vn E) (p : E × E) => ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * (φ p.1 * conj (φ p.2) * ex P (y - ε⁻¹ • (p.1 - p.2)))) (volume.prod (μ.prod μ)) :=
    joint_int (g := fun P => -s * ‖P‖ ^ 2) gP (by fun_prop) mφ2 (iφ2.congr (Filter.Eventually.of_forall fun p => by
      show ‖φ p.1‖ * ‖φ p.2‖ = ‖φ p.1 * conj (φ p.2)‖
      rw [norm_mul, RCLike.norm_conj])) (L := fun p => y - ε⁻¹ • (p.1 - p.2)) (by fun_prop)
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_integral_swap hi]
  -- P の積分
  have e2 : ∀ p : E × E, ∫ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * (φ p.1 * conj (φ p.2) * ex P (y - ε⁻¹ • (p.1 - p.2)))
      = (((Real.pi / s) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * (φ p.1 * conj (φ p.2) * (Gs s (y - ε⁻¹ • (p.1 - p.2)) : ℂ)) := fun p => by
    have : ∀ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * (φ p.1 * conj (φ p.2) * ex P (y - ε⁻¹ • (p.1 - p.2)))
        = φ p.1 * conj (φ p.2) * (((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P (y - ε⁻¹ • (p.1 - p.2))) := fun P => by ring
    simp only [this]
    rw [integral_mul_left, gaussP hs]
    push_cast
    ring
  simp only [e2]
  exact integral_mul_left _ _

/-- 定理（重）：変数変換 z = z′ + ε(y − v) -/
theorem husimi2 {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {φ : E → ℂ} (hφ : Integrable φ μ) (hm : StronglyMeasurable φ) {K : ℝ} (bφ : ∀ z, ‖φ z‖ ≤ K) (y : E) :
    ∫ p : E × E, φ p.1 * conj (φ p.2) * (Gs s (y - ε⁻¹ • (p.1 - p.2)) : ℂ) ∂(μ.prod μ) = ((ε ^ finrank ℝ E : ℝ) : ℂ) * ∫ v, (Gs s v : ℂ) * Ac μ ε φ (y - v) ∂μ := by
  set n := finrank ℝ E
  have iφ2 : Integrable (fun p : E × E => ‖φ p.1‖ * ‖φ p.2‖) (μ.prod μ) := hφ.norm.prod_mul hφ.norm
  have mφ2 : StronglyMeasurable fun p : E × E => φ p.1 * conj (φ p.2) := (hm.comp_measurable measurable_fst).mul (continuous_conj.comp_stronglyMeasurable (hm.comp_measurable measurable_snd))
  have G1 : ∀ v : E, Gs s v ≤ 1 := fun v => Real.exp_le_one_iff.2 (by have : 0 ≤ ‖Te E v‖ ^ 2 / (4 * s) := by positivity
                                                                      linarith)
  have cG : Continuous (Gs s : E → ℝ) := by unfold Gs; have := (Te E).continuous; fun_prop
  have G0 : ∀ v : E, 0 ≤ Gs s v := fun v => (Real.exp_pos _).le
  have i3 : Integrable (fun p : E × E => φ p.1 * conj (φ p.2) * (Gs s (y - ε⁻¹ • (p.1 - p.2)) : ℂ)) (μ.prod μ) := by
    refine Integrable.mono' iφ2 (mφ2.mul (by fun_prop : Continuous fun p : E × E => (Gs s (y - ε⁻¹ • (p.1 - p.2)) : ℂ)).stronglyMeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (G0 _)]
    exact mul_le_of_le_one_right (by positivity) (G1 _)
  rw [integral_prod_symm _ i3]
  have e3 : ∀ z' : E, ∫ z, φ z * conj (φ z') * (Gs s (y - ε⁻¹ • (z - z')) : ℂ) ∂μ = ((ε ^ n : ℝ) : ℂ) * ∫ v, (Gs s v : ℂ) * (φ (z' + ε • (y - v)) * conj (φ z')) ∂μ := fun z' => by
    have a1 := integral_add_left_eq_self (μ := μ) (fun z => φ z * conj (φ z') * (Gs s (y - ε⁻¹ • (z - z')) : ℂ)) z'
    have a2 := Measure.integral_comp_smul μ (fun u => φ (z' + u) * conj (φ z') * (Gs s (y - ε⁻¹ • u) : ℂ)) ε
    have a3 := integral_sub_left_eq_self (fun w => φ (z' + ε • w) * conj (φ z') * (Gs s (y - w) : ℂ)) μ y
    simp only [add_sub_cancel_left] at a1
    simp only [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at a2
    simp only [sub_sub_cancel] at a3
    rw [← a1]
    have ep : 0 < ε ^ n := by positivity
    have a4 : ∫ u, φ (z' + u) * conj (φ z') * (Gs s (y - ε⁻¹ • u) : ℂ) ∂μ = ((ε ^ n : ℝ) : ℂ) * ∫ w, φ (z' + ε • w) * conj (φ z') * (Gs s (y - w) : ℂ) ∂μ := by
      rw [a2, _root_.abs_of_pos (inv_pos.2 ep), real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ep.ne', ofReal_one, one_mul]
    rw [a4, ← a3]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
  simp only [e3]
  rw [integral_mul_left]
  congr 1
  have i4 : Integrable (uncurry fun (z' v : E) => (Gs s v : ℂ) * (φ (z' + ε • (y - v)) * conj (φ z'))) (μ.prod μ) := by
    refine Integrable.mono' ((hφ.norm.const_mul K).prod_mul (Gs_int (μ := μ) hs)) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have c1 : Continuous fun p : E × E => (Gs s p.2 : ℂ) := by fun_prop
      have c2 : Continuous fun p : E × E => p.1 + ε • (y - p.2) := by fun_prop
      exact (c1.stronglyMeasurable.mul ((hm.comp_measurable c2.measurable).mul (continuous_conj.comp_stronglyMeasurable (hm.comp_measurable measurable_fst)))).aestronglyMeasurable
    · obtain ⟨z', v⟩ := p
      simp only [uncurry_apply_pair]
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (G0 _)]
      have := mul_le_mul_of_nonneg_right (bφ (z' + ε • (y - v))) (mul_nonneg (norm_nonneg _) (G0 v) : 0 ≤ ‖φ z'‖ * Gs s v)
      linarith
  rw [integral_integral_swap i4]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show ∫ z', (Gs s v : ℂ) * (φ (z' + ε • (y - v)) * conj (φ z')) ∂μ = _
  rw [integral_mul_left]
  rfl

/-- 定理（重・主） -/
theorem husimi {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {φ : E → ℂ} (hφ : Integrable φ μ) (hm : StronglyMeasurable φ) {K : ℝ} (bφ : ∀ z, ‖φ z‖ ≤ K) (y : E) :
    ∫ P : Vn E, ((Real.exp (-s * ‖P‖ ^ 2) : ℝ) : ℂ) * ex P y * (ov μ ε φ P * conj (ov μ ε φ P))
      = (((Real.pi / s) ^ ((finrank ℝ E : ℝ) / 2) * ε ^ finrank ℝ E : ℝ) : ℂ) * ∫ v, (Gs s v : ℂ) * Ac μ ε φ (y - v) ∂μ := by
  rw [husimi1 hs hφ hm, husimi2 hε hs hφ hm bφ, ofReal_mul, mul_assoc]

end CFT.Husimi
