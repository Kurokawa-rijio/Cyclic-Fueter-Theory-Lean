/-
  鍵 K3（XV.9 の土台）：S³ の左からの回転 Y_a と、関数の重みの空間。

  Y_aψ(p) = d/dt|₀ ψ((cos t − sin t e_a)·p)（`Yd`、向きは −e_a p）。
  * [X_a, Y_b] = 0（`XY_comm`）、[Y_a, Y_b] = +2ε_abc Y_c（`commY01` ほか）、ΣY_a² = ΣX_a²（`lapY_eq`）
  * 平均は左からの回転でも不変（`mean_left`）、mean (Y_aψ) = 0（`mean_Yd`）、部分積分（`mean_ibpY`）
  * ΣX_a²f = −N(N + 2)f の関数は、N 次の単項式 z^a w^b z̄^c w̄^d との平均だけで決まる（`zero_of_mono`）
  * そのうち X₃f = i(s − t)f、Y₃f = iNf（s + t = N）をみたすものは、mean (z̄^s w̄^t f) だけで決まる（`zero_of_weight`）
  Peter–Weyl の定理は使わない。
-/
import CFT.Quantum.TTTensorSpectrum
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option maxHeartbeats 1000000

namespace CFT.TTS3

open Quaternion CFT.S3Dirac CFT.S3Op MeasureTheory

attribute [local instance] CFT.S3Op.instMeasS3 CFT.S3Op.instBorelS3 CFT.S3Op.instDivS3 CFT.S3Op.instInvS3

/-! ### 左からの回転 -/

/-- 線形なベクトル場 q ↦ −e_a q（定義） -/
noncomputable def fldL (a : Fin 3) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap (-(LinearMap.mulLeft ℝ (e a)))

theorem fldL_apply (a : Fin 3) (q : ℍ[ℝ]) : fldL a q = -(e a * q) := rfl

/-- 左からの回転による微分 Y_a（定義、実際の微分） -/
noncomputable def Yd (a : Fin 3) (ψ : S3 → ℂ) (p : S3) : ℂ := deriv (fun t : ℝ => ψ (ex a t * p)) 0

theorem ey_path (a : Fin 3) (p : S3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((ex a s * p : S3) : ℍ[ℝ])) (fldL a ((ex a t * p : S3) : ℍ[ℝ])) t := by
  have h : HasDerivAt (fun s : ℝ => Real.cos s • (p : ℍ[ℝ]) - Real.sin s • (e a * (p : ℍ[ℝ])))
      ((-Real.sin t) • (p : ℍ[ℝ]) - Real.cos t • (e a * (p : ℍ[ℝ]))) t :=
    ((Real.hasDerivAt_cos t).smul_const (p : ℍ[ℝ])).sub ((Real.hasDerivAt_sin t).smul_const (e a * (p : ℍ[ℝ])))
  have hv : ∀ s : ℝ, ((ex a s * p : S3) : ℍ[ℝ]) = Real.cos s • (p : ℍ[ℝ]) - Real.sin s • (e a * (p : ℍ[ℝ])) := by
    intro s
    show (Real.cos s • (1 : ℍ[ℝ]) - Real.sin s • e a) * (p : ℍ[ℝ]) = _
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  have hf : (fun s : ℝ => ((ex a s * p : S3) : ℍ[ℝ]))
      = fun s : ℝ => Real.cos s • (p : ℍ[ℝ]) - Real.sin s • (e a * (p : ℍ[ℝ])) := funext hv
  rw [hf, hv t, fldL_apply]
  refine h.congr_deriv ?_
  rw [mul_sub, mul_smul_comm, mul_smul_comm, ← mul_assoc, e_sq, neg_mul, one_mul]
  module

theorem Yd_eq {F : ℍ[ℝ] → ℂ} (hF : ContDiff ℝ smo F) {ψ : S3 → ℂ} (h : ∀ p : S3, ψ p = F p) (a : Fin 3) (p : S3) :
    Yd a ψ p = fderiv ℝ F (p : ℍ[ℝ]) (fldL a (p : ℍ[ℝ])) := by
  have k0 := (((hF.differentiable one_le_smo) ((ex a 0 * p : S3) : ℍ[ℝ])).hasFDerivAt).comp_hasDerivAt (0 : ℝ) (ey_path a p 0)
  have k := k0.deriv
  rw [ex_zero, one_mul] at k
  rw [← k]
  unfold Yd
  congr 1
  funext t
  exact h _

theorem Sm.pathY {ψ : S3 → ℂ} (h : Sm ψ) (a : Fin 3) (p : S3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (ex a s * p)) (Yd a ψ (ex a t * p)) t := by
  obtain ⟨F, hF, hψ⟩ := h
  rw [Yd_eq hF hψ a (ex a t * p)]
  have hf : (fun s : ℝ => ψ (ex a s * p)) = fun s : ℝ => F ((ex a s * p : S3) : ℍ[ℝ]) := funext fun s => hψ _
  rw [hf]
  exact (((hF.differentiable one_le_smo) ((ex a t * p : S3) : ℍ[ℝ])).hasFDerivAt).comp_hasDerivAt t (ey_path a p t)

theorem Sm.atY {ψ : S3 → ℂ} (h : Sm ψ) (a : Fin 3) (p : S3) : HasDerivAt (fun s : ℝ => ψ (ex a s * p)) (Yd a ψ p) 0 := by
  have k := Sm.pathY h a p 0
  rw [ex_zero, one_mul] at k
  exact k

theorem contDiff_fldL {F : ℍ[ℝ] → ℂ} (hF : ContDiff ℝ smo F) (a : Fin 3) : ContDiff ℝ smo fun q => fderiv ℝ F q (fldL a q) :=
  (hF.fderiv_right (m := smo) (le_of_eq ENat.coe_top_add_one)).clm_apply (fldL a).contDiff

theorem Sm.yd {ψ : S3 → ℂ} (h : Sm ψ) (a : Fin 3) : Sm (Yd a ψ) := by
  obtain ⟨F, hF, hψ⟩ := h
  exact ⟨fun q => fderiv ℝ F q (fldL a q), contDiff_fldL hF a, fun p => Yd_eq hF hψ a p⟩

theorem Yd_const (c : ℂ) (a : Fin 3) (p : S3) : Yd a (fun _ : S3 => c) p = 0 := deriv_const _ _

theorem Yd_add {f g : S3 → ℂ} (h : Sm f) (k : Sm g) (a : Fin 3) (p : S3) :
    Yd a (fun p => f p + g p) p = Yd a f p + Yd a g p := ((Sm.atY h a p).add (Sm.atY k a p)).deriv

theorem Yd_mul {f g : S3 → ℂ} (h : Sm f) (k : Sm g) (a : Fin 3) (p : S3) :
    Yd a (fun p => f p * g p) p = Yd a f p * g p + f p * Yd a g p := by
  have t := ((Sm.atY h a p).mul (Sm.atY k a p)).deriv
  simp only [ex_zero, one_mul] at t
  exact t

theorem Yd_cmul {f : S3 → ℂ} (c : ℂ) (h : Sm f) (a : Fin 3) (p : S3) : Yd a (fun p => c * f p) p = c * Yd a f p := by
  rw [Yd_mul (Sm.const c) h, Yd_const, zero_mul, zero_add]

theorem Yd_lc {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (c d : ℂ) (a : Fin 3) (p : S3) :
    Yd a (fun p => c * f p + d * g p) p = c * Yd a f p + d * Yd a g p := by
  rw [Yd_add (Sm.cmul c hf) (Sm.cmul d hg), Yd_cmul c hf, Yd_cmul d hg]

theorem Yd_bar {f : S3 → ℂ} (h : Sm f) (a : Fin 3) : Yd a (bar f) = bar (Yd a f) :=
  funext fun p => ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Sm.atY h a p)).deriv

/-! ### 交換関係 -/

/-- 2 階の微分の式：ベクトル場 A, B について (A(Bψ))(p) = F′(p)[B A p] + F″(p)[A p, B p] -/
theorem second_form {F : ℍ[ℝ] → ℂ} (hF : ContDiff ℝ smo F) (A B : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (q : ℍ[ℝ]) :
    fderiv ℝ (fun q => fderiv ℝ F q (B q)) q (A q)
      = fderiv ℝ F q (B (A q)) + fderiv ℝ (fderiv ℝ F) q (A q) (B q) := by
  have hF1 : ContDiff ℝ smo (fderiv ℝ F) := hF.fderiv_right (m := smo) (le_of_eq ENat.coe_top_add_one)
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) q) q := ((hF1.differentiable one_le_smo) q).hasFDerivAt
  have k := h2.clm_apply (B.hasFDerivAt (x := q))
  rw [k.fderiv]
  rfl

theorem second_symm {F : ℍ[ℝ] → ℂ} (hF : ContDiff ℝ smo F) (q v w : ℍ[ℝ]) :
    fderiv ℝ (fderiv ℝ F) q v w = fderiv ℝ (fderiv ℝ F) q w v := by
  have hF1 : ContDiff ℝ smo (fderiv ℝ F) := hF.fderiv_right (m := smo) (le_of_eq ENat.coe_top_add_one)
  exact second_derivative_symmetric (𝕜 := ℝ) (fun y => ((hF.differentiable one_le_smo) y).hasFDerivAt)
    ((hF1.differentiable one_le_smo) q).hasFDerivAt v w

/-- 種類：定理。左右の回転は可換：X_aY_b = Y_bX_a -/
theorem XY_comm {ψ : S3 → ℂ} (h : Sm ψ) (a b : Fin 3) (p : S3) : Xd a (Yd b ψ) p = Yd b (Xd a ψ) p := by
  obtain ⟨F, hF, hψ⟩ := h
  rw [Xd_eq (contDiff_fldL hF b) (fun p => Yd_eq hF hψ b p) a p, Yd_eq (contDiff_fld hF a) (fun p => Xd_eq hF hψ a p) b p,
    second_form hF (fld a) (fldL b), second_form hF (fldL b) (fld a), second_symm hF]
  congr 2
  rw [fldL_apply, fld_apply, fld_apply, fldL_apply, mul_neg, neg_mul, mul_assoc]

theorem YY_eq {ψ : S3 → ℂ} (h : Sm ψ) (a b : Fin 3) (p : S3) :
    ∃ L : ℍ[ℝ] →L[ℝ] ℂ, Yd a (Yd b ψ) p - Yd b (Yd a ψ) p = L ((e b * e a - e a * e b) * (p : ℍ[ℝ]))
      ∧ ∀ c, Yd c ψ p = L (-(e c * (p : ℍ[ℝ]))) := by
  obtain ⟨F, hF, hψ⟩ := h
  refine ⟨fderiv ℝ F (p : ℍ[ℝ]), ?_, fun c => Yd_eq hF hψ c p⟩
  rw [Yd_eq (contDiff_fldL hF b) (fun p => Yd_eq hF hψ b p) a p, Yd_eq (contDiff_fldL hF a) (fun p => Yd_eq hF hψ a p) b p,
    second_form hF (fldL a) (fldL b), second_form hF (fldL b) (fldL a), second_symm hF, add_sub_add_right_eq_sub, ← map_sub]
  congr 1
  rw [fldL_apply, fldL_apply, fldL_apply, fldL_apply, mul_neg, mul_neg, neg_neg, neg_neg, sub_mul, mul_assoc, mul_assoc]

/-- 種類：定理。[Y₁, Y₂] = 2Y₃ -/
theorem commY01 {f : S3 → ℂ} (h : Sm f) (p : S3) : Yd 0 (Yd 1 f) p - Yd 1 (Yd 0 f) p = 2 * Yd 2 f p := by
  obtain ⟨L, e1, e2⟩ := YY_eq h 0 1 p
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := e_table
  have k : (e 1 * e 0 - e 0 * e 1) * (p : ℍ[ℝ]) = (2 : ℝ) • -(e 2 * (p : ℍ[ℝ])) := by
    rw [t1, t4, sub_mul, neg_mul]
    module
  rw [e1, e2, k, _root_.map_smul, Complex.real_smul]
  push_cast
  ring

theorem commY12 {f : S3 → ℂ} (h : Sm f) (p : S3) : Yd 1 (Yd 2 f) p - Yd 2 (Yd 1 f) p = 2 * Yd 0 f p := by
  obtain ⟨L, e1, e2⟩ := YY_eq h 1 2 p
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := e_table
  have k : (e 2 * e 1 - e 1 * e 2) * (p : ℍ[ℝ]) = (2 : ℝ) • -(e 0 * (p : ℍ[ℝ])) := by
    rw [t2, t5, sub_mul, neg_mul]
    module
  rw [e1, e2, k, _root_.map_smul, Complex.real_smul]
  push_cast
  ring

theorem commY20 {f : S3 → ℂ} (h : Sm f) (p : S3) : Yd 2 (Yd 0 f) p - Yd 0 (Yd 2 f) p = 2 * Yd 1 f p := by
  obtain ⟨L, e1, e2⟩ := YY_eq h 2 0 p
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := e_table
  have k : (e 0 * e 2 - e 2 * e 0) * (p : ℍ[ℝ]) = (2 : ℝ) • -(e 1 * (p : ℍ[ℝ])) := by
    rw [t3, t6, sub_mul, neg_mul]
    module
  rw [e1, e2, k, _root_.map_smul, Complex.real_smul]
  push_cast
  ring

/-! ### ΣY_a² = ΣX_a² -/

/-- p の右からの積 p e_a、左からの積 e_a p の、基底 1, e₁, e₂, e₃ での成分 -/
theorem fld_comp (q : ℍ[ℝ]) :
    (fld 0 q = q.imI • (1 : ℍ[ℝ]) - q.re • e 0 - q.imK • e 1 + q.imJ • e 2 ∧
      fld 1 q = q.imJ • (1 : ℍ[ℝ]) + q.imK • e 0 - q.re • e 1 - q.imI • e 2 ∧
      fld 2 q = q.imK • (1 : ℍ[ℝ]) - q.imJ • e 0 + q.imI • e 1 - q.re • e 2) ∧
    (fldL 0 q = q.imI • (1 : ℍ[ℝ]) - q.re • e 0 + q.imK • e 1 - q.imJ • e 2 ∧
      fldL 1 q = q.imJ • (1 : ℍ[ℝ]) - q.imK • e 0 - q.re • e 1 + q.imI • e 2 ∧
      fldL 2 q = q.imK • (1 : ℍ[ℝ]) + q.imJ • e 0 - q.imI • e 1 - q.re • e 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only [fld_apply, fldL_apply] <;> ext <;> simp [e]

theorem fld_twice (a : Fin 3) (q : ℍ[ℝ]) : fld a (fld a q) = -q ∧ fldL a (fldL a q) = -q := by
  constructor
  · rw [fld_apply, fld_apply, neg_mul, neg_neg, mul_assoc, e_sq, mul_neg, mul_one]
  · rw [fldL_apply, fldL_apply, mul_neg, neg_neg, ← mul_assoc, e_sq, neg_mul, one_mul]

/-- 種類：定理（重）。左右の Casimir は等しい：Y₁² + Y₂² + Y₃² = X₁² + X₂² + X₃² -/
theorem lapY_eq {ψ : S3 → ℂ} (h : Sm ψ) (p : S3) :
    Yd 0 (Yd 0 ψ) p + Yd 1 (Yd 1 ψ) p + Yd 2 (Yd 2 ψ) p = lap ψ p := by
  obtain ⟨F, hF, hψ⟩ := h
  have hx : ∀ a, Xd a (Xd a ψ) p = fderiv ℝ F (p : ℍ[ℝ]) (-(p : ℍ[ℝ]))
      + fderiv ℝ (fderiv ℝ F) (p : ℍ[ℝ]) (fld a (p : ℍ[ℝ])) (fld a (p : ℍ[ℝ])) := fun a => by
    rw [Xd_eq (contDiff_fld hF a) (fun p => Xd_eq hF hψ a p) a p, second_form hF (fld a) (fld a), (fld_twice a _).1]
  have hy : ∀ a, Yd a (Yd a ψ) p = fderiv ℝ F (p : ℍ[ℝ]) (-(p : ℍ[ℝ]))
      + fderiv ℝ (fderiv ℝ F) (p : ℍ[ℝ]) (fldL a (p : ℍ[ℝ])) (fldL a (p : ℍ[ℝ])) := fun a => by
    rw [Yd_eq (contDiff_fldL hF a) (fun p => Yd_eq hF hψ a p) a p, second_form hF (fldL a) (fldL a), (fld_twice a _).2]
  rw [lap_three, hx, hx, hx, hy, hy, hy]
  generalize fderiv ℝ (fderiv ℝ F) (p : ℍ[ℝ]) = B
  generalize fderiv ℝ F (p : ℍ[ℝ]) = L
  generalize (p : ℍ[ℝ]) = q
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := fld_comp q
  rw [a0, a1, a2, b0, b1, b2]
  simp only [map_add, map_sub, _root_.map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, Complex.real_smul]
  ring

/-! ### 左からの回転での平均の不変性 -/

/-- 補題（中）：S³ の Haar 測度は右移動でも不変（コンパクト群） -/
theorem hm_right : hm.IsMulRightInvariant := by
  haveI := CFT.S3Op.instHaarS3
  haveI : IsFiniteMeasure hm := ⟨isCompact_univ.measure_lt_top⟩
  refine ⟨fun g => ?_⟩
  have hmes : Measurable fun x : S3 => x * g := (continuous_mul_right g).measurable
  haveI : IsFiniteMeasure (Measure.map (· * g) hm) := ⟨by rw [Measure.map_apply hmes MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have k := Measure.isMulInvariant_eq_smul_of_compactSpace (Measure.map (· * g) hm) hm
  have k1 := congrArg (fun μ : Measure S3 => μ Set.univ) k
  simp only [Measure.map_apply hmes MeasurableSet.univ, Set.preimage_univ, Measure.smul_apply] at k1
  have u0 : hm Set.univ ≠ 0 := (isOpen_univ.measure_pos hm Set.univ_nonempty).ne'
  have u1 : hm Set.univ ≠ ⊤ := measure_ne_top _ _
  have c1 : ((Measure.haarScalarFactor (Measure.map (· * g) hm) hm : NNReal) : ENNReal) = 1 := by
    have k2 : ((Measure.haarScalarFactor (Measure.map (· * g) hm) hm : NNReal) : ENNReal) * hm Set.univ = 1 * hm Set.univ := by
      rw [one_mul]
      exact k1.symm
    exact (ENNReal.mul_eq_mul_right u0 u1).mp k2
  have c2 : Measure.haarScalarFactor (Measure.map (· * g) hm) hm = 1 := ENNReal.coe_eq_one.mp c1
  rw [c2, one_smul] at k
  exact k

/-- 種類：定理。mean (f(h·)) = mean f -/
theorem mean_left (f : S3 → ℂ) (h : S3) : mean (fun p => f (h * p)) = mean f := by
  haveI := hm_right
  have k := integral_mul_right_eq_self (μ := hm) (fun g : S3 => f g⁻¹) h⁻¹
  unfold mean
  rw [← k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show f (h * g⁻¹) = f (g * h⁻¹)⁻¹
  rw [mul_inv_rev, inv_inv]

theorem mean_Yd {f : S3 → ℂ} (hf : Sm f) (a : Fin 3) : mean (Yd a f) = 0 := by
  have hc : Continuous (Yd a f) := (Sm.yd hf a).continuous
  haveI : IsFiniteMeasure hm := by
    haveI := CFT.S3Op.instHaarS3
    exact ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have mc : ∀ t : ℝ, Continuous fun g : S3 => ex a t * g⁻¹ := fun t => continuous_const.mul continuous_inv
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := hm) (𝕜 := ℝ)
    (F := fun (t : ℝ) (g : S3) => f (ex a t * g⁻¹)) (F' := fun (t : ℝ) (g : S3) => Yd a f (ex a t * g⁻¹))
    (x₀ := 0) (ε := 1) (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun t => (intble (hf.continuous.comp (mc t))).aestronglyMeasurable)
    (intble (hf.continuous.comp (mc 0)))
    (intble (hc.comp (mc 0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g t _ => hC _ (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun g t _ => Sm.pathY hf a g⁻¹ t)
  have h1 : (fun t : ℝ => ∫ g, f (ex a t * g⁻¹) ∂hm) = fun _ => mean f := funext fun t => mean_left f (ex a t)
  have h2 : (∫ g, Yd a f (ex a 0 * g⁻¹) ∂hm) = mean (Yd a f) := mean_left (Yd a f) (ex a 0)
  have h3 := key.2
  rw [h1] at h3
  rw [← h2]
  exact h3.unique (hasDerivAt_const (0 : ℝ) (mean f))

theorem mean_ibpY {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (a : Fin 3) :
    mean (fun p => Yd a f p * g p) = -mean (fun p => f p * Yd a g p) := by
  have h := mean_Yd (hf.mul hg) a
  have e1 : Yd a (fun p => f p * g p) = fun p => Yd a f p * g p + f p * Yd a g p := funext fun p => Yd_mul hf hg a p
  rw [e1, mean_add ((Sm.yd hf a).mul hg).continuous (hf.mul (Sm.yd hg a)).continuous] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### 単項式との平均 -/

/-- n(n + 2) = N(N + 2) なら n = N -/
theorem nn2_inj {n N : ℕ} (h : (N : ℂ) * ((N : ℂ) + 2) = (n : ℂ) * ((n : ℂ) + 2)) : n = N := by
  have h1 : N * (N + 2) = n * (n + 2) := by exact_mod_cast h
  nlinarith [Nat.lt_or_ge n N, Nat.lt_or_ge N n, sq_nonneg ((n : ℤ) - N)]

/-- 種類：定理（重）。ΣX_a²ψ = −N(N + 2)ψ で、N 次のモーメント mean (ℓ_u^N ψ) がすべて 0 なら ψ = 0 -/
theorem zero_of_moment {ψ : S3 → ℂ} (hψ : Sm ψ) (N : ℕ) (hl : ∀ p, lap ψ p = -((N : ℂ) * ((N : ℂ) + 2)) * ψ p)
    (hN : ∀ u, mean (fun p => ln u p ^ N * ψ p) = 0) (p : S3) : ψ p = 0 := by
  refine eq_zero_of_moments hψ.continuous (fun u => ?_) p
  have hs := ln_sm u
  have ib : ∀ f : S3 → ℂ, Sm f → mean (fun p => lap f p * ψ p) = -((N : ℂ) * ((N : ℂ) + 2)) * mean (fun p => f p * ψ p) := by
    intro f hf
    rw [mean_lap hf hψ, ← mean_cmul]
    congr 1
    funext p
    rw [hl p]
    ring1
  have use : ∀ n : ℕ, ((N : ℂ) * ((N : ℂ) + 2) - (n : ℂ) * ((n : ℂ) + 2)) * mean (fun p => ln u p ^ n * ψ p) = 0 →
      mean (fun p => ln u p ^ n * ψ p) = 0 := by
    intro n h
    rcases mul_eq_zero.mp h with k | k
    · rw [nn2_inj (sub_eq_zero.mp k)]
      exact hN u
    · exact k
  have step0 : mean (fun p => ln u p ^ 0 * ψ p) = 0 := by
    refine use 0 ?_
    have t := ib (fun p => ln u p ^ 0) (hs.pow 0)
    have e1 : (fun p : S3 => lap (fun p => ln u p ^ 0) p * ψ p) = fun p => 0 * ψ p := funext fun p => by
      have z : (fun p : S3 => ln u p ^ 0) = fun _ => (1 : ℂ) := funext fun _ => pow_zero _
      rw [z, lap_const]
    rw [e1, mean_cmul, zero_mul] at t
    rw [Nat.cast_zero, zero_mul, sub_zero]
    linear_combination t
  have step1 : mean (fun p => ln u p ^ 1 * ψ p) = 0 := by
    refine use 1 ?_
    have t := ib (fun p => ln u p ^ 1) (hs.pow 1)
    have e1 : (fun p : S3 => lap (fun p => ln u p ^ 1) p * ψ p) = fun p => -3 * (ln u p ^ 1 * ψ p) := funext fun p => by
      have z : (fun p : S3 => ln u p ^ 1) = ln u := funext fun _ => pow_one _
      rw [z, lap_ln, pow_one, mul_assoc]
    rw [e1, mean_cmul] at t
    rw [Nat.cast_one]
    linear_combination t
  have step : ∀ n : ℕ, mean (fun p => ln u p ^ n * ψ p) = 0 → mean (fun p => ln u p ^ (n + 2) * ψ p) = 0 := by
    intro n hn
    refine use (n + 2) ?_
    have t := ib (fun p => ln u p ^ (n + 2)) (hs.pow (n + 2))
    have e1 : (fun p : S3 => lap (fun p => ln u p ^ (n + 2)) p * ψ p)
        = fun p => -(((n : ℂ) + 2) * ((n : ℂ) + 4)) * (ln u p ^ (n + 2) * ψ p)
          + (((n : ℂ) + 2) * ((n : ℂ) + 1) * (nq u : ℂ)) * (ln u p ^ n * ψ p) := by
      funext p
      rw [lap_ln_pow]
      ring1
    rw [e1, mean_add (Sm.cmul _ ((hs.pow (n + 2)).mul hψ)).continuous (Sm.cmul _ ((hs.pow n).mul hψ)).continuous,
      mean_cmul, mean_cmul, hn, mul_zero, add_zero] at t
    push_cast
    linear_combination t
  have both : ∀ n : ℕ, mean (fun p => ln u p ^ n * ψ p) = 0 ∧ mean (fun p => ln u p ^ (n + 1) * ψ p) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨step0, step1⟩
    | succ n ih => exact ⟨ih.2, step n ih.1⟩
  exact fun n => (both n).1

/-- 単項式 z^a w^b z̄^c w̄^d（定義） -/
noncomputable def mono (a b c d : ℕ) (p : S3) : ℂ := zf p ^ a * wf p ^ b * bar zf p ^ c * bar wf p ^ d

theorem mono_sm (a b c d : ℕ) : Sm (mono a b c d) :=
  (((zf_sm.pow a).mul (wf_sm.pow b)).mul ((bar_sm zf_sm).pow c)).mul ((bar_sm wf_sm).pow d)

/-- ℓ_u は z, w, z̄, w̄ の線形結合 -/
theorem ln_lin (u : ℍ[ℝ]) : ∃ a b c d : ℂ, ∀ p, ln u p = a * zf p + b * wf p + c * bar zf p + d * bar wf p := by
  refine ⟨((u.re : ℂ) + Complex.I * u.imK) / 2, ((u.imI : ℂ) + Complex.I * u.imJ) / 2, ((u.re : ℂ) - Complex.I * u.imK) / 2,
    ((u.imI : ℂ) - Complex.I * u.imJ) / 2, fun p => ?_⟩
  have hz : zf p = ((p : ℍ[ℝ]).re : ℂ) - Complex.I * ((p : ℍ[ℝ]).imK : ℂ) := by
    unfold zf
    rw [cof_eq, cof_eq]
    simp [e]
    ring
  have hw : wf p = ((p : ℍ[ℝ]).imI : ℂ) - Complex.I * ((p : ℍ[ℝ]).imJ : ℂ) := by
    unfold wf
    rw [cof_eq, cof_eq]
    simp [e]
    ring
  have hz' : bar zf p = ((p : ℍ[ℝ]).re : ℂ) + Complex.I * ((p : ℍ[ℝ]).imK : ℂ) := by
    unfold bar
    rw [hz, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hw' : bar wf p = ((p : ℍ[ℝ]).imI : ℂ) + Complex.I * ((p : ℍ[ℝ]).imJ : ℂ) := by
    unfold bar
    rw [hw, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [ln_eq, inner_comp, hz, hw, hz', hw']
  push_cast
  linear_combination ((u.imK : ℂ) * ((p : ℍ[ℝ]).imK : ℂ) + (u.imJ : ℂ) * ((p : ℍ[ℝ]).imJ : ℂ)) * Complex.I_sq

/-- 補題（中）：ℓ_u^N の平均は N 次の単項式の平均で決まる -/
theorem mean_ln_mono {f : S3 → ℂ} (hf : Sm f) (u : ℍ[ℝ]) : ∀ (N a b c d : ℕ),
    (∀ a' b' c' d' : ℕ, a' + b' + c' + d' = N + (a + b + c + d) → mean (fun p => mono a' b' c' d' p * f p) = 0) →
      mean (fun p => ln u p ^ N * (mono a b c d p * f p)) = 0 := by
  obtain ⟨x, y, x', y', hu⟩ := ln_lin u
  intro N
  induction N with
  | zero =>
    intro a b c d h
    have k := h a b c d (by omega)
    rw [← k]
    congr 1
    funext p
    rw [pow_zero, one_mul]
  | succ N ih =>
    intro a b c d h
    have k1 := ih (a + 1) b c d fun a' b' c' d' e => h a' b' c' d' (by omega)
    have k2 := ih a (b + 1) c d fun a' b' c' d' e => h a' b' c' d' (by omega)
    have k3 := ih a b (c + 1) d fun a' b' c' d' e => h a' b' c' d' (by omega)
    have k4 := ih a b c (d + 1) fun a' b' c' d' e => h a' b' c' d' (by omega)
    have co : ∀ a b c d : ℕ, Sm fun p => ln u p ^ N * (mono a b c d p * f p) := fun a b c d =>
      ((ln_sm u).pow N).mul ((mono_sm a b c d).mul hf)
    have e : (fun p => ln u p ^ (N + 1) * (mono a b c d p * f p))
        = fun p => ((x * (ln u p ^ N * (mono (a + 1) b c d p * f p)) + y * (ln u p ^ N * (mono a (b + 1) c d p * f p)))
          + x' * (ln u p ^ N * (mono a b (c + 1) d p * f p))) + y' * (ln u p ^ N * (mono a b c (d + 1) p * f p)) := funext fun p => by
      rw [pow_succ]
      unfold mono
      linear_combination (ln u p ^ N * (zf p ^ a * wf p ^ b * bar zf p ^ c * bar wf p ^ d * f p)) * hu p
    rw [e, mean_add (((Sm.cmul x (co _ _ _ _)).add (Sm.cmul y (co _ _ _ _))).add (Sm.cmul x' (co _ _ _ _))).continuous
        (Sm.cmul y' (co _ _ _ _)).continuous,
      mean_add ((Sm.cmul x (co _ _ _ _)).add (Sm.cmul y (co _ _ _ _))).continuous (Sm.cmul x' (co _ _ _ _)).continuous,
      mean_add (Sm.cmul x (co _ _ _ _)).continuous (Sm.cmul y (co _ _ _ _)).continuous, mean_cmul, mean_cmul, mean_cmul, mean_cmul,
      k1, k2, k3, k4]
    ring

/-- 種類：定理（重）。ΣX_a²f = −N(N + 2)f の f は、N 次の単項式との平均で決まる -/
theorem zero_of_mono {f : S3 → ℂ} (hf : Sm f) (N : ℕ) (hl : ∀ p, lap f p = -((N : ℂ) * ((N : ℂ) + 2)) * f p)
    (h : ∀ a b c d : ℕ, a + b + c + d = N → mean (fun p => mono a b c d p * f p) = 0) (p : S3) : f p = 0 := by
  refine zero_of_moment hf N hl (fun u => ?_) p
  have k := mean_ln_mono hf u N 0 0 0 0 fun a b c d e => h a b c d (by omega)
  rw [← k]
  congr 1
  funext p
  unfold mono
  rw [pow_zero, pow_zero, pow_zero, pow_zero]
  ring

/-! ### 重み -/

/-- 固有関数の冪（X について。Y については `Yd_pow_eig`） -/
theorem Xd_pow_eig {f : S3 → ℂ} (h : Sm f) (a : Fin 3) (c : ℂ) (hc : ∀ p, Xd a f p = c * f p) (n : ℕ) (p : S3) :
    Xd a (fun p => f p ^ n) p = (n : ℂ) * c * f p ^ n := by
  induction n with
  | zero =>
    have e1 : (fun p => f p ^ 0) = fun _ => (1 : ℂ) := funext fun p => pow_zero _
    rw [e1, Xd_const, Nat.cast_zero, zero_mul, zero_mul]
  | succ n ih =>
    have e1 : (fun p => f p ^ (n + 1)) = fun p => f p ^ n * f p := funext fun p => pow_succ _ _
    rw [e1, Xd_mul (h.pow n) h, ih, hc]
    push_cast
    ring

theorem Yd_pow_eig {f : S3 → ℂ} (h : Sm f) (a : Fin 3) (c : ℂ) (hc : ∀ p, Yd a f p = c * f p) (n : ℕ) (p : S3) :
    Yd a (fun p => f p ^ n) p = (n : ℂ) * c * f p ^ n := by
  induction n with
  | zero =>
    have e1 : (fun p => f p ^ 0) = fun _ => (1 : ℂ) := funext fun p => pow_zero _
    rw [e1, Yd_const, Nat.cast_zero, zero_mul, zero_mul]
  | succ n ih =>
    have e1 : (fun p => f p ^ (n + 1)) = fun p => f p ^ n * f p := funext fun p => pow_succ _ _
    rw [e1, Yd_mul (h.pow n) h, ih, hc]
    push_cast
    ring

theorem Yd_cof (u : ℍ[ℝ]) (a : Fin 3) (p : S3) : Yd a (cof u) p = cof (e a * u) p := by
  have k := Yd_eq (F := fun q => Complex.ofRealCLM.comp (innerSL ℝ u) q) (ψ := cof u)
    (Complex.ofRealCLM.comp (innerSL ℝ u)).contDiff (fun _ => rfl) a p
  have k1 : fderiv ℝ (fun q => Complex.ofRealCLM.comp (innerSL ℝ u) q) (p : ℍ[ℝ]) = Complex.ofRealCLM.comp (innerSL ℝ u) :=
    (Complex.ofRealCLM.comp (innerSL ℝ u)).hasFDerivAt.fderiv
  rw [k, k1, cof_eq]
  show (((u * star (fldL a (p : ℍ[ℝ]))).re : ℝ) : ℂ) = _
  congr 1
  rw [fldL_apply]
  fin_cases a <;> simp [e] <;> ring

/-- Y の z, w への作用：Y₃z = iz、Y₃w = iw -/
theorem Y2_zw (p : S3) : Yd 2 zf p = Complex.I * zf p ∧ Yd 2 wf p = Complex.I * wf p := by
  have hI := Complex.I_sq
  have s1 : ∀ u : ℍ[ℝ], Sm (cof u) := cof_sm
  have ez : zf = fun p => 1 * cof 1 p + -Complex.I * cof (e 2) p := funext fun p => by
    unfold zf
    rw [one_mul]
  have ew : wf = fun p => 1 * cof (e 0) p + -Complex.I * cof (e 1) p := funext fun p => by
    unfold wf
    rw [one_mul]
  constructor
  · rw [ez, Yd_lc (s1 _) (s1 _), Yd_cof, Yd_cof]
    simp only [cof_eq]
    simp [e]
    linear_combination ((p : ℍ[ℝ]).imK : ℂ) * hI
  · rw [ew, Yd_lc (s1 _) (s1 _), Yd_cof, Yd_cof]
    simp only [cof_eq]
    simp [e]
    linear_combination ((p : ℍ[ℝ]).imJ : ℂ) * hI

/-- 種類：定理。単項式の重み：X₃ は i(a − b − c + d)、Y₃ は i(a + b − c − d) -/
theorem mono_weight (a b c d : ℕ) (p : S3) :
    Xd 2 (mono a b c d) p = Complex.I * ((a : ℂ) - b - c + d) * mono a b c d p ∧
      Yd 2 (mono a b c d) p = Complex.I * ((a : ℂ) + b - c - d) * mono a b c d p := by
  have cI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  have xz : ∀ p, Xd 2 zf p = Complex.I * zf p := X2z
  have xw : ∀ p, Xd 2 wf p = -Complex.I * wf p := X2w
  have xz' : ∀ p, Xd 2 (bar zf) p = -Complex.I * bar zf p := fun p => by
    rw [Xd_bar zf_sm]
    unfold bar
    rw [xz, map_mul, cI]
  have xw' : ∀ p, Xd 2 (bar wf) p = Complex.I * bar wf p := fun p => by
    rw [Xd_bar wf_sm]
    unfold bar
    rw [xw, map_mul, map_neg, cI, neg_neg]
  have yz' : ∀ p, Yd 2 (bar zf) p = -Complex.I * bar zf p := fun p => by
    rw [Yd_bar zf_sm]
    unfold bar
    rw [(Y2_zw p).1, map_mul, cI]
  have yw' : ∀ p, Yd 2 (bar wf) p = -Complex.I * bar wf p := fun p => by
    rw [Yd_bar wf_sm]
    unfold bar
    rw [(Y2_zw p).2, map_mul, cI]
  have s1 := zf_sm.pow a
  have s2 := wf_sm.pow b
  have s3 := (bar_sm zf_sm).pow c
  have s4 := (bar_sm wf_sm).pow d
  constructor
  · have k : Xd 2 (mono a b c d) p = _ := Xd_mul ((s1.mul s2).mul s3) s4 2 p
    rw [k, Xd_mul (s1.mul s2) s3, Xd_mul s1 s2, Xd_pow_eig zf_sm 2 _ xz, Xd_pow_eig wf_sm 2 _ xw,
      Xd_pow_eig (bar_sm zf_sm) 2 _ xz', Xd_pow_eig (bar_sm wf_sm) 2 _ xw']
    unfold mono
    ring
  · have k : Yd 2 (mono a b c d) p = _ := Yd_mul ((s1.mul s2).mul s3) s4 2 p
    rw [k, Yd_mul (s1.mul s2) s3, Yd_mul s1 s2, Yd_pow_eig zf_sm 2 _ fun p => (Y2_zw p).1,
      Yd_pow_eig wf_sm 2 _ fun p => (Y2_zw p).2, Yd_pow_eig (bar_sm zf_sm) 2 _ yz', Yd_pow_eig (bar_sm wf_sm) 2 _ yw']
    unfold mono
    ring

/-- 種類：定理（重）。ΣX_a²f = −N(N + 2)f、X₃f = iαf、Y₃f = iNf の f は、s + t = N、s − t = α の mean (z̄^s w̄^t f) が 0 なら 0。
    （α = s − t となる s, t がなければ、つねに 0） -/
theorem zero_of_weight {f : S3 → ℂ} (hf : Sm f) (N : ℕ) (α : ℂ) (hl : ∀ p, lap f p = -((N : ℂ) * ((N : ℂ) + 2)) * f p)
    (hX : ∀ p, Xd 2 f p = Complex.I * α * f p) (hY : ∀ p, Yd 2 f p = Complex.I * N * f p)
    (h : ∀ s t : ℕ, s + t = N → (s : ℂ) - t = α → mean (fun p => mono 0 0 s t p * f p) = 0) (p : S3) : f p = 0 := by
  refine zero_of_mono hf N hl (fun a b c d e => ?_) p
  have m := mono_sm a b c d
  by_contra hne
  have x : ((a : ℂ) - b - c + d) + α = 0 := by
    have k := mean_Xd (m.mul hf) 2
    have e1 : Xd 2 (fun p => mono a b c d p * f p)
        = fun p => Complex.I * (((a : ℂ) - b - c + d) + α) * (mono a b c d p * f p) := funext fun p => by
      rw [Xd_mul m hf, (mono_weight a b c d p).1, hX]
      ring
    rw [e1, mean_cmul] at k
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right hne)).resolve_left Complex.I_ne_zero
  have y : ((a : ℂ) + b - c - d) + N = 0 := by
    have k := mean_Yd (m.mul hf) 2
    have e1 : Yd 2 (fun p => mono a b c d p * f p)
        = fun p => Complex.I * (((a : ℂ) + b - c - d) + N) * (mono a b c d p * f p) := funext fun p => by
      rw [Yd_mul m hf, (mono_weight a b c d p).2, hY]
      ring
    rw [e1, mean_cmul] at k
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right hne)).resolve_left Complex.I_ne_zero
  have eN : (N : ℂ) = a + b + c + d := by rw [← e]; push_cast; ring
  have ab : ((2 * (a + b) : ℕ) : ℂ) = 0 := by push_cast; linear_combination y - eN
  have ab0 : 2 * (a + b) = 0 := Nat.cast_eq_zero.mp ab
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  exact hne (h c d (by omega) (by push_cast at x; linear_combination -x))

end CFT.TTS3
