/-
  正の試験関数（VI.8）。

  β を 0 のまわりの山の関数（偶関数）、φ(y) = β(y)e^{−iP₀(y)} とする。w = φ ⋆ φ は C_c^∞ 級で、
      ∫w(y)e^{iP(y)}dy = J(P)²、J(P) = ∫β(y)e^{i(P − P₀)(y)}dy は実数、J(P₀) > 0
  となる（`w_hat`・`J_real`・`J_pos`）。
-/
import CFT.Quantum.SemiclassicalFlow
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

namespace CFT.Semiclassical

open MeasureTheory Set Filter Topology Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {P0 P : E →L[ℝ] ℝ}

/-- 山の関数（定義） -/
noncomputable def bu (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-- 位相つきの山（定義） -/
noncomputable def fp (P : E →L[ℝ] ℝ) (y : E) : ℂ := (bu E y : ℂ) * Complex.exp (Complex.I * P y)

theorem fp_smooth (P : E →L[ℝ] ℝ) (n : ℕ) : ContDiff ℝ n (fp P) := by
  have h1 : ContDiff ℝ n fun y => ((bu E y : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (bu E).contDiff
  have h2 : ContDiff ℝ n fun y => ((P y : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp P.contDiff
  exact h1.mul (contDiff_const.mul h2).cexp

theorem fp_cpt (P : E →L[ℝ] ℝ) : HasCompactSupport (fp P) :=
  ((bu E).hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right

theorem fp_int (P : E →L[ℝ] ℝ) : Integrable (fp P) μ := ((fp_smooth P 0).continuous).integrable_of_hasCompactSupport (fp_cpt P)

/-- 自分との畳み込み（定義） -/
noncomputable def wc (μ : Measure E) (P0 : E →L[ℝ] ℝ) : E → ℂ := MeasureTheory.convolution (fp (-P0)) (fp (-P0)) (ContinuousLinearMap.mul ℝ ℂ) μ

theorem wc_smooth (n : ℕ) : ContDiff ℝ n (wc μ P0) :=
  (fp_cpt _).contDiff_convolution_right _ (fp_int (μ := μ) _).locallyIntegrable (fp_smooth _ n)

theorem wc_cpt : HasCompactSupport (wc μ P0) := (fp_cpt _).convolution _ (fp_cpt _)

/-- J(P)（定義） -/
noncomputable def Jp (μ : Measure E) (P0 P : E →L[ℝ] ℝ) : ℂ := ∫ y, fp (P - P0) y ∂μ

/-- 定理（重・主）：Fourier 変換は J² -/
theorem w_hat : ∫ y, wc μ P0 y * Complex.exp (Complex.I * P y) ∂μ = Jp μ P0 P ^ 2 := by
  have e : ∀ y, wc μ P0 y * Complex.exp (Complex.I * P y) = MeasureTheory.convolution (fp (P - P0)) (fp (P - P0)) (ContinuousLinearMap.mul ℝ ℂ) μ y := fun y => by
    unfold wc
    rw [convolution_def, convolution_def, ← integral_mul_right]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show fp (-P0) t * fp (-P0) (y - t) * Complex.exp (Complex.I * P y) = fp (P - P0) t * fp (P - P0) (y - t)
    have h : Complex.exp (Complex.I * (P - P0) t) * Complex.exp (Complex.I * (P - P0) (y - t))
        = Complex.exp (Complex.I * (-P0) t) * Complex.exp (Complex.I * (-P0) (y - t)) * Complex.exp (Complex.I * P y) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, map_sub]
      push_cast
      ring
    unfold fp
    linear_combination (-((bu E t : ℂ) * (bu E (y - t) : ℂ))) * h
  rw [integral_congr_ae (Eventually.of_forall e), integral_convolution _ (fp_int _) (fp_int _), sq]
  rfl

/-- 定理（中）：J は実数 -/
theorem J_real : Jp μ P0 P = ((Jp μ P0 P).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  unfold Jp
  rw [← integral_conj, ← integral_neg_eq_self (fun y => fp (P - P0) y)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show (starRingEnd ℂ) (fp (P - P0) y) = fp (P - P0) (-y)
  unfold fp
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, (bu E).neg, map_neg]
  push_cast
  ring_nf

theorem J_pos : Jp μ P0 P0 ≠ 0 := by
  have e : Jp μ P0 P0 = ((∫ y, bu E y ∂μ : ℝ) : ℂ) := by
    have h : ∫ y, ((bu E y : ℝ) : ℂ) ∂μ = ((∫ y, bu E y ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [← h]
    unfold Jp fp
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  rw [e]
  exact Complex.ofReal_ne_zero.2 (bu E).integral_pos.ne'

/-- 定理（中）：J は連続 -/
theorem J_cont : Continuous (Jp μ P0) := by
  have c : Continuous fun z : (E →L[ℝ] ℝ) × E => fp (z.1 - P0) z.2 := by
    have h1 : Continuous fun z : (E →L[ℝ] ℝ) × E => ((bu E z.2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((bu E).continuous.comp continuous_snd)
    have h2 : Continuous fun z : (E →L[ℝ] ℝ) × E => (((z.1 - P0) z.2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const).clm_apply continuous_snd)
    exact h1.mul (Complex.continuous_exp.comp (continuous_const.mul h2))
  have e : Jp μ P0 = fun P => ∫ y in closedBall (0 : E) 2, fp (P - P0) y ∂μ := by
    funext P
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have : bu E y = 0 := (bu E).zero_of_le_dist (not_le.1 fun h => hy h).le
    unfold fp
    rw [this, Complex.ofReal_zero, zero_mul]
  rw [e]
  exact continuous_parametric_integral_of_continuous (f := fun (P : E →L[ℝ] ℝ) (y : E) => fp (P - P0) y) c (isCompact_closedBall _ _)

/-- 正の試験関数（定義） -/
noncomputable def b1 (μ : Measure E) (P0 : E →L[ℝ] ℝ) {q0 : E} (χ : ContDiffBump q0) (p : E × E) : ℂ := ((χ p.1 : ℝ) : ℂ) * wc μ P0 p.2

theorem b1_test {O : Set E} {q0 : E} (χ : ContDiffBump q0) (h : closedBall q0 χ.rOut ⊆ O) : Test O (b1 μ P0 χ) where
  smooth n := by
    have h1 : ContDiff ℝ n fun p : E × E => ((χ p.1 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_fst)
    exact h1.mul ((wc_smooth n).comp contDiff_snd)
  cpt := by
    refine HasCompactSupport.intro ((isCompact_closedBall q0 χ.rOut).prod (wc_cpt (μ := μ) (P0 := P0)).isCompact) fun p hp => ?_
    unfold b1
    by_cases h1 : p.1 ∈ closedBall q0 χ.rOut
    · rw [image_eq_zero_of_nmem_tsupport (fun h2 => hp ⟨h1, h2⟩ : p.2 ∉ tsupport (wc μ P0)), mul_zero]
    · rw [χ.zero_of_le_dist (not_le.1 fun h => h1 h).le, Complex.ofReal_zero, zero_mul]
  sub := by
    refine (closure_minimal (t := closedBall q0 χ.rOut ×ˢ univ) (fun p hp => ?_) (Metric.isClosed_ball.prod isClosed_univ)).trans (prod_mono h Subset.rfl)
    by_contra hn
    have h1 : p.1 ∉ closedBall q0 χ.rOut := fun h => hn ⟨h, mem_univ _⟩
    refine hp ?_
    unfold b1
    rw [χ.zero_of_le_dist (not_le.1 fun h => h1 h).le, Complex.ofReal_zero, zero_mul]

/-- 定理（中）：b̂1 = χ·(Re J)² ≥ 0 -/
theorem b1_hat {q0 : E} (χ : ContDiffBump q0) (q : E) : hat μ (b1 μ P0 χ) q P = ((χ q * (Jp μ P0 P).re ^ 2 : ℝ) : ℂ) := by
  unfold hat b1
  have e : ∀ y : E, ((χ q : ℝ) : ℂ) * wc μ P0 y * Complex.exp (Complex.I * P y) = ((χ q : ℝ) : ℂ) * (wc μ P0 y * Complex.exp (Complex.I * P y)) := fun y => mul_assoc _ _ _
  show ∫ y, ((χ q : ℝ) : ℂ) * wc μ P0 y * Complex.exp (Complex.I * P y) ∂μ = _
  simp only [e]
  rw [integral_mul_left, w_hat, J_real]
  push_cast
  rfl

end CFT.Semiclassical
