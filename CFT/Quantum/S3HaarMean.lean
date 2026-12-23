/-
  鍵 K2（XV.20 の土台）：S³ の上の不変な積分と部分積分。

  S³ の群の Haar 測度（Mathlib）から、右移動で不変な積分 mean f = ∫ f(g⁻¹) dμ(g) を作る（`mean`）。
  * 右不変：mean (f(·h)) = mean f（`mean_right`、Haar 測度の左不変性から）
  * X_a の積分は 0：mean (X_af) = 0（`mean_Xd`、積分記号の下での微分）
  * 部分積分 mean ((X_af) g) = −mean (f X_ag)（`mean_ibp`）、mean ((ΣX_a²f) g) = mean (f ΣX_a²g)（`mean_lap`）
  * 正値性：f ≥ 0 が連続で mean f = 0 なら f = 0（`eq_zero_of_mean`）
-/
import CFT.Quantum.S3FrameCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace CFT.S3Op -- S³ の上の不変な積分（K2）

open Quaternion CFT.S3Dirac MeasureTheory

/-- S³ の Borel 集合族（定義、このファイルの中だけで使う） -/
local instance instMeasS3 : MeasurableSpace S3 := borel S3

/-- 補題（軽）：Borel 空間 -/
local instance instBorelS3 : BorelSpace S3 := ⟨rfl⟩

/-- S³ は除法モノイド（群の構造から、定義） -/
noncomputable local instance instDivS3 : DivisionMonoid S3 := instGroupS3.toDivisionMonoid

/-- S³ の逆元は対合（群の構造から、定義） -/
noncomputable local instance instInvS3 : InvolutiveInv S3 := instDivS3.toInvolutiveInv

/-- S³ の Haar 測度（定義） -/
noncomputable def hm : Measure S3 := Measure.haar

/-- 補題（軽）：Haar 測度であること -/
local instance instHaarS3 : hm.IsHaarMeasure := by
  unfold hm
  infer_instance

/-- 右移動で不変な積分 mean f = ∫ f(g⁻¹) dμ(g)（定義） -/
noncomputable def mean (f : S3 → ℂ) : ℂ := ∫ g, f g⁻¹ ∂hm

/-- 補題（軽）：連続関数は可積分 -/
theorem intble {f : S3 → ℂ} (h : Continuous f) : Integrable f hm :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- 補題（軽）：f(g⁻¹) は可積分 -/
theorem intble_inv {f : S3 → ℂ} (h : Continuous f) : Integrable (fun g => f g⁻¹) hm :=
  intble (h.comp continuous_inv)

/-- 補題（軽）：和 -/
theorem mean_add {f g : S3 → ℂ} (h : Continuous f) (k : Continuous g) :
    mean (fun p => f p + g p) = mean f + mean g := integral_add (intble_inv h) (intble_inv k)

/-- 補題（軽）：定数倍 -/
theorem mean_cmul (c : ℂ) (f : S3 → ℂ) : mean (fun p => c * f p) = c * mean f := integral_mul_left c _

/-- 補題（中）：右移動で不変 -/
theorem mean_right (f : S3 → ℂ) (h : S3) : mean (fun p => f (p * h)) = mean f := by
  have k := integral_mul_left_eq_self (μ := hm) (fun g : S3 => f g⁻¹) h⁻¹
  unfold mean
  rw [← k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show f (g⁻¹ * h) = f (h⁻¹ * g)⁻¹
  rw [mul_inv_rev, inv_inv]

/-- 補題（中）：連続関数の有界性から、|mean f| ≤ C·M（M は f によらない） -/
theorem mean_bound : ∃ M : ℝ, ∀ (f : S3 → ℂ) (C : ℝ), (∀ p, ‖f p‖ ≤ C) → ‖mean f‖ ≤ C * M :=
  ⟨(hm Set.univ).toReal, fun _ _ h => norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun g => h g⁻¹)⟩

/-- 定理（重）：mean (X_af) = 0 -/
theorem mean_Xd {f : S3 → ℂ} (hf : Sm f) (a : Fin 3) : mean (Xd a f) = 0 := by
  have hc : Continuous (Xd a f) := (hf.xd a).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have mc : ∀ t : ℝ, Continuous fun g : S3 => g⁻¹ * ex a t := fun t => continuous_inv.mul continuous_const
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := hm) (𝕜 := ℝ)
    (F := fun (t : ℝ) (g : S3) => f (g⁻¹ * ex a t)) (F' := fun (t : ℝ) (g : S3) => Xd a f (g⁻¹ * ex a t))
    (x₀ := 0) (ε := 1) (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun t => (intble (hf.continuous.comp (mc t))).aestronglyMeasurable)
    (intble (hf.continuous.comp (mc 0)))
    (intble (hc.comp (mc 0))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g t _ => hC _ (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun g t _ => hf.path a g⁻¹ t)
  have h1 : (fun t : ℝ => ∫ g, f (g⁻¹ * ex a t) ∂hm) = fun _ => mean f := funext fun t => mean_right f (ex a t)
  have h2 : (∫ g, Xd a f (g⁻¹ * ex a 0) ∂hm) = mean (Xd a f) := mean_right (Xd a f) (ex a 0)
  have h3 := key.2
  rw [h1] at h3
  rw [← h2]
  exact h3.unique (hasDerivAt_const (0 : ℝ) (mean f))

/-- 定理（中）：部分積分 mean ((X_af) g) = −mean (f X_ag) -/
theorem mean_ibp {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) (a : Fin 3) :
    mean (fun p => Xd a f p * g p) = -mean (fun p => f p * Xd a g p) := by
  have h := mean_Xd (hf.mul hg) a
  have e1 : Xd a (fun p => f p * g p) = fun p => Xd a f p * g p + f p * Xd a g p := funext fun p => Xd_mul hf hg a p
  rw [e1, mean_add ((hf.xd a).mul hg).continuous (hf.mul (hg.xd a)).continuous] at h
  exact eq_neg_of_add_eq_zero_left h

/-- 定理（中）：mean ((ΣX_a²f) g) = mean (f ΣX_a²g) -/
theorem mean_lap {f g : S3 → ℂ} (hf : Sm f) (hg : Sm g) :
    mean (fun p => lap f p * g p) = mean (fun p => f p * lap g p) := by
  have h : ∀ a, mean (fun p => Xd a (Xd a f) p * g p) = mean (fun p => f p * Xd a (Xd a g) p) := by
    intro a
    rw [mean_ibp (hf.xd a) hg a, mean_ibp hf (hg.xd a) a, neg_neg]
  have c1 : ∀ a, Continuous fun p => Xd a (Xd a f) p * g p := fun a => (((hf.xd a).xd a).mul hg).continuous
  have c2 : ∀ a, Continuous fun p => f p * Xd a (Xd a g) p := fun a => (hf.mul ((hg.xd a).xd a)).continuous
  have e1 : (fun p => lap f p * g p) = fun p => (Xd 0 (Xd 0 f) p * g p + Xd 1 (Xd 1 f) p * g p)
      + Xd 2 (Xd 2 f) p * g p := by
    funext p
    unfold lap
    rw [Fin.sum_univ_three]
    ring1
  have e2 : (fun p => f p * lap g p) = fun p => (f p * Xd 0 (Xd 0 g) p + f p * Xd 1 (Xd 1 g) p)
      + f p * Xd 2 (Xd 2 g) p := by
    funext p
    unfold lap
    rw [Fin.sum_univ_three]
    ring1
  rw [e1, e2, mean_add ((c1 0).add (c1 1)) (c1 2), mean_add (c1 0) (c1 1), mean_add ((c2 0).add (c2 1)) (c2 2),
    mean_add (c2 0) (c2 1), h 0, h 1, h 2]

/-- 定理（中）：f ≥ 0 が連続で mean f = 0 なら f = 0 -/
theorem eq_zero_of_mean {f : S3 → ℝ} (hc : Continuous f) (h0 : ∀ p, 0 ≤ f p) (h : mean (fun p => (f p : ℂ)) = 0)
    (p : S3) : f p = 0 := by
  have hc' : Continuous fun g : S3 => f g⁻¹ := hc.comp continuous_inv
  have hi : Integrable (fun g : S3 => f g⁻¹) hm :=
    hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ((∫ g, f g⁻¹ ∂hm : ℝ) : ℂ) = 0 := by
    rw [← h]
    exact (integral_ofReal (𝕜 := ℂ) (μ := hm) (f := fun g : S3 => f g⁻¹)).symm
  have h2 : (∫ g, f g⁻¹ ∂hm) = 0 := Complex.ofReal_eq_zero.mp h1
  have h3 : (fun g : S3 => f g⁻¹) =ᵐ[hm] 0 := (integral_eq_zero_iff_of_nonneg (fun g => h0 g⁻¹) hi).mp h2
  have h4 : (fun g : S3 => f g⁻¹) = 0 := (Continuous.ae_eq_iff_eq hm hc' continuous_zero).mp h3
  have h5 : f (p⁻¹)⁻¹ = 0 := congrFun h4 p⁻¹
  rwa [inv_inv] at h5

/-- 補題（軽）：mean 1 ≠ 0 -/
theorem mean_one_ne : mean (fun _ => 1) ≠ 0 := by
  intro h
  have k := eq_zero_of_mean (f := fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one)
    (by simpa using h) (1 : S3)
  exact one_ne_zero k

end CFT.S3Op
