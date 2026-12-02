/-
  QG12 負モードの有無・第2段 (b-3b) (2026-11-22 日中): 具体的な滑らかなバンプへの特殊化

  命題帳 QG12-2b: 無限個の負モードの数え上げ。2b-1 (線形代数の核心)、
  2b-2 (台が互いに素なバンプの族の構成)、2b-3a (積分レベルの直交性) が済み、
  残っていたのは対角性 B(φᵢ, φⱼ) = δᵢⱼ·bᵢ (bᵢ > 0) の「bᵢ > 0」の側を
  具体的な滑らかなバンプで実現することである。2b-2 の具体的なバンプ
  max 0 (R² - ‖x‖²) は球面上で微分可能でないため、ここでは Mathlib の
  ContDiffBump を使う:
  * 標準形の滑らかなバンプ φ₀ (rIn = 1, rOut = 2): 台は ball 0 2、
    closedBall 0 1 の上では 1、0 ≤ φ₀ ≤ 1、ContDiff ℝ ∞
    (qg12SmoothBumpData、qg12SmoothBump)。
  * 勾配の連続性 (qg12_gradient_continuous): ContDiff ℝ 2 なら
    ∇φ は連続 (fderiv の連続性と toDual の連続性から)。
  * 平行移動した関数の勾配 (qg12_grad_shift): ∇(φ(· - a)) x = ∇φ (x - a)
    (HasFDerivAt.comp と hasFDerivAt_sub_const による。注意:
    HasFDerivAt.sub_const は値の引き算であって合成ではない)。
  * 勾配はどこかで非零 (qg12SmoothBump_grad_ne_zero): 勾配が恒等的に 0 なら
    fderiv も 0 で、is_const_of_fderiv_eq_zero により φ₀ は定数になるが、
    φ₀ 0 = 1 かつ φ₀ (2•u) = 0 と矛盾する。
  * 勾配の 2 乗の可積分性: 勾配は連続で、‖∇φ‖² の台は閉球の中にあって
    コンパクト (Continuous.integrable_of_hasCompactSupport)。
  * 平行移動した族への特殊化と、対角性・正値性の組立て
    (qg12SmoothBumps_diagonal、qg12SmoothBumps_self_pos)。
  残りは 2b-3c: qg12GradB の双線形性 (BilinForm 化) と
  qg12_bumps_neg_modes への組立て。
  定理 18 件、定義 2 件。
-/
import CFT.Quantum.QG12IntegralOrthogonality
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

namespace CFT.QG12

open scoped Gradient
open scoped ContDiff

open Topology

/-- 滑らかなバンプのデータ: 中心 0、内半径 1、外半径 2。 -/
noncomputable def qg12SmoothBumpData : ContDiffBump (0 : EuclideanSpace ℝ (Fin 4)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- 滑らかなバンプ φ₀ : ℝ⁴ → ℝ (ContDiffBump の標準形)。 -/
noncomputable def qg12SmoothBump : EuclideanSpace ℝ (Fin 4) → ℝ :=
  qg12SmoothBumpData

/-- 滑らかなバンプの台は半径 2 の開球。 -/
theorem qg12SmoothBump_support :
    Function.support qg12SmoothBump = Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2 :=
  ContDiffBump.support_eq qg12SmoothBumpData

/-- 滑らかなバンプの台は半径 2 の閉球の中。 -/
theorem qg12SmoothBump_support_subset :
    Function.support qg12SmoothBump ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 := by
  rw [qg12SmoothBump_support]
  exact Metric.ball_subset_closedBall

/-- 滑らかなバンプは中心で 1。 -/
theorem qg12SmoothBump_zero : qg12SmoothBump 0 = 1 :=
  ContDiffBump.one_of_mem_closedBall qg12SmoothBumpData
    (Metric.mem_closedBall_self zero_le_one)

/-- 滑らかなバンプは非負。 -/
theorem qg12SmoothBump_nonneg (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ qg12SmoothBump x :=
  ContDiffBump.nonneg qg12SmoothBumpData

/-- 滑らかなバンプは 1 以下。 -/
theorem qg12SmoothBump_le_one (x : EuclideanSpace ℝ (Fin 4)) :
    qg12SmoothBump x ≤ 1 :=
  ContDiffBump.le_one qg12SmoothBumpData

/-- 滑らかなバンプは C^∞。 -/
theorem qg12SmoothBump_contDiff : ContDiff ℝ ∞ qg12SmoothBump :=
  ContDiffBump.contDiff qg12SmoothBumpData

/-- 滑らかなバンプは C² (勾配の連続性に要る分だけ)。 -/
theorem qg12SmoothBump_contDiff2 : ContDiff ℝ 2 qg12SmoothBump :=
  qg12SmoothBump_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)

/-- 滑らかなバンプは微分可能。 -/
theorem qg12SmoothBump_differentiable : Differentiable ℝ qg12SmoothBump :=
  qg12SmoothBump_contDiff.differentiable (WithTop.coe_le_coe.mpr le_top)

/-- C² 関数では勾配は連続 (fderiv の連続性と toDual の連続性から)。 -/
theorem qg12_gradient_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous fun x => ∇ φ x := by
  have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by norm_num)
  show Continuous fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp h1

/-- 平行移動した関数の勾配は、元の勾配の平行移動。 -/
theorem qg12_grad_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ : E → ℝ} {a x : E}
    (hφ : DifferentiableAt ℝ φ (x - a)) :
    ∇ (fun y => φ (y - a)) x = ∇ φ (x - a) := by
  have hcomp : HasFDerivAt (fun y => φ (y - a))
      (InnerProductSpace.toDual ℝ E (∇ φ (x - a))) x := by
    have h2 := hφ.hasGradientAt.hasFDerivAt
    have hsub : HasFDerivAt (fun y : E => y - a) (ContinuousLinearMap.id ℝ E) x :=
      hasFDerivAt_sub_const a
    have h3 := h2.comp x hsub
    simpa using h3
  have h1 : HasGradientAt (fun y => φ (y - a)) (∇ φ (x - a)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr hcomp
  have hdiff : DifferentiableAt ℝ (fun y => φ (y - a)) x := hcomp.differentiableAt
  exact hdiff.hasGradientAt.unique h1

/-- 滑らかなバンプの勾配はどこかで非零 (さもなければ定数になってしまう)。 -/
theorem qg12SmoothBump_grad_ne_zero : ∃ x, ∇ qg12SmoothBump x ≠ 0 := by
  by_contra h
  push_neg at h
  have hfderiv : ∀ x, fderiv ℝ qg12SmoothBump x = 0 := by
    intro x
    have h0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))).symm
        (fderiv ℝ qg12SmoothBump x) = 0 :=
      h x
    have h1 := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))) h0
    simpa using h1
  have hconst := is_const_of_fderiv_eq_zero qg12SmoothBump_differentiable hfderiv
    (0 : EuclideanSpace ℝ (Fin 4)) ((2 : ℝ) • qg12EuclideanUnit)
  rw [qg12SmoothBump_zero] at hconst
  have h2 : qg12SmoothBump ((2 : ℝ) • qg12EuclideanUnit) = 0 := by
    have hnorm : ‖(2 : ℝ) • qg12EuclideanUnit‖ = 2 := by
      rw [norm_smul, qg12_euclidean_unit_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have hmem : (2 : ℝ) • qg12EuclideanUnit ∉
        Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2 := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, hnorm]
      exact lt_irrefl 2
    rw [← qg12SmoothBump_support] at hmem
    exact not_not.mp hmem
  rw [h2] at hconst
  exact one_ne_zero hconst

/-- 平行移動した滑らかなバンプの勾配は連続。 -/
theorem qg12SmoothBump_shift_grad_cont {a : EuclideanSpace ℝ (Fin 4)} :
    Continuous fun x => ∇ (qg12BumpShift qg12SmoothBump a) x := by
  have hgrad : ∀ x, ∇ (qg12BumpShift qg12SmoothBump a) x = ∇ qg12SmoothBump (x - a) := by
    intro x
    exact qg12_grad_shift (qg12SmoothBump_differentiable.differentiableAt)
  simp only [hgrad]
  exact (qg12_gradient_continuous qg12SmoothBump_contDiff2).comp (continuous_sub_right a)

/-- 平行移動した滑らかなバンプの勾配の 2 乗はコンパクト台をもつ。 -/
theorem qg12SmoothBump_shift_grad_sq_hasCompactSupport {a : EuclideanSpace ℝ (Fin 4)} :
    HasCompactSupport fun x => (inner (∇ (qg12BumpShift qg12SmoothBump a) x)
      (∇ (qg12BumpShift qg12SmoothBump a) x) : ℝ) := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall a 2) (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_ball
  intro x hx
  by_contra hxball
  rw [Metric.mem_closedBall] at hxball
  apply hx
  show (inner (∇ (qg12BumpShift qg12SmoothBump a) x)
      (∇ (qg12BumpShift qg12SmoothBump a) x) : ℝ) = 0
  have hgrad0 : ∇ (qg12BumpShift qg12SmoothBump a) x = 0 := by
    have hgrad : ∇ (qg12BumpShift qg12SmoothBump a) x = ∇ qg12SmoothBump (x - a) :=
      qg12_grad_shift (qg12SmoothBump_differentiable.differentiableAt)
    rw [hgrad]
    apply qg12_gradient_eq_zero_of_eventuallyEq_zero
    have hnotin : (x - a) ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 := by
      rw [Metric.mem_closedBall]
      have hdist : dist (x - a) 0 = dist x a := by
        rw [dist_eq_norm, dist_eq_norm, sub_zero]
      rw [hdist]
      exact hxball
    have hmem : ∀ᶠ y in 𝓝 (x - a), y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 :=
      Metric.isClosed_ball.isOpen_compl.mem_nhds hnotin
    filter_upwards [hmem] with y hy
    by_contra hne
    exact hy (qg12SmoothBump_support_subset hne)
  simp [hgrad0]

/-- 平行移動した滑らかなバンプの勾配の 2 乗は可積分。 -/
theorem qg12SmoothBump_shift_grad_sq_integrable {a : EuclideanSpace ℝ (Fin 4)} :
    MeasureTheory.Integrable fun x => (inner (∇ (qg12BumpShift qg12SmoothBump a) x)
      (∇ (qg12BumpShift qg12SmoothBump a) x) : ℝ) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (qg12SmoothBump_shift_grad_cont).inner (qg12SmoothBump_shift_grad_cont)
  · exact qg12SmoothBump_shift_grad_sq_hasCompactSupport

/-- 平行移動した滑らかなバンプの勾配はどこかで非零。 -/
theorem qg12SmoothBump_shift_grad_ne_zero {a : EuclideanSpace ℝ (Fin 4)} :
    ∃ x, ∇ (qg12BumpShift qg12SmoothBump a) x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := qg12SmoothBump_grad_ne_zero
  refine ⟨x₀ + a, ?_⟩
  have hgrad : ∇ (qg12BumpShift qg12SmoothBump a) (x₀ + a) = ∇ qg12SmoothBump ((x₀ + a) - a) :=
    qg12_grad_shift (qg12SmoothBump_differentiable.differentiableAt)
  rw [hgrad, add_sub_cancel_right]
  exact hx₀

/-- 滑らかなバンプの族の対角形: i = j なら自己ペア、i ≠ j なら 0。 -/
theorem qg12SmoothBumps_diagonal {u : EuclideanSpace ℝ (Fin 4)} (hu : ‖u‖ = 1)
    {i j : ℕ} :
    qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i))
        (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 j))
      = if i = j then qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i))
          (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i)) else 0 :=
  qg12GradB_bumps_diagonal (by norm_num) qg12SmoothBump_support_subset hu

/-- 滑らかなバンプの族の自己ペアは真に正。 -/
theorem qg12SmoothBumps_self_pos {u : EuclideanSpace ℝ (Fin 4)} (i : ℕ) :
    0 < qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i))
        (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i)) := by
  apply qg12GradB_bumps_self_pos
  · intro k
    exact qg12SmoothBump_shift_grad_cont
  · intro k
    exact qg12SmoothBump_shift_grad_sq_integrable
  · intro k
    exact qg12SmoothBump_shift_grad_ne_zero

/-- まとめ: 滑らかなバンプの族は qg12GradB に対して対角的で、対角成分は正。 -/
theorem qg12_smooth_bump_family {u : EuclideanSpace ℝ (Fin 4)} (hu : ‖u‖ = 1) :
    (∀ i j : ℕ, qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i))
          (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 j))
        = if i = j then qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i))
            (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i)) else 0)
      ∧ ∀ i : ℕ, 0 < qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i))
          (qg12BumpShift qg12SmoothBump (qg12BumpCenter u 2 i)) :=
  ⟨fun i j => qg12SmoothBumps_diagonal hu, fun i => qg12SmoothBumps_self_pos i⟩

end CFT.QG12
