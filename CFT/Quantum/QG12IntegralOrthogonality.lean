/-
  QG12 負モードの有無・第2段 (b-3a) (2026-11-22 日中): 積分レベルの直交性

  命題帳 QG12-2b: 無限個の負モードの数え上げ。2b-1 (線形代数の核心) と
  2b-2 (台が互いに素なバンプの族の構成) が済み、残っていたのは積分レベル
  での対角性 B(φᵢ, φⱼ) = 0 (i ≠ j)、B(φᵢ, φᵢ) > 0 である。
  ここでは B を勾配の内積の積分
    qg12GradB φ ψ := ∫ x, ⟪∇φ x, ∇ψ x⟫
  として定義し、その直交性の側を示す:
  * 台が互いに素な閉球の中にある二つの関数では、各点でどちらかの勾配が
    0 になる (閉球の外では近傍で 0 だから)。よって各点で内積は 0
    (qg12_grad_inner_eq_zero_of_disjoint_balls)。
  * したがって積分も 0 (qg12GradB_eq_zero_of_disjoint_balls)。Bochner 積分
    の規約 (可積分でない関数の積分は 0) により、可積分性の仮定は要らない。
  * バンプの族への特殊化 (qg12GradB_bumps_eq_zero、qg12GradB_bumps_diagonal)。
  * 自己ペアは非負 (qg12GradB_self_nonneg)。勾配が連続でどこかで非零なら
    真に正 (qg12GradB_self_pos_of_grad_ne_zero)。バンプの族への特殊化
    (qg12GradB_bumps_self_pos)。
  注意: 2b-2 の具体的なバンプ max 0 (R² - ‖x‖²) は球面上で微分可能でない
  ため、この段の定理は「微分可能な φ₀」を仮定する形にした。具体的な滑ら
  かなバンプ (Mathlib の ContDiffBump など) への特殊化は 2b-3b に回す。
  また qg12GradB の双線形性 (BilinForm 化) と qg12_bumps_neg_modes への
  組立ては 2b-3c に回す。
  ガウス型バンプ φ = exp(-‖x‖²) では ∫‖∇φ‖² = π² (QG12-1 で sympy +
  mpmath 30 桁で照合済み)。この段の正値性の定理はその抽象版。
  定理 8 件、定義 1 件。
-/
import CFT.Quantum.QG12DisjointBumps
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.OpenPos

namespace CFT.QG12

open scoped Gradient

open Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- 近傍で 0 の関数の勾配は 0。 -/
theorem qg12_gradient_eq_zero_of_eventuallyEq_zero {φ : E → ℝ} {x : E}
    (h : φ =ᶠ[𝓝 x] fun _ => 0) : ∇ φ x = 0 := by
  have hderiv : HasFDerivAt φ (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq h
  have hgrad0 : HasGradientAt φ 0 x := by
    have h0 := hderiv.hasGradientAt
    simpa using h0
  have hgrad : HasGradientAt φ (∇ φ x) x := hderiv.differentiableAt.hasGradientAt
  exact hgrad.unique hgrad0

/-- 台が互いに素な閉球の中にある二つの関数では、各点で勾配の内積は 0。
    各点ではどちらかの閉球の外にあり、その関数は近傍で 0 になるから。 -/
theorem qg12_grad_inner_eq_zero_of_disjoint_balls {φ ψ : E → ℝ} {a b : E} {R : ℝ}
    (hsφ : Function.support φ ⊆ Metric.closedBall a R)
    (hsψ : Function.support ψ ⊆ Metric.closedBall b R)
    (hdisj : Disjoint (Metric.closedBall a R) (Metric.closedBall b R)) (x : E) :
    (inner (∇ φ x) (∇ ψ x) : ℝ) = 0 := by
  by_cases hx : x ∈ Metric.closedBall a R
  · have hxb : x ∉ Metric.closedBall b R := Set.disjoint_left.mp hdisj hx
    have hψ0 : ψ =ᶠ[𝓝 x] fun _ => 0 := by
      have hmem : ∀ᶠ y in 𝓝 x, y ∉ Metric.closedBall b R :=
        Metric.isClosed_ball.isOpen_compl.mem_nhds hxb
      filter_upwards [hmem] with y hy
      by_contra hne
      exact hy (hsψ hne)
    rw [qg12_gradient_eq_zero_of_eventuallyEq_zero hψ0, inner_zero_right]
  · have hφ0 : φ =ᶠ[𝓝 x] fun _ => 0 := by
      have hmem : ∀ᶠ y in 𝓝 x, y ∉ Metric.closedBall a R :=
        Metric.isClosed_ball.isOpen_compl.mem_nhds hx
      filter_upwards [hmem] with y hy
      by_contra hne
      exact hy (hsφ hne)
    rw [qg12_gradient_eq_zero_of_eventuallyEq_zero hφ0, inner_zero_left]

/-- 勾配の内積の積分による双線形形式 (の候補)。B(φ, ψ) = ∫ ⟪∇φ, ∇ψ⟫。 -/
noncomputable def qg12GradB (φ ψ : EuclideanSpace ℝ (Fin 4) → ℝ) : ℝ :=
  ∫ x, (inner (∇ φ x) (∇ ψ x) : ℝ)

/-- 台が互いに素な閉球の中にあれば、勾配の内積の積分は 0。 -/
theorem qg12GradB_eq_zero_of_disjoint_balls
    {φ ψ : EuclideanSpace ℝ (Fin 4) → ℝ} {a b : EuclideanSpace ℝ (Fin 4)} {R : ℝ}
    (hsφ : Function.support φ ⊆ Metric.closedBall a R)
    (hsψ : Function.support ψ ⊆ Metric.closedBall b R)
    (hdisj : Disjoint (Metric.closedBall a R) (Metric.closedBall b R)) :
    qg12GradB φ ψ = 0 := by
  unfold qg12GradB
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with x
  exact qg12_grad_inner_eq_zero_of_disjoint_balls hsφ hsψ hdisj x

/-- バンプの族: i ≠ j なら B(φᵢ, φⱼ) = 0。 -/
theorem qg12GradB_bumps_eq_zero {φ₀ : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : ‖u‖ = 1)
    {i j : ℕ} (hij : i ≠ j) :
    qg12GradB (qg12BumpShift φ₀ (qg12BumpCenter u R i))
        (qg12BumpShift φ₀ (qg12BumpCenter u R j)) = 0 :=
  qg12GradB_eq_zero_of_disjoint_balls
    (qg12_shift_support_subset hφ _)
    (qg12_shift_support_subset hφ _)
    (qg12_closedBall_disjoint_of_centers hu hR hij)

/-- 自己ペアは非負。 -/
theorem qg12GradB_self_nonneg (φ : EuclideanSpace ℝ (Fin 4) → ℝ) :
    0 ≤ qg12GradB φ φ := by
  unfold qg12GradB
  apply MeasureTheory.integral_nonneg_of_ae
  filter_upwards with x
  rw [real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- 勾配が連続でどこかで非零なら、自己ペアは真に正。 -/
theorem qg12GradB_self_pos_of_grad_ne_zero {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hcont : Continuous fun x => ∇ φ x)
    (hint : MeasureTheory.Integrable fun x => (inner (∇ φ x) (∇ φ x) : ℝ))
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : ∇ φ x₀ ≠ 0) :
    0 < qg12GradB φ φ := by
  have hnn : (0 : EuclideanSpace ℝ (Fin 4) → ℝ) ≤ᵐ[MeasureTheory.volume]
      (fun x => (inner (∇ φ x) (∇ φ x) : ℝ)) :=
    Filter.Eventually.of_forall fun x => by
      show (0 : ℝ) ≤ inner (∇ φ x) (∇ φ x)
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
  unfold qg12GradB
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hcontf : Continuous fun x => (inner (∇ φ x) (∇ φ x) : ℝ) := hcont.inner hcont
  have hpos : (0 : ℝ) < inner (∇ φ x₀) (∇ φ x₀) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hx₀) 2
  have hopen : IsOpen ((fun x => (inner (∇ φ x) (∇ φ x) : ℝ)) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    isOpen_compl_singleton.preimage hcontf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀
    (show inner (∇ φ x₀) (∇ φ x₀) ∈ ({0}ᶜ : Set ℝ) from ne_of_gt hpos)
  have hsub : Metric.ball x₀ ε ⊆
      Function.support (fun x => (inner (∇ φ x) (∇ φ x) : ℝ)) := by
    intro y hy
    exact hball hy
  calc 0 < MeasureTheory.volume (Metric.ball x₀ ε) :=
        Metric.measure_ball_pos _ _ hε
    _ ≤ MeasureTheory.volume (Function.support (fun x => (inner (∇ φ x) (∇ φ x) : ℝ))) :=
        MeasureTheory.measure_mono hsub

/-- バンプの族の対角形: i = j なら自己ペア、i ≠ j なら 0。 -/
theorem qg12GradB_bumps_diagonal {φ₀ : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    (hR : 0 < R)
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : ‖u‖ = 1)
    {i j : ℕ} :
    qg12GradB (qg12BumpShift φ₀ (qg12BumpCenter u R i))
        (qg12BumpShift φ₀ (qg12BumpCenter u R j))
      = if i = j then qg12GradB (qg12BumpShift φ₀ (qg12BumpCenter u R i))
          (qg12BumpShift φ₀ (qg12BumpCenter u R i)) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
  · rw [if_neg hij]
    exact qg12GradB_bumps_eq_zero hR hφ hu hij

/-- バンプの族の自己ペアの正値性 (勾配の連続性・可積分性・非零を仮定として)。 -/
theorem qg12GradB_bumps_self_pos {φ₀ : EuclideanSpace ℝ (Fin 4) → ℝ} {R : ℝ}
    {u : EuclideanSpace ℝ (Fin 4)}
    (hcont : ∀ k, Continuous fun x =>
      ∇ (qg12BumpShift φ₀ (qg12BumpCenter u R k)) x)
    (hint : ∀ k, MeasureTheory.Integrable fun x =>
      (inner (∇ (qg12BumpShift φ₀ (qg12BumpCenter u R k)) x)
        (∇ (qg12BumpShift φ₀ (qg12BumpCenter u R k)) x) : ℝ))
    (hne : ∀ k, ∃ x, ∇ (qg12BumpShift φ₀ (qg12BumpCenter u R k)) x ≠ 0)
    (i : ℕ) :
    0 < qg12GradB (qg12BumpShift φ₀ (qg12BumpCenter u R i))
        (qg12BumpShift φ₀ (qg12BumpCenter u R i)) := by
  obtain ⟨x₀, hx₀⟩ := hne i
  exact qg12GradB_self_pos_of_grad_ne_zero (hcont i) (hint i) hx₀

end CFT.QG12
