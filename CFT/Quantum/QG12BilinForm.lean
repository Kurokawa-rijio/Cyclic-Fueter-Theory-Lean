/-
  QG12 負モードの有無・第2段 (b-3c) (2026-11-22 日中): qg12GradB の双線形性と組立て

  命題帳 QG12-2b: 無限個の負モードの数え上げ。2b-1 (線形代数の核心)、
  2b-2 (台が互いに素なバンプの族の構成)、2b-3a (積分レベルの直交性)、
  2b-3b (具体的な滑らかなバンプへの特殊化) が済み、残っていたのは
  qg12GradB の双線形性 (BilinForm 化) と qg12_bumps_neg_modes への
  組立てである:
  * 勾配の加法性・スカラー倍 (qg12_grad_add、qg12_grad_smul):
    HasFDerivAt の加法性・スカラー倍と勾配の一意性による。
    (注意: この Mathlib には HasGradientAt.add / HasGradientAt.const_smul
    がないため、HasFDerivAt 経由で証明する。hasGradientAt_iff_hasFDerivAt
    は Iff.rfl なので、HasFDerivAt から HasGradientAt へは .mpr で移る。)
  * C² かつコンパクト台の関数のなす部分加群 qg12C2Compact:
    qg12GradB の双線形性はこの部分加群の上で成り立つ。勾配の加法性には
    微分可能性が要り、積分の線形性には内積 ⟨∇φ, ∇ψ⟩ の可積分性が要る。
    内積は連続 (C² なので勾配は連続) で、台は tsupport φ の中にあって
    コンパクトなので可積分 (qg12_grad_inner_integrable)。
    (注意: Function.support は閉包ではないので、台の議論は tsupport で
    行う。x が tsupport φ の外なら φ は x の近傍で 0 なので ∇φ x = 0。)
  * 双線形形式 qg12GradBilin (LinearMap.BilinForm ℝ ↥qg12C2Compact)。
  * 滑らかなバンプの族 qg12BumpFamily と、その対角性・正値性
    (qg12GradBilin_bump_diagonal、qg12GradBilin_bump_self_pos)。
  * 主定理 qg12_inf_many_neg_modes_bumps: 2b-1 の
    qg12_inf_many_neg_modes に組立て、任意の N に対して N 次元の
    負の部分空間が取れる。すなわち U_β のまわりの共形方向には
    無限個の負モードがある (任意の有限個の負の方向の形で)。
  * 橋 qg12_second_deriv_integral: QG12-1 の点ごとの二次変分
    2·(-c·‖∇φ‖²) を積分すると 2·Q(φ) になる。物理定数版
    qg12_inf_many_neg_modes_physical (c = 3/(8πG)) も付けた。
  これで QG12-2b がすべて揃った。QG12 の残りは QG12-3
  (輪郭回転後の TT モード、GPY 1982 の原典確認) と、QG7c-3 の
  振幅の意味への反映。
  定理 19 件、定義 3 件。
-/
import CFT.Quantum.QG12SmoothBump
import CFT.Quantum.QG12NegativeModeCount
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic

namespace CFT.QG12

open scoped Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- 勾配は和に分配される (微分可能な関数の場合)。 -/
theorem qg12_grad_add {φ ψ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    ∇ (φ + ψ) x = ∇ φ x + ∇ ψ x := by
  have h2 : HasFDerivAt (φ + ψ)
      (InnerProductSpace.toDual ℝ E (∇ φ x + ∇ ψ x)) x := by
    rw [map_add]
    exact (hφ.hasGradientAt.hasFDerivAt).add (hψ.hasGradientAt.hasFDerivAt)
  have h3 : HasGradientAt (φ + ψ) (∇ φ x + ∇ ψ x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr h2
  exact (h3.unique (hφ.add hψ).hasGradientAt).symm

/-- 勾配はスカラー倍に分配される (微分可能な関数の場合)。 -/
theorem qg12_grad_smul {φ : E → ℝ} {x : E} (c : ℝ) (hφ : DifferentiableAt ℝ φ x) :
    ∇ (c • φ) x = c • ∇ φ x := by
  have h2 : HasFDerivAt (c • φ)
      (InnerProductSpace.toDual ℝ E (c • ∇ φ x)) x := by
    rw [map_smul]
    exact (hφ.hasGradientAt.hasFDerivAt).const_smul c
  have h3 : HasGradientAt (c • φ) (c • ∇ φ x) x :=
    hasGradientAt_iff_hasFDerivAt.mpr h2
  exact (h3.unique (hφ.const_smul c).hasGradientAt).symm

/-- C² かつコンパクト台の関数のなす部分加群。qg12GradB の双線形性は
    この部分加群の上で成り立つ。 -/
def qg12C2Compact : Submodule ℝ (EuclideanSpace ℝ (Fin 4) → ℝ) where
  carrier := {f | ContDiff ℝ 2 f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by
    apply HasCompactSupport.of_support_subset_isCompact (K := ∅) isCompact_empty
    simp⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c {f} hf => ⟨hf.1.const_smul c, by
    apply HasCompactSupport.of_support_subset_isCompact hf.2
    intro x hx
    have hne : (c • f) x ≠ 0 := Function.mem_support.mp hx
    have hfx : f x ≠ 0 := fun h => hne (by simp [Pi.smul_apply, h])
    exact subset_closure (Function.mem_support.mpr hfx)⟩

/-- 部分加群の元は C²。 -/
theorem qg12C2Compact_contDiff {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) : ContDiff ℝ 2 φ := hφ.1

/-- 部分加群の元はコンパクト台。 -/
theorem qg12C2Compact_hasCompactSupport {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) : HasCompactSupport φ := hφ.2

/-- 部分加群の元の勾配は連続 (C² だから)。 -/
theorem qg12C2Compact_grad_continuous {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) : Continuous fun x => ∇ φ x :=
  qg12_gradient_continuous hφ.1

/-- 部分加群の元は各点で微分可能。 -/
theorem qg12C2Compact_differentiableAt {φ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (x : EuclideanSpace ℝ (Fin 4)) :
    DifferentiableAt ℝ φ x :=
  ((qg12C2Compact_contDiff hφ).differentiable (by norm_num)).differentiableAt

/-- 内積 ⟨∇φ, ∇ψ⟩ の台は tsupport φ の中にある: x が tsupport φ の外なら
    φ は x の近傍で 0 なので ∇φ x = 0。 -/
theorem qg12_grad_inner_hasCompactSupport {φ ψ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (hψ : ψ ∈ qg12C2Compact) :
    HasCompactSupport fun x => (inner (∇ φ x) (∇ ψ x) : ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact hφ.2
  intro x hx
  by_contra hnotin
  have hgrad : ∇ φ x = 0 := by
    apply qg12_gradient_eq_zero_of_eventuallyEq_zero
    have hmem : ∀ᶠ y in 𝓝 x, y ∉ tsupport φ :=
      (isClosed_tsupport φ).isOpen_compl.mem_nhds hnotin
    filter_upwards [hmem] with y hy
    by_contra hne
    exact hy (subset_closure (Function.mem_support.mpr hne))
  have hne : (inner (∇ φ x) (∇ ψ x) : ℝ) ≠ 0 := Function.mem_support.mp hx
  rw [hgrad, inner_zero_left] at hne
  exact hne rfl

/-- 内積 ⟨∇φ, ∇ψ⟩ は可積分: 連続でコンパクト台だから。 -/
theorem qg12_grad_inner_integrable {φ ψ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (hψ : ψ ∈ qg12C2Compact) :
    MeasureTheory.Integrable fun x => (inner (∇ φ x) (∇ ψ x) : ℝ) :=
  Continuous.integrable_of_hasCompactSupport
    ((qg12C2Compact_grad_continuous hφ).inner (qg12C2Compact_grad_continuous hψ))
    (qg12_grad_inner_hasCompactSupport hφ hψ)

/-- qg12GradB の左の加法性。 -/
theorem qg12GradB_add_left {φ ψ χ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (hψ : ψ ∈ qg12C2Compact) (hχ : χ ∈ qg12C2Compact) :
    qg12GradB (φ + ψ) χ = qg12GradB φ χ + qg12GradB ψ χ := by
  unfold qg12GradB
  rw [← MeasureTheory.integral_add
    (qg12_grad_inner_integrable hφ hχ) (qg12_grad_inner_integrable hψ hχ)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [qg12_grad_add (qg12C2Compact_differentiableAt hφ x)
    (qg12C2Compact_differentiableAt hψ x), inner_add_left]

/-- qg12GradB の左のスカラー倍。 -/
theorem qg12GradB_smul_left (c : ℝ) {φ χ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (hχ : χ ∈ qg12C2Compact) :
    qg12GradB (c • φ) χ = c • qg12GradB φ χ := by
  unfold qg12GradB
  rw [← MeasureTheory.integral_smul c]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [qg12_grad_smul c (qg12C2Compact_differentiableAt hφ x),
    real_inner_smul_left, smul_eq_mul]

/-- qg12GradB の右の加法性。 -/
theorem qg12GradB_add_right {φ χ ψ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (hχ : χ ∈ qg12C2Compact) (hψ : ψ ∈ qg12C2Compact) :
    qg12GradB φ (χ + ψ) = qg12GradB φ χ + qg12GradB φ ψ := by
  unfold qg12GradB
  rw [← MeasureTheory.integral_add
    (qg12_grad_inner_integrable hφ hχ) (qg12_grad_inner_integrable hφ hψ)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [qg12_grad_add (qg12C2Compact_differentiableAt hχ x)
    (qg12C2Compact_differentiableAt hψ x), inner_add_right]

/-- qg12GradB の右のスカラー倍。 -/
theorem qg12GradB_smul_right (c : ℝ) {φ χ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hφ : φ ∈ qg12C2Compact) (hχ : χ ∈ qg12C2Compact) :
    qg12GradB φ (c • χ) = c • qg12GradB φ χ := by
  unfold qg12GradB
  rw [← MeasureTheory.integral_smul c]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [qg12_grad_smul c (qg12C2Compact_differentiableAt hχ x),
    real_inner_smul_right, smul_eq_mul]

/-- 勾配の内積の積分を、C²・コンパクト台の部分加群の上の双線形形式として
    パッケージしたもの。 -/
noncomputable def qg12GradBilin : LinearMap.BilinForm ℝ ↥qg12C2Compact :=
  LinearMap.mk₂ ℝ (fun φ ψ => qg12GradB φ.1 ψ.1)
    (fun φ ψ χ => qg12GradB_add_left φ.2 ψ.2 χ.2)
    (fun c φ χ => qg12GradB_smul_left c φ.2 χ.2)
    (fun φ χ ψ => qg12GradB_add_right φ.2 χ.2 ψ.2)
    (fun c φ χ => qg12GradB_smul_right c φ.2 χ.2)

/-- 平行移動した滑らかなバンプは C²。 -/
theorem qg12SmoothBump_shift_contDiff2 {a : EuclideanSpace ℝ (Fin 4)} :
    ContDiff ℝ 2 (qg12BumpShift qg12SmoothBump a) := by
  have hsub : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 4) => x - a) :=
    contDiff_id.sub contDiff_const
  have hcomp : ContDiff ℝ 2 (qg12SmoothBump ∘ fun x : EuclideanSpace ℝ (Fin 4) => x - a) :=
    qg12SmoothBump_contDiff2.comp hsub
  exact hcomp

/-- 平行移動した滑らかなバンプはコンパクト台。 -/
theorem qg12SmoothBump_shift_hasCompactSupport {a : EuclideanSpace ℝ (Fin 4)} :
    HasCompactSupport (qg12BumpShift qg12SmoothBump a) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 2)
    (qg12_shift_support_subset qg12SmoothBump_support_subset a)

/-- 滑らかなバンプの族を部分加群の元として。中心は第 1 座標方向に
    間隔 6 (R = 2 なので 3R) で並ぶ。 -/
noncomputable def qg12BumpFamily (i : ℕ) : ↥qg12C2Compact :=
  ⟨qg12BumpShift qg12SmoothBump (qg12BumpCenter qg12EuclideanUnit 2 i),
    qg12SmoothBump_shift_contDiff2, qg12SmoothBump_shift_hasCompactSupport⟩

/-- 滑らかなバンプの族の対角形 (双線形形式の言葉で)。 -/
theorem qg12GradBilin_bump_diagonal {i j : ℕ} :
    qg12GradBilin (qg12BumpFamily i) (qg12BumpFamily j)
      = if i = j then
          qg12GradB (qg12BumpShift qg12SmoothBump (qg12BumpCenter qg12EuclideanUnit 2 i))
            (qg12BumpShift qg12SmoothBump (qg12BumpCenter qg12EuclideanUnit 2 i))
        else 0 :=
  qg12SmoothBumps_diagonal qg12_euclidean_unit_norm

/-- 滑らかなバンプの族の自己ペアは真に正 (双線形形式の言葉で)。 -/
theorem qg12GradBilin_bump_self_pos (i : ℕ) :
    0 < qg12GradBilin (qg12BumpFamily i) (qg12BumpFamily i) :=
  qg12SmoothBumps_self_pos i

/-- 無限個の負モード (組立て): 滑らかなバンプの族から、任意の N に対して
    N 次元の部分空間 W が取れ、その上の非零の一次結合はすべて
    Q(φ) = -c·B(φ, φ) < 0 を満たす。 -/
theorem qg12_inf_many_neg_modes_bumps {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ W : Submodule ℝ ↥qg12C2Compact, Module.finrank ℝ W = N ∧
      ∀ g : Fin N → ℝ, (∃ i, g i ≠ 0) →
        qg12NegQuad c qg12GradBilin (∑ i, g i • qg12BumpFamily (i : ℕ)) < 0 ∧
        (∑ i, g i • qg12BumpFamily (i : ℕ)) ∈ W :=
  qg12_inf_many_neg_modes (B := qg12GradBilin) (v := qg12BumpFamily)
    (b := fun i => qg12GradB
      (qg12BumpShift qg12SmoothBump (qg12BumpCenter qg12EuclideanUnit 2 i))
      (qg12BumpShift qg12SmoothBump (qg12BumpCenter qg12EuclideanUnit 2 i)))
    hc (fun i => qg12GradBilin_bump_self_pos i)
    (fun i j => qg12GradBilin_bump_diagonal) N

/-- 物理定数版: c = 3/(8πG) > 0 (G > 0) の場合。 -/
theorem qg12_inf_many_neg_modes_physical {G : ℝ} (hG : 0 < G) (N : ℕ) :
    ∃ W : Submodule ℝ ↥qg12C2Compact, Module.finrank ℝ W = N ∧
      ∀ g : Fin N → ℝ, (∃ i, g i ≠ 0) →
        qg12NegQuad (3 / (8 * Real.pi * G)) qg12GradBilin
            (∑ i, g i • qg12BumpFamily (i : ℕ)) < 0 ∧
        (∑ i, g i • qg12BumpFamily (i : ℕ)) ∈ W := by
  apply qg12_inf_many_neg_modes_bumps _ N
  positivity

/-- QG12-1 の点ごとの二次変分 2·(-c·‖∇φ‖²) を積分すると 2·Q(φ) になる。 -/
theorem qg12_second_deriv_integral {φ : ↥qg12C2Compact} {c : ℝ} :
    ∫ x, 2 * (-c * ‖∇ φ.1 x‖ ^ 2) = 2 * qg12NegQuad c qg12GradBilin φ := by
  have h3 : ∫ x, (‖∇ φ.1 x‖ ^ 2 : ℝ) = qg12GradB φ.1 φ.1 := by
    unfold qg12GradB
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [real_inner_self_eq_norm_sq]
  have h2 : ∫ x, (-c * ‖∇ φ.1 x‖ ^ 2 : ℝ) = -c * ∫ x, (‖∇ φ.1 x‖ ^ 2 : ℝ) := by
    have heq : (fun x => (-c) * ‖∇ φ.1 x‖ ^ 2) = fun x => (-c) • ‖∇ φ.1 x‖ ^ 2 := by
      funext x
      rw [smul_eq_mul]
    rw [heq, MeasureTheory.integral_smul, smul_eq_mul]
  have h1 : ∫ x, (2 : ℝ) * (-c * ‖∇ φ.1 x‖ ^ 2) = 2 * ∫ x, (-c * ‖∇ φ.1 x‖ ^ 2 : ℝ) := by
    have heq : (fun x => (2 : ℝ) * (-c * ‖∇ φ.1 x‖ ^ 2))
        = fun x => (2 : ℝ) • (-c * ‖∇ φ.1 x‖ ^ 2) := by
      funext x
      rw [smul_eq_mul]
    rw [heq, MeasureTheory.integral_smul, smul_eq_mul]
  rw [h1, h2, h3]
  unfold qg12NegQuad
  rfl

end CFT.QG12
