/-
  QG12 負モードの有無・第2段 (b-2) (2026-11-22): 台が互いに素なバンプの族の構成

  命題帳 QG12-2b: 無限個の負モードの数え上げ。QG12-2b-1 では、対角的な族
  B(vᵢ, vⱼ) = δᵢⱼ·bᵢ (bᵢ > 0) さえ与えられれば、任意の N に対して N 次元の
  負の部分空間が取れることを線形代数だけで示した (qg12_inf_many_neg_modes)。
  この段では、その対角的な族の解析の側の材料である「台が互いに素なバンプの
  無限族」を構成する:
  * 基のバンプ φ₀ : E → ℝ (台は closedBall 0 R の中) を中心 a に平行移動した
    もの qg12BumpShift φ₀ a (x) = φ₀ (x - a)。その台は closedBall a R の中
    (qg12_shift_support_subset)。
  * 中心を第 1 座標軸上に 3R 間隔で並べる (qg12BumpCenter u R k = (3Rk)•u、
    u は単位ベクトル)。i ≠ j なら dist は 3R|i - j| ≥ 3R > 2R
    (qg12_bump_center_dist) なので、半径 R の閉球は互いに素
    (qg12_closedBall_disjoint_of_centers)。
  * よって平行移動したバンプの族の台は対ごとに素
    (qg12_supports_pairwiseDisjoint)。各バンプは中心で φ₀ 0 ≠ 0 なら
    非零で、族は互いに異なる関数 (qg12_bumps_ne)。
  * 具体的なバンプの形 φ₀(x) = max 0 (R² - ‖x‖²) (qg12BumpProfile) も付けた:
    台は closedBall 0 R の中、0 での値は R² > 0。
  * ℝ⁴ (EuclideanSpace ℝ (Fin 4)) での具体化: 単位ベクトルは第 1 座標方向
    (qg12EuclideanUnit)。台の対ごとの非交わりと族の相異をそのまま得る。
  * 2b-3 への橋: i ≠ j なら各点で φᵢ(x)·φⱼ(x) = 0
    (qg12_bumps_mul_eq_zero)。台が素なら積分でも B(φᵢ, φⱼ) = 0 になる
    はずで、それが 2b-3 の内容。
  * 2b-1 への組立て: 対角性の仮定のもとで qg12_inf_many_neg_modes を
    そのまま適用できる (qg12_bumps_neg_modes)。対角性そのもの
    (B(φᵢ, φⱼ) = 0 (i ≠ j)、B(φᵢ, φᵢ) > 0) の証明は 2b-3 に回す。
  sympy で照合済み (/tmp/qg12_2b2_check.py): dist = 3R|i - j|、球の間の
  隙間は R、φ₀(0) = R²。
  定理 15 件、定義 4 件。
-/
import CFT.Quantum.QG12NegativeModeCount
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Tactic

namespace CFT.QG12

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 平行移動したバンプ: 基のバンプ φ₀ を中心 a に移したもの。 -/
noncomputable def qg12BumpShift (φ₀ : E → ℝ) (a : E) : E → ℝ := fun x => φ₀ (x - a)

/-- 第 1 座標軸上に 3R 間隔で並べた中心。u は単位ベクトル。 -/
noncomputable def qg12BumpCenter (u : E) (R : ℝ) (k : ℕ) : E := (3 * R * k) • u

/-- 具体的なバンプの形: φ₀(x) = max 0 (R² - ‖x‖²)。台は球 0 R の中。 -/
noncomputable def qg12BumpProfile (R : ℝ) (x : E) : ℝ := max 0 (R ^ 2 - ‖x‖ ^ 2)

/-- ℝ⁴ での単位ベクトル: 第 1 座標方向。 -/
noncomputable def qg12EuclideanUnit : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single 0 1

/-- 平行移動したバンプの台は、中心のまわりの半径 R の閉球の中。 -/
theorem qg12_shift_support_subset {φ₀ : E → ℝ} {R : ℝ}
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R) (a : E) :
    Function.support (qg12BumpShift φ₀ a) ⊆ Metric.closedBall a R := by
  intro x hx
  have h1 : x - a ∈ Function.support φ₀ := hx
  have h2 : dist (x - a) 0 ≤ R := hφ h1
  rw [Metric.mem_closedBall]
  have hdist : dist x a = dist (x - a) 0 := by
    rw [dist_eq_norm, dist_eq_norm, sub_zero]
  rw [hdist]
  exact h2

/-- 中心から R より遠ければ、平行移動したバンプは 0。 -/
theorem qg12_shift_eq_zero_of_dist {φ₀ : E → ℝ} {R : ℝ}
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R) (a x : E)
    (h : R < dist x a) : qg12BumpShift φ₀ a x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (qg12BumpShift φ₀ a) := hne
  have hle := qg12_shift_support_subset hφ a hmem
  rw [Metric.mem_closedBall] at hle
  exact absurd hle (not_le_of_gt h)

/-- 中心の間の距離: i ≠ j なら 3R|i - j| ≥ 3R > 2R。 -/
theorem qg12_bump_center_dist {u : E} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R)
    {i j : ℕ} (hij : i ≠ j) :
    2 * R < dist (qg12BumpCenter u R i) (qg12BumpCenter u R j) := by
  have hdist : dist (qg12BumpCenter u R i) (qg12BumpCenter u R j)
      = 3 * R * |(i : ℝ) - j| := by
    unfold qg12BumpCenter
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
    have hsub : (3 * R * (i : ℝ)) - 3 * R * (j : ℝ) = 3 * R * ((i : ℝ) - j) := by ring
    rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos hR]
  rw [hdist]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.add_one_le_of_lt h
      have hnonneg : (0 : ℝ) ≤ (j : ℝ) - i := by linarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      linarith
    · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.add_one_le_of_lt h
      have hnonneg : (0 : ℝ) ≤ (i : ℝ) - j := by linarith
      rw [abs_of_nonneg hnonneg]
      linarith
  calc 2 * R < 3 * R := by linarith
    _ ≤ 3 * R * |(i : ℝ) - j| := by
        have hle := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hR.le)
        simpa using hle

/-- 中心が異なれば、半径 R の閉球は互いに素。 -/
theorem qg12_closedBall_disjoint_of_centers {u : E} (hu : ‖u‖ = 1) {R : ℝ}
    (hR : 0 < R) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Metric.closedBall (qg12BumpCenter u R i) R)
      (Metric.closedBall (qg12BumpCenter u R j) R) := by
  apply Metric.closedBall_disjoint_closedBall
  have hdist := qg12_bump_center_dist hu hR hij
  linarith

/-- 平行移動したバンプの族の台は対ごとに素。 -/
theorem qg12_supports_pairwiseDisjoint {φ₀ : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R) {u : E} (hu : ‖u‖ = 1) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun k => Function.support (qg12BumpShift φ₀ (qg12BumpCenter u R k))) := by
  intro i _ j _ hij
  exact Disjoint.mono (qg12_shift_support_subset hφ _)
    (qg12_shift_support_subset hφ _)
    (qg12_closedBall_disjoint_of_centers hu hR hij)

/-- 平行移動したバンプは中心で φ₀ 0 の値を取る。φ₀ 0 ≠ 0 なら非零。 -/
theorem qg12_bump_shift_ne_zero_at_center {φ₀ : E → ℝ} (h0 : φ₀ 0 ≠ 0) (a : E) :
    qg12BumpShift φ₀ a a ≠ 0 := by
  show φ₀ (a - a) ≠ 0
  rw [sub_self]
  exact h0

/-- 中心が異なれば、平行移動したバンプは異なる関数。 -/
theorem qg12_bumps_ne {φ₀ : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R) (h0 : φ₀ 0 ≠ 0)
    {u : E} (hu : ‖u‖ = 1) {i j : ℕ} (hij : i ≠ j) :
    qg12BumpShift φ₀ (qg12BumpCenter u R i) ≠
      qg12BumpShift φ₀ (qg12BumpCenter u R j) := by
  intro heq
  have hne : qg12BumpShift φ₀ (qg12BumpCenter u R i)
      (qg12BumpCenter u R i) ≠ 0 :=
    qg12_bump_shift_ne_zero_at_center h0 _
  rw [heq] at hne
  have hmem : qg12BumpCenter u R i ∈
      Function.support (qg12BumpShift φ₀ (qg12BumpCenter u R j)) := hne
  have hle := qg12_shift_support_subset hφ _ hmem
  rw [Metric.mem_closedBall] at hle
  have hdist := qg12_bump_center_dist hu hR hij
  linarith

/-- 具体的なバンプの台は closedBall 0 R の中 (0 ≤ R)。 -/
theorem qg12_bump_profile_support_subset (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) :
    Function.support (qg12BumpProfile (E := E) R) ⊆
      Metric.closedBall (0 : E) R := by
  intro x hx
  have hpos : 0 < R ^ 2 - ‖x‖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    apply hx
    show max 0 (R ^ 2 - ‖x‖ ^ 2) = 0
    exact max_eq_left hcon
  rw [Metric.mem_closedBall, dist_zero_right]
  have h2 : ‖x‖ ^ 2 < R ^ 2 := by linarith
  have h3 := (sq_lt_sq).mp h2
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR] at h3
  exact le_of_lt h3

/-- 具体的なバンプの 0 での値は R²。 -/
theorem qg12_bump_profile_at_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} :
    qg12BumpProfile (E := E) R 0 = R ^ 2 := by
  show max 0 (R ^ 2 - ‖(0 : E)‖ ^ 2) = R ^ 2
  rw [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
  exact max_eq_right (sq_nonneg R)

/-- 具体的なバンプは 0 で非零 (R > 0)。 -/
theorem qg12_bump_profile_ne_zero_at_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) :
    qg12BumpProfile (E := E) R 0 ≠ 0 := by
  rw [qg12_bump_profile_at_zero]
  exact pow_ne_zero 2 (ne_of_gt hR)

/-- ℝ⁴ での単位ベクトルのノルムは 1。 -/
theorem qg12_euclidean_unit_norm : ‖qg12EuclideanUnit‖ = 1 := by
  show ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1
  rw [EuclideanSpace.norm_single]
  simp

/-- ℝ⁴ での具体的なバンプの族の台は対ごとに素。 -/
theorem qg12_euclidean_bumps_pairwiseDisjoint {R : ℝ} (hR : 0 < R) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun k => Function.support (qg12BumpShift (qg12BumpProfile R)
        (qg12BumpCenter qg12EuclideanUnit R k))) :=
  qg12_supports_pairwiseDisjoint hR
    (qg12_bump_profile_support_subset (EuclideanSpace ℝ (Fin 4))
      (hR := le_of_lt hR))
    qg12_euclidean_unit_norm

/-- ℝ⁴ での具体的なバンプの族は互いに異なる関数。 -/
theorem qg12_euclidean_bumps_ne {R : ℝ} (hR : 0 < R) {i j : ℕ} (hij : i ≠ j) :
    qg12BumpShift (qg12BumpProfile R) (qg12BumpCenter qg12EuclideanUnit R i) ≠
      qg12BumpShift (qg12BumpProfile R)
        (qg12BumpCenter qg12EuclideanUnit R j) :=
  qg12_bumps_ne hR
    (qg12_bump_profile_support_subset (EuclideanSpace ℝ (Fin 4))
      (hR := le_of_lt hR))
    (qg12_bump_profile_ne_zero_at_zero (EuclideanSpace ℝ (Fin 4)) hR)
    qg12_euclidean_unit_norm hij

/-- 2b-3 への橋: i ≠ j なら各点で φᵢ(x)·φⱼ(x) = 0。 -/
theorem qg12_bumps_mul_eq_zero {φ₀ : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R) {u : E} (hu : ‖u‖ = 1)
    {i j : ℕ} (hij : i ≠ j) (x : E) :
    qg12BumpShift φ₀ (qg12BumpCenter u R i) x *
        qg12BumpShift φ₀ (qg12BumpCenter u R j) x = 0 := by
  by_cases hi : qg12BumpShift φ₀ (qg12BumpCenter u R i) x = 0
  · rw [hi, zero_mul]
  · have hmem_i : x ∈ Function.support
        (qg12BumpShift φ₀ (qg12BumpCenter u R i)) := hi
    have hsub_i := qg12_shift_support_subset hφ _ hmem_i
    rw [Metric.mem_closedBall] at hsub_i
    have hdist : R < dist x (qg12BumpCenter u R j) := by
      have h2 := qg12_bump_center_dist hu hR hij
      have h3 := dist_triangle (qg12BumpCenter u R i) x (qg12BumpCenter u R j)
      have h4 : dist (qg12BumpCenter u R i) x ≤ R := by
        rw [dist_comm]
        exact hsub_i
      linarith
    rw [qg12_shift_eq_zero_of_dist hφ _ x hdist, mul_zero]

/-- 2b-1 への組立て: 対角性の仮定のもとで、バンプの族から任意の N に対して
    N 次元の負の部分空間が取れる。対角性そのものは 2b-3 で証明する。 -/
theorem qg12_bumps_neg_modes {φ₀ : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hφ : Function.support φ₀ ⊆ Metric.closedBall 0 R) {u : E} (hu : ‖u‖ = 1)
    {B : LinearMap.BilinForm ℝ (E → ℝ)} {b : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hb : ∀ i, 0 < b i)
    (hdiag : ∀ i j, B (qg12BumpShift φ₀ (qg12BumpCenter u R i))
        (qg12BumpShift φ₀ (qg12BumpCenter u R j)) = if i = j then b i else 0)
    (N : ℕ) :
    ∃ W : Submodule ℝ (E → ℝ), Module.finrank ℝ W = N ∧
      ∀ g : Fin N → ℝ, (∃ i, g i ≠ 0) →
        qg12NegQuad c B
          (∑ i, g i • qg12BumpShift φ₀ (qg12BumpCenter u R (i : ℕ))) < 0 ∧
        (∑ i, g i • qg12BumpShift φ₀ (qg12BumpCenter u R (i : ℕ))) ∈ W :=
  qg12_inf_many_neg_modes hc hb hdiag N

end CFT.QG12
