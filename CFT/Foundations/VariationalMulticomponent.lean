import CFT.Foundations.VariationalFundamentalLemma

/-!
# 変分法の多成分化と自然境界条件

有限成分 `Fin n` の変分問題と、端点で消えない試験関数に対する
自然境界条件の一般論。単成分の基本補題・第一変分・
Euler–Lagrange 方程式の導出（`VariationalFundamentalLemma`）を
土台とし、帰着の段そのものを定理として証明する。

* `singleVariation`：第 `i` 成分だけを変分し、他成分を `0` とする
  変分族。試験関数性・`C¹` 性を保ち、和の第一変分は単成分の
  第一変分に帰着する（`integral_sum_singleVariation_eq`）。
* `eulerLagrange_multicomponent_of_forall_sum_variation_eq_zero`：
  全成分を同時に変分する停留条件から、各成分の
  Euler–Lagrange 方程式を導く。作用の局所極値の形
  （`eulerLagrange_multicomponent_of_isLocalExtr`）も示す。
  第一変分の公式そのものは仮定として型に明示する。
* `eulerLagrange_and_naturalBoundary_of_forall_variation_eq_zero`：
  端点で消えない `C¹` 試験関数に対する停留条件から、
  Euler–Lagrange 方程式に加えて自然境界条件 `B a = 0`、`B b = 0`
  （`B` は `∂₃L` を軌道に沿って評価したもの）を導く。
  多成分版も示す。
* `C¹` 仮定からの接続：`B` が `C¹` なら連続性と微分の仮定は
  `deriv B` で供給でき、偏微分を軌道に沿って評価した係数についても
  同様の組立てが成り立つ。
-/

namespace CFT.Variational

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-- 零関数は試験関数である。 -/
theorem isTestFunction_zero {a b : ℝ} : IsTestFunction a b (fun _ => 0) := by
  refine ⟨(contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ))), ?_, ?_⟩
  · exact hasCompactSupport_of_support_subset_Ioo (a := a) (b := b)
      (fun y hy => (Function.mem_support.mp hy rfl).elim)
  · intro y hy
    exact (Function.mem_support.mp hy rfl).elim

/-- 第 `i` 成分だけを `φ` とし、他成分を `0` とする変分族。
    成分ごとに独立に変分するための埋め込みである。 -/
def singleVariation {n : ℕ} (i : Fin n) (φ : ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun j => if j = i then φ else fun _ => 0

/-- 単成分変分の第 `i` 成分は `φ` 自身である。 -/
@[simp]
theorem singleVariation_self {n : ℕ} (i : Fin n) (φ : ℝ → ℝ) :
    singleVariation i φ i = φ := by
  simp [singleVariation]

/-- 単成分変分の第 `i` 成分以外は零関数である。 -/
theorem singleVariation_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (φ : ℝ → ℝ) :
    singleVariation i φ j = fun _ => 0 := by
  simp [singleVariation, h]

/-- 試験関数の単成分埋め込みは、各成分が試験関数である変分族を与える。 -/
theorem isTestFunction_singleVariation {n : ℕ} {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTestFunction a b φ) (i : Fin n) :
    ∀ j : Fin n, IsTestFunction a b (singleVariation i φ j) := by
  intro j
  by_cases h : j = i
  · subst h
    rw [singleVariation_self]
    exact hφ
  · rw [singleVariation_of_ne h]
    exact isTestFunction_zero

/-- `C¹` 関数の単成分埋め込みは、各成分が `C¹` である変分族を与える。 -/
theorem contDiff_one_singleVariation {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (i : Fin n) :
    ∀ j : Fin n, ContDiff ℝ 1 (singleVariation i φ j) := by
  intro j
  by_cases h : j = i
  · subst h
    rw [singleVariation_self]
    exact hφ
  · rw [singleVariation_of_ne h]
    exact contDiff_const

/-- 単成分埋め込みに対する和の第一変分は、その成分の第一変分に等しい。
    他成分の項はすべて消える。 -/
theorem integral_sum_singleVariation_eq {n : ℕ} {A B : Fin n → ℝ → ℝ}
    {a b : ℝ} (i : Fin n) (φ : ℝ → ℝ) :
    ∫ x in a..b, ∑ j, (A j x * singleVariation i φ j x
        + B j x * deriv (singleVariation i φ j) x)
      = ∫ x in a..b, (A i x * φ x + B i x * deriv φ x) := by
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  have hsum : (∑ j, (A j x * singleVariation i φ j x
        + B j x * deriv (singleVariation i φ j) x))
      = A i x * singleVariation i φ i x
        + B i x * deriv (singleVariation i φ i) x :=
    Finset.sum_eq_single i
      (fun j _ hji => by rw [singleVariation_of_ne hji]; simp [deriv_const])
      (fun hi => absurd (Finset.mem_univ i) hi)
  rw [hsum, singleVariation_self]

/-- 全成分を同時に変分する停留条件からは、各成分を単独で変分した
    第一変分の消滅が従う（他成分を `0` とする埋め込みによる）。 -/
theorem forall_single_variation_eq_zero_of_forall_sum_variation_eq_zero
    {n : ℕ} {A B : Fin n → ℝ → ℝ} {a b : ℝ}
    (hvar : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, IsTestFunction a b (Φ i)) →
      ∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x) = 0)
    (i : Fin n) (φ : ℝ → ℝ) (hφ : IsTestFunction a b φ) :
    ∫ x in a..b, (A i x * φ x + B i x * deriv φ x) = 0 := by
  have h := hvar (singleVariation i φ) (isTestFunction_singleVariation hφ i)
  rwa [integral_sum_singleVariation_eq] at h

/-- 成分ごとの第一変分の消滅から、各成分の Euler–Lagrange 方程式
    `A i - B' i = 0` が閉区間上で従う。単成分の定理の成分ごとの適用である。 -/
theorem eulerLagrange_multicomponent_of_forall_single_variation_eq_zero
    {n : ℕ} {A B B' : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin n, Continuous (A i))
    (hBcont : ∀ i : Fin n, Continuous (B i))
    (hB'cont : ∀ i : Fin n, Continuous (B' i))
    (hB : ∀ i : Fin n, ∀ x ∈ Set.uIcc a b, HasDerivAt (B i) (B' i x) x)
    (hvar : ∀ (i : Fin n) (φ : ℝ → ℝ), IsTestFunction a b φ →
      ∫ x in a..b, (A i x * φ x + B i x * deriv φ x) = 0) :
    ∀ i : Fin n, ∀ x ∈ Set.Icc a b, A i x - B' i x = 0 :=
  fun i => eulerLagrange_eq_zero_of_forall_variation_eq_zero hab (hA i)
    (hBcont i) (hB'cont i) (hB i) (hvar i)

/-- **多成分の Euler–Lagrange 方程式**：全成分を同時に変分する
    停留条件（和の第一変分がすべての試験関数族に対して消える）から、
    各成分の Euler–Lagrange 方程式が閉区間上で従う。 -/
theorem eulerLagrange_multicomponent_of_forall_sum_variation_eq_zero
    {n : ℕ} {A B B' : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin n, Continuous (A i))
    (hBcont : ∀ i : Fin n, Continuous (B i))
    (hB'cont : ∀ i : Fin n, Continuous (B' i))
    (hB : ∀ i : Fin n, ∀ x ∈ Set.uIcc a b, HasDerivAt (B i) (B' i x) x)
    (hvar : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, IsTestFunction a b (Φ i)) →
      ∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x) = 0) :
    ∀ i : Fin n, ∀ x ∈ Set.Icc a b, A i x - B' i x = 0 :=
  eulerLagrange_multicomponent_of_forall_single_variation_eq_zero hab hA
    hBcont hB'cont hB
    (fun i φ hφ =>
      forall_single_variation_eq_zero_of_forall_sum_variation_eq_zero
        hvar i φ hφ)

/-- 作用の停留条件からの多成分 Euler–Lagrange 方程式：
    変分族 `Φ` に対する作用 `S Φ` が `ε = 0` で局所極値を取り、
    その微分が和の第一変分で与えられる（この公式は仮定として明示する）なら、
    各成分の Euler–Lagrange 方程式が成り立つ。 -/
theorem eulerLagrange_multicomponent_of_isLocalExtr
    {n : ℕ} {A B B' : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin n, Continuous (A i))
    (hBcont : ∀ i : Fin n, Continuous (B i))
    (hB'cont : ∀ i : Fin n, Continuous (B' i))
    (hB : ∀ i : Fin n, ∀ x ∈ Set.uIcc a b, HasDerivAt (B i) (B' i x) x)
    {S : (Fin n → ℝ → ℝ) → ℝ → ℝ}
    (hderiv : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, IsTestFunction a b (Φ i)) →
      HasDerivAt (S Φ)
        (∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x)) 0)
    (hstat : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, IsTestFunction a b (Φ i)) → IsLocalExtr (S Φ) 0) :
    ∀ i : Fin n, ∀ x ∈ Set.Icc a b, A i x - B' i x = 0 :=
  eulerLagrange_multicomponent_of_forall_sum_variation_eq_zero hab hA
    hBcont hB'cont hB
    (fun Φ hΦ => (hstat Φ hΦ).hasDerivAt_eq_zero (hderiv Φ hΦ))

/-- 第一変分の部分積分による書き換えの `C¹` 版：係数の連続性と
    試験関数の `C¹` 性から、可積分性の仮定はすべて供給される。
    端点で消えない試験関数に対しても境界項込みで成り立つ。 -/
theorem integral_firstVariation_eq_of_contDiff_one {A B B' φ : ℝ → ℝ}
    {a b : ℝ}
    (hA : Continuous A) (hBcont : Continuous B) (hB'cont : Continuous B')
    (hB : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x)
    (hφ : ContDiff ℝ 1 φ) :
    ∫ x in a..b, (A x * φ x + B x * deriv φ x)
      = (∫ x in a..b, (A x - B' x) * φ x) + (B b * φ b - B a * φ a) :=
  integral_firstVariation_eq hB
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    (hB'cont.intervalIntegrable a b)
    ((hφ.continuous_deriv (by simp)).intervalIntegrable a b)
    ((hA.mul hφ.continuous).intervalIntegrable a b)
    ((hB'cont.mul hφ.continuous).intervalIntegrable a b)
    ((hBcont.mul (hφ.continuous_deriv (by simp))).intervalIntegrable a b)

/-- **自然境界条件**：Euler–Lagrange 方程式が既に成り立ち、第一変分が
    端点で消えないものも含むすべての `C¹` 試験関数に対して消えるなら、
    境界項の係数は両端点で消える `B a = 0`、`B b = 0`。
    一方の端点で `1`、他方で `0` となる一次関数を試験関数に取る。 -/
theorem naturalBoundary_eq_zero_of_eulerLagrange_of_forall_variation_eq_zero
    {A B B' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : Continuous A) (hBcont : Continuous B) (hB'cont : Continuous B')
    (hB : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x)
    (hEL : ∀ x ∈ Set.Icc a b, A x - B' x = 0)
    (hvar : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ x in a..b, (A x * φ x + B x * deriv φ x) = 0) :
    B a = 0 ∧ B b = 0 := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have key : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → B b * φ b - B a * φ a = 0 := by
    intro φ hφ
    have h1 := hvar φ hφ
    rw [integral_firstVariation_eq_of_contDiff_one hA hBcont hB'cont hB hφ]
      at h1
    have hint : ∫ x in a..b, (A x - B' x) * φ x = 0 := by
      have hzero : (∫ x in a..b, (A x - B' x) * φ x)
          = ∫ _x in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [Set.uIcc_of_le hab.le] at hx
        rw [hEL x hx]
        simp
      rw [hzero]
      simp
    rw [hint, zero_add] at h1
    exact h1
  have hL := key (fun x => (b - a)⁻¹ * (b - x))
    (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hR := key (fun x => (b - a)⁻¹ * (x - a))
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  simp only [sub_self, mul_zero, inv_mul_cancel₀ hba, mul_one, zero_sub] at hL
  simp only [sub_self, mul_zero, inv_mul_cancel₀ hba, mul_one, sub_zero] at hR
  exact ⟨neg_eq_zero.mp hL, hR⟩

/-- 自由端点の停留条件：第一変分がすべての `C¹` 試験関数に対して
    消えるなら、Euler–Lagrange 方程式と自然境界条件
    `B a = 0`、`B b = 0` の双方が成り立つ。
    方程式の部分は試験関数への制限による。 -/
theorem eulerLagrange_and_naturalBoundary_of_forall_variation_eq_zero
    {A B B' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : Continuous A) (hBcont : Continuous B) (hB'cont : Continuous B')
    (hB : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x)
    (hvar : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ x in a..b, (A x * φ x + B x * deriv φ x) = 0) :
    (∀ x ∈ Set.Icc a b, A x - B' x = 0) ∧ B a = 0 ∧ B b = 0 := by
  have hEL : ∀ x ∈ Set.Icc a b, A x - B' x = 0 := by
    apply eulerLagrange_eq_zero_of_forall_variation_eq_zero hab hA hBcont
      hB'cont hB
    intro φ hφ
    exact hvar φ (hφ.1.of_le (by simp))
  exact ⟨hEL, naturalBoundary_eq_zero_of_eulerLagrange_of_forall_variation_eq_zero
    hab hA hBcont hB'cont hB hEL hvar⟩

/-- 多成分の自由端点の停留条件：和の第一変分が、各成分が `C¹` である
    すべての変分族に対して消えるなら、各成分について
    Euler–Lagrange 方程式と自然境界条件 `B i a = 0`、`B i b = 0`
    の双方が成り立つ。 -/
theorem eulerLagrange_and_naturalBoundary_multicomponent_of_forall_sum_variation_eq_zero
    {n : ℕ} {A B B' : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin n, Continuous (A i))
    (hBcont : ∀ i : Fin n, Continuous (B i))
    (hB'cont : ∀ i : Fin n, Continuous (B' i))
    (hB : ∀ i : Fin n, ∀ x ∈ Set.uIcc a b, HasDerivAt (B i) (B' i x) x)
    (hvar : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, ContDiff ℝ 1 (Φ i)) →
      ∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x) = 0) :
    ∀ i : Fin n,
      (∀ x ∈ Set.Icc a b, A i x - B' i x = 0) ∧ B i a = 0 ∧ B i b = 0 := by
  intro i
  apply eulerLagrange_and_naturalBoundary_of_forall_variation_eq_zero hab
    (hA i) (hBcont i) (hB'cont i) (hB i)
  intro φ hφ
  have h := hvar (singleVariation i φ) (contDiff_one_singleVariation hφ i)
  rwa [integral_sum_singleVariation_eq] at h

/-- `C¹` 関数の微分は連続である。連続性の仮定の供給に用いる。 -/
theorem continuous_deriv_of_contDiff_one {B : ℝ → ℝ}
    (hB : ContDiff ℝ 1 B) : Continuous (deriv B) :=
  hB.continuous_deriv (by simp)

/-- `C¹` 関数は各点で `deriv B` を微分係数として微分可能である。
    微分の仮定の供給に用いる。 -/
theorem hasDerivAt_of_contDiff_one {B : ℝ → ℝ}
    (hB : ContDiff ℝ 1 B) (x : ℝ) : HasDerivAt B (deriv B x) x :=
  (hB.differentiable (by simp) x).hasDerivAt

/-- `B` が `C¹` の場合の Euler–Lagrange 方程式：
    `B'` の連続性と微分の仮定は `deriv B` で供給される。 -/
theorem eulerLagrange_eq_zero_of_contDiff_one {A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : Continuous A) (hB : ContDiff ℝ 1 B)
    (hvar : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      ∫ x in a..b, (A x * φ x + B x * deriv φ x) = 0) :
    ∀ x ∈ Set.Icc a b, A x - deriv B x = 0 :=
  eulerLagrange_eq_zero_of_forall_variation_eq_zero hab hA hB.continuous
    (continuous_deriv_of_contDiff_one hB)
    (fun x _ => hasDerivAt_of_contDiff_one hB x) hvar

/-- `B` が `C¹` の場合の自由端点の停留条件：
    Euler–Lagrange 方程式 `A - (deriv B) = 0` と自然境界条件
    `B a = 0`、`B b = 0` が従う。 -/
theorem eulerLagrange_and_naturalBoundary_of_contDiff_one
    {A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : Continuous A) (hB : ContDiff ℝ 1 B)
    (hvar : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ x in a..b, (A x * φ x + B x * deriv φ x) = 0) :
    (∀ x ∈ Set.Icc a b, A x - deriv B x = 0) ∧ B a = 0 ∧ B b = 0 :=
  eulerLagrange_and_naturalBoundary_of_forall_variation_eq_zero hab hA
    hB.continuous (continuous_deriv_of_contDiff_one hB)
    (fun x _ => hasDerivAt_of_contDiff_one hB x) hvar

/-- 各成分の `B i` が `C¹` の場合の多成分 Euler–Lagrange 方程式。 -/
theorem eulerLagrange_multicomponent_of_contDiff_one
    {n : ℕ} {A B : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin n, Continuous (A i))
    (hB : ∀ i : Fin n, ContDiff ℝ 1 (B i))
    (hvar : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, IsTestFunction a b (Φ i)) →
      ∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x) = 0) :
    ∀ i : Fin n, ∀ x ∈ Set.Icc a b, A i x - deriv (B i) x = 0 :=
  eulerLagrange_multicomponent_of_forall_sum_variation_eq_zero hab hA
    (fun i => (hB i).continuous)
    (fun i => continuous_deriv_of_contDiff_one (hB i))
    (fun i x _ => hasDerivAt_of_contDiff_one (hB i) x) hvar

/-- 各成分の `B i` が `C¹` の場合の多成分の自由端点の停留条件：
    各成分の Euler–Lagrange 方程式と自然境界条件が従う。 -/
theorem eulerLagrange_and_naturalBoundary_multicomponent_of_contDiff_one
    {n : ℕ} {A B : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin n, Continuous (A i))
    (hB : ∀ i : Fin n, ContDiff ℝ 1 (B i))
    (hvar : ∀ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, ContDiff ℝ 1 (Φ i)) →
      ∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x) = 0) :
    ∀ i : Fin n,
      (∀ x ∈ Set.Icc a b, A i x - deriv (B i) x = 0)
        ∧ B i a = 0 ∧ B i b = 0 :=
  eulerLagrange_and_naturalBoundary_multicomponent_of_forall_sum_variation_eq_zero
    hab hA (fun i => (hB i).continuous)
    (fun i => continuous_deriv_of_contDiff_one (hB i))
    (fun i x _ => hasDerivAt_of_contDiff_one (hB i) x) hvar

/-- 偏微分 `P x y z` が `(x, y, z)` について連続で、軌道 `u`、`v` が
    連続なら、軌道に沿った評価 `x ↦ P x (u x) (v x)` は連続である。
    係数 `A`、`B` の連続性の供給に用いる。 -/
theorem continuous_partial_comp {P : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    (hP : Continuous fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
    (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => P x (u x) (v x) :=
  hP.comp (continuous_id.prod_mk (hu.prod_mk hv))

/-- 偏微分の形の Euler–Lagrange 方程式：`A` が `∂₂L` の軌道に沿った
    評価 `P x (u x) (v x)`、`B` が `∂₃L` の評価 `Q x (u x) (v x)` で、
    後者が `x` について `C¹` なら、停留条件から
    `P x (u x) (v x) - (d/dx) Q x (u x) (v x) = 0` が従う。 -/
theorem eulerLagrange_partial_of_contDiff_one
    {P Q : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hP : Continuous fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
    (hu : Continuous u) (hv : Continuous v)
    (hQ : ContDiff ℝ 1 fun x => Q x (u x) (v x))
    (hvar : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      ∫ x in a..b, (P x (u x) (v x) * φ x
        + Q x (u x) (v x) * deriv φ x) = 0) :
    ∀ x ∈ Set.Icc a b,
      P x (u x) (v x) - deriv (fun x => Q x (u x) (v x)) x = 0 :=
  eulerLagrange_eq_zero_of_contDiff_one hab
    (continuous_partial_comp hP hu hv) hQ hvar

/-- 偏微分の形の自由端点の停留条件：Euler–Lagrange 方程式に加えて
    自然境界条件 `Q a (u a) (v a) = 0`、`Q b (u b) (v b) = 0`
    （すなわち両端点で `∂₃L = 0`）が従う。 -/
theorem eulerLagrange_and_naturalBoundary_partial_of_contDiff_one
    {P Q : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hP : Continuous fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2)
    (hu : Continuous u) (hv : Continuous v)
    (hQ : ContDiff ℝ 1 fun x => Q x (u x) (v x))
    (hvar : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ →
      ∫ x in a..b, (P x (u x) (v x) * φ x
        + Q x (u x) (v x) * deriv φ x) = 0) :
    (∀ x ∈ Set.Icc a b,
      P x (u x) (v x) - deriv (fun x => Q x (u x) (v x)) x = 0)
      ∧ Q a (u a) (v a) = 0 ∧ Q b (u b) (v b) = 0 :=
  eulerLagrange_and_naturalBoundary_of_contDiff_one hab
    (continuous_partial_comp hP hu hv) hQ hvar

end CFT.Variational
