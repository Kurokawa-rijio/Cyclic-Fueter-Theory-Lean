import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic

/-!
# 変分法の基本補題と第一変分

区間 `[a, b]` 上の作用積分から Euler–Lagrange 方程式を導くための一般論。

* `eq_zero_of_forall_integral_mul_test_eq_zero`：変分法の基本補題。連続関数
  `f` が、開区間 `(a, b)` の中に台を持つすべての滑らかな試験関数 `φ` に対して
  `∫ f φ = 0` を満たせば、`f` は `(a, b)` 上で消える。端点まで込めた形、
  端点で消える試験関数による形も示す。
* `exists_const_of_forall_integral_mul_test_eq_zero_of_integral_eq_zero`：
  du Bois-Reymond の補題。積分が `0` の試験関数に対して直交する連続関数は定数。
* `integral_firstVariation_eq`：第一変分の部分積分による書き換え
  `∫ (A φ + B φ') = ∫ (A - B') φ + [B φ]_a^b`。
* `hasDerivAt_integral_of_continuous_deriv`：被積分関数の `ε` 微分が
  `(ε, x)` について連続なら、積分と微分は交換できる。
* `hasDerivAt_action`：ラグランジアン `L x y z` が `(y, z)` について
  微分可能で、その微分が変分に沿って連続なら、作用
  `ε ↦ ∫ L x (u x + ε φ x) (v x + ε ψ x) dx` の `ε = 0` での微分は
  `∫ D x (u x) (v x) (φ x, ψ x) dx`（`D` は `(y, z)` についての微分）。
  偏微分の形 `∫ (∂₂L φ + ∂₃L ψ)` への分解も示す。
* `eulerLagrange_eq_zero_of_isLocalExtr_action`：停留条件から
  Euler–Lagrange 方程式 `∂₂L - (d/dx) ∂₃L = 0` を導く組立て。
-/

namespace CFT.Variational

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-- 開区間 `(a, b)` の中に台を持つ滑らかな試験関数。 -/
def IsTestFunction (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Ioo a b

/-- 台が開区間 `(a, b)` の中にある関数はコンパクト台を持つ
    （台の閉包が `[a, b]` の中にあるため）。 -/
theorem hasCompactSupport_of_support_subset_Ioo {a b : ℝ} {φ : ℝ → ℝ}
    (h : Function.support φ ⊆ Set.Ioo a b) : HasCompactSupport φ := by
  show IsCompact (closure (Function.support φ))
  apply isCompact_Icc.of_isClosed_subset isClosed_closure
  exact (closure_mono h).trans
    (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc)

/-- 試験関数は左端点で消える。 -/
theorem IsTestFunction.apply_left_eq_zero {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTestFunction a b φ) : φ a = 0 := by
  by_contra hne
  have ha : a ∈ Set.Ioo a b := hφ.2.2 (Function.mem_support.mpr hne)
  exact lt_irrefl a ha.1

/-- 試験関数は右端点で消える。 -/
theorem IsTestFunction.apply_right_eq_zero {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTestFunction a b φ) : φ b = 0 := by
  by_contra hne
  have hb : b ∈ Set.Ioo a b := hφ.2.2 (Function.mem_support.mpr hne)
  exact lt_irrefl b hb.2

/-- **変分法の基本補題**：連続関数 `f` がすべての試験関数と直交すれば、
    `f` は開区間 `(a, b)` 上で消える。

    証明は通常のバンプ関数による議論：`f x₀ > 0` なら連続性により
    `x₀` の近傍で `f > 0` であり、その近傍の中に台を持つ非負のバンプ
    （`ContDiffBump`）との積分は正になる。`f x₀ < 0` の場合は `-f` に帰着する。 -/
theorem eq_zero_of_forall_integral_mul_test_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (h : ∀ φ : ℝ → ℝ, IsTestFunction a b φ → ∫ x in a..b, f x * φ x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) : f x₀ = 0 := by
  have key : ∀ g : ℝ → ℝ, Continuous g →
      (∀ φ : ℝ → ℝ, IsTestFunction a b φ → ∫ x in a..b, g x * φ x = 0) →
      0 < g x₀ → False := by
    intro g hg hgint hgpos
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hg.continuousAt
      (g x₀ / 2) (half_pos hgpos)
    set r := min δ (min (x₀ - a) (b - x₀)) with hr_def
    have hr : 0 < r := lt_min hδ (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
    have hrδ : r ≤ δ := min_le_left _ _
    have hra : r ≤ x₀ - a := (min_le_right _ _).trans (min_le_left _ _)
    have hrb : r ≤ b - x₀ := (min_le_right _ _).trans (min_le_right _ _)
    let ψ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hψtest : IsTestFunction a b ψ := by
      refine ⟨ψ.contDiff, ψ.hasCompactSupport, ?_⟩
      rw [ψ.support_eq]
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy' := abs_lt.mp (hy.trans_le (by exact le_of_eq rfl))
      constructor <;> linarith [hy'.1, hy'.2]
    have hpos : 0 < ∫ x in a..b, g x * ψ x := by
      apply intervalIntegral.integral_pos (hx₀.1.trans hx₀.2)
        (hg.mul ψ.continuous).continuousOn
      · intro y _
        by_cases hyb : y ∈ Metric.ball x₀ r
        · have hdist : dist y x₀ < δ := (Metric.mem_ball.mp hyb).trans_le hrδ
          have hgy : 0 < g y := by
            have hlt := hδ' hdist
            rw [Real.dist_eq] at hlt
            have := (abs_lt.mp hlt).1
            linarith
          exact mul_nonneg hgy.le ψ.nonneg
        · have hψy : ψ y = 0 := by
            by_contra hne
            exact hyb (ψ.support_eq ▸ Function.mem_support.mpr hne)
          simp [hψy]
      · refine ⟨x₀, Set.Ioo_subset_Icc_self hx₀, ?_⟩
        have hψx₀ : ψ x₀ = 1 :=
          ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
        rw [hψx₀, mul_one]
        exact hgpos
    exact ne_of_gt hpos (hgint ψ hψtest)
  rcases lt_trichotomy (f x₀) 0 with hneg | heq | hpos
  · exfalso
    apply key (fun x => -f x) hf.neg _ (by simpa using hneg)
    intro φ hφ
    have := h φ hφ
    rw [← neg_eq_zero, ← intervalIntegral.integral_neg]
    convert this using 1
    apply intervalIntegral.integral_congr
    intro x _
    ring
  · exact heq
  · exact absurd (key f hf h hpos) (not_false)

/-- 基本補題の閉区間版：`a < b` なら連続性により端点でも消える。 -/
theorem eq_zero_on_Icc_of_forall_integral_mul_test_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f)
    (h : ∀ φ : ℝ → ℝ, IsTestFunction a b φ → ∫ x in a..b, f x * φ x = 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 := by
  have hclosed : IsClosed {x : ℝ | f x = 0} := isClosed_eq hf continuous_const
  have hsub : closure (Set.Ioo a b) ⊆ {x : ℝ | f x = 0} :=
    closure_minimal
      (fun x hx => eq_zero_of_forall_integral_mul_test_eq_zero hf h hx) hclosed
  rw [closure_Ioo hab.ne] at hsub
  exact fun x hx => hsub hx

/-- 基本補題の変形：試験関数の台の条件を、滑らかさと端点での消滅だけに
    弱めても結論は同じ（バンプ関数はこの弱い条件も満たすため）。 -/
theorem eq_zero_of_forall_integral_mul_eq_zero_of_contDiff {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ a = 0 → φ b = 0 →
      ∫ x in a..b, f x * φ x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) : f x₀ = 0 :=
  eq_zero_of_forall_integral_mul_test_eq_zero hf
    (fun φ hφ => h φ hφ.1 hφ.apply_left_eq_zero hφ.apply_right_eq_zero) hx₀

/-- **du Bois-Reymond の補題**：連続関数 `f` が、積分が `0` のすべての
    試験関数と直交すれば、`f` は `(a, b)` 上で定数である。

    証明：積分が正の固定したバンプ `η` を取り、`c = ∫ f η / ∫ η` と置く。
    任意の試験関数 `ψ` に対して `ψ - (∫ ψ / ∫ η) η` は積分 `0` の試験関数
    なので、`∫ (f - c) ψ = 0` が従い、基本補題が適用できる。 -/
theorem exists_const_of_forall_integral_mul_test_eq_zero_of_integral_eq_zero
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (h : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      ∫ x in a..b, φ x = 0 → ∫ x in a..b, f x * φ x = 0) :
    ∃ c : ℝ, ∀ x ∈ Set.Ioo a b, f x = c := by
  set m := (a + b) / 2 with hm_def
  set r := (b - a) / 4 with hr_def
  have hr : 0 < r := by simp only [hr_def]; linarith
  let ψb : ContDiffBump m := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set η : ℝ → ℝ := (ψb : ℝ → ℝ) with hη_def
  have hηtest : IsTestFunction a b η := by
    refine ⟨ψb.contDiff, ψb.hasCompactSupport, ?_⟩
    rw [ψb.support_eq]
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' := abs_lt.mp hy
    constructor <;> simp only [hm_def, hr_def] at hy' ⊢ <;> linarith [hy'.1, hy'.2]
  have hηcont : Continuous η := ψb.continuous
  have hηint_pos : 0 < ∫ x in a..b, η x := by
    apply intervalIntegral.integral_pos hab hηcont.continuousOn
    · intro y _
      exact ψb.nonneg
    · refine ⟨m, ⟨by linarith, by linarith⟩, ?_⟩
      have : η m = 1 :=
        ψb.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
      rw [this]
      norm_num
  have hηint_ne : (∫ x in a..b, η x) ≠ 0 := ne_of_gt hηint_pos
  set c := (∫ x in a..b, f x * η x) / (∫ x in a..b, η x) with hc_def
  refine ⟨c, fun x hx => ?_⟩
  have hmain : ∀ ψ : ℝ → ℝ, IsTestFunction a b ψ →
      ∫ x in a..b, (f x - c) * ψ x = 0 := by
    intro ψ hψ
    have hψcont : Continuous ψ := hψ.1.continuous
    set k := (∫ x in a..b, ψ x) / (∫ x in a..b, η x) with hk_def
    set φ : ℝ → ℝ := fun x => ψ x - k * η x with hφ_def
    have hφtest : IsTestFunction a b φ := by
      refine ⟨hψ.1.sub (contDiff_const.mul ψb.contDiff), ?_, ?_⟩
      · apply hasCompactSupport_of_support_subset_Ioo
        intro y hy
        by_cases hψy : ψ y = 0
        · by_cases hηy : η y = 0
          · exfalso
            exact hy (by simp [hφ_def, hψy, hηy])
          · exact hηtest.2.2 (Function.mem_support.mpr hηy)
        · exact hψ.2.2 (Function.mem_support.mpr hψy)
      · intro y hy
        by_cases hψy : ψ y = 0
        · by_cases hηy : η y = 0
          · exfalso
            exact hy (by simp [hφ_def, hψy, hηy])
          · exact hηtest.2.2 (Function.mem_support.mpr hηy)
        · exact hψ.2.2 (Function.mem_support.mpr hψy)
    have hφint : ∫ x in a..b, φ x = 0 := by
      rw [intervalIntegral.integral_sub (hψcont.intervalIntegrable a b)
        ((continuous_const.mul hηcont).intervalIntegrable a b),
        intervalIntegral.integral_const_mul]
      simp [hk_def, div_mul_cancel₀ _ hηint_ne]
    have hfφ := h φ hφtest hφint
    have hexpand : ∫ x in a..b, f x * φ x
        = (∫ x in a..b, f x * ψ x) - k * ∫ x in a..b, f x * η x := by
      rw [← intervalIntegral.integral_const_mul (μ := volume),
        ← intervalIntegral.integral_sub (μ := volume)
          ((hf.mul hψcont).intervalIntegrable a b)
          ((continuous_const.mul (hf.mul hηcont)).intervalIntegrable a b)]
      apply intervalIntegral.integral_congr
      intro x _
      simp [hφ_def]
      ring
    rw [hexpand] at hfφ
    have hψeq : ∫ x in a..b, f x * ψ x = k * ∫ x in a..b, f x * η x :=
      sub_eq_zero.mp hfφ
    have hexpand2 : ∫ x in a..b, (f x - c) * ψ x
        = (∫ x in a..b, f x * ψ x) - c * ∫ x in a..b, ψ x := by
      rw [← intervalIntegral.integral_const_mul (μ := volume),
        ← intervalIntegral.integral_sub (μ := volume)
          ((hf.mul hψcont).intervalIntegrable a b)
          ((continuous_const.mul hψcont).intervalIntegrable a b)]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    rw [hexpand2, hψeq]
    have : k * ∫ x in a..b, f x * η x = c * ∫ x in a..b, ψ x := by
      rw [hk_def, hc_def]
      field_simp
      ring
    rw [this, sub_self]
  have := eq_zero_of_forall_integral_mul_test_eq_zero
    (f := fun x => f x - c) (hf.sub continuous_const) hmain hx
  exact sub_eq_zero.mp this

/-- 第一変分の部分積分による書き換え：
    `∫ (A φ + B φ') = ∫ (A - B') φ + [B φ]_a^b`。
    `B'` は `B` の微分（各点で `HasDerivAt B (B' x) x`）である。 -/
theorem integral_firstVariation_eq {A B B' φ : ℝ → ℝ} {a b : ℝ}
    (hB : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x)
    (hφ : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (deriv φ x) x)
    (hB' : IntervalIntegrable B' volume a b)
    (hφ' : IntervalIntegrable (deriv φ) volume a b)
    (hAφ : IntervalIntegrable (fun x => A x * φ x) volume a b)
    (hB'φ : IntervalIntegrable (fun x => B' x * φ x) volume a b)
    (hBφ' : IntervalIntegrable (fun x => B x * deriv φ x) volume a b) :
    ∫ x in a..b, (A x * φ x + B x * deriv φ x)
      = (∫ x in a..b, (A x - B' x) * φ x) + (B b * φ b - B a * φ a) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hB hφ hB' hφ'
  have hsplit : ∫ x in a..b, (A x - B' x) * φ x
      = (∫ x in a..b, A x * φ x) - ∫ x in a..b, B' x * φ x := by
    rw [← intervalIntegral.integral_sub hAφ hB'φ]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [intervalIntegral.integral_add hAφ hBφ', hsplit, hibp]
  ring

/-- 端点で消える変分に対する第一変分：境界項は落ちる。 -/
theorem integral_firstVariation_eq_of_apply_eq_zero {A B B' φ : ℝ → ℝ} {a b : ℝ}
    (hB : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x)
    (hφ : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (deriv φ x) x)
    (hB' : IntervalIntegrable B' volume a b)
    (hφ' : IntervalIntegrable (deriv φ) volume a b)
    (hAφ : IntervalIntegrable (fun x => A x * φ x) volume a b)
    (hB'φ : IntervalIntegrable (fun x => B' x * φ x) volume a b)
    (hBφ' : IntervalIntegrable (fun x => B x * deriv φ x) volume a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ x in a..b, (A x * φ x + B x * deriv φ x)
      = ∫ x in a..b, (A x - B' x) * φ x := by
  rw [integral_firstVariation_eq hB hφ hB' hφ' hAφ hB'φ hBφ', hφa, hφb]
  simp

/-- 積分号下の微分（連続微分の形）：被積分関数 `F ε x` の `ε` 微分が
    `G ε x` で、`G` が `(ε, x)` について連続、`F ε` が各 `ε` で `x` について
    連続なら、`ε ↦ ∫ F ε x dx` は `ε = 0` で微分可能で、微分は
    `∫ G 0 x dx` である。支配関数はコンパクト集合
    `[-1, 1] × [a, b]` 上の `G` の有界性から得る。 -/
theorem hasDerivAt_integral_of_continuous_deriv {F G : ℝ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hFcont : ∀ ε : ℝ, Continuous fun x => F ε x)
    (hGcont : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (hderiv : ∀ ε x : ℝ, HasDerivAt (fun ε => F ε x) (G ε x) ε) :
    HasDerivAt (fun ε => ∫ x in a..b, F ε x) (∫ x in a..b, G 0 x) 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    isCompact_Icc).exists_bound_of_continuousOn hGcont.continuousOn
  have hG0cont : Continuous fun x => G 0 x :=
    hGcont.comp (continuous_const.prod_mk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (ε := 1) (bound := fun _ => C) one_pos
    (Filter.Eventually.of_forall fun ε => (hFcont ε).aestronglyMeasurable)
    ((hFcont 0).intervalIntegrable a b)
    hG0cont.aestronglyMeasurable
    (by
      filter_upwards with x hx ε hε
      refine hC (ε, x) ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
        exact ⟨by linarith [(abs_lt.mp hε).1], by linarith [(abs_lt.mp hε).2]⟩
      · rw [Set.uIoc_of_le hab] at hx
        exact Set.Ioc_subset_Icc_self hx)
    intervalIntegrable_const
    (by filter_upwards with x _ ε _; exact hderiv ε x)).2

/-- ラグランジアンの第一変分：`L x y z` の `(y, z)` についての微分を
    `D x y z` とし、変分に沿った被積分関数とその微分が連続であるとする。
    このとき作用 `ε ↦ ∫ L x (u x + ε φ x) (v x + ε ψ x) dx` の
    `ε = 0` での微分は `∫ D x (u x) (v x) (φ x, ψ x) dx` である。 -/
theorem hasDerivAt_action {L : ℝ → ℝ → ℝ → ℝ} {u v φ ψ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hFcont : ∀ ε : ℝ,
      Continuous fun x => L x (u x + ε * φ x) (v x + ε * ψ x))
    (hGcont : Continuous fun p : ℝ × ℝ =>
      D p.2 (u p.2 + p.1 * φ p.2) (v p.2 + p.1 * ψ p.2) (φ p.2, ψ p.2))
    (hD : ∀ ε x : ℝ, HasFDerivAt (fun p : ℝ × ℝ => L x p.1 p.2)
      (D x (u x + ε * φ x) (v x + ε * ψ x))
      (u x + ε * φ x, v x + ε * ψ x)) :
    HasDerivAt (fun ε => ∫ x in a..b, L x (u x + ε * φ x) (v x + ε * ψ x))
      (∫ x in a..b, D x (u x) (v x) (φ x, ψ x)) 0 := by
  have h := hasDerivAt_integral_of_continuous_deriv hab hFcont hGcont
    (F := fun ε x => L x (u x + ε * φ x) (v x + ε * ψ x))
    (G := fun ε x =>
      D x (u x + ε * φ x) (v x + ε * ψ x) (φ x, ψ x))
    (by
      intro ε x
      have hinner : HasDerivAt
          (fun ε : ℝ => (u x + ε * φ x, v x + ε * ψ x)) (φ x, ψ x) ε := by
        have h1 : HasDerivAt (fun ε : ℝ => u x + ε * φ x) (φ x) ε := by
          simpa using ((hasDerivAt_id ε).mul_const (φ x)).const_add (u x)
        have h2 : HasDerivAt (fun ε : ℝ => v x + ε * ψ x) (ψ x) ε := by
          simpa using ((hasDerivAt_id ε).mul_const (ψ x)).const_add (v x)
        exact h1.prod h2
      have hcomp := (hD ε x).comp_hasDerivAt ε hinner
      simpa [Function.comp_def] using hcomp)
  simpa using h

/-- 第一変分の偏微分の形：`D x (u x) (v x) (1, 0)` が `∂₂L`、
    `D x (u x) (v x) (0, 1)` が `∂₃L` に対応し、微分は
    `∫ (∂₂L φ + ∂₃L ψ) dx` と書ける。 -/
theorem hasDerivAt_action_partial {L : ℝ → ℝ → ℝ → ℝ} {u v φ ψ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hFcont : ∀ ε : ℝ,
      Continuous fun x => L x (u x + ε * φ x) (v x + ε * ψ x))
    (hGcont : Continuous fun p : ℝ × ℝ =>
      D p.2 (u p.2 + p.1 * φ p.2) (v p.2 + p.1 * ψ p.2) (φ p.2, ψ p.2))
    (hD : ∀ ε x : ℝ, HasFDerivAt (fun p : ℝ × ℝ => L x p.1 p.2)
      (D x (u x + ε * φ x) (v x + ε * ψ x))
      (u x + ε * φ x, v x + ε * ψ x)) :
    HasDerivAt (fun ε => ∫ x in a..b, L x (u x + ε * φ x) (v x + ε * ψ x))
      (∫ x in a..b, ((D x (u x) (v x) (1, 0)) * φ x
        + (D x (u x) (v x) (0, 1)) * ψ x)) 0 := by
  have h := hasDerivAt_action hab hFcont hGcont hD
  convert h using 1
  apply intervalIntegral.integral_congr
  intro x _
  have hdecomp : (φ x, ψ x) = φ x • (1, 0) + ψ x • (0, 1) := by
    ext <;> simp
  have hsplit : D x (u x) (v x) (φ x, ψ x)
      = (D x (u x) (v x) (1, 0)) * φ x + (D x (u x) (v x) (0, 1)) * ψ x := by
    simp only [hdecomp, map_add, _root_.map_smul, smul_eq_mul]
    ring
  exact hsplit.symm

/-- 第一変分がすべての試験関数に対して消えれば、Euler–Lagrange 式
    `A - B'` は閉区間上で消える。ここで `A` は `∂₂L`、`B` は `∂₃L` を
    軌道に沿って評価したもの、`B'` はその微分である。 -/
theorem eulerLagrange_eq_zero_of_forall_variation_eq_zero
    {A B B' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : Continuous A) (hBcont : Continuous B) (hB'cont : Continuous B')
    (hB : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x)
    (hvar : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      ∫ x in a..b, (A x * φ x + B x * deriv φ x) = 0) :
    ∀ x ∈ Set.Icc a b, A x - B' x = 0 := by
  apply eq_zero_on_Icc_of_forall_integral_mul_test_eq_zero hab
    (hA.sub hB'cont)
  intro φ hφ
  have hφcont : Continuous φ := hφ.1.continuous
  have hφderiv_cont : Continuous (deriv φ) :=
    hφ.1.continuous_deriv (by simp)
  have hφderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (deriv φ x) x :=
    fun x _ => (hφ.1.differentiable (by simp) x).hasDerivAt
  rw [← hvar φ hφ]
  exact (integral_firstVariation_eq_of_apply_eq_zero hB hφderiv
    (hB'cont.intervalIntegrable a b) (hφderiv_cont.intervalIntegrable a b)
    ((hA.mul hφcont).intervalIntegrable a b)
    ((hB'cont.mul hφcont).intervalIntegrable a b)
    ((hBcont.mul hφderiv_cont).intervalIntegrable a b)
    hφ.apply_left_eq_zero hφ.apply_right_eq_zero).symm

/-- 停留条件から Euler–Lagrange 方程式へ：作用がすべての試験関数方向に
    停留（`ε = 0` が局所極値）なら、`∂₂L - (d/dx) ∂₃L = 0` が
    閉区間上で成り立つ。`v` は通常 `deriv u` であり、その場合
    `ψ = deriv φ` として第一変分が適用される。 -/
theorem eulerLagrange_eq_zero_of_isLocalExtr_action
    {L : ℝ → ℝ → ℝ → ℝ} {u v : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {B' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFcont : ∀ φ : ℝ → ℝ, IsTestFunction a b φ → ∀ ε : ℝ,
      Continuous fun x => L x (u x + ε * φ x) (v x + ε * deriv φ x))
    (hGcont : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      Continuous fun p : ℝ × ℝ =>
        D p.2 (u p.2 + p.1 * φ p.2) (v p.2 + p.1 * deriv φ p.2)
          (φ p.2, deriv φ p.2))
    (hD : ∀ φ : ℝ → ℝ, IsTestFunction a b φ → ∀ ε x : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => L x p.1 p.2)
        (D x (u x + ε * φ x) (v x + ε * deriv φ x))
        (u x + ε * φ x, v x + ε * deriv φ x))
    (hA : Continuous fun x => D x (u x) (v x) (1, 0))
    (hBcont : Continuous fun x => D x (u x) (v x) (0, 1))
    (hB'cont : Continuous B')
    (hB : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => D x (u x) (v x) (0, 1)) (B' x) x)
    (hstat : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      IsLocalExtr (fun ε => ∫ x in a..b,
        L x (u x + ε * φ x) (v x + ε * deriv φ x)) 0) :
    ∀ x ∈ Set.Icc a b, D x (u x) (v x) (1, 0) - B' x = 0 := by
  apply eulerLagrange_eq_zero_of_forall_variation_eq_zero hab hA hBcont
    hB'cont hB
  intro φ hφ
  have hfirst := hasDerivAt_action_partial hab.le (hFcont φ hφ)
    (hGcont φ hφ) (hD φ hφ)
  exact (hstat φ hφ).hasDerivAt_eq_zero hfirst

end CFT.Variational
