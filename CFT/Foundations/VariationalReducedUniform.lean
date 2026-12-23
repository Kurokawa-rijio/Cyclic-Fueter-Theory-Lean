import CFT.Foundations.VariationalMulticomponent

/-!
# 変分の豊富さの実関数での実現と、一様場の方程式の変分法による導出

区間上の実関数に対する変分問題について、次を証明する。

* 試験関数の豊富さ：開区間の任意の内点 `x₀` と任意の半径 `ε > 0`
  に対して、`x₀` で値 `1` を取り、`0 ≤ φ ≤ 1` で、台が
  `(a, b) ∩ B(x₀, ε)` の中にある滑らかな試験関数が存在する
  （`exists_isTestFunction_eq_one_support_subset_ball`）。
  したがって有限成分の変分族は、内点で任意に指定した値を
  同時に実現でき（`exists_test_family_apply_eq`）、一成分だけを
  指定して他成分を零にすることもできる
  （`exists_test_family_single_apply_eq`）。試験関数は和と
  定数倍で閉じている。
* 第一変分と Euler–Lagrange 係数の同値：連続な係数
  `E i`（`i : Fin n`）について、第一変分
  `∫ ∑ i, E i x * Φ i x` がすべての試験関数族 `Φ` に対して
  消えることと、すべての `E i` が閉区間上で消えることは同値である
  （`forall_sum_integral_eq_zero_iff_el_eq_zero`）。五成分の場合を
  五つの係数の連言の形で述べる
  （`five_el_eq_zero_iff_forall_sum_integral_eq_zero`）。
  係数が `A i` と `B i` の形（第一変分が
  `∫ ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x)`）の場合も、
  停留条件から五つの Euler–Lagrange 方程式
  `A i - deriv (B i) = 0` が従う
  （`five_el_eq_zero_of_forall_sum_variation`、
  `five_el_eq_zero_of_isLocalExtr`）。
* 二次型ラグランジアン `L(y, z) = z²/2 - V(y)` の一般論：
  作用がすべての試験関数方向に停留なら
  `deriv (deriv f) = -W ∘ f`（`W = V'`）が成り立つ
  （`second_deriv_eq_neg_of_isLocalExtr_quadraticAction`）。
  第一変分の公式は仮定ではなく、積分号下の微分で証明する。
* 一様場への特殊化：ポテンシャル `V(f) = (1 - f²)²/2` に対して
  停留条件から `f'' = 2f(1 - f²)` が従い
  （`uniform_second_deriv_eq_of_isLocalExtr`）、
  ポテンシャル `V(Ω) = Ω²/2` に対して停留条件から
  `Ω'' = -Ω` が従う（`omega_second_deriv_eq_of_isLocalExtr`）。
  両者を合わせ、エネルギー `f'² + (1 - f²)²` と `Ω'² + Ω²` の
  保存も含めて述べる（`uniform_ym_omega_assembly`）。
* トレース型の方程式：共形因子 `Ω` についての公式と
  Einstein 方程式のトレース `-R = κ * T`、および物質の
  トレースの消滅 `T = 0` から `Ω'' = -Ω` が従う
  （`omega_second_deriv_eq_neg_of_trace`）。一様場 `f` は
  トレース `T` を通してのみ現れるため、`T` が場によらず
  消えれば `Ω` の方程式は `f` によらない
  （`omega_second_deriv_eq_neg_independent_of_uniform_field`）。

ここで証明しないこと：縮約したラグランジアンが四次元の作用の
角度積分であることの同定、物質のトレースが消えることの
Yang–Mills 場からの導出、および一様 ansatz への縮約そのものは、
仮定として型に明示する範囲に留める。上の変分問題は区間上の
実関数（一変数の切片）に対するものである。
-/

namespace CFT.Variational

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-- 試験関数の定数倍は試験関数である。 -/
theorem IsTestFunction.const_mul {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsTestFunction a b φ) (c : ℝ) :
    IsTestFunction a b (fun x => c * φ x) := by
  have hsupp : Function.support (fun x => c * φ x) ⊆ Set.Ioo a b := by
    intro y hy
    apply hφ.2.2
    exact Function.mem_support.mpr
      (fun h => (Function.mem_support.mp hy) (by simp [h]))
  exact ⟨contDiff_const.mul hφ.1,
    hasCompactSupport_of_support_subset_Ioo hsupp, hsupp⟩

/-- 試験関数の和は試験関数である。 -/
theorem IsTestFunction.add {a b : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsTestFunction a b φ) (hψ : IsTestFunction a b ψ) :
    IsTestFunction a b (fun x => φ x + ψ x) := by
  have hsupp : Function.support (fun x => φ x + ψ x) ⊆ Set.Ioo a b := by
    intro y hy
    by_cases hφy : φ y = 0
    · apply hψ.2.2
      exact Function.mem_support.mpr
        (fun h => (Function.mem_support.mp hy) (by simp [hφy, h]))
    · exact hφ.2.2 (Function.mem_support.mpr hφy)
  exact ⟨hφ.1.add hψ.1,
    hasCompactSupport_of_support_subset_Ioo hsupp, hsupp⟩

/-- **変分の豊富さ（実関数での実現）**：開区間 `(a, b)` の内点 `x₀`
    と任意の `ε > 0` に対して、`x₀` で値 `1` を取り、`0 ≤ φ ≤ 1` で、
    台が `(a, b)` の中かつ半径 `ε` の球の中にある滑らかな試験関数が
    存在する。台はいくらでも小さくできる。 -/
theorem exists_isTestFunction_eq_one_support_subset_ball
    {a b x₀ ε : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b) (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, IsTestFunction a b φ ∧ φ x₀ = 1 ∧
      (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      Function.support φ ⊆ Metric.ball x₀ ε := by
  set r := min ε (min (x₀ - a) (b - x₀)) with hr_def
  have hr : 0 < r :=
    lt_min hε (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
  have hrε : r ≤ ε := min_le_left _ _
  have hra : r ≤ x₀ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ b - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  let ψ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨ψ, ⟨ψ.contDiff, ψ.hasCompactSupport, ?_⟩, ?_,
    fun x => ⟨ψ.nonneg, ψ.le_one⟩, ?_⟩
  · rw [ψ.support_eq]
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' := abs_lt.mp hy
    constructor <;> linarith [hy'.1, hy'.2]
  · exact ψ.one_of_mem_closedBall
      (Metric.mem_closedBall_self (half_pos hr).le)
  · rw [ψ.support_eq]
    exact Metric.ball_subset_ball hrε

/-- 有限成分の変分族は、内点で任意に指定した値を同時に実現できる。
    各成分は台の小さい試験関数の定数倍である。 -/
theorem exists_test_family_apply_eq {n : ℕ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (u : Fin n → ℝ) :
    ∃ Φ : Fin n → ℝ → ℝ,
      (∀ i : Fin n, IsTestFunction a b (Φ i)) ∧
        ∀ i : Fin n, Φ i x₀ = u i := by
  obtain ⟨φ, hφ, hφx₀, -, -⟩ :=
    exists_isTestFunction_eq_one_support_subset_ball hx₀ one_pos
  exact ⟨fun i x => u i * φ x, fun i => hφ.const_mul (u i),
    fun i => by simp [hφx₀]⟩

/-- 一成分だけを指定した値を取り、他成分は恒等的に零である
    変分族が存在する。成分ごとの独立な変分が実関数で実現できる
    ことを表す。 -/
theorem exists_test_family_single_apply_eq {n : ℕ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (i : Fin n) (u : ℝ) :
    ∃ Φ : Fin n → ℝ → ℝ,
      (∀ j : Fin n, IsTestFunction a b (Φ j)) ∧ Φ i x₀ = u ∧
        ∀ j : Fin n, j ≠ i → ∀ x : ℝ, Φ j x = 0 := by
  obtain ⟨φ, hφ, hφx₀, -, -⟩ :=
    exists_isTestFunction_eq_one_support_subset_ball hx₀ one_pos
  refine ⟨singleVariation i (fun x => u * φ x),
    isTestFunction_singleVariation (hφ.const_mul u) i, ?_, ?_⟩
  · rw [singleVariation_self]
    simp [hφx₀]
  · intro j hj x
    simp [singleVariation_of_ne hj]

/-- **第一変分の消滅と Euler–Lagrange 係数の消滅の同値**
    （有限成分、区間上の実関数）：連続な係数 `E i` について、
    第一変分 `∫ ∑ i, E i x * Φ i x` がすべての試験関数族に対して
    消えることと、すべての係数が閉区間上で消えることは同値である。
    順方向は一成分だけを変分する埋め込みと変分法の基本補題による。 -/
theorem forall_sum_integral_eq_zero_iff_el_eq_zero
    {n : ℕ} {E : Fin n → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hE : ∀ i : Fin n, Continuous (E i)) :
    (∀ Φ : Fin n → ℝ → ℝ,
        (∀ i : Fin n, IsTestFunction a b (Φ i)) →
        ∫ x in a..b, ∑ i, E i x * Φ i x = 0) ↔
      ∀ i : Fin n, ∀ x ∈ Set.Icc a b, E i x = 0 := by
  constructor
  · intro hvar i
    apply eq_zero_on_Icc_of_forall_integral_mul_test_eq_zero hab (hE i)
    intro φ hφ
    have h := hvar (singleVariation i φ)
      (isTestFunction_singleVariation hφ i)
    have hsingle := integral_sum_singleVariation_eq
      (A := E) (B := fun _ _ => 0) (a := a) (b := b) i φ
    simp only [zero_mul, add_zero] at hsingle
    rw [hsingle] at h
    exact h
  · intro hE0 Φ _
    have hzero : (∫ x in a..b, ∑ i, E i x * Φ i x)
        = ∫ _x in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      exact Finset.sum_eq_zero
        (fun i _ => by rw [hE0 i x hx]; simp)
    rw [hzero]
    simp

/-- 五成分の場合：第一変分がすべての試験関数族に対して消えることと、
    五つの Euler–Lagrange 係数がすべて閉区間上で消えることは同値である。 -/
theorem five_el_eq_zero_iff_forall_sum_integral_eq_zero
    {E : Fin 5 → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hE : ∀ i : Fin 5, Continuous (E i)) :
    (∀ Φ : Fin 5 → ℝ → ℝ,
        (∀ i : Fin 5, IsTestFunction a b (Φ i)) →
        ∫ x in a..b, ∑ i, E i x * Φ i x = 0) ↔
      ∀ x ∈ Set.Icc a b,
        E 0 x = 0 ∧ E 1 x = 0 ∧ E 2 x = 0 ∧ E 3 x = 0 ∧ E 4 x = 0 := by
  rw [forall_sum_integral_eq_zero_iff_el_eq_zero hab hE]
  constructor
  · intro h x hx
    exact ⟨h 0 x hx, h 1 x hx, h 2 x hx, h 3 x hx, h 4 x hx⟩
  · intro h i x hx
    fin_cases i
    · exact (h x hx).1
    · exact (h x hx).2.1
    · exact (h x hx).2.2.1
    · exact (h x hx).2.2.2.1
    · exact (h x hx).2.2.2.2

/-- 五成分の第一変分（`A i` と `B i` の形）がすべての試験関数族に
    対して消えれば、五つの Euler–Lagrange 方程式
    `A i - deriv (B i) = 0` が閉区間上で成り立つ。 -/
theorem five_el_eq_zero_of_forall_sum_variation
    {A B : Fin 5 → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin 5, Continuous (A i))
    (hB : ∀ i : Fin 5, ContDiff ℝ 1 (B i))
    (hvar : ∀ Φ : Fin 5 → ℝ → ℝ,
      (∀ i : Fin 5, IsTestFunction a b (Φ i)) →
      ∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x) = 0) :
    ∀ x ∈ Set.Icc a b,
      (A 0 x - deriv (B 0) x = 0) ∧ (A 1 x - deriv (B 1) x = 0) ∧
        (A 2 x - deriv (B 2) x = 0) ∧ (A 3 x - deriv (B 3) x = 0) ∧
        (A 4 x - deriv (B 4) x = 0) := by
  have h := eulerLagrange_multicomponent_of_contDiff_one hab hA hB hvar
  intro x hx
  exact ⟨h 0 x hx, h 1 x hx, h 2 x hx, h 3 x hx, h 4 x hx⟩

/-- 五成分の作用がすべての試験関数族の方向に停留し、その微分が
    和の第一変分で与えられる（この公式は仮定として明示する）なら、
    五つの Euler–Lagrange 方程式が閉区間上で成り立つ。 -/
theorem five_el_eq_zero_of_isLocalExtr
    {A B : Fin 5 → ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hA : ∀ i : Fin 5, Continuous (A i))
    (hBcont : ∀ i : Fin 5, Continuous (B i))
    (hB'cont : ∀ i : Fin 5, Continuous (deriv (B i)))
    (hB : ∀ i : Fin 5, ∀ x ∈ Set.uIcc a b,
      HasDerivAt (B i) (deriv (B i) x) x)
    {S : (Fin 5 → ℝ → ℝ) → ℝ → ℝ}
    (hderiv : ∀ Φ : Fin 5 → ℝ → ℝ,
      (∀ i : Fin 5, IsTestFunction a b (Φ i)) →
      HasDerivAt (S Φ)
        (∫ x in a..b, ∑ i, (A i x * Φ i x + B i x * deriv (Φ i) x)) 0)
    (hstat : ∀ Φ : Fin 5 → ℝ → ℝ,
      (∀ i : Fin 5, IsTestFunction a b (Φ i)) → IsLocalExtr (S Φ) 0) :
    ∀ x ∈ Set.Icc a b,
      (A 0 x - deriv (B 0) x = 0) ∧ (A 1 x - deriv (B 1) x = 0) ∧
        (A 2 x - deriv (B 2) x = 0) ∧ (A 3 x - deriv (B 3) x = 0) ∧
        (A 4 x - deriv (B 4) x = 0) := by
  have h := eulerLagrange_multicomponent_of_isLocalExtr hab hA hBcont
    hB'cont hB hderiv hstat
  intro x hx
  exact ⟨h 0 x hx, h 1 x hx, h 2 x hx, h 3 x hx, h 4 x hx⟩

/-- 二次型ラグランジアン `L(y, z) = z²/2 - V(y)`。
    `y` は場、`z` はその微分に対応する。 -/
noncomputable def quadraticLagrangian (V : ℝ → ℝ) (y z : ℝ) : ℝ :=
  z ^ 2 / 2 - V y

/-- 二次型ラグランジアンの作用：場 `f` を試験関数 `φ` の方向に
    `ε` だけ変分した作用。 -/
noncomputable def quadraticAction (V : ℝ → ℝ) (f φ : ℝ → ℝ) (a b ε : ℝ) : ℝ :=
  ∫ x in a..b,
    quadraticLagrangian V (f x + ε * φ x) (deriv f x + ε * deriv φ x)

/-- 二次型ラグランジアンの第一変分：作用の `ε = 0` での微分は
    `∫ (-W(f x) * φ x + f' x * φ' x) dx`（`W = V'`）である。
    積分号下の微分により証明する。 -/
theorem hasDerivAt_quadraticAction
    {V W f φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hf' : Continuous (deriv f))
    (hV : ∀ y : ℝ, HasDerivAt V (W y) y) (hW : Continuous W)
    (hφ : IsTestFunction a b φ) :
    HasDerivAt (quadraticAction V f φ a b)
      (∫ x in a..b, (-W (f x) * φ x + deriv f x * deriv φ x)) 0 := by
  have hφcont : Continuous φ := hφ.1.continuous
  have hφ'cont : Continuous (deriv φ) :=
    hφ.1.continuous_deriv (by simp)
  have hVcont : Continuous V :=
    continuous_iff_continuousAt.mpr (fun y => (hV y).continuousAt)
  have hFcont : ∀ ε : ℝ, Continuous fun x =>
      (deriv f x + ε * deriv φ x) ^ 2 / 2 - V (f x + ε * φ x) :=
    fun ε => (((hf'.add (continuous_const.mul hφ'cont)).pow 2).div_const 2).sub
      (hVcont.comp (hf.add (continuous_const.mul hφcont)))
  have hGcont : Continuous fun p : ℝ × ℝ =>
      (deriv f p.2 + p.1 * deriv φ p.2) * deriv φ p.2
        - W (f p.2 + p.1 * φ p.2) * φ p.2 := by
    have hc1 : Continuous fun p : ℝ × ℝ => deriv f p.2 :=
      hf'.comp continuous_snd
    have hc2 : Continuous fun p : ℝ × ℝ => deriv φ p.2 :=
      hφ'cont.comp continuous_snd
    have hc3 : Continuous fun p : ℝ × ℝ => f p.2 :=
      hf.comp continuous_snd
    have hc4 : Continuous fun p : ℝ × ℝ => φ p.2 :=
      hφcont.comp continuous_snd
    exact ((hc1.add (continuous_fst.mul hc2)).mul hc2).sub
      ((hW.comp (hc3.add (continuous_fst.mul hc4))).mul hc4)
  have hderiv : ∀ ε x : ℝ,
      HasDerivAt
        (fun ε => (deriv f x + ε * deriv φ x) ^ 2 / 2
          - V (f x + ε * φ x))
        ((deriv f x + ε * deriv φ x) * deriv φ x
          - W (f x + ε * φ x) * φ x) ε := by
    intro ε x
    have hinner1 : HasDerivAt (fun ε : ℝ => deriv f x + ε * deriv φ x)
        (deriv φ x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (deriv φ x)).const_add
        (deriv f x)
    have hinner2 : HasDerivAt (fun ε : ℝ => f x + ε * φ x)
        (φ x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (φ x)).const_add (f x)
    have h1 := ((hinner1.pow 2).div_const 2)
    have h2 := (hV (f x + ε * φ x)).comp ε hinner2
    have h := h1.sub h2
    refine h.congr_deriv ?_
    ring
  have h := hasDerivAt_integral_of_continuous_deriv hab hFcont hGcont hderiv
  show HasDerivAt
    (fun ε => ∫ x in a..b,
      ((deriv f x + ε * deriv φ x) ^ 2 / 2 - V (f x + ε * φ x)))
    (∫ x in a..b, (-W (f x) * φ x + deriv f x * deriv φ x)) 0
  refine h.congr_deriv ?_
  apply intervalIntegral.integral_congr
  intro x _
  simp only [zero_mul, add_zero]
  ring

/-- 二次型ラグランジアンの Euler–Lagrange 方程式：作用がすべての
    試験関数方向に停留なら、`deriv (deriv f) η = -W (f η)`
    （`W = V'`）が閉区間上で成り立つ。 -/
theorem second_deriv_eq_neg_of_isLocalExtr_quadraticAction
    {V W f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hf' : Continuous (deriv f))
    (hf'C1 : ContDiff ℝ 1 (deriv f))
    (hV : ∀ y : ℝ, HasDerivAt V (W y) y) (hW : Continuous W)
    (hstat : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      IsLocalExtr (quadraticAction V f φ a b) 0) :
    ∀ η ∈ Set.Icc a b, deriv (deriv f) η = -W (f η) := by
  have hEL := eulerLagrange_eq_zero_of_contDiff_one hab
    (A := fun x => -W (f x)) (B := deriv f)
    ((hW.comp hf).neg) hf'C1
    (fun φ hφ => (hstat φ hφ).hasDerivAt_eq_zero
      (hasDerivAt_quadraticAction hab.le hf hf' hV hW hφ))
  intro η hη
  have h := hEL η hη
  simp only [] at h
  linarith [h]

/-- 一様場のポテンシャル `V(f) = (1 - f²)²/2`（二重井戸）。 -/
noncomputable def uniformPotential (y : ℝ) : ℝ := (1 - y ^ 2) ^ 2 / 2

/-- 一様場のポテンシャルの微分は `V'(y) = -2y(1 - y²)`。 -/
theorem uniformPotential_hasDerivAt (y : ℝ) :
    HasDerivAt uniformPotential (-(2 * y * (1 - y ^ 2))) y := by
  show HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2 / 2)
    (-(2 * y * (1 - y ^ 2))) y
  have h := ((((hasDerivAt_id y).pow 2).const_sub 1).pow 2).div_const 2
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- 共形因子のポテンシャル `V(Ω) = Ω²/2`。 -/
noncomputable def omegaPotential (y : ℝ) : ℝ := y ^ 2 / 2

/-- 共形因子のポテンシャルの微分は `V'(y) = y`。 -/
theorem omegaPotential_hasDerivAt (y : ℝ) :
    HasDerivAt omegaPotential y y := by
  show HasDerivAt (fun t : ℝ => t ^ 2 / 2) y y
  have h := ((hasDerivAt_id y).pow 2).div_const 2
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- **一様場の方程式の変分法による導出**：ラグランジアン
    `f'²/2 - (1 - f²)²/2` の作用がすべての試験関数方向に
    停留なら、`f'' = 2f(1 - f²)` が閉区間上で成り立つ。 -/
theorem uniform_second_deriv_eq_of_isLocalExtr
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hf' : Continuous (deriv f))
    (hf'C1 : ContDiff ℝ 1 (deriv f))
    (hstat : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      IsLocalExtr (quadraticAction uniformPotential f φ a b) 0) :
    ∀ η ∈ Set.Icc a b,
      deriv (deriv f) η = 2 * f η * (1 - (f η) ^ 2) := by
  have hWcont : Continuous (fun y : ℝ => -(2 * y * (1 - y ^ 2))) :=
    ((continuous_const.mul continuous_id).mul
      (continuous_const.sub (continuous_id.pow 2))).neg
  have h := second_deriv_eq_neg_of_isLocalExtr_quadraticAction hab hf hf'
    hf'C1 uniformPotential_hasDerivAt hWcont hstat
  intro η hη
  rw [h η hη]
  ring

/-- **共形因子の方程式の変分法による導出**：ラグランジアン
    `Ω'²/2 - Ω²/2` の作用がすべての試験関数方向に停留なら、
    `Ω'' = -Ω` が閉区間上で成り立つ。 -/
theorem omega_second_deriv_eq_of_isLocalExtr
    {Ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hΩ : Continuous Ω) (hΩ' : Continuous (deriv Ω))
    (hΩ'C1 : ContDiff ℝ 1 (deriv Ω))
    (hstat : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      IsLocalExtr (quadraticAction omegaPotential Ω φ a b) 0) :
    ∀ η ∈ Set.Icc a b, deriv (deriv Ω) η = -Ω η := by
  have h := second_deriv_eq_neg_of_isLocalExtr_quadraticAction hab hΩ hΩ'
    hΩ'C1 omegaPotential_hasDerivAt continuous_id hstat
  intro η hη
  exact h η hη

/-- 一様場と共形因子の組立て：それぞれの作用の停留条件から
    `f'' = 2f(1 - f²)` と `Ω'' = -Ω` が従い、エネルギー
    `f'² + (1 - f²)²` と `Ω'² + Ω²` は保存する。`Ω` の方程式に
    `f` は現れない。 -/
theorem uniform_ym_omega_assembly
    {f Ω : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (hf' : Continuous (deriv f))
    (hf'C1 : ContDiff ℝ 1 (deriv f))
    (hfdiff : ∀ η : ℝ, HasDerivAt f (deriv f η) η)
    (hΩ : Continuous Ω) (hΩ' : Continuous (deriv Ω))
    (hΩ'C1 : ContDiff ℝ 1 (deriv Ω))
    (hΩdiff : ∀ η : ℝ, HasDerivAt Ω (deriv Ω η) η)
    (hstatf : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      IsLocalExtr (quadraticAction uniformPotential f φ a b) 0)
    (hstatΩ : ∀ φ : ℝ → ℝ, IsTestFunction a b φ →
      IsLocalExtr (quadraticAction omegaPotential Ω φ a b) 0) :
    (∀ η ∈ Set.Icc a b,
        deriv (deriv f) η = 2 * f η * (1 - (f η) ^ 2) ∧
          deriv (deriv Ω) η = -Ω η) ∧
      ∀ η ∈ Set.Icc a b,
        HasDerivAt (fun t => (deriv f t) ^ 2 + (1 - (f t) ^ 2) ^ 2) 0 η ∧
          HasDerivAt (fun t => (deriv Ω t) ^ 2 + (Ω t) ^ 2) 0 η := by
  have hfEq := uniform_second_deriv_eq_of_isLocalExtr hab hf hf' hf'C1 hstatf
  have hΩEq := omega_second_deriv_eq_of_isLocalExtr hab hΩ hΩ' hΩ'C1 hstatΩ
  refine ⟨fun η hη => ⟨hfEq η hη, hΩEq η hη⟩, fun η hη => ⟨?_, ?_⟩⟩
  · have h1 : HasDerivAt (deriv f)
        (2 * f η * (1 - (f η) ^ 2)) η := by
      have h := hasDerivAt_of_contDiff_one hf'C1 η
      rwa [hfEq η hη] at h
    have h := ((h1.pow 2).add
      ((((hfdiff η).pow 2).const_sub 1).pow 2))
    refine h.congr_deriv ?_
    ring
  · have h1 : HasDerivAt (deriv Ω) (-Ω η) η := by
      have h := hasDerivAt_of_contDiff_one hΩ'C1 η
      rwa [hΩEq η hη] at h
    have h := ((h1.pow 2).add ((hΩdiff η).pow 2))
    refine h.congr_deriv ?_
    ring

/-- **トレース型の方程式**：共形因子 `Ω`（`η` のみの関数）について、
    共形変換の公式 `Ω³R = 6Ω - 6□̂Ω`（ここで `□̂Ω = -Ω''`）、
    Einstein 方程式のトレース `-R = κ * T`、および物質の
    トレースの消滅 `T = 0` から、`Ω'' = -Ω` が従う。
    公式とトレースの消滅は仮定として明示する。 -/
theorem omega_second_deriv_eq_neg_of_trace
    {Ω R T : ℝ → ℝ} {κ η : ℝ}
    (hformula : (Ω η) ^ 3 * R η
      = 6 * Ω η - 6 * (-(deriv (deriv Ω) η)))
    (htrace : -R η = κ * T η) (hT : T η = 0) :
    deriv (deriv Ω) η = -Ω η := by
  have hR : R η = 0 := by
    rw [hT, mul_zero] at htrace
    linarith
  rw [hR, mul_zero] at hformula
  linarith

/-- `Ω'' = -Ω` が一様場 `f` によらないこと：場は物質のトレース
    `T f` を通してのみトレース型の方程式に現れる。トレースが
    どの場に対しても消えれば、`Ω` の方程式は場の値によらず
    `Ω'' = -Ω` である。 -/
theorem omega_second_deriv_eq_neg_independent_of_uniform_field
    {Ω R : ℝ → ℝ} {T : (ℝ → ℝ) → ℝ → ℝ} {κ η : ℝ} (f : ℝ → ℝ)
    (hformula : (Ω η) ^ 3 * R η
      = 6 * Ω η - 6 * (-(deriv (deriv Ω) η)))
    (htrace : -R η = κ * T f η)
    (hT : ∀ g : ℝ → ℝ, T g η = 0) :
    deriv (deriv Ω) η = -Ω η :=
  omega_second_deriv_eq_neg_of_trace hformula htrace (hT f)

end CFT.Variational
