/-
  XV.13 の部品（B）：相互作用 U の補正を、指数関数の成分ごとに、ħ について厳密に解く。

  入力（ここでは導かない）：自由場 (ρ, X, φ) の量子の拘束が閉じるために U がみたすべき式
    (∂_ρ + α∂_X)U + (ħ/4π)(2∂_ρ∂_X − ∂_φ²)U = 2U
  と、中心電荷の式 2 + c_m − 24πα/ħ（c_m は W などの物質の分）。このファイルでは仮定として使う。
  片方の向きのモードの代数からは、それぞれ `VertexWeight` の `weight_from_modes`、`GravityCentral` の `gravity_central` で導いた
  （場からモードへの移しかえは手計算。範囲は各ファイルを参照）。
  符号が負の場も含めて、すべてのモードで n > 0 を消滅演算子とする正規順序を選んでいる（別の選び方では、2 と重みの式が変わる）。
  結果：全体の中心電荷を 26 とすると α = (c_m − 24)ħ/(24π)。W（φ）によらない成分 U = e^{k_ρρ − bX}（κ = 0）は、u = ħb/(2π) とおくと、u ≠ 1 で
    k_ρ = 2 + (c_m/12)·u/(1 − u)。
  * 古典の値 k_ρ = 2 からのずれは、物質の分 c_m に比例する。c_m = 0 なら補正はない。
  * ħ → 0（b は固定）で k_ρ → 2。
  * c_m > 0 なら、下から u → 1 とすると k_ρ → +∞。u = 1、c_m ≠ 0 では、κ = 0 のこの形の解はない。
  * X = r²/2 では e^{−bX} = e^{−u·A/(4ħ)}、A = 4πr²（G = 1）。u = 1 の成分は e^{−A/(4ħ)}。
  範囲：指数関数の一つの成分だけ。実際の U は X のべきで、すべての b > 0 の重ね合わせなので、c_m ≠ 0 では
  u = 1 の極を必ず含む。重ね合わせの意味づけと収束、W² と W⁴ の部分（∂_φ² が効く）、U の 2 次以上は扱わない。A/(4ħ) と熱力学のエントロピーの関係は、この定理の中身ではない。
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

set_option maxHeartbeats 400000

namespace CFT.EntropyPole

open Filter Topology

/-- U がみたすべき式（定義） -/
def WeightEq (α h : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (ρ X φ : ℝ) : Prop :=
  deriv (fun s => U s X φ) ρ + α * deriv (fun s => U ρ s φ) X
    + h / (4 * Real.pi) * (2 * deriv (fun y => deriv (fun s => U s y φ) ρ) X
      - deriv (fun p => deriv (fun s => U ρ X s) p) φ) = 2 * U ρ X φ

/-- 指数関数の成分 e^{aρ + kX + κφ}（定義） -/
noncomputable def ex (a k κ ρ X φ : ℝ) : ℝ := Real.exp (a * ρ + k * X + κ * φ)

/-- 指数関数の成分では、式は指数の代数の式と同じ -/
theorem weight_iff (α h a k κ ρ X φ : ℝ) :
    WeightEq α h (ex a k κ) ρ X φ ↔ a + α * k + h / (4 * Real.pi) * (2 * a * k - κ ^ 2) = 2 := by
  have d1 : ∀ s y p, HasDerivAt (fun s => ex a k κ s y p) (a * ex a k κ s y p) s := fun s y p => by
    have := ((((hasDerivAt_id s).const_mul a).add_const (k * y)).add_const (κ * p)).exp
    refine this.congr_deriv ?_
    simp only [ex, id, mul_one]; ring
  have d2 : ∀ s y p, HasDerivAt (fun y => ex a k κ s y p) (k * ex a k κ s y p) y := fun s y p => by
    have := ((((hasDerivAt_id y).const_mul k).const_add (a * s)).add_const (κ * p)).exp
    refine this.congr_deriv ?_
    simp only [ex, id, mul_one]; ring
  have d3 : ∀ s y p, HasDerivAt (fun p => ex a k κ s y p) (κ * ex a k κ s y p) p := fun s y p => by
    have := (((hasDerivAt_id p).const_mul κ).const_add (a * s + k * y)).exp
    refine this.congr_deriv ?_
    simp only [ex, id, mul_one]; ring
  have e1 : (fun y => deriv (fun s => ex a k κ s y φ) ρ) = fun y => a * ex a k κ ρ y φ := funext fun y => (d1 ρ y φ).deriv
  have e2 : (fun p => deriv (fun s => ex a k κ ρ X s) p) = fun p => κ * ex a k κ ρ X p := funext fun p => (d3 ρ X p).deriv
  unfold WeightEq
  rw [(d1 ρ X φ).deriv, (d2 ρ X φ).deriv, e1, e2, ((d2 ρ X φ).const_mul a).deriv, ((d3 ρ X φ).const_mul κ).deriv]
  have p : ex a k κ ρ X φ ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro H
    apply mul_right_cancel₀ p
    linear_combination H
  · intro H
    linear_combination ex a k κ ρ X φ * H

/-- 全体の中心電荷が 26 になる α -/
theorem alpha_iff {h : ℝ} (hh : h ≠ 0) (c α : ℝ) :
    2 + c - 24 * Real.pi * α / h = 26 ↔ α = (c - 24) * h / (24 * Real.pi) := by
  have := Real.pi_ne_zero
  constructor
  · intro H
    field_simp at H ⊢
    linear_combination -H
  · intro H
    rw [H]
    field_simp
    ring

/-- 厳密な指数（κ = 0）：u ≠ 1 なら、解は a = 2 + (c/12)·u/(1 − u) のときに限る -/
theorem exact_exponent {h : ℝ} (hh : h ≠ 0) (c a ρ X φ : ℝ) {u : ℝ} (hu : u ≠ 1) :
    WeightEq ((c - 24) * h / (24 * Real.pi)) h (ex a (-(2 * Real.pi * u / h)) 0) ρ X φ ↔
      a = 2 + c / 12 * (u / (1 - u)) := by
  rw [weight_iff]
  have hp := Real.pi_ne_zero
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have e : a + (c - 24) * h / (24 * Real.pi) * (-(2 * Real.pi * u / h))
      + h / (4 * Real.pi) * (2 * a * (-(2 * Real.pi * u / h)) - 0 ^ 2) = a * (1 - u) - (c - 24) / 12 * u := by
    field_simp
    ring
  rw [e]
  constructor
  · intro H
    apply mul_right_cancel₀ h1
    have : (2 + c / 12 * (u / (1 - u))) * (1 - u) = 2 * (1 - u) + c / 12 * u := by
      field_simp
      ring
    rw [this]
    linear_combination H
  · intro H
    have : (2 + c / 12 * (u / (1 - u))) * (1 - u) = 2 * (1 - u) + c / 12 * u := by
      field_simp
      ring
    rw [H, this]
    ring

/-- u = 1、κ = 0 では、c ≠ 0 なら解はなく、c = 0 ならすべての a が解 -/
theorem pole {h : ℝ} (hh : h ≠ 0) (c a ρ X φ : ℝ) :
    WeightEq ((c - 24) * h / (24 * Real.pi)) h (ex a (-(2 * Real.pi / h)) 0) ρ X φ ↔ c = 0 := by
  rw [weight_iff]
  have hp := Real.pi_ne_zero
  have e : a + (c - 24) * h / (24 * Real.pi) * (-(2 * Real.pi / h))
      + h / (4 * Real.pi) * (2 * a * (-(2 * Real.pi / h)) - 0 ^ 2) = 2 - c / 12 := by
    field_simp
    ring
  rw [e]
  constructor <;> intro H <;> linarith

/-- 下から u → 1 とすると k_ρ → +∞（c > 0） -/
theorem blow_up {c : ℝ} (hc : 0 < c) : Tendsto (fun u : ℝ => 2 + c / 12 * (u / (1 - u))) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 : u < 1 := hu
      show 0 < 1 - u
      linarith
  have h2 : Tendsto (fun u : ℝ => u * (1 - u)⁻¹) (𝓝[<] 1) atTop :=
    Tendsto.mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) (tendsto_inv_zero_atTop.comp h1)
  exact tendsto_atTop_add_const_left _ _ (h2.const_mul_atTop (by positivity))

/-- b を固定して ħ → 0 とすると k_ρ → 2 -/
theorem classical_limit (c b : ℝ) :
    Tendsto (fun h : ℝ => 2 + c / 12 * (h * b / (2 * Real.pi) / (1 - h * b / (2 * Real.pi)))) (𝓝 0) (𝓝 2) := by
  have a : ContinuousAt (fun h : ℝ => 2 + c / 12 * (h * b / (2 * Real.pi) / (1 - h * b / (2 * Real.pi)))) 0 := by
    refine continuousAt_const.add (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
    simp
  have := a.tendsto
  simpa using this

/-- X = r²/2 では、成分 u は e^{−u·A/(4ħ)}、A = 4πr² -/
theorem area_form (h u r : ℝ) :
    Real.exp (-(2 * Real.pi * u / h) * (r ^ 2 / 2)) = Real.exp (-(u * (4 * Real.pi * r ^ 2 / (4 * h)))) := by
  congr 1
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · field_simp; ring

end CFT.EntropyPole
