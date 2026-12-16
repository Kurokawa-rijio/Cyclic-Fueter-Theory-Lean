/-
  命題帳 QG8 の残り：Ĥ_YM の離散スペクトルの上の波束と、相対ゆらぎ

   の点検で残った二つ：(i) ガウス波束が E < 0 にも広がり Ĥ_YM ≥ 0 と合わない、
  (ii) 古典極限の中身は相対ゆらぎ Δ(a²)/⟨a²⟩ → 0 にある。

  入力（Lean では導いていない）
  * Ĥ_YM = π² + (1 − f²)² は二つの非負の作用素の和なので固有値は E_n ≥ 0。ポテンシャルが |f| → ∞ で
    無限大になるので、スペクトルは離散：V ≥ 2f² − 3（`CFT.GeoRe.potential_comparison`）から Ĥ は調和振動子
    π² + 2f² − 3 以上で、min-max の原理により固有値は ∞ に行く。
  * a²(θ) = ℓ²cos²θ·Ĥ_YM（QG5）。θ は時計のパラメータ。

  この段で示すこと（有限個の固有状態の重ね合わせ Ψ = Σ ψ_n|n⟩、重み p_n = |ψ_n|²）
  * ⟨a²(θ)⟩ = ℓ²cos²θ·⟨Ĥ⟩、Var a²(θ) = ℓ⁴cos⁴θ·Var Ĥ（`mean_scale`・`var_scale`）。
    よって cos θ ≠ 0 では Δ(a²)/⟨a²⟩ = ΔĤ/⟨Ĥ⟩ で、θ によらない（`relative_scale`）。
  * 固有値が非負なら ⟨a²(θ)⟩ ≥ 0（`mean_nonneg`）：負のエネルギーには重みが乗らない。
  * 一つの固有状態（重みの乗る準位がすべて同じ E）ならゆらぎは 0（`var_eq_zero_of_const`）。
  * 族で ⟨Ĥ⟩ → ε > 0 かつ ΔĤ → 0 なら相対ゆらぎ → 0（`relative_tendsto_zero`）。

  数値（スペクトルの上の離散ガウス波束、ε = 1、σ = β^{−1/2}）
      β = 20：⟨Ĥ⟩ = 0.9952、ΔĤ/⟨Ĥ⟩ = 0.204（1σ 内に 13 準位）
      β = 80：⟨Ĥ⟩ = 0.9991、ΔĤ/⟨Ĥ⟩ = 0.104（29 準位）
      β = 300：⟨Ĥ⟩ = 0.9998、ΔĤ/⟨Ĥ⟩ = 0.054（64 準位）
    最低固有値は 0.0497・0.0125・0.0033（すべて正）。準位の間隔は E ≈ 1.15 で 0.0386・0.0094・0.0025 で、
    古典周期からの予想 ΔE = 2π/(β T(E))（T(E) = ∮ df/√(E − V) は β によらない古典周期）
    0.0371・0.0093・0.0025 と合う（固有値の差 × β は波束の ⟨f⟩ の角振動数で、この幾何の一様 YM の方程式
    f″ = −V′(f)/2 の古典の角振動数 2π/T(E) と一致する、という対応による）。
    間隔 ~ 1/β が σ = β^{−1/2} より速く 0 に行くので、波束に入る準位の数 ~ β^{1/2} は増え続け、
    相対ゆらぎ ~ σ/ε = β^{−1/2} → 0。
  範囲：一様な場合。間隔 ~ 1/β の評価は数値と準古典の議論で、Lean では示していない。
-/
import Mathlib

namespace CFT.QG8D

open Finset Filter Topology

variable {ι : Type*} (s : Finset ι) (p E : ι → ℝ)

/-- 期待値 Σ p_n E_n -/
noncomputable def mean : ℝ := ∑ i ∈ s, p i * E i

/-- 分散 Σ p_n (E_n − ⟨E⟩)² -/
noncomputable def var : ℝ := ∑ i ∈ s, p i * (E i - mean s p E) ^ 2

/-- 【QG8】⟨k·Ĥ⟩ = k·⟨Ĥ⟩（k = ℓ²cos²θ） -/
theorem mean_scale (k : ℝ) : mean s p (fun i => k * E i) = k * mean s p E := by
  simp only [mean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- 【QG8】Var(k·Ĥ) = k²·Var Ĥ -/
theorem var_scale (k : ℝ) : var s p (fun i => k * E i) = k ^ 2 * var s p E := by
  simp only [var, mean_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- 【QG8】k > 0 なら相対ゆらぎは k によらない：√Var(kĤ)/⟨kĤ⟩ = √Var Ĥ/⟨Ĥ⟩ -/
theorem relative_scale (k : ℝ) (hk : 0 < k) :
    Real.sqrt (var s p (fun i => k * E i)) / mean s p (fun i => k * E i)
      = Real.sqrt (var s p E) / mean s p E := by
  rw [var_scale, mean_scale, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  rw [mul_div_mul_left _ _ hk.ne']

/-- 【QG8】重みも固有値も非負なら期待値は非負 -/
theorem mean_nonneg (hp : ∀ i ∈ s, 0 ≤ p i) (hE : ∀ i ∈ s, 0 ≤ E i) : 0 ≤ mean s p E := by
  unfold mean
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (hE i hi)

/-- 【QG8】重みの乗る準位がすべて同じ e なら（固有状態）、期待値は e、分散は 0 -/
theorem var_eq_zero_of_const (e : ℝ) (hsum : ∑ i ∈ s, p i = 1)
    (hconst : ∀ i ∈ s, p i ≠ 0 → E i = e) :
    mean s p E = e ∧ var s p E = 0 := by
  have hm : mean s p E = e := by
    unfold mean
    calc ∑ i ∈ s, p i * E i = ∑ i ∈ s, p i * e := by
          refine Finset.sum_congr rfl fun i hi => ?_
          by_cases h0 : p i = 0
          · rw [h0, zero_mul, zero_mul]
          · rw [hconst i hi h0]
      _ = e := by rw [← Finset.sum_mul, hsum, one_mul]
  refine ⟨hm, ?_⟩
  unfold var
  rw [hm]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases h0 : p i = 0
  · rw [h0, zero_mul]
  · rw [hconst i hi h0, sub_self]
    ring

/-- 【QG8】⟨Ĥ⟩ → ε > 0、ΔĤ → 0 なら相対ゆらぎ ΔĤ/⟨Ĥ⟩ → 0 -/
theorem relative_tendsto_zero {α : Type*} {l : Filter α} (m σ : α → ℝ) (ε : ℝ) (hε : ε ≠ 0)
    (hm : Tendsto m l (𝓝 ε)) (hσ : Tendsto σ l (𝓝 0)) :
    Tendsto (fun x => σ x / m x) l (𝓝 0) := by
  have h := hσ.div hm hε
  simpa using h

end CFT.QG8D
