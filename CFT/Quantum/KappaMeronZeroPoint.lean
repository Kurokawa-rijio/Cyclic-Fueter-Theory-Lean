/-
  命題 4：背景 f によって変わる零点と、結合を評価するスケール κ

  入力はこの幾何の中のスペクトルだけ：S³（半径 1）の上のメロン（f = 0、A = ½θ）のまわりの揺らぎの固有値
      λ(l, J) = 2l(l + 1) + 2J(J + 1) − 2，重複 (2l + 1)(2J + 1)
  （ベクトル L₁ は J ∈ l ⊗ (0 ⊕ 1 ⊕ 2)、スカラー L₀ は J ∈ l ⊗ 1。`CFT.F7Meron`）と、真空（f = ±1）の
  スペクトル（`CFT.F7Meron` の真空の枝）。零点エネルギーは E = ½Σ√λ(L₁) − ½Σ√λ(L₀)。

  ζ 正則化：ζ(s) = Σ d λ^{−s}、E(μ) = ½μ^{2s+1}ζ(s) の s = −½ で極を除く（最小の引き算）と
      E = ½·FP + Res·ln(μR)
  （Res は ζ の極の係数）。尾 k ≥ K₀ は ((k + α)² + β)^{−s} の二項展開とフルヴィッツの ζ で、極の項は
      [C − εC′][1/(2ε) − ψ(a)] = C/(2ε) − Cψ(a) − C′/2 + O(ε)          （`pole_term_expansion`）
  （C = C(½, m)、C′ はその微分、ψ はディガンマ）。数値の結果（K₀ = 20〜80 で 1e-7 まで安定）：
  * 真空：Res = 0、E_vac = 11/40（F4 の YM の値を再現：照合）。
  * メロン：Res = −11/4（F7 の b₀ = 22/3 を再現）、E_meron = 0.0342361（λ = −2 の負のモード＝一様モードを除く）。
  一様モードは H_η が厳密に扱うので両側から除く（真空側は ω = 2 の零点 ½·2 = 1 を引く）と
      ΔΣ := Σ_other(メロン) − Σ_other(真空) = 0.0342361 − (11/40 − 1) = 0.7592361。
  結合の走り β(μ) = β(1/R) + (11/4) ln(μR)（`CFT.F7`）で、障壁の頂上の高さ β + ΔΣ を β(μ) の一つの値に
  まとめると μ = κ/R、
      (11/4) ln κ = ΔΣ，  κ = e^{4ΔΣ/11} = 1.3180                         （`kappa_matches`）
  （一様モードを除かずに比べると κ = e^{4(−0.2407638)/11} = 0.9162。）
  帰結：段2の半周期の照合のスケールは μ* = 2κ/ℓ = 2.636/ℓ。c₀ の中の非一様モードの零点は、真空で
  Σ_other(±1) = 11/40 − 1 = −29/40（YM）、頂上で −29/40 + 0.7592361 = 0.0342361。
  範囲：ΔΣ(f) を途中の f で求めていない（頂上と真空の二点だけ）。β ↦ β + ΔΣ と置き直すのは、ΔΣ(f) が
  V(f) に比例すると近似した場合にあたる。
-/
import Mathlib

namespace CFT.KappaMeron

/-- 極の項の展開：(C − εC′)(1/(2ε) − ψ) = C/(2ε) − Cψ − C′/2 + εC′ψ -/
theorem pole_term_expansion (C C' ψ ε : ℝ) (hε : ε ≠ 0) :
    (C - ε * C') * (1 / (2 * ε) - ψ) = C / (2 * ε) - C * ψ - C' / 2 + ε * C' * ψ := by
  field_simp <;> ring

/-- C(½, m) の微分の例：m = 1 で C = ½、C′ = 1；m = 2 で C(x, 2) = x(x − 1)/2、C′ = x − ½ -/
theorem binom_half_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * (y - 1) / 2) (x - 1 / 2) x := by
  have h := ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)).div_const 2
  convert h using 1
  ring

/-- 一様モードを両側から除く：dS = E_meron − (E_vac − 1) -/
theorem delta_sigma_composition (Em Ev : ℝ) : Em - (Ev - 1) = (Em - Ev) + 1 := by ring

/-- 真空の非一様モードの零点：11/40 − 1 = −29/40 -/
theorem vacuum_other : (11 : ℚ) / 40 - 1 = -29 / 40 := by norm_num

/-- κ = e^{4dS/11} なら (11/4) ln κ = dS、すなわち β(1/R) + dS = β(κ/R) -/
theorem kappa_matches (β0 dS R : ℝ) (hR : 0 < R) :
    β0 + 11 / 4 * Real.log (Real.exp (4 * dS / 11) / R * R) = β0 + dS := by
  rw [div_mul_cancel₀ _ hR.ne', Real.log_exp]
  ring

/-- κ > 1 ⟺ dS > 0（頂上の零点が真空より大きいと、照合のスケールは 1/R より上） -/
theorem kappa_gt_one_iff (dS : ℝ) : 1 < Real.exp (4 * dS / 11) ↔ 0 < dS := by
  rw [← Real.exp_zero, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

end CFT.KappaMeron
