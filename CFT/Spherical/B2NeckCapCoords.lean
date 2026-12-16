/-
  B2-1.4（首モードと帽子モードの対応づけ）と B2-3.3.1
  （試験関数 h のくさび座標への書き直し）の代数核。

  喉の AdS₂ 計量は (1/sin²χ)(−dη² + dχ²)（ℓ = 1、B1-1.1）で、
  大域 AdS₂ 座標 ds² = (ℓ²/sin²𝔲)(−dτ² + d𝔲²)
  （`NeckInstabilityThreshold`）とは τ = η、𝔲 = χ で文字通り一致する。
  すなわち首の動径座標 𝔲 は帽子の χ そのものであり、首は χ → 0
  （極）の側、帽子は χ ~ π/2 の側である。接合 sin χ_c = sech(L/ℓ)
  は χ = χ_c の線であり、くさび座標 u = (η−χ)/√2、v = (η+χ)/√2
  では対角帯 √2χ_c ≤ v − u ≤ π/√2 になる。成長因子は
  e^{λτ} = e^{λ(u+v)/√2}。

  試験関数 h = sin(πy/Y)、y = log((π/2)/χ)、Y = log((π/2)/χ_c) は
  くさび座標で h = sin((π/Y)·log(π/(√2(v−u)))) と書け、
  帯の両端（接合 χ = χ_c と赤道 χ = π/2）で消える。
  Liouville 変換 f = √χ·h(y) では f_χ = (h/2 − h′)/√χ で、
  比較ポテンシャル 1/χ² の二次形式密度は
  h′² − hh′ − (3/4)h²（hh′ 項は境界項で、両端 h = 0 のため消える）
  となり、`NeckInstabilityThreshold.Q_value` の形に一致する。

  注意：首の二次形式 Q（Rayleigh 商、Q < 0 ⟺ Y > 2π/√3）と
  B1 の flux 由来の Q_i は別の量である（B2-3.2.4：Q_i は純ゲージ
  方向でも非ゼロ）。座標対応がついても両者は同一視できない。
  sympy 照合：検証記録（厳密部全 PASS、
  符号の数値表はフロート診断）。
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Real

namespace CFT.B2NeckCap

/-- くさび座標の逆変換：u = (η−χ)/√2、v = (η+χ)/√2 なら
    η = (u+v)/√2、χ = (v−u)/√2。√2 は sq2（sq2² = 2）。 -/
theorem wedge_inversion (sq2 eta chi : ℝ) (hsq : sq2 ^ 2 = 2) (hne : sq2 ≠ 0) :
    ((eta - chi) / sq2 + (eta + chi) / sq2) / sq2 = eta
      ∧ ((eta + chi) / sq2 - (eta - chi) / sq2) / sq2 = chi := by
  constructor
  · field_simp
    linear_combination (-eta) * hsq
  · field_simp
    linear_combination (-chi) * hsq

/-- 喉の計量のくさび表示の核：dη = (du+dv)/√2、dχ = (dv−du)/√2 のもとで
    −dη² + dχ² = −2 du dv。よって喉の計量は
    −(2/sin²((v−u)/√2)) du dv。 -/
theorem throat_metric_wedge (sq2 du dv : ℝ) (hsq : sq2 ^ 2 = 2) (hne : sq2 ≠ 0) :
    - ((du + dv) / sq2) ^ 2 + ((dv - du) / sq2) ^ 2 = -2 * du * dv := by
  field_simp
  linear_combination (2 * du * dv * sq2 ^ 2) * hsq

/-- モード方程式の核：f″ + f/sin²χ = λ²f（首のモード方程式）なら
    λ²f − f″ = f/sin²χ。δW = e^{λη}f(χ) では
    (−∂_η² + ∂_χ²)δW = −(f/sin²χ)e^{λη} の係数部分。 -/
theorem mode_eq_kernel (f fpp s lam : ℝ) (hs : s ≠ 0)
    (h : fpp + f / s ^ 2 = lam ^ 2 * f) :
    lam ^ 2 * f - fpp = f / s ^ 2 := by
  linarith

/-- Liouville 変換の密度：f = √χ·h(y)、y = log((π/2)/χ) では
    f_χ = (h/2 − h′)/√χ で、比較二次形式
    ∫(f_χ² − f²/χ²)dχ の y 密度（|dχ/dy| = χ を掛けたもの）は
    (h/2 − h′)² − h² = h′² − hh′ − (3/4)h²。
    hh′ は境界項 (h²/2)′ で、両端 h = 0 のため積分では消える。 -/
theorem liouville_density (h hp : ℝ) :
    (h / 2 - hp) ^ 2 - h ^ 2 = hp ^ 2 - h * hp - 3 / 4 * h ^ 2 := by
  ring

/-- 試験関数 h(y) = sin(πy/Y) は両端 y = 0（赤道 χ = π/2）と
    y = Y（接合 χ = χ_c）で消える。 -/
theorem test_fn_endpoints (Y : ℝ) (hY : Y ≠ 0) :
    sin (π * 0 / Y) = 0 ∧ sin (π * Y / Y) = 0 := by
  constructor
  · simp
  · rw [mul_div_cancel_right₀ π hY]; exact sin_pi

/-- 接合帯のくさび表示：χ = (v−u)/√2、sq2 > 0 のもとで
    χ_c ≤ χ ≤ π/2 ⟺ √2χ_c ≤ v − u ≤ √2(π/2)。 -/
theorem junction_strip (sq2 uc v u : ℝ) (hpos : 0 < sq2) :
    (uc ≤ (v - u) / sq2 ∧ (v - u) / sq2 ≤ π / 2)
      ↔ (sq2 * uc ≤ v - u ∧ v - u ≤ sq2 * (π / 2)) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := (le_div_iff₀ hpos).mp h1; linarith [this]
    · have := (div_le_iff₀ hpos).mp h2; linarith [this]
  · rintro ⟨h1, h2⟩
    constructor
    · apply (le_div_iff₀ hpos).mpr; linarith [h1]
    · apply (div_le_iff₀ hpos).mpr; linarith [h2]

/-- h のくさび表示の引数：χ = (v−u)/√2 のもとで
    log((π/2)/χ) = log(π/(√2(v−u)))。
    よって h = sin((π/Y)·log(π/(√2(v−u)))) で、v − u のみに依存する。 -/
theorem test_fn_wedge_arg (sq2 v u : ℝ) (hsq : sq2 ^ 2 = 2) (hne : sq2 ≠ 0)
    (hvu : v - u ≠ 0) :
    log ((π / 2) / ((v - u) / sq2)) = log (π / (sq2 * (v - u))) := by
  congr 1
  have h2 : sq2 * (v - u) ≠ 0 := mul_ne_zero hne hvu
  rw [eq_div_iff h2]
  field_simp
  linear_combination (π * (v - u)) * hsq

/-- 成長因子のくさび表示の指数：τ = η = (u+v)/√2 なので
    λτ = λ(u+v)/√2。 -/
theorem growth_exponent_wedge (sq2 lam u v : ℝ) :
    lam * ((u + v) / sq2) = lam * (u + v) / sq2 := by
  ring

end CFT.B2NeckCap
