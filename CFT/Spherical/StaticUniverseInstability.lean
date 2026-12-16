/-
  命題帳 C2：C0（n = 1、アインシュタイン静的宇宙、共形平坦な範囲）の代数を Lean に入れる

  共形の枠 g = Ω²ĝ、ĝ = −dη² + dχ² + sin²χ dΩ²（ℝ × 単位 S³、R̂ = 6）。宇宙項 Λ があると、
  Einstein の方程式のトレースは R[g] = 4Λ（YM のエネルギー運動量はトレース 0）。計量 Ω²ĝ の曲率を
  直接計算すると R[Ω²ĝ] = Ω⁻³(6Ω − 6□̂Ω)（一様な Ω では `CFT.GeoRe.ricci_from_connection` の
  R = 6(a″ + a)/a³。一様でない Ω でも直接の曲率計算で数値照合、誤差 2e-6。外の公式は使わない）から
      □̂Ω = Ω − (2/3)ΛΩ³        （Λ = 0 で `CFT.Conformal` の □̂Ω = Ω に戻る）
  ここで □̂ = −∂²_η + Δ_{S³}（帽子 Ω = ℓ cos η で □̂Ω = −Ω̈ = Ω、`CFT.Conformal.cap_box` と同じ符号）。

  この段で示すこと（すべて代数。偏微分方程式そのものは扱わない）
  * 静的な一様解：F(Ω) = Ω − (2/3)ΛΩ³ の 0 でない根は ΛΩ₀² = 3/2 と同値（`static_root`・`static_root_iff`）。
  * 物質との釣り合い：静的宇宙（半径 R）の二つの Friedmann の式 Λ = 8πGρ と Λ = 3/(2R²)、メロンの
    エネルギー密度 ρ = 3/(2g²R⁴)（`CFT.SelfDual.cap_rhs` と同じ形）、ℓ² = 4πG/g² から R² = 2ℓ²、
    Λℓ² = 3/4（`einstein_static_radius`）。命題帳 C0 の Λ = 3/(4ℓ²) はこれ。二つの Friedmann の式は
    この幾何の拘束 −(c² − 2c) = 1 + (a′/a)² と曲率 R = 6(a″ + a)/a³ から出る（`CFT.GeoRe.hamiltonian_constraint`）。
  * 線形化：Ω = Ω₀(1 + δ) とおくと F(Ω₀(1+δ)) = −2Ω₀δ − 3Ω₀δ² − Ω₀δ³（厳密、`rhs_expand`）。
    一様なずれ δ(η) は −Ω₀δ̈ = −2Ω₀δ、すなわち δ̈ = 2δ。S³ の調和関数 Y_k（四元数の左不変な枠 X_a の
    カシミール ΣX_a² = −k(k+2)、命題帳 F2・F3）を
    かけたずれでは δ̈ = (2 − k(k+2))δ。
  * 成長するのは k = 0 だけ（`growth_iff_k_zero`）：不安定モードは一様な 1 つで、成長率は √2
    （`growth_mode`：δ = e^{√2η} は δ̈ = 2δ をみたす）。k = 1 では δ̈ = −δ（振動）。
  範囲：共形平坦な摂動（Ω だけを動かす）に限る。ワイル曲率をもつ摂動（C3）や YM の摂動は含まない。
-/
import Mathlib

namespace CFT.StaticESU

open Real

/-- トレースの方程式の右辺 F(Ω) = Ω − (2/3)ΛΩ³（□̂Ω = F(Ω)） -/
noncomputable def rhsF (Λ Ω : ℝ) : ℝ := Ω - 2 / 3 * Λ * Ω ^ 3

/-- 【C2】ΛΩ₀² = 3/2 なら Ω₀ は静的な一様解（F(Ω₀) = 0） -/
theorem static_root (Λ Ω₀ : ℝ) (h : Λ * Ω₀ ^ 2 = 3 / 2) : rhsF Λ Ω₀ = 0 := by
  unfold rhsF
  linear_combination (-(2 / 3) * Ω₀) * h

/-- 【C2】逆向き：0 でない静的な一様解は ΛΩ₀² = 3/2 をみたす -/
theorem static_root_iff (Λ Ω₀ : ℝ) (hΩ : Ω₀ ≠ 0) : rhsF Λ Ω₀ = 0 ↔ Λ * Ω₀ ^ 2 = 3 / 2 := by
  constructor
  · intro h
    unfold rhsF at h
    have h2 : Ω₀ * (3 / 2 - Λ * Ω₀ ^ 2) = 0 := by linear_combination (3 / 2) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hΩ
    · linarith
  · exact static_root Λ Ω₀

/-- 【C2】Λ = 3/(4ℓ²) のとき静的解は Ω₀² = 2ℓ²（S³ の半径 √2ℓ） -/
theorem static_radius (l Λ Ω₀ : ℝ) (hΛ : Λ * l ^ 2 = 3 / 4)
    (h : Λ * Ω₀ ^ 2 = 3 / 2) : Ω₀ ^ 2 = 2 * l ^ 2 := by
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    norm_num at hΛ
  have e : Λ * (Ω₀ ^ 2 - 2 * l ^ 2) = 0 := by linear_combination h - 2 * hΛ
  rcases mul_eq_zero.mp e with h3 | h3
  · exact absurd h3 hΛ0
  · linarith

/-- 【C2】静的宇宙の釣り合い：Λ = 8πGρ（ä = 0）、ΛR² = 3/2（ȧ = 0 の Friedmann）、ρ = 3/(2g²R⁴)（メロン）、
ℓ²g² = 4πG から R² = 2ℓ² と Λℓ² = 3/4。分母を払った形で書く：
h1 は Λ·g²R⁴ = 12πG（= 8πG·3/2）、h2 は ΛR² = 3/2、hl は ℓ²g² = 4πG -/
theorem einstein_static_radius (G g R l Λ : ℝ) (hg : g ≠ 0)
    (h1 : Λ * g ^ 2 * R ^ 4 = 12 * π * G) (h2 : Λ * R ^ 2 = 3 / 2) (hl : l ^ 2 * g ^ 2 = 4 * π * G) :
    R ^ 2 = 2 * l ^ 2 ∧ Λ * l ^ 2 = 3 / 4 := by
  have e : g ^ 2 * (3 / 2 * R ^ 2 - 3 * l ^ 2) = 0 := by
    linear_combination (-(g ^ 2 * R ^ 2)) * h2 + h1 - 3 * hl
  have key : R ^ 2 = 2 * l ^ 2 := by
    rcases mul_eq_zero.mp e with h3 | h3
    · exact absurd h3 (pow_ne_zero 2 hg)
    · linarith
  refine ⟨key, ?_⟩
  linear_combination (1 / 2) * h2 - (Λ / 2) * key

/-- 【C2】線形化の厳密な展開：ΛΩ₀² = 3/2 なら F(Ω₀(1+δ)) = −2Ω₀δ − 3Ω₀δ² − Ω₀δ³。
一次の係数 −2 から、一様なずれは −Ω₀δ̈ = −2Ω₀δ、すなわち δ̈ = 2δ -/
theorem rhs_expand (Λ Ω₀ δ : ℝ) (h : Λ * Ω₀ ^ 2 = 3 / 2) :
    rhsF Λ (Ω₀ * (1 + δ)) = -2 * Ω₀ * δ - 3 * Ω₀ * δ ^ 2 - Ω₀ * δ ^ 3 := by
  unfold rhsF
  linear_combination (-(2 / 3) * Ω₀ * (1 + δ) ^ 3) * h

/-- 【C2】モード k の成長率の二乗 2 − k(k+2) が正になるのは k = 0 のときだけ（不安定モードは一様な 1 つ） -/
theorem growth_iff_k_zero (k : ℕ) : 0 < (2 : ℝ) - k * (k + 2) ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    nlinarith
  · rintro rfl
    norm_num

/-- 【C2】k = 1 のモードは δ̈ = −δ（振動） -/
theorem k_one_rate : (2 : ℝ) - (1 : ℕ) * ((1 : ℕ) + 2) = -1 := by norm_num

/-- 【C2】成長するモード δ = e^{√2η}：δ̇ = √2 e^{√2η}、δ̈ = 2e^{√2η} = 2δ -/
theorem growth_mode (η : ℝ) :
    HasDerivAt (fun e => rexp (Real.sqrt 2 * e)) (Real.sqrt 2 * rexp (Real.sqrt 2 * η)) η ∧
    HasDerivAt (fun e => Real.sqrt 2 * rexp (Real.sqrt 2 * e)) (2 * rexp (Real.sqrt 2 * η)) η := by
  have h1 : HasDerivAt (fun e => rexp (Real.sqrt 2 * e)) (Real.sqrt 2 * rexp (Real.sqrt 2 * η)) η := by
    have h := ((hasDerivAt_id' η).const_mul (Real.sqrt 2)).exp
    convert h using 1
    ring
  refine ⟨h1, ?_⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h := h1.const_mul (Real.sqrt 2)
  convert h using 1
  linear_combination (-rexp (Real.sqrt 2 * η)) * hs

end CFT.StaticESU
