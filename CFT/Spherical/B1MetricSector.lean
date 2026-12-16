/-
  B1-4.4 / B1-5.3 / B1-6.3 / B1-7.3（計量部門込みの三条件）の代数核。

  背景（ℓ = 1）：r₀ = cos η · sin χ、Ω₀ = cos²η、W₀ = cos χ。
  極で正則な摂動を相対変数
    ρ = δr / r₀、  ω = δΩ / Ω₀
  で書くと、二次変分 flux の計量・混合部門の見かけの極特異性
  （sin⁻²χ）がすべて消える：
    δA = (ω/2 − ρ)/sin²χ、
    A₂ = (−ωρ + 3ρ²/2)/sin²χ、
    q_met = V₀(2ωρ − 3ρ²)、
    q_mix = −(ω − 2ρ)·V₀′·δW   （V₀′ = cos χ sin²χ）、
    sin²χ·S = V₀(−ω_ηρ − ωρ_η + 3ρρ_η) + V₀′δW(ω_η/2 − ρ_η)。
  したがって三条件 Q₀, Q₁, Q₂ の共通密度 D は正則変数で有限に書け、
  側面（χ = 0, π）の寄与は flux 差 QuadF^u − QuadF^v で B が相殺して
  sin²χ 因子だけが残るため消える。C0 モード（ρ = a、ω = 2a）では
  q_mix = 0、q_met = a²V₀、計量ソースは −V₀·a·a′。
  sympy 照合：検証記録（全差 0）。
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CFT.B1MetricSector

/-- 一次変分 δA の正則変数表示：δA = (ω/2 − ρ)/sin²χ。
    ここで δr = ρ·(cos η sin χ)、δΩ = ω·cos²η。 -/
theorem deltaA_regular (ceta s rho om : ℝ) (hc : ceta ≠ 0) (hs : s ≠ 0) :
    (om * ceta ^ 2) / (2 * (ceta * s) ^ 2)
      - ceta ^ 2 * (rho * (ceta * s)) / (ceta * s) ^ 3
    = (om / 2 - rho) / s ^ 2 := by
  field_simp
  ring

/-- 二次変分 A₂ の正則変数表示：A₂ = (−ωρ + 3ρ²/2)/sin²χ。 -/
theorem a2_regular (ceta s rho om : ℝ) (hc : ceta ≠ 0) (hs : s ≠ 0) :
    - (om * ceta ^ 2) * (rho * (ceta * s)) / (ceta * s) ^ 3
      + (3 / 2) * ceta ^ 2 * (rho * (ceta * s)) ^ 2 / (ceta * s) ^ 4
    = (- om * rho + 3 / 2 * rho ^ 2) / s ^ 2 := by
  field_simp
  ring

/-- 計量部門のスライス密度 q_met = −2 sin²χ·A₂V₀ は
    V₀(2ωρ − 3ρ²) に等しく、極で有限（sin の分母なし）。 -/
theorem qMet_regular (s rho om V0 : ℝ) (hs : s ≠ 0) :
    -2 * s ^ 2 * ((- om * rho + 3 / 2 * rho ^ 2) / s ^ 2) * V0
    = V0 * (2 * om * rho - 3 * rho ^ 2) := by
  field_simp
  ring

/-- 混合部門のスライス密度 q_mix = −2 sin²χ·δA·V₀′δW は
    −(ω − 2ρ)·V₀′·δW に等しく、極で有限。 -/
theorem qMix_regular (s rho om Vp dW : ℝ) (hs : s ≠ 0) :
    -2 * s ^ 2 * ((om / 2 - rho) / s ^ 2) * Vp * dW
    = - (om - 2 * rho) * Vp * dW := by
  field_simp
  ring

/-- 三条件の共通密度の計量・混合部分 sin²χ·S
    （S = V₀∂_ηA₂ + V₀′δW∂_ηδA）の正則変数表示。極で有限。 -/
theorem sourceDensity_regular
    (s rho om rhoe ome V0 Vp dW : ℝ) (hs : s ≠ 0) :
    s ^ 2 * (V0 * ((- ome * rho - om * rhoe + 3 * rho * rhoe) / s ^ 2)
      + Vp * dW * ((ome / 2 - rhoe) / s ^ 2))
    = V0 * (- ome * rho - om * rhoe + 3 * rho * rhoe)
      + Vp * dW * (ome / 2 - rhoe) := by
  field_simp
  ring

/-- flux 差では計量部門 B が相殺する：
    QuadF^u − QuadF^v = (δW_v² − δW_u²)/2。側面寄与の消滅の核。 -/
theorem flux_diff_cancel (Wu Wv B : ℝ) :
    (Wv ^ 2 / 2 - B) - (Wu ^ 2 / 2 - B) = (Wv ^ 2 - Wu ^ 2) / 2 := by
  ring

/-- 側面（χ = 0, π、すなわち sin χ = 0）では側面密度
    −sin²χ·δW_ηδW_χ は消える。 -/
theorem side_density_vanishes (s dWeta dWchi : ℝ) (hs : s = 0) :
    - s ^ 2 * dWeta * dWchi = 0 := by
  rw [hs]
  ring

/-- C0 モード（ρ = a、ω = 2a）では q_met = a²V₀。 -/
theorem c0_qMet (a V0 : ℝ) :
    V0 * (2 * (2 * a) * a - 3 * a ^ 2) = a ^ 2 * V0 := by
  ring

/-- C0 モードでは混合係数 ω − 2ρ = 0、すなわち q_mix = 0（δA = 0）。 -/
theorem c0_mix_coeff (a : ℝ) : (2 * a) - 2 * a = 0 := by
  ring

/-- C0 モードの計量ソース係数：
    −ω_ηρ − ωρ_η + 3ρρ_η = −a·a′（ω = 2a、ρ = a）。 -/
theorem c0_source_coeff (a ap : ℝ) :
    - (2 * ap) * a - (2 * a) * ap + 3 * a * ap = - a * ap := by
  ring

/-- C0＋一様 W の Q₀ の端点形の算術：
    ∫₀^π V₀ dχ = 5π/32（sympy 照合済み）のもと
    Q₀^full = −(5π/32)·(a₂² − a₁²)/2 = −(5π/64)(a₂² − a₁²)。 -/
theorem c0_q0_endpoint (a1 a2 : ℝ) :
    - (5 * Real.pi / 32) * ((a2 ^ 2 - a1 ^ 2) / 2)
    = - (5 * Real.pi / 64) * (a2 ^ 2 - a1 ^ 2) := by
  ring

/-- C0＋一様 W では Q₀^full = 0 ⟺ a₂² = a₁²（端点の振幅の絶対値が等しい）。 -/
theorem c0_q0_zero_iff (a1 a2 : ℝ) :
    - (5 * Real.pi / 64) * (a2 ^ 2 - a1 ^ 2) = 0 ↔ a2 ^ 2 = a1 ^ 2 := by
  constructor
  · intro h
    have hpi : (5 * Real.pi / 64 : ℝ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by norm_num)
    have : a2 ^ 2 - a1 ^ 2 = 0 := by
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hpi)
    exact sub_eq_zero.mp this
  · intro h
    rw [h]
    ring

end CFT.B1MetricSector
