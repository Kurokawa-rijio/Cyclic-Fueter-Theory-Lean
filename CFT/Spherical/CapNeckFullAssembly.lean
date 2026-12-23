/-
  帽子と首の共形の枠の組立てと、首の座標の両端の極限

  首の座標 `x(u) = ℓ log tan(u/2)`（`ℓ > 0`）は、`u → 0+` で
  `-∞` へ、`u → π-` で `+∞` へ発散する。すなわち首の円柱の
  両端の無限遠は、`S³` の二つの極 `u = 0` と `u = π` に対応する。

  これに、帽子 `Ω = ℓ cos η` と首 `Ω = ℓ/sin u` がどちらも
  スカラー平坦であること、静的な倍率 `Ω = (A + Bu)/sin u` が
  静的な方程式 `□̂Ω = Ω` をみたすこと、跡ゼロの物質から
  `□̂Ω = Ω` と `R = 0` が従うこと、首の座標の微分
  `dx/du = ℓ/sin u` を、一つの連言にまとめる。

  共形変換の公式 `Ω³R = 6Ω − 6□̂Ω` そのものと、物質の応力の
  跡が消えること `tr T = 0` の同定は、仮定として型に明示した
  まま引き継ぎ、ここでは証明しない。
-/
import CFT.Spherical.CapNeckConformalBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real Filter Topology

namespace CFT.CapNeckFullAssembly

/-- 種類：極限の計算（首の座標の両端）。
    強さ：`tan(u/2)` が `u → 0+` で正の側から `0` へ近づき、
    `u → π-` で `+∞` へ発散することと、対数の両端の極限の合成まで。
    仮定：`ℓ > 0`。
    結論：`x(u) = ℓ log tan(u/2)` は `u → 0+` で `atBot` へ、
    `u → π-` で `atTop` へ発散する -/
theorem neck_coordinate_tendsto_ends {l : ℝ} (hl : 0 < l) :
    Tendsto (fun u => l * Real.log (Real.tan (u / 2))) (𝓝[>] 0) atBot
      ∧ Tendsto (fun u => l * Real.log (Real.tan (u / 2))) (𝓝[<] π) atTop := by
  have hdiv0 : Tendsto (fun u : ℝ => u / (2 : ℝ)) (𝓝 (0 : ℝ))
      (𝓝 ((0 : ℝ) / 2)) := by
    simpa using (continuous_id.tendsto (0 : ℝ)).div_const (2 : ℝ)
  have htan0 : Tendsto (fun u : ℝ => Real.tan (u / 2)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (Real.tan ∘ fun u : ℝ => u / (2 : ℝ)) (𝓝 (0 : ℝ))
        (𝓝 (Real.tan ((0 : ℝ) / 2))) :=
      Filter.Tendsto.comp
        ((Real.continuousAt_tan.mpr
          (show Real.cos ((0 : ℝ) / 2) ≠ 0 by simp)) :
          Tendsto Real.tan (𝓝 ((0 : ℝ) / 2)) (𝓝 (Real.tan ((0 : ℝ) / 2))))
        hdiv0
    simpa only [Function.comp_apply, zero_div, Real.tan_zero] using h
  have htan0' : Tendsto (fun u : ℝ => Real.tan (u / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact htan0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with u hu
      show 0 < Real.tan (u / 2)
      exact tan_pos_of_pos_of_lt_pi_div_two (by linarith [hu.1])
        (by linarith [hu.2, pi_pos])
  have hlog0 : Tendsto (fun u : ℝ => Real.log (Real.tan (u / 2)))
      (𝓝[>] 0) atBot := by
    simpa only [Function.comp_apply] using
      Real.tendsto_log_nhdsWithin_zero_right.comp htan0'
  have hdivπ : Tendsto (fun u : ℝ => u / 2) (𝓝[<] π) (𝓝[<] (π / 2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun u : ℝ => u / 2) (𝓝 π) (𝓝 (π / 2)) := by
        simpa using (continuous_id.tendsto π).div_const 2
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u < π := hu
      show u / 2 < π / 2
      linarith
  have htanπ : Tendsto (fun u : ℝ => Real.tan (u / 2)) (𝓝[<] π) atTop := by
    simpa only [Function.comp_apply] using
      Real.tendsto_tan_pi_div_two.comp hdivπ
  have hlogπ : Tendsto (fun u : ℝ => Real.log (Real.tan (u / 2)))
      (𝓝[<] π) atTop := by
    simpa only [Function.comp_apply] using
      Real.tendsto_log_atTop.comp htanπ
  exact ⟨Tendsto.const_mul_atBot hl hlog0, Tendsto.const_mul_atTop hl hlogπ⟩

/-- 種類：組立て定理（帽子と首の共形の枠の全体）。
    強さ：首の座標の両端の極限、帽子と首のスカラー平坦性、
    静的な倍率の方程式、跡ゼロの物質からの `□̂Ω = Ω` と
    `R = 0`、首の座標の微分を一つの連言にまとめることまで。
    共形変換の公式そのものと `tr T = 0` の同定は含まない。
    仮定：`ℓ > 0`、`0 < u < π`、`cos η ≠ 0`、帽子と首それぞれの
    共形変換の公式、および一般の倍率に対する公式と
    Einstein 方程式の跡 `−R = κ·tr T`、`tr T = 0`、`Ω ≠ 0`。
    結論：首の座標は両端で `-∞` と `+∞` へ発散し、帽子と首の
    スカラー曲率はどちらも `0` でどちらも `□̂Ω = Ω` をみたし、
    静的な倍率 `(A + Bu)/sin u` は静的な方程式をみたし、
    跡ゼロの物質からは `□̂Ω = Ω` と `R = 0` が従い、
    首の座標の微分は `ℓ/sin u` である -/
theorem xiii1_full (l η u A B Rcap Rneck Ω box R κ T : ℝ)
    (hl : 0 < l) (h0 : 0 < u) (h1 : u < π) (hcos : cos η ≠ 0)
    (hformulaCap : (l * cos η) ^ 3 * Rcap
      = (l * cos η) * 6
        - 6 * CFT.CapNeckAssembly.boxValue (-(l * cos η)) 0 0 (cos u / sin u))
    (hformulaNeck : (l / sin u) ^ 3 * Rneck
      = (l / sin u) * 6
        - 6 * CFT.CapNeckAssembly.boxValue 0 (l * (1 + cos u ^ 2) / sin u ^ 3)
            (-(l * cos u) / sin u ^ 2) (cos u / sin u))
    (hΩ : Ω ≠ 0)
    (hformula : Ω ^ 3 * R = Ω * 6 - 6 * box)
    (htrace : -R = κ * T) (hT : T = 0) :
    (Tendsto (fun v => l * Real.log (Real.tan (v / 2))) (𝓝[>] 0) atBot
      ∧ Tendsto (fun v => l * Real.log (Real.tan (v / 2))) (𝓝[<] π) atTop)
      ∧ (Rcap = 0 ∧ Rneck = 0
        ∧ CFT.CapNeckAssembly.boxValue (-(l * cos η)) 0 0 (cos u / sin u)
            = l * cos η
        ∧ CFT.CapNeckAssembly.boxValue 0 (l * (1 + cos u ^ 2) / sin u ^ 3)
              (-(l * cos u) / sin u ^ 2) (cos u / sin u)
            = l / sin u)
      ∧ (((A + B * u) * sin u ^ 2
            - 2 * cos u * (B * sin u - (A + B * u) * cos u)) / sin u ^ 3
          + 2 * (cos u / sin u)
            * ((B * sin u - (A + B * u) * cos u) / sin u ^ 2)
        = (A + B * u) / sin u)
      ∧ (box = Ω ∧ R = 0)
      ∧ HasDerivAt (fun v => l * Real.log (Real.tan (v / 2))) (l / sin u) u := by
  have hs : sin u ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  exact ⟨neck_coordinate_tendsto_ends hl,
    CFT.CapNeckBridge.xiii1_cap_neck_scalar_flat l η u Rcap Rneck
      hl.ne' hcos hs hformulaCap hformulaNeck,
    CFT.Conformal.static_general A B u hs,
    CFT.CapNeckBridge.xiii1_box_of_traceless Ω box R κ T hΩ hformula htrace hT,
    CFT.Conformal.neck_coordinate l u h0 h1⟩

end CFT.CapNeckFullAssembly
