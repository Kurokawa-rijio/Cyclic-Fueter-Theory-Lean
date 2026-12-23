/-
  球対称な熱力学の見出しの連言。

  表面重力を κ = F′/2 とし、動径座標を r = r₊ + κρ²/2 と
  置く。地平線近くで F の値が線形近似 2κ(r − r₊) に一致
  すること、原点で滑らかであることの要請 κβ = 2π、見かけの
  地平線に沿った半径の変化率の式 (B/r_uv)r_u は仮定として
  型に明示する。線形近似の導出（Taylor 展開）、係数を
  ユークリッド化した計量 F dτ² + dr²/F の係数と読む同定、
  滑らかさを要請すること自体、変化率の式の導出は主張の外に
  置く。τ 方向の係数が (κρ)²、動径方向の係数の比
  (dr/dρ)²/F が 1 になること、滑らかさの条件から周期
  β = 4π/F′ と温度 1/β = F′/(4π) が出ること、第二法則の
  符号を一つの連言として述べる。
-/
import CFT.Spherical.XV28ThermoAssembly

open Real

namespace CFT.XV28Headline

/-- 種類：組立て定理（球対称な熱力学の見出しの連言）。
    強さ：表面重力 κ = F′/2、座標の置き方 r = r₊ + κρ²/2、
    線形近似の値の一致、滑らかさの条件 κβ = 2π、半径の
    変化率の式 (B/r_uv)r_u が与えられた上での主張である。
    線形近似の導出、ユークリッド化した計量との同定、
    滑らかさを要請すること自体、変化率の式の導出は含まない。
    仮定：F′ ≠ 0、ρ ≠ 0、F(r(ρ)) = 2κ(r(ρ) − r₊)、
    κβ = 2π、エネルギーの流入 B ≥ 0、r_uv < 0、r_u < 0、
    半径 r ≥ 0。
    結論：τ 方向の係数 F(r(ρ)) は (κρ)² に等しく、動径方向
    の係数の比 (dr/dρ)²/F(r(ρ)) は 1 であり、周期は
    β = 4π/F′、温度は 1/β = F′/(4π) であり、半径の変化率
    (B/r_uv)r_u と面積 4πr² の変化率 8πr(B/r_uv)r_u は
    負にならない -/
theorem xv28_headline_assembly (F : ℝ → ℝ) (F' β B ruv ru r rp ρ : ℝ)
    (hF : F' ≠ 0) (hρ : ρ ≠ 0)
    (hlin : F (rp + (F' / 2) * ρ ^ 2 / 2)
      = 2 * (F' / 2) * ((rp + (F' / 2) * ρ ^ 2 / 2) - rp))
    (hsmooth : (F' / 2) * β = 2 * π)
    (hB : 0 ≤ B) (hruv : ruv < 0) (hru : ru < 0) (hr : 0 ≤ r) :
    (F (rp + (F' / 2) * ρ ^ 2 / 2) = ((F' / 2) * ρ) ^ 2
      ∧ (deriv (fun x : ℝ => rp + (F' / 2) * x ^ 2 / 2) ρ) ^ 2
          / F (rp + (F' / 2) * ρ ^ 2 / 2) = 1)
    ∧ (β = 4 * π / F' ∧ 1 / β = F' / (4 * π))
    ∧ 0 ≤ B / ruv * ru
    ∧ 0 ≤ 8 * π * r * (B / ruv * ru) := by
  have h := CFT.XV28Assembly.xv28_thermodynamics_assembly
    F' β B ruv ru r rp ρ hF hρ hsmooth hB hruv hru hr
  refine ⟨⟨?_, ?_⟩, h.2.1, CFT.SC.sc_second_law B ruv ru hB hruv hru, h.2.2⟩
  · rw [hlin]; exact h.1.1
  · rw [hlin]; exact h.1.2

end CFT.XV28Headline
