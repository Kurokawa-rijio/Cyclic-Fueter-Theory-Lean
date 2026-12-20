/-
  完全流体の連続の式と相対論的 Euler 方程式を、ℝ⁴ 上の C^∞ 関数で述べる。

  抽象版（`CFT.Fluid.fluid_energy`、`CFT.Fluid.fluid_euler`）は可換環と
  有理数の作用（規格化 u·u = −1 の微分で 2 で割る段）の上で証明されている。
  有理数の作用を定数関数として実現すれば（`ratAlgebraSm`）、偏微分 `pd 4` と
  合わせてそのまま実関数に下りる。
-/
import CFT.Foundations.SmoothFunctionRationalAlgebra
import CFT.Unification.RelativisticFluidMHD

namespace CFT.SmoothBridge

/-- 完全流体の連続の式を ℝ⁴ 上の C^∞ 関数で：
    応力 T^{μν} = (ρ + p)u^μu^ν + pη^{μν} の保存 ∂_μT^{μν} = 0（すべての ν）と
    規格化 −(u⁰)² + (u¹)² + (u²)² + (u³)² = −1 から、
    Σ_μ ∂_μ((ρ + p)u^μ) = Σ_μ u^μ∂_μ p。
    種類: 定理 ／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: 応力の保存、4 元速度の規格化。ρ、p、u は C^∞ 関数 -/
theorem fluid_energy_smooth (ρ p : Sm 4) (u : Fin 4 → Sm 4)
    (h : ∀ ν, CFT.Fluid.divT (pd 4) ρ p u ν = 0)
    (hn : -(u 0) ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1) :
    ∑ μ, pd 4 μ ((ρ + p) * u μ) = ∑ μ, u μ * pd 4 μ p := by
  letI := ratAlgebraSm 4
  exact CFT.Fluid.fluid_energy (pd 4) ρ p u h hn

/-- 完全流体の相対論的 Euler 方程式を ℝ⁴ 上の C^∞ 関数で：
    応力の保存と規格化から
    (ρ + p)Σ_μ u^μ∂_μu^ν = −η^{νν}∂_ν p − u^νΣ_μ u^μ∂_μ p。
    種類: 定理 ／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: 応力の保存、4 元速度の規格化。ρ、p、u は C^∞ 関数 -/
theorem fluid_euler_smooth (ρ p : Sm 4) (u : Fin 4 → Sm 4)
    (h : ∀ ν, CFT.Fluid.divT (pd 4) ρ p u ν = 0)
    (hn : -(u 0) ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1) (ν : Fin 4) :
    (ρ + p) * (∑ μ, u μ * pd 4 μ (u ν))
      = -(CFT.Fluid.eta ν ν * pd 4 ν p) - u ν * (∑ μ, u μ * pd 4 μ p) := by
  letI := ratAlgebraSm 4
  exact CFT.Fluid.fluid_euler (pd 4) ρ p u h hn ν

end CFT.SmoothBridge
