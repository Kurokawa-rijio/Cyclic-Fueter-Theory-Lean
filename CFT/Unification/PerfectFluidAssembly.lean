/-
  完全流体の連続の式と相対論的 Euler 方程式を一つの定理にまとめる。

  応力 `T^{μν} = (ρ + p)u^μu^ν + pη^{μν}` の保存 `∂_μT^{μν} = 0` と
  規格化 `u·u = −1` を前提として、連続の式と Euler 方程式の両方が
  ℝ⁴ 上の C^∞ 関数で従う。
-/
import CFT.Unification.PerfectFluidSmooth

namespace CFT.SmoothBridge

/-- 種類: 組立て定理（完全流体）。
    強さ: 連続の式 `Σ_μ ∂_μ((ρ + p)u^μ) = Σ_μ u^μ∂_μ p` と
    相対論的 Euler 方程式
    `(ρ + p)Σ_μ u^μ∂_μu^ν = −η^{νν}∂_ν p − u^νΣ_μ u^μ∂_μ p`（すべての `ν`）を
    一つの連言として述べる。保存則の成分形 `divT` と規格化は前提として
    型に明示する。
    仮定: 応力の保存（すべての `ν`）、4 元速度の規格化。
    `ρ`、`p`、`u` は ℝ⁴ 上の C^∞ 関数 -/
theorem perfect_fluid_continuity_euler_smooth (ρ p : Sm 4) (u : Fin 4 → Sm 4)
    (h : ∀ ν, CFT.Fluid.divT (pd 4) ρ p u ν = 0)
    (hn : -(u 0) ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1) :
    (∑ μ, pd 4 μ ((ρ + p) * u μ) = ∑ μ, u μ * pd 4 μ p)
      ∧ ∀ ν, (ρ + p) * (∑ μ, u μ * pd 4 μ (u ν))
          = -(CFT.Fluid.eta ν ν * pd 4 ν p) - u ν * (∑ μ, u μ * pd 4 μ p) :=
  ⟨fluid_energy_smooth ρ p u h hn,
    fun ν => fluid_euler_smooth ρ p u h hn ν⟩

end CFT.SmoothBridge
