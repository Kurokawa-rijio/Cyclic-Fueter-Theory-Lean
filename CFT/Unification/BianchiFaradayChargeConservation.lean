/-
  Bianchi の恒等式、Faraday の法則、電荷の保存。

  可換な導分 ∂₀, …, ∂₃（∂₀ = ∂_t）をもつ体 S の上で
  F_{μν} = ∂_μA_ν − ∂_νA_μ、E_i = F_{i0}、
  B = (F₂₃, F₃₁, F₁₂) とする。磁気の側は方程式を使わない恒等式である：
  ∇·B = 0 と (∇×E)_i + ∂_tB_i = 0（i = 1, 2, 3）。
  電気の側では、Maxwell の方程式 ∂_μF^{μν} + J^ν = 0（すべての ν）
  から電荷の保存 ∂_tρ + ∇·J = 0（ρ = J⁰）が従う。
-/
import CFT.Unification.MaxwellFromAction

namespace CFT.BianchiFaradayCharge

section

variable {S : Type*} [Field S] [CharZero S]
variable (D : Fin 4 → Derivation ℤ S S) (A J : Fin 4 → S)
variable (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))

/-- 定理（計算・軽）：Faraday の法則の第 2 成分
    (∇×E)₂ + ∂_tB₂ = 0 は恒等式である。
    種類：定理（恒等式）／強さ：偏微分の可換性だけから／仮定：hc -/
theorem faraday_two (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) :
    (D 3 (CFT.Classical.Ef D A 1) - D 1 (CFT.Classical.Ef D A 3))
        + D 0 (CFT.Classical.B2 D A) = 0 := by
  simp only [CFT.Classical.Ef, CFT.Classical.B2, CFT.Classical.F, map_sub,
    hc 3 1, hc 3 0, hc 1 0]
  ring

/-- 定理（計算・軽）：Faraday の法則の第 3 成分
    (∇×E)₃ + ∂_tB₃ = 0 は恒等式である。
    種類：定理（恒等式）／強さ：偏微分の可換性だけから／仮定：hc -/
theorem faraday_three (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x)) :
    (D 1 (CFT.Classical.Ef D A 2) - D 2 (CFT.Classical.Ef D A 1))
        + D 0 (CFT.Classical.B3 D A) = 0 := by
  simp only [CFT.Classical.Ef, CFT.Classical.B3, CFT.Classical.F, map_sub,
    hc 1 2, hc 1 0, hc 2 0]
  ring

/-- 定理（計算・軽）：電荷の保存 ∂_tρ + ∇·J = 0（ρ = J⁰）。
    種類：定理／強さ：Maxwell の方程式の 4 成分すべてから
    （`CFT.Classical.charge_conservation` の成分表示）／
    仮定：hc、すべての ν で EL の式 ∂_μF^{μν} + J^ν = 0 -/
theorem charge_conservation_components
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hEL : ∀ ν, CFT.Classical.EL D A J ν = 0) :
    D 0 (J 0) + (D 1 (J 1) + D 2 (J 2) + D 3 (J 3)) = 0 := by
  have h := CFT.Classical.charge_conservation D A J hc hEL
  rw [Fin.sum_univ_four] at h
  linear_combination h

/-- 組立て定理（計算・軽）：Bianchi の恒等式 ∇·B = 0、Faraday の法則
    (∇×E)_i + ∂_tB_i = 0（i = 1, 2, 3）、電荷の保存
    ∂_tρ + ∇·J = 0（ρ = J⁰）。
    種類：組立て定理／強さ：磁気の側は恒等式
    （`CFT.Classical.bianchi_div`・`CFT.Classical.faraday`・
    `faraday_two`・`faraday_three`）、電荷の保存は Maxwell の方程式から
    （`charge_conservation_components`）／
    仮定：hc（偏微分の可換性）、すべての ν で EL の式
    ∂_μF^{μν} + J^ν = 0（電荷の保存にのみ使う） -/
theorem bianchi_faraday_charge_conservation
    (hc : ∀ μ ν x, D μ (D ν x) = D ν (D μ x))
    (hEL : ∀ ν, CFT.Classical.EL D A J ν = 0) :
    (D 1 (CFT.Classical.B1 D A) + D 2 (CFT.Classical.B2 D A)
        + D 3 (CFT.Classical.B3 D A) = 0)
      ∧ ((D 2 (CFT.Classical.Ef D A 3) - D 3 (CFT.Classical.Ef D A 2))
          + D 0 (CFT.Classical.B1 D A) = 0)
      ∧ ((D 3 (CFT.Classical.Ef D A 1) - D 1 (CFT.Classical.Ef D A 3))
          + D 0 (CFT.Classical.B2 D A) = 0)
      ∧ ((D 1 (CFT.Classical.Ef D A 2) - D 2 (CFT.Classical.Ef D A 1))
          + D 0 (CFT.Classical.B3 D A) = 0)
      ∧ (D 0 (J 0) + (D 1 (J 1) + D 2 (J 2) + D 3 (J 3)) = 0) :=
  ⟨CFT.Classical.bianchi_div D A hc,
    CFT.Classical.faraday D A hc,
    faraday_two D A hc,
    faraday_three D A hc,
    charge_conservation_components D A J hc hEL⟩

end

end CFT.BianchiFaradayCharge
