/-
  III.4 の組立て：a = ℓ と「首は平坦に開けない」を一つの定理にまとめる。

  * `CFT.AlphaIII.a_eq_l`：接合で M₂ が連続なら、キャップの半径は a = ℓ。
  * `CFT.Glue.no_flat_from_constraints`：区間 [s₀, s₁] で拘束方程式・閉じ込められていないこと
    |r K_T| ≤ r′・優勢エネルギー |J| ≤ ρ を仮定し、s₀ で境界的（r′² = r²K_T²）かつ r(s₀) > 0 なら、
    区間のすべての点で質量 M = r(1 − r′² + r²K_T²) ≠ 0。
  ここでは、平坦（r′ = 1、K_T = 0）なら M = 0 であることを使い、区間のどの点でも平坦にならないことを導く。
-/
import CFT.Junction.CapNeckGluing
import CFT.Junction.DumbbellJunctionNecessity

namespace CFT.NeckNoFlat

open Set

/-- III.4（組立て定理・中）：接合で M₂ が連続なら a = ℓ であり、さらに拘束方程式・
    閉じ込められていないこと・優勢エネルギー・s₀ で境界的・r(s₀) > 0 のもとでは、
    区間 [s₀, s₁] のどの点でも平坦（r′ = 1 かつ K_T = 0）にならない。
    種類：組立て定理／強さ：区間全体の主張／仮定：拘束方程式（場の式）、|rK_T| ≤ r′、|J| ≤ ρ、
    r′(s₀)² = r(s₀)²K_T(s₀)²、r(s₀) > 0、M の定義 -/
theorem neck_radius_and_no_flat (a l : ℝ)
    (hcont : a * Real.sin (Real.pi / 2) ^ 3 = l * (1 - 0 ^ 2 + l ^ 2 * 0 ^ 2))
    (r rp rpp a' KT KTp ρ J M : ℝ → ℝ) (s0 s1 : ℝ)
    (hM : ∀ s, M s = r s * (1 - rp s ^ 2 + r s ^ 2 * KT s ^ 2))
    (hr0 : ∀ s ∈ Icc s0 s1, r s ≠ 0)
    (d1 : ∀ s ∈ Icc s0 s1, HasDerivAt r (rp s) s)
    (d2 : ∀ s ∈ Icc s0 s1, HasDerivAt rp (rpp s) s)
    (d3 : ∀ s ∈ Icc s0 s1, HasDerivAt KT (KTp s) s)
    (hH : ∀ s ∈ Icc s0 s1, 2 * (1 - rp s ^ 2 - 2 * r s * rpp s) / r s ^ 2
      + 4 * a' s * KT s + 2 * KT s ^ 2 = 2 * ρ s)
    (hMom : ∀ s ∈ Icc s0 s1, 2 * (rp s / r s) * (a' s - KT s) - 2 * KTp s = J s)
    (hunt : ∀ s ∈ Icc s0 s1, |r s * KT s| ≤ rp s)
    (hdec : ∀ s ∈ Icc s0 s1, |J s| ≤ ρ s)
    (hmarg : rp s0 ^ 2 = r s0 ^ 2 * KT s0 ^ 2) (hpos : 0 < r s0) :
    a = l ∧ (∀ s ∈ Icc s0 s1, M s ≠ 0) ∧ (∀ s ∈ Icc s0 s1, ¬ (rp s = 1 ∧ KT s = 0)) := by
  have hne := CFT.Glue.no_flat_from_constraints r rp rpp a' KT KTp ρ J M s0 s1 hM hr0 d1 d2 d3
    hH hMom hunt hdec hmarg hpos
  refine ⟨CFT.AlphaIII.a_eq_l a l hcont, hne, ?_⟩
  rintro s hs ⟨h1, h2⟩
  apply hne s hs
  rw [hM s, h1, h2]
  ring

end CFT.NeckNoFlat
