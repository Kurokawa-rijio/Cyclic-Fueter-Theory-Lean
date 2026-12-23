/-
  不変な配位と正則性、帽子の非不変性、首の不変性

  球対称な部門の三つの共形 Killing ベクトル場に対する作用は、
  倍率 `Ω(η, χ)` については `δΩ = ξ(Ω) + φΩ`、プロファイル
  `W(η, χ)` についてはスカラーとして `δW = ξ(W)` と置く。
  この表示のもとでは、`ξ₀` と `ξ₁` で不変な倍率は `η` によらず、
  開区間 `(0, π)` では面積半径 `r = Ω sin χ` が定数であり、
  `Ω = a/sin χ` の形に限られ、`ξ₂` での不変性も従う。極を含めて
  正則（すべての `χ` で微分可能）な不変な倍率は恒等的に `0` である。
  帽子 `Ω = ℓ cos η`、`W = cos χ` は不変ではなく、首
  `Ω = ℓ/sin χ`、`W = 0` は三つの生成子すべてで不変で、面積半径は
  定数 `ℓ` であり、首の座標は両端の極で無限遠へ発散する。

  ここでは、`δΩ`、`δW` の表示が計量と Yang–Mills 場のゲージ作用から
  出ることと、球対称なアンザッツ自体は扱わない。作用の表示は
  定義として型に明示し、有限の流れによる軌道の記述は含まない。
-/
import CFT.Quantum.NeckInvariantConfiguration
import CFT.Spherical.CapNeckFullAssembly

open Real Set Filter Topology

namespace CFT.XV5InvariantAssembly

/-- 種類：組立て定理（不変な配位、正則な配位、帽子、首）。
    強さ：不変性は `ξ₀` と `ξ₁` での `δΩ = 0` から述べ、`ξ₂` での
    不変性は結論として従う。分類では `χ` 方向の微分可能性は
    開区間 `(0, π)` の上だけを仮定するので、極で特異な首の形は
    排除されない。正則性の主張では極を含むすべての `χ` での
    微分可能性を仮定する。帽子の非不変性は無限小の作用が
    消えないことまでであり、有限の流れの記述は含まない。
    仮定：`ℓ > 0`。
    結論：不変な倍率は開区間上で `Ω = a/sin χ` で面積半径が
    定数 `a` であり、正則な不変な倍率は恒等的に `0` であり、
    帽子への `ξ₁` の作用は `δΩ`、`δW` ともに消えず、首と
    `W = 0` は三つの生成子すべてで不変で面積半径は `ℓ` であり、
    首の座標は両端の極で `-∞` と `+∞` へ発散する -/
theorem xv5_invariant_regular_cap_neck (l : ℝ) (hl : 0 < l) :
    (∀ {Ω Ωe Ωc : ℝ → ℝ → ℝ},
        (∀ η χ, HasDerivAt (fun t => Ω t χ) (Ωe η χ) η)
        → (∀ η χ, χ ∈ Ioo 0 π
            → HasDerivAt (fun t => Ω η t) (Ωc η χ) χ)
        → (∀ η χ, CFT.NeckInvariant.deltaOmega 1 0 0
            (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
        → (∀ η χ, χ ∈ Ioo 0 π
            → CFT.NeckInvariant.deltaOmega (sin η * cos χ)
                (cos η * sin χ) (cos η * cos χ)
                (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
        → ∃ a, (∀ η χ, χ ∈ Ioo 0 π
              → Ω η χ = a / sin χ ∧ Ω η χ * sin χ = a)
            ∧ ∀ η χ, χ ∈ Ioo 0 π
              → CFT.NeckInvariant.deltaOmega (cos η * cos χ)
                  (-(sin η * sin χ)) (-(sin η * cos χ))
                  (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
      ∧ (∀ {Ω Ωe Ωc : ℝ → ℝ → ℝ},
          (∀ η χ, HasDerivAt (fun t => Ω t χ) (Ωe η χ) η)
          → (∀ η χ, HasDerivAt (fun t => Ω η t) (Ωc η χ) χ)
          → (∀ η χ, CFT.NeckInvariant.deltaOmega 1 0 0
              (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
          → (∀ η χ, CFT.NeckInvariant.deltaOmega (sin η * cos χ)
              (cos η * sin χ) (cos η * cos χ)
              (Ωe η χ) (Ωc η χ) (Ω η χ) = 0)
          → ∀ η χ, Ω η χ = 0)
      ∧ (CFT.NeckInvariant.deltaOmega (sin 0 * cos 0)
            (cos 0 * sin 0) (cos 0 * cos 0)
            (-(l * sin 0)) 0 (l * cos 0) ≠ 0
          ∧ CFT.NeckInvariant.deltaW (sin 0 * cos (π / 2))
              (cos 0 * sin (π / 2)) 0 (-sin (π / 2)) ≠ 0)
      ∧ (∀ η χ, sin χ ≠ 0
          → CFT.NeckInvariant.deltaOmega 1 0 0
                0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0
            ∧ CFT.NeckInvariant.deltaOmega (sin η * cos χ)
                (cos η * sin χ) (cos η * cos χ)
                0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0
            ∧ CFT.NeckInvariant.deltaOmega (cos η * cos χ)
                (-(sin η * sin χ)) (-(sin η * cos χ))
                0 (-(l * cos χ) / sin χ ^ 2) (l / sin χ) = 0
            ∧ (∀ A B : ℝ, CFT.NeckInvariant.deltaW A B 0 0 = 0)
            ∧ (l / sin χ) * sin χ = l)
      ∧ (Tendsto (fun u => l * Real.log (Real.tan (u / 2)))
            (𝓝[>] 0) atBot
          ∧ Tendsto (fun u => l * Real.log (Real.tan (u / 2)))
              (𝓝[<] π) atTop) := by
  refine ⟨?_, ?_, CFT.NeckInvariant.cap_not_invariant l hl.ne', ?_,
    CFT.CapNeckFullAssembly.neck_coordinate_tendsto_ends hl⟩
  · intro Ω Ωe Ωc hΩe hΩc hinv0 hinv1
    have hΩe0 : ∀ η χ, Ωe η χ = 0 := by
      intro η χ
      have h := hinv0 η χ
      rwa [CFT.NeckInvariant.deltaOmega_xi0] at h
    have hstatic : ∀ η χ, Ω η χ = Ω 0 χ := by
      intro η χ
      exact is_const_of_deriv_eq_zero
        (fun t => (hΩe t χ).differentiableAt)
        (fun t => by rw [(hΩe t χ).deriv]; exact hΩe0 t χ) η 0
    have hbracket : ∀ η χ, χ ∈ Ioo 0 π
        → sin χ * Ωc η χ + cos χ * Ω η χ = 0 := by
      intro η χ hχ
      have h := hinv1 0 χ hχ
      rw [CFT.NeckInvariant.deltaOmega_xi1] at h
      have hb0 : sin χ * Ωc 0 χ + cos χ * Ω 0 χ = 0 := by
        simpa using h
      have hΩc_eq : Ωc η χ = Ωc 0 χ := by
        have h1 := (hΩc η χ hχ).deriv
        have h2 := (hΩc 0 χ hχ).deriv
        have hfun : (fun t => Ω η t) = (fun t => Ω 0 t) :=
          funext fun t => hstatic η t
        rw [hfun] at h1
        rw [← h1]
        exact h2
      rw [hΩc_eq, hstatic η χ]
      exact hb0
    obtain ⟨a, ha, -⟩ :=
      CFT.ClaimAssemblyXV.xv7_neck_unique_and_invariant
        (Ω := fun χ => Ω 0 χ) (Ωc := fun χ => Ωc 0 χ)
        (fun χ hχ => hΩc 0 χ hχ)
        (fun χ hχ => hbracket 0 χ hχ)
    refine ⟨a, fun η χ hχ => ⟨?_, ?_⟩, fun η χ hχ => ?_⟩
    · rw [hstatic η χ]
      exact ha χ hχ
    · rw [hstatic η χ, ha χ hχ]
      exact div_mul_cancel₀ a
        (sin_pos_of_pos_of_lt_pi hχ.1 hχ.2).ne'
    · rw [CFT.NeckInvariant.deltaOmega_xi2, hΩe0 η χ,
        hbracket η χ hχ]
      ring
  · intro Ω Ωe Ωc hΩe hΩc hinv0 hinv1
    exact CFT.NeckInvariant.invariant_regular_omega_eq_zero
      hΩe hΩc hinv0 hinv1
  · intro η χ hs
    have h := CFT.NeckInvariant.neck_invariant_all l η χ hs
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      div_mul_cancel₀ l hs⟩

end CFT.XV5InvariantAssembly
