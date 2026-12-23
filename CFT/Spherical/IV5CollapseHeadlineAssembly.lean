/-
  有限時間崩壊の組立て

  転回点から出発し、源について `(rW)² ≥ κ`、`2κ ≥ ℓ²` をみたす
  中心の式の正の解は、固有時 `πr₁/2` より長くは続かない。
  帽子については、時間対称な初期値で `a″ = −a` の解は
  `a = ℓ cos η` に限られ、崩壊 `η = π/2` での中心の固有時は
  `ℓ` で、`ℓ < πℓ/2` であり、エネルギー密度 `3/(2a⁴)` は
  `η → π/2⁻` で発散する。
-/
import CFT.Spherical.GoursatEvolutionConstraints

open Real Set Filter Topology

namespace CFT.IV5CollapseHeadline

/-- 種類：組立て定理（有限時間崩壊の上限と帽子の崩壊時刻）。
    強さ：中心の式 `r̈ = acc ℓ r ṙ W` と源の条件
    `κ ≤ W²r²`、`ℓ² ≤ 2κ`、帽子の式 `a″ = −a` と時間対称な
    初期値を入力とする主張。中心の式と帽子の式の場の方程式からの
    導出、源 `W` 自身の発展方程式との連立、特性初期値問題の
    適切性は型に含めない。源の条件は `W = 0` の首を含まないので、
    首の崩壊は含まない。
    仮定：`τ₁ < τ₂`、区間 `[τ₁, τ₂]` で `r > 0`、`r` と `ṙ` の
    微分可能性と中心の式、`ℓ² ≤ 2κ`、各点で `κ ≤ W²r²`、
    `ṙ(τ₁) = 0`、`r(τ₁) = r₁`、`0 < ℓ`、帽子の微分可能性と
    `a″ = −a`、`a(0) = ℓ`、`a′(0) = 0`。
    結論：`τ₂ − τ₁ < πr₁/2` であり、帽子は `a = ℓ cos η`、
    `a(π/2) = 0`、中心の固有時 `ℓ sin η` の微分は `ℓ cos η` で
    崩壊での値は `ℓ`、`ℓ < πℓ/2`、密度 `3/(2(ℓ cos η)⁴)` は
    `η → π/2⁻` で発散する。 -/
theorem iv5_finite_collapse_headline_assembly
    (r rp W A A' : ℝ → ℝ) (l κ τ₁ τ₂ r₁ : ℝ)
    (h12 : τ₁ < τ₂)
    (hpos : ∀ τ ∈ Icc τ₁ τ₂, 0 < r τ)
    (h1 : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt r (rp τ) τ)
    (h2 : ∀ τ ∈ Icc τ₁ τ₂, HasDerivAt rp (CFT.Z9.acc l (r τ) (rp τ) (W τ)) τ)
    (hk : l ^ 2 ≤ 2 * κ)
    (hW : ∀ τ ∈ Icc τ₁ τ₂, κ ≤ W τ ^ 2 * r τ ^ 2)
    (h0 : rp τ₁ = 0) (hr₁ : r τ₁ = r₁)
    (hl : 0 < l)
    (hA1 : ∀ η, HasDerivAt A (A' η) η)
    (hA2 : ∀ η, HasDerivAt A' (-A η) η)
    (hA0 : A 0 = l) (hA0' : A' 0 = 0) :
    τ₂ - τ₁ < π * r₁ / 2
      ∧ (∀ η, A η = l * cos η)
      ∧ A (π / 2) = 0
      ∧ (∀ η, HasDerivAt (fun η => l * sin η) (l * cos η) η)
      ∧ l * sin (π / 2) = l
      ∧ l < π * l / 2
      ∧ Tendsto (fun η => 3 / (2 * (l * cos η) ^ 4)) (𝓝[<] (π / 2)) atTop := by
  have hcap : ∀ η, A η = l * cos η := CFT.S5.cap_unique l A A' hA1 hA2 hA0 hA0'
  refine ⟨CFT.Z9.z9_collapse r rp W l κ τ₁ τ₂ r₁ h12 hpos h1 h2 hk hW h0 hr₁,
    hcap, ?_, fun η => (CFT.S5.cap_proper_time l η).1,
    (CFT.S5.cap_proper_time l (π / 2)).2,
    CFT.S5.t_sing_lt l hl, CFT.S5.cap_crunch l hl⟩
  rw [hcap (π / 2), cos_pi_div_two, mul_zero]

end CFT.IV5CollapseHeadline
