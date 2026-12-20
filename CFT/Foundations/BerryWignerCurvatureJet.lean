/-
  Berry 接続と Wigner 接続の曲率の閉じた形（ジェットの水準）。

  接続を `A p a b`（`b = 0`）、その微分のジェットを `dA p a a' 0` とする。
  運動量が質量殻 `p₀² + p₁² + p₂² = E² − m²`（`E > m > 0`）の上にあるとき、
  Wigner 係数 `a = −1/(2m(E+m))`、`a' = 1/(4mE(E+m)²)` に対する曲率の三成分は
  閉じた形 `FWc m E p` に一致し、Berry 係数 `a = 1/(2E(E+m))`、
  `a' = −(2E+m)/(4E³(E+m)²)` に対する曲率の三成分は `FBc m E p` に一致する。

  ここで示すのはジェット（点での接続と微分の値）に対する同定である。
  接続を運動量の滑らかな関数として与え、その偏微分がこのジェットに一致することの
  同定は含まない。
-/
import CFT.Foundations.BerryWignerNotGauge

namespace CFT.BerryWignerJet

open CFT.AlphaI_AW CFT.BerryWignerGauge

/-- Wigner 接続の曲率のジェットは閉じた形 `FWc` に一致する。
    仮定：`0 < m < E`、質量殻 `p₀² + p₁² + p₂² = E² − m²` -/
theorem wigner_curvature_jet (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (p : Fin 3 → ℂ)
    (hs : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ((E ^ 2 - m ^ 2 : ℝ) : ℂ)) :
    F p ((-1 / (2 * m * (E + m)) : ℝ) : ℂ) ((1 / (4 * m * E * (E + m) ^ 2) : ℝ) : ℂ) 0 0 1 2
        = FWc m E p 0 ∧
      F p ((-1 / (2 * m * (E + m)) : ℝ) : ℂ) ((1 / (4 * m * E * (E + m) ^ 2) : ℝ) : ℂ) 0 0 2 0
        = FWc m E p 1 ∧
      F p ((-1 / (2 * m * (E + m)) : ℝ) : ℂ) ((1 / (4 * m * E * (E + m) ^ 2) : ℝ) : ℂ) 0 0 0 1
        = FWc m E p 2 := by
  have hE : 0 < E := lt_trans hm hEm
  obtain ⟨h1, h2, h3⟩ := curv_formula p
    ((-1 / (2 * m * (E + m)) : ℝ) : ℂ) ((1 / (4 * m * E * (E + m) ^ 2) : ℝ) : ℂ) 0 0
  obtain ⟨hw1, hw2⟩ := wigner_coeffs m E hm hE
  have hα : 2 * (((-1 / (2 * m * (E + m)) : ℝ) : ℂ)
      + ((1 / (4 * m * E * (E + m) ^ 2) : ℝ) : ℂ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (0 : ℂ) ^ 2) = ((-1 / (2 * m * E) : ℝ) : ℂ) := by
    rw [hs]
    exact_mod_cast hw1
  have hβ : -2 * (((-1 / (2 * m * (E + m)) : ℝ) : ℂ) ^ 2
      + ((1 / (4 * m * E * (E + m) ^ 2) : ℝ) : ℂ))
      = ((-1 / (2 * m ^ 2 * E * (E + m)) : ℝ) : ℂ) := by
    exact_mod_cast hw2
  have hγ : 2 * (((-1 / (2 * m * (E + m)) : ℝ) : ℂ) * 0 + 0) = 0 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simp only [hα, hβ, hγ, FWc]
  · rw [h2]; simp only [hα, hβ, hγ, FWc]
  · rw [h3]; simp only [hα, hβ, hγ, FWc]

/-- Berry 接続の曲率のジェットは閉じた形 `FBc` に一致する。
    仮定：`0 < m < E`、質量殻 `p₀² + p₁² + p₂² = E² − m²` -/
theorem berry_curvature_jet (m E : ℝ) (hm : 0 < m) (hEm : m < E)
    (p : Fin 3 → ℂ)
    (hs : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ((E ^ 2 - m ^ 2 : ℝ) : ℂ)) :
    F p ((1 / (2 * E * (E + m)) : ℝ) : ℂ) ((-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2) : ℝ) : ℂ) 0 0 1 2
        = FBc m E p 0 ∧
      F p ((1 / (2 * E * (E + m)) : ℝ) : ℂ) ((-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2) : ℝ) : ℂ) 0 0 2 0
        = FBc m E p 1 ∧
      F p ((1 / (2 * E * (E + m)) : ℝ) : ℂ) ((-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2) : ℝ) : ℂ) 0 0 0 1
        = FBc m E p 2 := by
  have hE : 0 < E := lt_trans hm hEm
  obtain ⟨h1, h2, h3⟩ := curv_formula p
    ((1 / (2 * E * (E + m)) : ℝ) : ℂ) ((-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2) : ℝ) : ℂ) 0 0
  obtain ⟨hb1, hb2⟩ := berry_coeffs m E hm hE
  have hα : 2 * (((1 / (2 * E * (E + m)) : ℝ) : ℂ)
      + ((-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2) : ℝ) : ℂ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)
      - (0 : ℂ) ^ 2) = ((m / (2 * E ^ 3) : ℝ) : ℂ) := by
    rw [hs]
    exact_mod_cast hb1
  have hβ : -2 * (((1 / (2 * E * (E + m)) : ℝ) : ℂ) ^ 2
      + ((-(2 * E + m) / (4 * E ^ 3 * (E + m) ^ 2) : ℝ) : ℂ))
      = ((1 / (2 * E ^ 3 * (E + m)) : ℝ) : ℂ) := by
    exact_mod_cast hb2
  have hγ : 2 * (((1 / (2 * E * (E + m)) : ℝ) : ℂ) * 0 + 0) = 0 := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; simp only [hα, hβ, hγ, FBc]
  · rw [h2]; simp only [hα, hβ, hγ, FBc]
  · rw [h3]; simp only [hα, hβ, hγ, FBc]

end CFT.BerryWignerJet
