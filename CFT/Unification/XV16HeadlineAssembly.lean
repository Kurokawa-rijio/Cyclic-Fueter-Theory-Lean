/-
  首の近くの JT 重力の照合の見出しの連言。

  Φ = r²、W = 0 で縮約したポテンシャル U(Φ) = 2 − 2ℓ²/Φ は
  首 Φ = ℓ² で消え、U′(ℓ²) = 2/ℓ²、U′(ℓ²)ℓ² = 2 である。
  Φ = ℓ²(1 + φ) での密度 (ΦR + U(Φ))/(4G) の積分は、位相の項
  (ℓ²/4G)∫R、JT の項 (ℓ²/4G)∫φ(R + 2/ℓ²)、余りの積分の和に
  厳密に等しい。ここで測度は √−h d²x に対応するものとし、
  ∫R = 4π という同定を入力として明示すると、位相の項は
  πℓ²/G になる。W のポテンシャルは −2 + 4W² − 2W⁴ であり、
  無次元質量の同定を入力として明示すると m²ℓ² = −1 で、
  Δ(Δ − 1) = −1 に実の解はない。

  密度への縮約そのもの、運動項 (∇Φ)²/(2Φ) と境界の項、
  ∫R = 4π の同定の導出、πℓ²/G をエントロピーと読む同定、
  線形化した方程式から無次元質量を読む同定の導出は主張の外に
  置く。
-/
import CFT.Unification.JTNeckAssembly
import CFT.Quantum.NeckWModeDimensionAssembly

open Real MeasureTheory

namespace CFT.XV16Headline

/-- 種類：組立て定理（首の近くの JT 重力の照合の見出しの連言）。
    強さ：ポテンシャルの首での値と傾き、密度の積分の厳密な
    分解（余りまで）、位相の項の値、W のポテンシャル、
    無次元質量と実の Δ の不存在を一つの連言として述べる。
    測度は √−h d²x に対応するものとし、∫R = 4π の同定と
    無次元質量の同定は仮定として明示する。密度への縮約、
    運動項と境界の項、エントロピーとの同定は含めない。
    仮定：ℓ ≠ 0、G ≠ 0、全点で 1 + φ ≠ 0、三つの密度の
    可積分性、∫R = 4π、μ = m²ℓ²、
    μ = −(W(1 − W²) の W = 0 での微分)。
    結論：U(Φ) = 2 − 2ℓ²/Φ、U(ℓ²) = 0、U′(ℓ²) = 2/ℓ²、
    U′(ℓ²)ℓ² = 2、密度の積分は位相の項と JT の項から余りの
    積分を引いたものに等しく、位相の項は πℓ²/G、W の
    ポテンシャルは −2 + 4W² − 2W⁴、m²ℓ² = −1、
    Δ(Δ − 1) ≠ −1 -/
theorem xv16_headline_assembly {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (R φ : α → ℝ) (l G W m2 μdim Δ : ℝ)
    (hl : l ≠ 0) (hG : G ≠ 0) (hφ : ∀ x, 1 + φ x ≠ 0)
    (hIntTop : Integrable (fun x => l ^ 2 / (4 * G) * R x) μ)
    (hIntJT : Integrable
      (fun x => l ^ 2 / (4 * G) * φ x * (R x + 2 / l ^ 2)) μ)
    (hIntRem : Integrable
      (fun x => 1 / (4 * G) * (2 * (φ x) ^ 2 / (1 + φ x))) μ)
    (hGB : ∫ x, R x ∂μ = 4 * π)
    (hμ : μdim = m2 * l ^ 2)
    (hid : μdim = -deriv (fun W : ℝ => W * (1 - W ^ 2)) 0) :
    (∀ Φ : ℝ, CFT.JT.U l Φ = 2 - 2 * l ^ 2 / Φ)
      ∧ CFT.JT.U l (l ^ 2) = 0
      ∧ HasDerivAt (CFT.JT.U l) (2 / l ^ 2) (l ^ 2)
      ∧ (2 / l ^ 2) * l ^ 2 = 2
      ∧ (∫ x, (l ^ 2 * (1 + φ x) * R x
            + CFT.JT.U l (l ^ 2 * (1 + φ x))) / (4 * G) ∂μ)
          = (∫ x, l ^ 2 / (4 * G) * R x ∂μ)
            + (∫ x, l ^ 2 / (4 * G) * φ x * (R x + 2 / l ^ 2) ∂μ)
            - (∫ x, 1 / (4 * G) * (2 * (φ x) ^ 2 / (1 + φ x)) ∂μ)
      ∧ (∫ x, l ^ 2 / (4 * G) * R x ∂μ) = π * l ^ 2 / G
      ∧ -2 * l ^ 2 * (1 - W ^ 2) ^ 2 / l ^ 2 = -2 + 4 * W ^ 2 - 2 * W ^ 4
      ∧ m2 * l ^ 2 = -1
      ∧ Δ * (Δ - 1) ≠ -1 := by
  have hneck := CFT.JTNeck.xv16_jt_neck_assembly l G 0 0 W Δ hl hG
    (by norm_num)
  have hmass := CFT.NeckWModeAssembly.neck_w_mode_mass_dimension
    m2 l μdim hμ hid
  have hpoint : ∀ x, (l ^ 2 * (1 + φ x) * R x
        + CFT.JT.U l (l ^ 2 * (1 + φ x))) / (4 * G)
      = l ^ 2 / (4 * G) * R x
        + l ^ 2 / (4 * G) * φ x * (R x + 2 / l ^ 2)
        - 1 / (4 * G) * (2 * (φ x) ^ 2 / (1 + φ x)) :=
    fun x => CFT.CanonicalQuantumFamous.xv16_jt_density_expansion
      l G (R x) (φ x) hl hG (hφ x)
  have hint : (∫ x, (l ^ 2 * (1 + φ x) * R x
          + CFT.JT.U l (l ^ 2 * (1 + φ x))) / (4 * G) ∂μ)
      = (∫ x, l ^ 2 / (4 * G) * R x ∂μ)
        + (∫ x, l ^ 2 / (4 * G) * φ x * (R x + 2 / l ^ 2) ∂μ)
        - (∫ x, 1 / (4 * G) * (2 * (φ x) ^ 2 / (1 + φ x)) ∂μ) := by
    have hsub := integral_sub (μ := μ)
      (f := fun x => l ^ 2 / (4 * G) * R x
        + l ^ 2 / (4 * G) * φ x * (R x + 2 / l ^ 2))
      (g := fun x => 1 / (4 * G) * (2 * (φ x) ^ 2 / (1 + φ x)))
      (hIntTop.add hIntJT) hIntRem
    have hadd := integral_add (μ := μ) hIntTop hIntJT
    rw [integral_congr_ae (Filter.Eventually.of_forall hpoint), hsub, hadd]
  have htop : (∫ x, l ^ 2 / (4 * G) * R x ∂μ) = π * l ^ 2 / G := by
    rw [integral_mul_left, hGB]
    exact CFT.FAM.fam_jt_S0 G l hG
  exact ⟨fun Φ => rfl, hneck.1, hneck.2.1, hneck.2.2.1, hint, htop,
    hneck.2.2.2.2.2.1, hmass.2.1, hneck.2.2.2.2.2.2⟩

end CFT.XV16Headline
