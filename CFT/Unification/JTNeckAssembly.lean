/-
  首の近くの JT 重力の組立て。

  Φ = r²、W = 0 で縮約したポテンシャルは U(Φ) = 2 − 2ℓ²/Φ である。
  首 Φ = ℓ² では U = 0、U′ = 2/ℓ²、すなわち U′ℓ² = 2 であり、
  Φ = ℓ²(1 + φ) での密度 (ΦR + U(Φ))/(4G) は位相の項
  (ℓ²/4G)R と JT の項 (ℓ²/4G)φ(R + 2/ℓ²) と余りの和に厳密に等しい。
  位相の項の係数に 4π を掛けると πℓ²/G になる。W のポテンシャルは
  −2 + 4W² − 2W⁴ であり、Δ(Δ − 1) = −1 に実の解はない。

  密度から作用の積分の形への読み替え、∫√−h R = 4π という同定、
  πℓ²/G をエントロピーと読む同定、W の二次の係数を m²ℓ² = −1 と
  読む同定は、ここでは証明せず、読み替えの範囲として明記する。
  運動項 (∇Φ)²/(2Φ) と境界の項も密度には含めない。
-/
import CFT.Unification.CanonicalQuantumFamousAssembly

open Real

namespace CFT.JTNeck

/-- 種類：組立て定理（首の特徴付け）。
    強さ：定数の Φ についての二つの方程式、計量の方程式 U(Φ) = 0 と
    Φ の方程式 R₂ + U′(Φ) = 0（U′(Φ) = 2ℓ²/Φ²）の組が、首
    Φ = ℓ²、R₂ = −2/ℓ² と同値であることを述べる。方程式そのものの
    導出は主張の外。
    仮定：ℓ ≠ 0、Φ ≠ 0。
    結論：U(Φ) = 0 かつ R₂ + 2ℓ²/Φ² = 0 であることと、
    Φ = ℓ² かつ R₂ = −2/ℓ² であることは同値 -/
theorem xv16_neck_characterization (l Φ R2 : ℝ) (hl : l ≠ 0) (hΦ : Φ ≠ 0) :
    (CFT.JT.U l Φ = 0 ∧ R2 + 2 * l ^ 2 / Φ ^ 2 = 0)
      ↔ (Φ = l ^ 2 ∧ R2 = -2 / l ^ 2) := by
  constructor
  · intro h
    exact CFT.JT.neck_exact l Φ R2 hl hΦ h.1 h.2
  · intro h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · exact CFT.FAM.fam_jt_U0 l hl
    · field_simp <;> ring

/-- 種類：組立て定理（首の近くの JT 重力、密度の形）。
    強さ：首の条件、密度の厳密な分解（余りまで）、位相の項の係数、
    W のポテンシャル、実の Δ の不存在を一つの連言として述べる。
    作用の積分の形、エントロピーとの同定、W の質量の読み替えは
    主張に含めない。
    仮定：ℓ ≠ 0、G ≠ 0、1 + φ ≠ 0。Φ = ℓ²(1 + φ)、
    U(Φ) = 2 − 2ℓ²/Φ。
    結論：U(ℓ²) = 0、U′(ℓ²) = 2/ℓ²、U′(ℓ²)ℓ² = 2、
    (ΦR + U(Φ))/(4G) = (ℓ²/4G)R + (ℓ²/4G)φ(R + 2/ℓ²)
    − (1/4G)·2φ²/(1 + φ)、(ℓ²/4G)·4π = πℓ²/G、
    W のポテンシャルは −2 + 4W² − 2W⁴、Δ(Δ − 1) ≠ −1 -/
theorem xv16_jt_neck_assembly (l G R φ W Δ : ℝ)
    (hl : l ≠ 0) (hG : G ≠ 0) (hφ : 1 + φ ≠ 0) :
    CFT.JT.U l (l ^ 2) = 0
    ∧ HasDerivAt (CFT.JT.U l) (2 / l ^ 2) (l ^ 2)
    ∧ (2 / l ^ 2) * l ^ 2 = 2
    ∧ (l ^ 2 * (1 + φ) * R + CFT.JT.U l (l ^ 2 * (1 + φ))) / (4 * G)
        = l ^ 2 / (4 * G) * R + l ^ 2 / (4 * G) * φ * (R + 2 / l ^ 2)
          - 1 / (4 * G) * (2 * φ ^ 2 / (1 + φ))
    ∧ l ^ 2 / (4 * G) * (4 * π) = π * l ^ 2 / G
    ∧ -2 * l ^ 2 * (1 - W ^ 2) ^ 2 / l ^ 2 = -2 + 4 * W ^ 2 - 2 * W ^ 4
    ∧ Δ * (Δ - 1) ≠ -1 := by
  have hderiv : HasDerivAt (CFT.JT.U l) (2 / l ^ 2) (l ^ 2) := by
    have h := CFT.JT.U_deriv l (l ^ 2) (pow_ne_zero 2 hl)
    convert h using 1
    field_simp <;> ring
  refine ⟨CFT.FAM.fam_jt_U0 l hl, hderiv, ?_,
    CFT.CanonicalQuantumFamous.xv16_jt_density_expansion l G R φ hl hG hφ,
    CFT.FAM.fam_jt_S0 G l hG, CFT.FAM.fam_jt_Wmass W l hl,
    CFT.FAM.fam_no_real_dim Δ⟩
  exact div_mul_cancel₀ 2 (pow_ne_zero 2 hl)

/-- 種類：組立て定理（JT の密度の一次近似の誤差）。
    強さ：密度と一次の形（位相の項と JT の項の和）との差が余りそのもの
    であり、|φ| ≤ 1/2 の範囲では φ の二次の大きさに収まることを述べる。
    仮定：ℓ ≠ 0、G ≠ 0、|φ| ≤ 1/2。
    結論：密度 − [(ℓ²/4G)R + (ℓ²/4G)φ(R + 2/ℓ²)]
    = −(1/4G)·2φ²/(1 + φ)、かつその絶対値は |φ|²/|G| 以下 -/
theorem xv16_jt_linearization_error (l G R φ : ℝ)
    (hl : l ≠ 0) (hG : G ≠ 0) (hφ : |φ| ≤ 1 / 2) :
    (l ^ 2 * (1 + φ) * R + CFT.JT.U l (l ^ 2 * (1 + φ))) / (4 * G)
        - (l ^ 2 / (4 * G) * R + l ^ 2 / (4 * G) * φ * (R + 2 / l ^ 2))
      = -(1 / (4 * G) * (2 * φ ^ 2 / (1 + φ)))
    ∧ |(l ^ 2 * (1 + φ) * R + CFT.JT.U l (l ^ 2 * (1 + φ))) / (4 * G)
        - (l ^ 2 / (4 * G) * R + l ^ 2 / (4 * G) * φ * (R + 2 / l ^ 2))|
      ≤ |φ| ^ 2 / |G| := by
  have hφ1 : (1 : ℝ) + φ ≠ 0 := by
    intro h
    have h1 : φ = -1 := by linarith
    rw [h1] at hφ
    norm_num at hφ
  have hdiff := CFT.CanonicalQuantumFamous.xv16_jt_density_expansion
    l G R φ hl hG hφ1
  have hG' : (0 : ℝ) < |G| := abs_pos.mpr hG
  have hφ' : (1 : ℝ) / 2 ≤ |1 + φ| := by
    have h := abs_add_le (1 + φ) (-φ)
    rw [show (1 : ℝ) + φ + -φ = 1 by ring, abs_one, abs_neg] at h
    linarith
  have hφ'' : |1 + φ| ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < |1 + φ|)
  have heq : |1 / (4 * G) * (2 * φ ^ 2 / (1 + φ))|
      = |φ| ^ 2 / (2 * |G| * |1 + φ|) := by
    have hG'' : |G| ≠ 0 := ne_of_gt hG'
    rw [abs_mul, abs_div, abs_div, abs_one, abs_mul, abs_mul, abs_pow]
    simp only [show |(4 : ℝ)| = 4 from abs_of_pos (by norm_num),
      show |(2 : ℝ)| = 2 from abs_of_pos (by norm_num)]
    field_simp <;> ring
  constructor
  · rw [hdiff]
    ring
  · rw [hdiff]
    have hsub : l ^ 2 / (4 * G) * R + l ^ 2 / (4 * G) * φ * (R + 2 / l ^ 2)
        - 1 / (4 * G) * (2 * φ ^ 2 / (1 + φ))
        - (l ^ 2 / (4 * G) * R + l ^ 2 / (4 * G) * φ * (R + 2 / l ^ 2))
        = -(1 / (4 * G) * (2 * φ ^ 2 / (1 + φ))) := by ring
    rw [hsub, abs_neg, heq]
    have hden : |G| ≤ 2 * |G| * |1 + φ| := by
      have h := mul_le_mul_of_nonneg_left hφ'
        (by positivity : (0 : ℝ) ≤ 2 * |G|)
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg |φ|) hG' hden

end CFT.JTNeck
