import CFT.Spherical.R2PhiAuxASignProp

/-
  PHI-0.94-d2b1b1b5b1a2a1a2a2b: 単調性入力のプロファイル認定のうち
  s := 1−W² ≤ r と Ω の不等式 Ω(2s²−r²) > 2r²r_u r_v を、
  Misner–Sharp 型の量 E := 1 + 2r_u r_v/Ω（= 2m/r、m := rE/2）で
  書き直す。場の方程式は
  W_uv = ΩWs/(2r²)、r_uv = Ω(s²−r²)/(2r³) − r_u r_v/r、
  拘束は r_uu = (Ω_u/Ω)r_u − 2W_u²/r、
  r_vv = (Ω_v/Ω)r_v − 2W_v²/r とする。

  厳密な恒等式:
  - Ω(2s²−r²) − 2r²r_u r_v = Ω(2s² − r²E)。
    よって Ω_v/Ω の u 減少は単一の不等式 2s² > r²E と同値である
    （帯 u ∈ [0.87, 0.885] の診断では 2s²−r²E ≥ 0.144、
    E ≤ 1.090）。
  - A := ∂_v(r−s) = r_v + 2WW_v、B := ∂_u(r−s) = r_u + 2WW_u と
    置くと、∂_u A = ∂_v B =: D は
    D = 2W_u W_v + Ω(2W²sr + s² − r²E)/(2r³)
    と分解する。首（u = 0）で A = 0、帽子（v = 0）で B = 0 かつ
    r−s = 0 であるから、矩形上で D ≥ 0 なら A, B ≥ 0、r ≥ s が
    従う。D ≥ 0 は W_u W_v ≥ 0、Ω > 0 のもと単一のプロファイル
    不等式 2W²sr + s² ≥ r²E に帰着する（診断では帯で左辺−右辺
    ≥ 0.165、全格子で非負）。
  - 二つの括弧の差は s(2W²r − s) で、帯では符号が一定しない。
  - 質量の微分は m_v = −2W_v²r_u/Ω + r_v s²/(2r²)、
    m_u = −2W_u²r_v/Ω + r_u s²/(2r²)（拘束と r_uv の式から）。
    帯の診断では m_v ∈ [0.017, 0.037]、m_u ∈ [−0.336, −0.191]。

  残るプロファイル認定: 2s² > r²E（帯）、2W²sr + s² ≥ r²E
  （矩形）、T3 の u 増加、Ω_v/Ω・W_v の v 減少。
  検証記録 全 PASS（恒等式は厳密、格子は診断）。
-/

namespace CFT.R2PhiAuxAMassE

open intervalIntegral

/-- Ω の不等式の余裕の恒等式:
    Ω(2s²−r²) − 2r²r_u r_v = Ω(2s² − r²E)、E = 1 + 2r_u r_v/Ω。 -/
theorem om_margin_identity {Om s r ru rv : ℝ} (hOm : Om ≠ 0) :
    Om * (2 * s ^ 2 - r ^ 2) - 2 * r ^ 2 * ru * rv
      = Om * (2 * s ^ 2 - r ^ 2 * (1 + 2 * ru * rv / Om)) := by
  field_simp
  ring

/-- 2s² > r²E なら Ω_v/Ω の u 微分は負（前段の符号伝播と接続）。 -/
theorem ovr_u_deriv_neg_of_bracket {Om s r ru rv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r)
    (hb : r ^ 2 * (1 + 2 * ru * rv / Om) < 2 * s ^ 2) :
    -2 * (Om * (s ^ 2 - r ^ 2) / (2 * r ^ 3) - ru * rv / r) / r
        - Om * s ^ 2 / r ^ 4 < 0 := by
  apply CFT.R2PhiAuxASignProp.ovr_u_deriv_neg hr
  have hid := om_margin_identity (Om := Om) (s := s) (r := r)
    (ru := ru) (rv := rv) (ne_of_gt hOm)
  have hpos : 0 < Om * (2 * s ^ 2 - r ^ 2 * (1 + 2 * ru * rv / Om)) :=
    mul_pos hOm (by linarith)
  rw [← hid] at hpos
  linarith

/-- D = ∂_u A = ∂_v B の分解:
    2W_u W_v + 2W·W_uv + r_uv
      = 2W_u W_v + Ω(2W²sr + s² − r²E)/(2r³)。 -/
theorem d_decomposition {W Om r Wu Wv ru rv : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0) :
    2 * Wu * Wv + 2 * W * (Om * W * (1 - W ^ 2) / (2 * r ^ 2))
        + (Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3) - ru * rv / r)
      = 2 * Wu * Wv
        + Om * (2 * W ^ 2 * (1 - W ^ 2) * r + (1 - W ^ 2) ^ 2
            - r ^ 2 * (1 + 2 * ru * rv / Om)) / (2 * r ^ 3) := by
  field_simp
  ring

/-- D ≥ 0 の十分条件: W_u W_v ≥ 0、Ω, r > 0、
    2W²sr + s² ≥ r²E。 -/
theorem d_nonneg_of_bracket {W Om r Wu Wv ru rv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hprod : 0 ≤ Wu * Wv)
    (hb : r ^ 2 * (1 + 2 * ru * rv / Om)
      ≤ 2 * W ^ 2 * (1 - W ^ 2) * r + (1 - W ^ 2) ^ 2) :
    0 ≤ 2 * Wu * Wv + 2 * W * (Om * W * (1 - W ^ 2) / (2 * r ^ 2))
        + (Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3) - ru * rv / r) := by
  rw [d_decomposition (ne_of_gt hOm) (ne_of_gt hr)]
  have h1 : 0 ≤ Om * (2 * W ^ 2 * (1 - W ^ 2) * r + (1 - W ^ 2) ^ 2
      - r ^ 2 * (1 + 2 * ru * rv / Om)) / (2 * r ^ 3) := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (le_of_lt hOm) (by linarith)
  linarith

/-- 二つの括弧の差: (2W²sr + s² − r²E) − (2s² − r²E) = s(2W²r − s)。 -/
theorem bracket_diff {W r E : ℝ} :
    (2 * W ^ 2 * (1 - W ^ 2) * r + (1 - W ^ 2) ^ 2 - r ^ 2 * E)
        - (2 * (1 - W ^ 2) ^ 2 - r ^ 2 * E)
      = (1 - W ^ 2) * (2 * W ^ 2 * r - (1 - W ^ 2)) := by
  ring

/-- 質量の v 微分: m = rE/2、拘束 C_v と r_uv の式のもと
    m_v = −2W_v²r_u/Ω + r_v s²/(2r²)。 -/
theorem mass_v_formula {W Om r Wv ru rv Ov : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0) :
    rv * (1 + 2 * ru * rv / Om) / 2
        + r / 2 * (2 * ((Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3)
              - ru * rv / r) * rv
            + ru * (Ov / Om * rv - 2 * Wv ^ 2 / r)) / Om
          - 2 * ru * rv * Ov / Om ^ 2)
      = -2 * Wv ^ 2 * ru / Om + rv * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) := by
  field_simp
  ring

/-- 質量の u 微分: m = rE/2、拘束 C_u と r_uv の式のもと
    m_u = −2W_u²r_v/Ω + r_u s²/(2r²)。 -/
theorem mass_u_formula {W Om r Wu ru rv Ou : ℝ}
    (hOm : Om ≠ 0) (hr : r ≠ 0) :
    ru * (1 + 2 * ru * rv / Om) / 2
        + r / 2 * (2 * (((Ou / Om * ru - 2 * Wu ^ 2 / r)) * rv
            + ru * (Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3)
              - ru * rv / r)) / Om
          - 2 * ru * rv * Ou / Om ^ 2)
      = -2 * Wu ^ 2 * rv / Om + ru * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) := by
  field_simp
  ring

/-- m_v > 0 の十分条件: r_u < 0、r_v ≤ 0、Ω, r > 0 のもと
    |r_v|s²Ω < 4W_v²|r_u|r² なら −2W_v²r_u/Ω + r_v s²/(2r²) > 0。 -/
theorem mass_v_pos_of_ratio {W Om r Wv ru rv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hru : ru < 0) (hrv : rv ≤ 0)
    (h : -rv * (1 - W ^ 2) ^ 2 * Om < 4 * Wv ^ 2 * (-ru) * r ^ 2) :
    0 < -2 * Wv ^ 2 * ru / Om + rv * (1 - W ^ 2) ^ 2 / (2 * r ^ 2) := by
  rw [div_add_div _ _ (ne_of_gt hOm) (by positivity : (2 : ℝ) * r ^ 2 ≠ 0)]
  apply div_pos _ (by positivity)
  nlinarith [h, sq_nonneg Wv, sq_nonneg (1 - W ^ 2)]

/-- 組立て: D ≥ 0 の蓄積で A ≥ 0、A ≥ 0 の蓄積で r−s ≥ 0
    （首で A = 0、帽子で r−s = 0 という蓄積形を仮定）。 -/
theorem s_le_r_assembly {A D h : ℝ → ℝ} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : A x = A 0 + ∫ t in (0)..x, D t) (hA0 : A 0 = 0)
    (hD : ∀ t ∈ Set.Icc 0 x, 0 ≤ D t)
    (hh : h y = h 0 + ∫ t in (0)..y, A t) (hh0 : h 0 = 0)
    (hA' : ∀ t ∈ Set.Icc 0 y, 0 ≤ A t) :
    0 ≤ A x ∧ 0 ≤ h y := by
  constructor
  · have := CFT.R2PhiAuxASignProp.le_of_integral_nonneg hx hA hD
    linarith
  · have := CFT.R2PhiAuxASignProp.le_of_integral_nonneg hy hh hA'
    linarith

end CFT.R2PhiAuxAMassE
