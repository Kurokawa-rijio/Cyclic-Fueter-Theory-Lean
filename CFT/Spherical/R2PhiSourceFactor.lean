import CFT.Spherical.R2PhiJetTransport

/-
  PHI-0.94-d2b1b1b5a/b の前段:
  輸送ソース S_W（6項）・S_Ω（11項）を因子化して項数を減らし、
  区間評価（b5a: 1階ジェット、b5b: ソース積分）で評価すべき
  量を最小化する。因子 (1-W²)・(1-W²)² が明示的に現れる形にする。

    S_W = (1-W²)·W·(Ω_v/(2r²) - Ω·r_v/r³) + Ω·W_v·(1-3W²)/(2r²)   (2項)
    S_Ω = (1-W²)²·(6Ω²r_v/r⁵ - 3ΩΩ_v/r⁴) + 8Ω²WW_v(1-W²)/r⁴
          - 4ΩW_v²r_u/r³ + 6r_uv(Ωr_v/r² - Ω_v/r)                  (4項)

  本モジュールは恒等式と三角不等式による絶対値組立てのみを主張し、
  ジェットの区間評価そのもの（b5a/b5b）は主張しない。
  sympy 照合: 両恒等式とも差 0（phi094_source_factor_検証スクリプト）。
-/

namespace CFT.R2PhiSourceFactor

/-- S_W の因子化: 6項 → 2項。 -/
theorem sw_factor {Om Ov W Wv r rv : ℝ} (hr : r ≠ 0) :
    Om * W ^ 3 * rv / r ^ 3 - 3 / 2 * Om * W ^ 2 * Wv / r ^ 2
        - Om * W * rv / r ^ 3 + Om * Wv / (2 * r ^ 2)
        - Ov * W ^ 3 / (2 * r ^ 2) + Ov * W / (2 * r ^ 2)
      = (1 - W ^ 2) * W * (Ov / (2 * r ^ 2) - Om * rv / r ^ 3)
        + Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2) := by
  field_simp
  ring

/-- S_Ω の因子化: 11項 → 4項。 -/
theorem som_factor {Om Ov W Wv r rv ru ruv : ℝ} (hr : r ≠ 0) :
    6 * Om ^ 2 * W ^ 4 * rv / r ^ 5 - 8 * Om ^ 2 * W ^ 3 * Wv / r ^ 4
        - 12 * Om ^ 2 * W ^ 2 * rv / r ^ 5 + 8 * Om ^ 2 * W * Wv / r ^ 4
        + 6 * Om ^ 2 * rv / r ^ 5 - 3 * Om * Ov * W ^ 4 / r ^ 4
        + 6 * Om * Ov * W ^ 2 / r ^ 4 - 3 * Om * Ov / r ^ 4
        - 4 * Om * Wv ^ 2 * ru / r ^ 3 + 6 * Om * ruv * rv / r ^ 2
        - 6 * Ov * ruv / r
      = (1 - W ^ 2) ^ 2 * (6 * Om ^ 2 * rv / r ^ 5 - 3 * Om * Ov / r ^ 4)
        + 8 * Om ^ 2 * W * Wv * (1 - W ^ 2) / r ^ 4
        - 4 * Om * Wv ^ 2 * ru / r ^ 3
        + 6 * ruv * (Om * rv / r ^ 2 - Ov / r) := by
  field_simp
  ring

/-- 積分因子形 S_Ω/Ω の因子化（b5b で実際に積分する被積分関数）。 -/
theorem som_div_om_factor {Om Ov W Wv r rv ru ruv : ℝ}
    (hr : r ≠ 0) (hOm : Om ≠ 0) :
    (6 * Om ^ 2 * W ^ 4 * rv / r ^ 5 - 8 * Om ^ 2 * W ^ 3 * Wv / r ^ 4
        - 12 * Om ^ 2 * W ^ 2 * rv / r ^ 5 + 8 * Om ^ 2 * W * Wv / r ^ 4
        + 6 * Om ^ 2 * rv / r ^ 5 - 3 * Om * Ov * W ^ 4 / r ^ 4
        + 6 * Om * Ov * W ^ 2 / r ^ 4 - 3 * Om * Ov / r ^ 4
        - 4 * Om * Wv ^ 2 * ru / r ^ 3 + 6 * Om * ruv * rv / r ^ 2
        - 6 * Ov * ruv / r) / Om
      = (1 - W ^ 2) ^ 2 * (6 * Om * rv / r ^ 5 - 3 * Ov / r ^ 4)
        + 8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4
        - 4 * Wv ^ 2 * ru / r ^ 3
        + 6 * ruv * (rv / r ^ 2 - Ov / (Om * r)) := by
  field_simp
  ring

/-- |S_W| の2項三角組立て（b5b 用）。 -/
theorem sw_abs_le {Om Ov W Wv r rv : ℝ} (hr : r ≠ 0) :
    |Om * W ^ 3 * rv / r ^ 3 - 3 / 2 * Om * W ^ 2 * Wv / r ^ 2
        - Om * W * rv / r ^ 3 + Om * Wv / (2 * r ^ 2)
        - Ov * W ^ 3 / (2 * r ^ 2) + Ov * W / (2 * r ^ 2)|
      ≤ |(1 - W ^ 2) * W * (Ov / (2 * r ^ 2) - Om * rv / r ^ 3)|
        + |Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2)| := by
  rw [sw_factor hr]
  exact abs_add _ _

/-- |S_Ω/Ω| の4項三角組立て（b5b 用）。 -/
theorem som_div_om_abs_le {Om Ov W Wv r rv ru ruv : ℝ}
    (hr : r ≠ 0) (hOm : Om ≠ 0) :
    |(6 * Om ^ 2 * W ^ 4 * rv / r ^ 5 - 8 * Om ^ 2 * W ^ 3 * Wv / r ^ 4
        - 12 * Om ^ 2 * W ^ 2 * rv / r ^ 5 + 8 * Om ^ 2 * W * Wv / r ^ 4
        + 6 * Om ^ 2 * rv / r ^ 5 - 3 * Om * Ov * W ^ 4 / r ^ 4
        + 6 * Om * Ov * W ^ 2 / r ^ 4 - 3 * Om * Ov / r ^ 4
        - 4 * Om * Wv ^ 2 * ru / r ^ 3 + 6 * Om * ruv * rv / r ^ 2
        - 6 * Ov * ruv / r) / Om|
      ≤ |(1 - W ^ 2) ^ 2 * (6 * Om * rv / r ^ 5 - 3 * Ov / r ^ 4)|
        + |8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4|
        + |4 * Wv ^ 2 * ru / r ^ 3|
        + |6 * ruv * (rv / r ^ 2 - Ov / (Om * r))| := by
  rw [som_div_om_factor hr hOm]
  have key : ∀ a b c d : ℝ, |a + b - c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    have h1 := abs_add (a + b - c) d
    have h2 := abs_sub (a + b) c
    have h3 := abs_add a b
    linarith
  exact key _ _ _ _

/-- W_v 項の符号: Ω>0, W_v≤0, 1-3W²≥0 なら第2項 ≤ 0。 -/
theorem sw_wv_term_nonpos {Om W Wv r : ℝ}
    (hOm : 0 < Om) (hWv : Wv ≤ 0) (hW : 0 ≤ 1 - 3 * W ^ 2)
    (hr : r ≠ 0) :
    Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  · have : Om * Wv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hOm.le hWv
    exact mul_nonpos_of_nonpos_of_nonneg this hW
  · positivity

/-- cap（W=1）での S_W の簡約: (1-W²) 項が消える。 -/
theorem sw_at_cap {Om Ov Wv r rv : ℝ} (hr : r ≠ 0) :
    Om * 1 ^ 3 * rv / r ^ 3 - 3 / 2 * Om * 1 ^ 2 * Wv / r ^ 2
        - Om * 1 * rv / r ^ 3 + Om * Wv / (2 * r ^ 2)
        - Ov * 1 ^ 3 / (2 * r ^ 2) + Ov * 1 / (2 * r ^ 2)
      = -Om * Wv / r ^ 2 := by
  field_simp
  ring

/-- neck（W=0）での S_W の簡約。 -/
theorem sw_at_neck {Om Ov Wv r rv : ℝ} (hr : r ≠ 0) :
    Om * 0 ^ 3 * rv / r ^ 3 - 3 / 2 * Om * 0 ^ 2 * Wv / r ^ 2
        - Om * 0 * rv / r ^ 3 + Om * Wv / (2 * r ^ 2)
        - Ov * 0 ^ 3 / (2 * r ^ 2) + Ov * 0 / (2 * r ^ 2)
      = Om * Wv / (2 * r ^ 2) := by
  field_simp

end CFT.R2PhiSourceFactor
