import CFT.Spherical.R2PhiSourceFactor

/-
  PHI-0.94-d2b1b1b5b の細分:
  ソース積分の片側 bound。必要な方向は W_vv の上界（∫S_W の上界）と
  Ω_vv の下界（∫S_Ω/Ω の下界）である。

  項別積分の診断（v = 0.87、格子 float、証明ではない）:
    ∫S_W   = Ov項 -0.0686 + rv項 +0.0007 + Wv項 +0.0014 = -0.0665
    ∫S_Ω/Ω = rv項 -0.0094 + Ov項 +1.4492 + WWv項 +0.0541
             + Wv²ru項 +0.0050 + ruv項 -0.1287 = +1.3703
  両ソースとも主項は Ov 項であり、符号だけで Ov 項を落とす素朴な
  片側 bound（∫S_W ≤ +0.0021、∫S_Ω/Ω ≥ -0.1381）は ∂_vΦ ≤ -17/20 の
  余裕 0.3121 を食い潰す。落としてよいのは非負の小項
  （WWv項 + Wv²ru項、積分 ≈ +0.059）だけである。
  したがって b5b の本体は主項 ∫(1-W²)²|Ω_v|/r⁴ と
  ∫(1-W²)W|Ω_v|/(2r²) の下界、および ruv項の下界に絞られる。

  本モジュールは項分解・符号・片側組立てのみを主張し、
  ジェットの区間評価（b5a/b5b 本体）は主張しない。
  sympy 照合: 両項分解とも差 0（phi094_onesided_検証スクリプト）。
  ブートストラップ符号: Ω > 0、Ω_v ≤ 0、0 ≤ W ≤ 1、W_v ≥ 0、
  r_u ≤ 0、r_v ≤ 0、r > 0。
  注意: R2PhiSourceFactor.sw_wv_term_nonpos は W_v ≤ 0 を仮定するが、
  ブートストラップでは W_v ≥ 0 であり、そのままでは適用できない。
-/

namespace CFT.R2PhiOneSided

/-- S_W の項分解: Ov項 + rv項 + Wv項。 -/
theorem sw_term_split {Om Ov W Wv r rv : ℝ} (hr : r ≠ 0) :
    (1 - W ^ 2) * W * (Ov / (2 * r ^ 2) - Om * rv / r ^ 3)
        + Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2)
      = (1 - W ^ 2) * W * Ov / (2 * r ^ 2)
        + (1 - W ^ 2) * W * (-Om * rv / r ^ 3)
        + Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2) := by
  field_simp
  ring

/-- S_Ω/Ω の項分解: rv項 + Ov項 + WWv項 + Wv²ru項 + ruv項。 -/
theorem som_div_om_term_split {Om Ov W Wv r rv ru ruv : ℝ}
    (hr : r ≠ 0) (hOm : Om ≠ 0) :
    (1 - W ^ 2) ^ 2 * (6 * Om * rv / r ^ 5 - 3 * Ov / r ^ 4)
        + 8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4
        - 4 * Wv ^ 2 * ru / r ^ 3
        + 6 * ruv * (rv / r ^ 2 - Ov / (Om * r))
      = (1 - W ^ 2) ^ 2 * (6 * Om * rv / r ^ 5)
        + (1 - W ^ 2) ^ 2 * (-3 * Ov / r ^ 4)
        + 8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4
        + (-4 * Wv ^ 2 * ru / r ^ 3)
        + 6 * ruv * (rv / r ^ 2 - Ov / (Om * r)) := by
  field_simp
  ring

/-- S_W の Ov項（主項）は非正。 -/
theorem sw_ov_term_nonpos {Ov W r : ℝ}
    (hOv : Ov ≤ 0) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hr : r ≠ 0) :
    (1 - W ^ 2) * W * Ov / (2 * r ^ 2) ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have h1 : 0 ≤ (1 - W ^ 2) * W := by
    apply mul_nonneg _ hW0
    nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos h1 hOv

/-- S_W の rv項は非負（小項、積分 ≈ +0.0007）。 -/
theorem sw_rv_term_nonneg {Om W r rv : ℝ}
    (hOm : 0 < Om) (hW0 : 0 ≤ W) (hW1 : W ≤ 1)
    (hrv : rv ≤ 0) (hr : 0 < r) :
    0 ≤ (1 - W ^ 2) * W * (-Om * rv / r ^ 3) := by
  apply mul_nonneg
  · apply mul_nonneg _ hW0
    nlinarith
  · apply div_nonneg _ (by positivity)
    have : 0 ≤ Om * (-rv) := mul_nonneg hOm.le (by linarith)
    linarith

/-- S_W の片側上界: 主項 Ov項を残し、Wv項は 1 - 3W² ≤ 1 で粗く抑える。 -/
theorem sw_le_main_plus_small {Om Ov W Wv r rv : ℝ}
    (hOm : 0 < Om) (hWv : 0 ≤ Wv) (hr : r ≠ 0) :
    (1 - W ^ 2) * W * (Ov / (2 * r ^ 2) - Om * rv / r ^ 3)
        + Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2)
      ≤ (1 - W ^ 2) * W * Ov / (2 * r ^ 2)
        + (1 - W ^ 2) * W * (-Om * rv / r ^ 3)
        + Om * Wv / (2 * r ^ 2) := by
  rw [sw_term_split hr]
  have hden : (0:ℝ) < 2 * r ^ 2 := by positivity
  have hcoef : Om * Wv * (1 - 3 * W ^ 2) ≤ Om * Wv := by
    have h1 : (0:ℝ) ≤ Om * Wv := mul_nonneg hOm.le hWv
    have h2 : Om * Wv * (1 - 3 * W ^ 2) ≤ Om * Wv * 1 := by
      apply mul_le_mul_of_nonneg_left _ h1
      nlinarith [sq_nonneg W]
    linarith
  have hterm : Om * Wv * (1 - 3 * W ^ 2) / (2 * r ^ 2)
      ≤ Om * Wv / (2 * r ^ 2) :=
    div_le_div_of_nonneg_right hcoef hden.le
  linarith

/-- S_Ω/Ω の Ov項（主項）は非負。 -/
theorem som_ov_term_nonneg {Ov W r : ℝ}
    (hOv : Ov ≤ 0) (hr : r ≠ 0) :
    0 ≤ (1 - W ^ 2) ^ 2 * (-3 * Ov / r ^ 4) := by
  apply mul_nonneg (sq_nonneg _)
  apply div_nonneg _ (by positivity)
  linarith

/-- S_Ω/Ω の小項 WWv項 + Wv²ru項は非負（落としてよい、積分 ≈ +0.059）。 -/
theorem som_small_terms_nonneg {Om W Wv r ru : ℝ}
    (hOm : 0 < Om) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hWv : 0 ≤ Wv)
    (hru : ru ≤ 0) (hr : 0 < r) :
    0 ≤ 8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4
        + (-4 * Wv ^ 2 * ru / r ^ 3) := by
  have h1 : 0 ≤ 8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4 := by
    apply div_nonneg _ (by positivity)
    have hW2 : (0:ℝ) ≤ 1 - W ^ 2 := by nlinarith
    positivity
  have h2 : 0 ≤ -4 * Wv ^ 2 * ru / r ^ 3 := by
    apply div_nonneg _ (by positivity)
    have : (0:ℝ) ≤ Wv ^ 2 * (-ru) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  linarith

/-- S_Ω/Ω の片側下界: 主項 Ov項と rv項・ruv項を残し、小項を落とす。 -/
theorem som_div_om_ge_main {Om Ov W Wv r rv ru ruv : ℝ}
    (hOm : 0 < Om) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hWv : 0 ≤ Wv)
    (hru : ru ≤ 0) (hr : 0 < r) :
    (1 - W ^ 2) ^ 2 * (6 * Om * rv / r ^ 5)
        + (1 - W ^ 2) ^ 2 * (-3 * Ov / r ^ 4)
        + 6 * ruv * (rv / r ^ 2 - Ov / (Om * r))
      ≤ (1 - W ^ 2) ^ 2 * (6 * Om * rv / r ^ 5 - 3 * Ov / r ^ 4)
        + 8 * Om * W * Wv * (1 - W ^ 2) / r ^ 4
        - 4 * Wv ^ 2 * ru / r ^ 3
        + 6 * ruv * (rv / r ^ 2 - Ov / (Om * r)) := by
  rw [som_div_om_term_split hr.ne' hOm.ne']
  have hsmall := som_small_terms_nonneg hOm hW0 hW1 hWv hru hr
  linarith

/-- 積分レベルの組立て: 主項積分の下界と小項・ruv項の bound から
    ∫S_Ω/Ω の下界（b5b の受け皿）。 -/
theorem som_integral_ge_of_parts {I_main I_rv I_ruv I_small B : ℝ}
    (hsmall : 0 ≤ I_small)
    (hsum : B ≤ I_rv + I_main + I_ruv) :
    B ≤ I_rv + I_main + I_small + I_ruv := by
  linarith

end CFT.R2PhiOneSided
