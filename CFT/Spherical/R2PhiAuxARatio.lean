import CFT.Spherical.R2PhiMainDropSplit

/-
  PHI-0.94-d2b1b1b5b1a2a の細分:
  A := (1-W²)r_u + r·W·W_u ≤ 0 の認定を、比
    ρ := r·W·W_u / ((1-W²)|r_u|)
  の v 輸送と、A/Ω² の v 輸送の2経路に帰着させる。

  帽子 v=0 では r = 1-W² = cos²(u/√2), W = sin(u/√2),
  W_u = cos(u/√2)/√2, r_u = -√2 sin(u/√2)cos(u/√2) で
    A(u,0) = -(1/√2) sin(u/√2)cos³(u/√2) ≤ 0,  ρ(u,0) = 1/2
  が厳密に成り立つ。よって ρ ≤ 1（すなわち
  ∫₀^v (log ρ)_v dv ≤ log 2）が認定できれば A ≤ 0。
  (log ρ)_v の厳密式（場の方程式 r_uv, W_uv のもと、sympy 差0）:
    (log ρ)_v = 2r_v/r + W_v(1/W + 2W/(1-W²))
              + ΩW(1-W²)/(2r²W_u) - Ω((1-W²)²-r²)/(2r³r_u)
  第1・4項はブートストラップ符号で ≤ 0。
  格子診断（float、証明ではない）: ρ の最大は 0.811988（u=v=0.885）、
  log(2ρ) 最大 0.484878 < log 2 = 0.693147（余裕30%）。
  積分 bound の認定は新葉 b5b1a2a1（OPEN・重い）。

  代替経路: (A/Ω²)_v の分子 Ω·N - 4r³Ω_v·A（N は A_v の分子）の
  7項展開も与える。診断では (A/Ω²)_v ≤ 0 だが、正項の和と
  負の主項 |T6| = |4r³Ω_v(1-W²)r_u| の比は最大 0.925906 で
  余裕7.4%しかなく、ρ 経路より鋭い。分子 ≤ 0 の認定は
  新葉 b5b1a2a2（OPEN）。
  本モジュールは恒等式・符号・組立ての代数のみを主張する。
-/

namespace CFT.R2PhiAuxARatio

/-- 帽子での A の厳密値: A(u,0) = -(1/a)·sn·cs³（a² = 2）。
    sn = sin(u/√2), cs = cos(u/√2), a = √2。 -/
theorem auxA_cap_eq {a sn cs : ℝ} (ha : a ^ 2 = 2) (ha0 : a ≠ 0) :
    cs ^ 2 * (-a * sn * cs) + cs ^ 2 * sn * (cs / a)
      = -(1 / a) * sn * cs ^ 3 := by
  field_simp
  linear_combination (-(sn * cs ^ 3)) * ha

/-- 帽子では A ≤ 0（sn, cs, a ≥ 0 の範囲）。 -/
theorem auxA_cap_nonpos {a sn cs : ℝ} (ha : 0 < a)
    (hsn : 0 ≤ sn) (hcs : 0 ≤ cs) :
    -(1 / a) * sn * cs ^ 3 ≤ 0 := by
  have h1 : (0:ℝ) ≤ (1 / a) * sn * cs ^ 3 := by positivity
  linarith

/-- 帽子での比 ρ の厳密値: ρ(u,0) = 1/2。 -/
theorem rho_cap_eq_half {a sn cs : ℝ} (ha : 0 < a) (ha2 : a ^ 2 = 2)
    (hsn : 0 < sn) (hcs : 0 < cs) :
    (cs ^ 2 * sn * (cs / a)) / (cs ^ 2 * |(-a * sn * cs)|) = 1 / 2 := by
  rw [abs_of_neg (by nlinarith [mul_pos (mul_pos ha hsn) hcs] : (-a * sn * cs) < 0)]
  field_simp
  linear_combination (-(cs ^ 3 * sn)) * ha2

/-- ρ ≤ 1 なら A ≤ 0（1-W² > 0, r_u < 0）。 -/
theorem auxA_nonpos_of_rho_le_one {r ru W Wu : ℝ}
    (hs : 0 < 1 - W ^ 2) (hru : ru < 0)
    (hrho : r * W * Wu / ((1 - W ^ 2) * |ru|) ≤ 1) :
    (1 - W ^ 2) * ru + r * W * Wu ≤ 0 := by
  rw [abs_of_neg hru] at hrho
  have hden : (0:ℝ) < (1 - W ^ 2) * (-ru) := mul_pos hs (by linarith)
  have h := (div_le_one hden).mp hrho
  nlinarith

/-- (log ρ)_v の厳密式（r_uv, W_uv のもと）。左辺は
    r_v/r + W_v/W + W_uv/W_u + 2WW_v/(1-W²) - r_uv/r_u。 -/
theorem log_rho_v_formula {Om r ru rv W Wu Wv ruv Wuv : ℝ}
    (hr : r ≠ 0) (hru : ru ≠ 0) (hW : W ≠ 0) (hWu : Wu ≠ 0)
    (hs : (1:ℝ) - W ^ 2 ≠ 0)
    (hruv : ruv = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (hWuv : Wuv = (1 / 2) * Om * W * (1 - W ^ 2) / r ^ 2) :
    rv / r + Wv / W + Wuv / Wu + 2 * W * Wv / (1 - W ^ 2) - ruv / ru
      = 2 * rv / r + Wv * (1 / W + 2 * W / (1 - W ^ 2))
        + Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu)
        - Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3 * ru) := by
  rw [hruv, hWuv]
  field_simp
  ring

/-- (log ρ)_v の第1項は ≤ 0（r > 0, r_v ≤ 0）。 -/
theorem log_rho_v_term1_nonpos {r rv : ℝ} (hr : 0 < r) (hrv : rv ≤ 0) :
    2 * rv / r ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg _ hr.le
  linarith

/-- (log ρ)_v の第4項は ≤ 0（Ω ≥ 0, r > 0, r_u < 0,
    (1-W²)² ≤ r² すなわち r ≥ 1-W² の側）。 -/
theorem log_rho_v_term4_nonpos {Om r ru W : ℝ} (hOm : 0 ≤ Om)
    (hr : 0 < r) (hru : ru < 0) (hge : (1 - W ^ 2) ^ 2 ≤ r ^ 2) :
    -Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3 * ru) ≤ 0 := by
  apply div_nonpos_of_nonneg_of_nonpos
  · nlinarith [mul_nonneg hOm (sub_nonneg.mpr hge)]
  · have h3 : (0:ℝ) < r ^ 3 := by positivity
    nlinarith [mul_pos h3 (show (0:ℝ) < -ru by linarith)]

/-- (A/Ω²)_v の分子の7項展開: Ω·N - 4r³Ω_v·A
    （N は A_v = N/(2r³) の分子、A = (1-W²)r_u + rWW_u）。 -/
theorem auxA_div_om_sq_num {Om r ru rv W Wu Wv Ov : ℝ} :
    Om * (Om * (1 - W ^ 2) ^ 2 * ((1 - W ^ 2) - r ^ 2)
        - 2 * r ^ 2 * (1 - W ^ 2) * ru * rv
        + 2 * r ^ 3 * rv * W * Wu
        - 4 * W * Wv * r ^ 3 * ru
        + 2 * Wu * Wv * r ^ 4)
      - 4 * r ^ 3 * Ov * ((1 - W ^ 2) * ru + r * W * Wu)
    = Om ^ 2 * (1 - W ^ 2) ^ 2 * ((1 - W ^ 2) - r ^ 2)
      - 2 * Om * r ^ 2 * (1 - W ^ 2) * ru * rv
      + 2 * Om * r ^ 3 * rv * W * Wu
      - 4 * Om * W * Wv * r ^ 3 * ru
      + 2 * Om * Wu * Wv * r ^ 4
      - 4 * r ^ 3 * Ov * (1 - W ^ 2) * ru
      - 4 * r ^ 4 * Ov * W * Wu := by
  ring

/-- 組立て: 正項の和が負の主項 T6 の絶対値以下で、残りの2項が
    ≤ 0 なら分子 ≤ 0。 -/
theorem num_nonpos_of_pos_le {t1 t2 t3 t4 t5 t6 t7 : ℝ}
    (h2 : t2 ≤ 0) (h3 : t3 ≤ 0) (h6 : t6 ≤ 0)
    (hpos : t1 + t4 + t5 + t7 ≤ -t6) :
    t1 + t2 + t3 + t4 + t5 + t6 + t7 ≤ 0 := by
  linarith

end CFT.R2PhiAuxARatio
