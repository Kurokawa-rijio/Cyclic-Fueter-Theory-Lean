import CFT.Spherical.R2PhiAuxARatio

/-
  PHI-0.94-d2b1b1b5b1a2a1 の細分:
  ∫₀^v (log ρ)_v dv ≤ log 2 の認定を、端点の1ジェット bound に帰着させる。

  厳密式 (log ρ)_v = T1 + T2 + T3 + T4 のうち
    T1 = 2r_v/r                     = (log r²)_v
    T2 = W_v(1/W + 2W/(1-W²))       = (log (W/(1-W²)))_v
    T3 = ΩW(1-W²)/(2r²W_u) = W_uv/W_u = (log W_u)_v   （場の方程式）
  はちょうど log Q の v 微分で、Q := r²·W·W_u/(1-W²)。
  T4 ≤ 0（18回 `log_rho_v_term4_nonpos`）なので
    log(2ρ(u,v)) = log E2(u,v) + ∫₀^v T4 dv ≤ log E2(u,v),
    E2(u,v) := Q(u,v)/Q(u,0),  Q(u,0) = sin(u/√2)cos³(u/√2)/√2。
  よって端点 bound E2 ≤ 2（すなわち
  Q(u,v) ≤ √2 sin(u/√2)cos³(u/√2)）が認定できれば ρ ≤ 1、A ≤ 0。
  v 積分のソース評価は不要になり、要るのは端点 (u,v) の1ジェット
  (r, W, W_u) のプロファイル bound のみ。新葉 b5b1a2a1a（OPEN）。

  格子診断（float、証明ではない）: E2 の最大は 1.719762（u=v=0.885）、
  log E2 最大 0.542186 < log 2（余裕 0.150961）。u→0 で E2→1。
  本モジュールは恒等式・符号・組立ての代数のみを主張する。
-/

namespace CFT.R2PhiAuxAEndpoint

/-- 帽子での端点量 Q の厳密値: Q(u,0) = sn·cs³/a
    （r = 1-W² = cs², W = sn, W_u = cs/a）。 -/
theorem endpointQ_cap_eq {a sn cs : ℝ} (ha : a ≠ 0) (hcs : cs ≠ 0) :
    (cs ^ 2) ^ 2 * sn * (cs / a) / cs ^ 2 = sn * cs ^ 3 / a := by
  field_simp
  ring

/-- T2 の係数の閉形式: 1/W + 2W/(1-W²) = (1+W²)/(W(1-W²))。 -/
theorem t2_coeff_eq {W : ℝ} (hW : W ≠ 0) (hs : (1:ℝ) - W ^ 2 ≠ 0) :
    1 / W + 2 * W / (1 - W ^ 2) = (1 + W ^ 2) / (W * (1 - W ^ 2)) := by
  field_simp
  ring

/-- T3 は W_uv/W_u そのもの（場の方程式 W_uv = ΩW(1-W²)/(2r²) のもと）。 -/
theorem t3_eq_wuv_div_wu {Om r W Wu Wuv : ℝ} (hr : r ≠ 0) (hWu : Wu ≠ 0)
    (hWuv : Wuv = (1 / 2) * Om * W * (1 - W ^ 2) / r ^ 2) :
    Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu) = Wuv / Wu := by
  rw [hWuv]
  field_simp

/-- 組分け: (log ρ)_v = (T1 + T2 + T3) + T4。厳密式の言い換えで、
    前半が log Q の v 微分、T4 が落とせる非正項。 -/
theorem log_rho_v_grouped {Om r ru rv W Wu Wv ruv Wuv : ℝ}
    (hr : r ≠ 0) (hru : ru ≠ 0) (hW : W ≠ 0) (hWu : Wu ≠ 0)
    (hs : (1:ℝ) - W ^ 2 ≠ 0)
    (hruv : ruv = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (hWuv : Wuv = (1 / 2) * Om * W * (1 - W ^ 2) / r ^ 2) :
    rv / r + Wv / W + Wuv / Wu + 2 * W * Wv / (1 - W ^ 2) - ruv / ru
      = (2 * rv / r + Wv * (1 / W + 2 * W / (1 - W ^ 2))
          + Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu))
        + (-Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3 * ru)) := by
  have h := CFT.R2PhiAuxARatio.log_rho_v_formula (Wv := Wv) hr hru hW hWu hs hruv hWuv
  rw [h]
  ring

/-- 被積分関数の片側 bound: T4 ≤ 0 のもと (log ρ)_v ≤ T1 + T2 + T3。 -/
theorem log_rho_v_le_grouped {Om r ru rv W Wu Wv : ℝ}
    (hOm : 0 ≤ Om) (hr : 0 < r) (hru : ru < 0)
    (hge : (1 - W ^ 2) ^ 2 ≤ r ^ 2) :
    (2 * rv / r + Wv * (1 / W + 2 * W / (1 - W ^ 2))
        + Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu))
      + (-Om * ((1 - W ^ 2) ^ 2 - r ^ 2) / (2 * r ^ 3 * ru))
    ≤ 2 * rv / r + Wv * (1 / W + 2 * W / (1 - W ^ 2))
        + Om * W * (1 - W ^ 2) / (2 * r ^ 2 * Wu) := by
  have h4 := CFT.R2PhiAuxARatio.log_rho_v_term4_nonpos hOm hr hru hge
  linarith

/-- 端点 bound の言い換え: Q(u,0) > 0 のもと
    Q(u,v)/Q(u,0) ≤ 2 ⟺ Q(u,v) ≤ 2·Q(u,0)。 -/
theorem endpoint_ratio_le_two_iff {Q Q0 : ℝ} (hQ0 : 0 < Q0) :
    Q / Q0 ≤ 2 ↔ Q ≤ 2 * Q0 := by
  rw [div_le_iff₀ hQ0]

/-- 組立て（log 形）: log ρ = log(1/2) + log E2 + I、I ≤ 0（T4 の積分）、
    0 < E2 ≤ 2 なら ρ ≤ 1。 -/
theorem rho_le_one_of_endpoint {rho E2 I : ℝ}
    (hrho : 0 < rho) (hE2 : 0 < E2) (hE2le : E2 ≤ 2) (hI : I ≤ 0)
    (hlog : Real.log rho = Real.log (1 / 2) + Real.log E2 + I) :
    rho ≤ 1 := by
  have h1 : Real.log (1 / 2) + Real.log E2 ≤ 0 := by
    rw [← Real.log_mul (by norm_num) (ne_of_gt hE2)]
    have h2 : (1 / 2 : ℝ) * E2 ≤ 1 := by linarith
    have h3 : (0:ℝ) < (1 / 2) * E2 := by positivity
    exact Real.log_nonpos h3.le h2
  have hlogle : Real.log rho ≤ 0 := by linarith
  have h := Real.exp_le_exp.mpr hlogle
  rwa [Real.exp_log hrho, Real.exp_zero] at h

end CFT.R2PhiAuxAEndpoint
