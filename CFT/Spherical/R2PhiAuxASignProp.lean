import CFT.Spherical.R2PhiAuxAMonoReduce

/-
  PHI-0.94-d2b1b1b5b1a2a1a2a2: 単調性入力の符号伝播。帯
  u ∈ [0.87, 0.885] で辺への帰着に使う単調性のうち、場の方程式
  W_uv = ΩW(1−W²)/(2r²)、
  r_uv = Ω((1−W²)²−r²)/(2r³) − r_u r_v/r、
  Ω_uv = Ω_uΩ_v/Ω − 2Ω r_uv/r − Ω²(1−W²)²/r⁴
  と帽子・首データから代数的に従う部分を切り分ける。

  プロファイル符号 Ω > 0、0 < W < 1、r > 0、s := 1−W² ≤ r のもと:
  - W_uv > 0 ゆえ W_u > 0（帽子 cosθ/√2 から v 方向に蓄積）、
    W_v ≥ 0（首で 0 から u 方向に蓄積）。
  - r_u r_v ≥ 0 なら r_uv ≤ 0。ゆえに r_v ≤ 0（帽子で 0）、
    r_u < 0（帽子で −√2 sinθcosθ < 0）が伝播し、
    ∂_u(−2r_v/r) = −2r_uv/r + 2r_v r_u/r² ≥ 0。
  - 第3項 T = W_v(1−3W²)/(W(1−W²)) の u 微分は
    W_uv·g(W) + W_v·g'(W)·W_u、g(W) = (1−3W²)/(W(1−W²))、
    g'(W) = −(3W⁴+1)/(W²(1−W²)²) < 0（恒等式）。3W² > 1 なら
    両項とも負で ∂_u T < 0。帯の帽子側の隅では 3W²−1 が僅かに
    負になりうる（診断 −0.00084）が、その場合も十分条件は
    W_uv(1−3W²)/(W(1−W²)) < W_v(3W⁴+1)W_u/(W²(1−W²)²)
    という1つの不等式に帰着する（診断では ∂_u T ≤ −0.62）。
  - ∂_u(Ω_v/Ω) = −2r_uv/r − Ω(1−W²)²/r⁴ で、厳密に
    r⁴·∂_u(Ω_v/Ω) = Ω(r²−2(1−W²)²) + 2r²r_u r_v。
    よって Ω_v/Ω の u 減少は単一のプロファイル不等式
    Ω(2(1−W²)²−r²) > 2r²r_u r_v と同値（診断の余裕は帯で
    0.035 以上）。

  残るプロファイル認定: s ≤ r 自体（∂_v(s−r) = −2WW_v − r_v、
  診断 [−0.157, −0.069]）、上記の Ω の不等式、T3 の u 増加
  （W_uu < 0 が要る。診断 W_uu ∈ [−0.293, −0.215] だが
  ∂_v W_uu は符号を変える）、Ω_v/Ω・W_v の v 減少（自由ジェット
  Ω_vv・W_vv が入る）。T3 の v 減少は3帯 bound そのものである。
  検証 検証記録 全 PASS（恒等式は厳密、格子は診断）。
-/

namespace CFT.R2PhiAuxASignProp

open intervalIntegral

/-- 蓄積形の符号伝播: f(x) = f(0) + ∫₀ˣ h、h ≥ 0 なら f(0) ≤ f(x)。 -/
theorem le_of_integral_nonneg {f h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : f x = f 0 + ∫ t in (0)..x, h t)
    (hh : ∀ t ∈ Set.Icc 0 x, 0 ≤ h t) : f 0 ≤ f x := by
  rw [hf]
  have h1 : 0 ≤ ∫ t in (0)..x, h t := integral_nonneg hx hh
  linarith

/-- 蓄積形の符号伝播（非正版）: h ≤ 0 なら f(x) ≤ f(0)。 -/
theorem le_of_integral_nonpos {f h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : f x = f 0 + ∫ t in (0)..x, h t)
    (hh : ∀ t ∈ Set.Icc 0 x, h t ≤ 0) : f x ≤ f 0 := by
  rw [hf]
  have h1 : (∫ t in (0)..x, h t) ≤ 0 := by
    have h2 : 0 ≤ ∫ t in (0)..x, -h t :=
      integral_nonneg hx (fun t ht => neg_nonneg.mpr (hh t ht))
    rw [integral_neg] at h2
    linarith
  linarith

/-- g'(W) の符号: −(3W⁴+1)/(W²(1−W²)²) < 0（W ≠ 0、W² ≠ 1）。 -/
theorem gprime_neg {W : ℝ} (hW : W ≠ 0) (hs : (1 : ℝ) - W ^ 2 ≠ 0) :
    -(3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2) < 0 := by
  apply div_neg_of_neg_of_pos
  · have : 0 ≤ W ^ 4 := by positivity
    linarith
  · positivity

/-- 第3項の u 微分の符号（3W² > 1 の場合）:
    W_uv·g(W) + W_v·g'(W)·W_u < 0。 -/
theorem term3_u_deriv_neg {W Wuv Wv Wu : ℝ}
    (hW : 0 < W) (hW1 : W < 1) (h3 : 1 < 3 * W ^ 2)
    (hWuv : 0 < Wuv) (hWv : 0 < Wv) (hWu : 0 < Wu) :
    Wuv * ((1 - 3 * W ^ 2) / (W * (1 - W ^ 2)))
      + Wv * (-(3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2)) * Wu < 0 := by
  have hs : 0 < 1 - W ^ 2 := by nlinarith
  have hg : (1 - 3 * W ^ 2) / (W * (1 - W ^ 2)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hgp : -(3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2) < 0 :=
    gprime_neg (ne_of_gt hW) (ne_of_gt hs)
  have t1 : Wuv * ((1 - 3 * W ^ 2) / (W * (1 - W ^ 2))) < 0 :=
    mul_neg_of_pos_of_neg hWuv hg
  have t2 : Wv * (-(3 * W ^ 4 + 1) / (W ^ 2 * (1 - W ^ 2) ^ 2)) * Wu < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hWv hgp) hWu
  linarith

/-- r_uv ≤ 0: s = 1−W² ≤ r、Ω, r > 0、r_u r_v ≥ 0 のもと
    Ω(s²−r²)/(2r³) − r_u r_v/r ≤ 0。 -/
theorem ruv_nonpos {Om s r ru rv : ℝ}
    (hOm : 0 < Om) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hprod : 0 ≤ ru * rv) :
    Om * (s ^ 2 - r ^ 2) / (2 * r ^ 3) - ru * rv / r ≤ 0 := by
  have h1 : Om * (s ^ 2 - r ^ 2) / (2 * r ^ 3) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · have : s ^ 2 ≤ r ^ 2 := by nlinarith
      nlinarith
    · positivity
  have h2 : 0 ≤ ru * rv / r := div_nonneg hprod (le_of_lt hr)
  linarith

/-- ∂_u(−2r_v/r) ≥ 0: −2r_uv/r + 2r_v r_u/r²（r_uv ≤ 0、
    r_v r_u ≥ 0、r > 0）。 -/
theorem neg2rvr_u_deriv_nonneg {ruv r ru rv : ℝ}
    (hr : 0 < r) (hruv : ruv ≤ 0) (hprod : 0 ≤ rv * ru) :
    0 ≤ -2 * ruv / r + 2 * rv * ru / r ^ 2 := by
  have h1 : 0 ≤ -2 * ruv / r :=
    div_nonneg (by linarith) (le_of_lt hr)
  have h2 : 0 ≤ 2 * rv * ru / r ^ 2 := by
    apply div_nonneg _ (by positivity)
    nlinarith
  linarith

/-- 鍵の恒等式: r_uv の表示のもと
    r⁴·(−2r_uv/r − Ωs²/r⁴) = Ω(r²−2s²) + 2r²r_u r_v。 -/
theorem ovr_u_deriv_identity {Om s r ru rv : ℝ} (hr : r ≠ 0) :
    r ^ 4 * (-2 * (Om * (s ^ 2 - r ^ 2) / (2 * r ^ 3) - ru * rv / r) / r
        - Om * s ^ 2 / r ^ 4)
      = Om * (r ^ 2 - 2 * s ^ 2) + 2 * r ^ 2 * ru * rv := by
  field_simp
  ring

/-- Ω_v/Ω の u 減少は単一のプロファイル不等式と同値:
    Ω(2s²−r²) > 2r²r_u r_v なら ∂_u(Ω_v/Ω) < 0。 -/
theorem ovr_u_deriv_neg {Om s r ru rv : ℝ} (hr : 0 < r)
    (hbound : 2 * r ^ 2 * ru * rv < Om * (2 * s ^ 2 - r ^ 2)) :
    -2 * (Om * (s ^ 2 - r ^ 2) / (2 * r ^ 3) - ru * rv / r) / r
        - Om * s ^ 2 / r ^ 4 < 0 := by
  have hid := ovr_u_deriv_identity (Om := Om) (s := s) (r := r)
    (ru := ru) (rv := rv) (ne_of_gt hr)
  have hr4 : (0 : ℝ) < r ^ 4 := by positivity
  have hneg : r ^ 4 * (-2 * (Om * (s ^ 2 - r ^ 2) / (2 * r ^ 3)
        - ru * rv / r) / r - Om * s ^ 2 / r ^ 4) < 0 := by
    rw [hid]; linarith
  by_contra hcon
  push_neg at hcon
  have := mul_nonneg (le_of_lt hr4) hcon
  linarith

/-- 組立て: 帽子・首データと蓄積形から W_u > 0、W_v ≥ 0、
    r_v ≤ 0、r_u < 0 が伝播する（W_uv ≥ 0、r_uv ≤ 0 を仮定）。 -/
theorem sign_propagation {Wu Wv rv ru Wuv ruv : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x)
    (hWu : Wu x = Wu 0 + ∫ t in (0)..x, Wuv t)
    (hWu0 : 0 < Wu 0)
    (hWv : Wv x = Wv 0 + ∫ t in (0)..x, Wuv t)
    (hWv0 : Wv 0 = 0)
    (hrv : rv x = rv 0 + ∫ t in (0)..x, ruv t)
    (hrv0 : rv 0 = 0)
    (hru : ru x = ru 0 + ∫ t in (0)..x, ruv t)
    (hru0 : ru 0 < 0)
    (hWuv : ∀ t ∈ Set.Icc 0 x, 0 ≤ Wuv t)
    (hruv : ∀ t ∈ Set.Icc 0 x, ruv t ≤ 0) :
    0 < Wu x ∧ 0 ≤ Wv x ∧ rv x ≤ 0 ∧ ru x < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := le_of_integral_nonneg hx hWu hWuv; linarith
  · have := le_of_integral_nonneg hx hWv hWuv; linarith
  · have := le_of_integral_nonpos hx hrv hruv; linarith
  · have := le_of_integral_nonpos hx hru hruv; linarith

end CFT.R2PhiAuxASignProp
