import CFT.Spherical.R2SvFar6b

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4
  :
  S_v ≥ 0 の自己完結照合、b@0.83 の壁に対する NegInt 天井の先——
  Omlo の厳密項と Wvlo 被積分関数の 1/r² 対 sec⁴。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR-6b（`R2SvFar6b`）で NegInt = 0 の天井
  は SV −0.0507 と確定し、NegInt 経路だけでは 0.83 は閉じない。
  本回はその天井の先の二つの側を定量化した。

  診断（`検証スクリプト`、B1 数値解 検証記録 との対照。
  npz 値は診断のみ。50 桁区間演算は生成器 `検証スクリプト` の側）:
  - Side A（Omlo の厳密項 v·√2·tan + 2 ln cosh）:
    (log Ω)_v(u,0) = −√2·tan(u/√2) が格子上で最大誤差 3e-06 で成立
    （符号の反対は誤差 1.88 で排除）。tan 項にゆるみはない——
    **Side A-tan は閉じた**。Omlo の log ゆるみ（u=0.83 で +0.2499、
    Omlo/真値 = 0.779）はすべて Φ 項：K(u) + a²·NegInt/2 で、
    K(u) = ∫₀^a (a−t)·∫₀^u Φ ds dt は正（u=0.83 で +0.2127）。
    さらに Φ ≥ 0 が [0,0.83]² の格子全点で成立（min +0.005、
    (−Φ)⁺ の最大は 0）——すなわち ∫₀^u (−Φ)⁺ ds ≡ 0 で、
    NegInt の罰則は実際の解に対しては全面的に余計である。
    Φ の sympy による六項分解（`検証スクリプト`）は符号が
    混ざる（GOOD 2 項・BAD 4 項）ため、Φ ≥ 0 の認定は新葉 6b4a
    として残る。帽子値 I(u,0) = sin²θ/cos⁴θ は厳密（格子 0.6381
    に対し公式 0.6380）。
  - Side B（Wvlo 被積分関数の 1/r² 対 sec⁴）:
    Wvlo[108] = 0.049508 に対し真の W_v = 0.061431（比 0.806）。
    因子分解（V0 = 0.050169 を基準）：sec⁴ → 真の 1/r² は
    ×1.0050（(cos²/r)² は最大 1.0218 でほぼ tight——**sec⁴ 側は
    閉じた**）、Omlo → 真の Ω は ×1.1222、sin → 真の W は
    ×1.0850。Wvlo → 真値の天井は ×1.2408 で、SV 利得 +0.2426
    （余裕 −0.118058 → +0.1246、Aprof 固定）。
  - F7（Wvlo の不動点）: Wvlo 被積分関数の下界は高さ t ∈ [0,a]
    のすべてで有効（各因子が t について正しい向きに単調）なので
    W_v(s,t) ≥ Wvlo(s) がすべての t ≤ a で成り立ち、
    W(s,a) ≥ sin(s/√2) + a·Wvlo(s) =: Wlo2(s)。Wlo2 を W 因子に
    使って Wvlo を作り直す不動点反復は有効で、診断では
    Wvlo[108] 0.049508 → 0.051896（×1.0482、7 回で収束）、
    SV 利得 +0.0513（Aprof 固定、余裕 → −0.0667）。
    生成器 `検証スクリプト` に SVFAR_F7 として実装し、
    b@0.83 で実行（`検証スクリプト`）。
    F7 単独では 0.83 は通らないが、NegInt = 0（Φ ≥ 0 の認定）と
    合わせれば −0.0507 + 0.051 ≈ 0 の境界に届く見込み。

  本モジュールはこの解析の代数核——1/r² ≥ sec⁴、sec⁴ の原始関数、
  Wvlo 被積分関数の点別比較、F7 反復の単調性、Omlo の log 分解と
  ゆるみの二分割、W 下界の積分形——を形式化する。区間演算の照合
  そのものは生成器の側に残す（従来の流儀）。

  検証：sympy による Φ の六項分解の照合（検証スクリプト、全チェック
  PASS）、npz との対照（Taylor 恒等式の残差 5.6e-06、W_v 積分恒等式の
  残差 2.2e-14）。フロートは表示と診断のみ。
-/

namespace CFT.R2SvFar6b4

/-- (SVFAR6B4-0) 1/r² ≥ sec⁴：0 < r ≤ cos²θ なら
    1/r² ≥ 1/cos⁴θ。照合では r(s,a) ≤ cos²(s/√2)（r_v ≤ 0 と帽子値）
    から Wvlo 被積分関数の 1/r² を sec⁴ で下から押さえる（E）。
    診断では (cos²/r)² ≤ 1.0218 で、sec⁴ 側のゆるみは積分で
    わずか ×1.0050（ほぼ tight）。 -/
theorem one_div_r_sq_ge_sec4 {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h : r ≤ c ^ 2) :
    1 / c ^ 4 ≤ 1 / r ^ 2 := by
  have hr2 : (0:ℝ) < r ^ 2 := by positivity
  have hc4 : (0:ℝ) < c ^ 4 := by positivity
  have hle : r ^ 2 ≤ c ^ 4 := by
    calc r ^ 2 ≤ (c ^ 2) ^ 2 := by
          apply pow_le_pow_left₀ (le_of_lt hr) h
        _ = c ^ 4 := by ring
  exact one_div_le_one_div_of_le hr2 hle

/-- (SVFAR6B4-1) sec⁴ の原始関数：
    (√2/3)·sec³(s/√2) の s についての微分は sin(s/√2)·sec⁴(s/√2)。
    照合ではセル積分 ∫ sin(s/√2)·sec⁴(s/√2) ds
    = √2·(sec³(th₁) − sec³(th₀))/3（th = s/√2）の閉形式を与える。
    cos(s/√2) ≠ 0 が要る。 -/
theorem sec4_antideriv_hasDerivAt {s : ℝ}
    (hc : Real.cos (s / Real.sqrt 2) ≠ 0) :
    HasDerivAt (fun t => Real.sqrt 2 / 3 * (Real.cos (t / Real.sqrt 2))⁻¹ ^ 3)
      (Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4) s := by
  have hsqrt : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h1 : HasDerivAt (fun t => t / Real.sqrt 2) (1 / Real.sqrt 2) s := by
    simpa using (hasDerivAt_id s).div_const (Real.sqrt 2)
  have h2 : HasDerivAt (fun t => Real.cos (t / Real.sqrt 2))
      (-(Real.sin (s / Real.sqrt 2) * (Real.sqrt 2)⁻¹)) s := by
    have h := (Real.hasDerivAt_cos (s / Real.sqrt 2)).comp s h1
    simpa [Function.comp_def] using h
  have h3 : HasDerivAt (fun t => (Real.cos (t / Real.sqrt 2))⁻¹)
      (Real.sin (s / Real.sqrt 2) / (Real.sqrt 2 * (Real.cos (s / Real.sqrt 2)) ^ 2)) s := by
    have h := h2.inv hc
    have hval : -(-(Real.sin (s / Real.sqrt 2) * (Real.sqrt 2)⁻¹))
        / (Real.cos (s / Real.sqrt 2)) ^ 2
        = Real.sin (s / Real.sqrt 2) / (Real.sqrt 2 * (Real.cos (s / Real.sqrt 2)) ^ 2) := by
      field_simp
    rw [hval] at h
    exact h
  have h4 : HasDerivAt (fun t => ((Real.cos (t / Real.sqrt 2))⁻¹) ^ 3)
      (3 * ((Real.cos (s / Real.sqrt 2))⁻¹) ^ 2
        * (Real.sin (s / Real.sqrt 2) / (Real.sqrt 2 * (Real.cos (s / Real.sqrt 2)) ^ 2))) s :=
    h3.pow 3
  have h5 : HasDerivAt (fun t => Real.sqrt 2 / 3 * ((Real.cos (t / Real.sqrt 2))⁻¹) ^ 3)
      (Real.sqrt 2 / 3 * (3 * ((Real.cos (s / Real.sqrt 2))⁻¹) ^ 2
        * (Real.sin (s / Real.sqrt 2) / (Real.sqrt 2 * (Real.cos (s / Real.sqrt 2)) ^ 2)))) s :=
    h4.const_mul (Real.sqrt 2 / 3)
  have heq : Real.sqrt 2 / 3 * (3 * ((Real.cos (s / Real.sqrt 2))⁻¹) ^ 2
        * (Real.sin (s / Real.sqrt 2) / (Real.sqrt 2 * (Real.cos (s / Real.sqrt 2)) ^ 2)))
      = Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4 := by
    field_simp
    ring
  rw [heq] at h5
  exact h5

/-- (SVFAR6B4-2) Wvlo セル被積分関数の点別比較（F7 の有効性の核）：
    すべての因子の下界がその高さ t でも有効なら、コードの被積分関数
    (Omlo/2)·sin·sec⁴·(1−Whi²)⁺ は真の被積分関数
    (Ω/(2r²))·W·(1−W²) 以下。因子はすべて非負。
    照合では Omlo(s,a) ≤ Ω(s,t)（Omlo は v について非増加）、
    sec⁴ ≤ 1/r²（SVFAR6B4-0、t によらない）、sin ≤ W（W_v ≥ 0）、
    (1−WhiA(a)²)⁺ ≤ 1−W(t)²（W は v について非減少）。 -/
theorem wvlo_cell_integrand_le {Omlo Om rinv2 sec4 Wlo W g1 g2 : ℝ}
    (hOm : Omlo ≤ Om) (hr : sec4 ≤ rinv2) (hW : Wlo ≤ W)
    (hg : g1 ≤ g2) (hOm_nn : 0 ≤ Omlo) (hr_nn : 0 ≤ sec4)
    (hW_nn : 0 ≤ Wlo) (hg_nn : 0 ≤ g1) :
    Omlo / 2 * Wlo * sec4 * g1 ≤ Om / 2 * W * rinv2 * g2 := by
  have hOm2 : (0:ℝ) ≤ Om / 2 := by linarith
  have hWnn : (0:ℝ) ≤ W := by linarith
  have hrnn : (0:ℝ) ≤ rinv2 := by linarith
  have h1 : Omlo / 2 * Wlo ≤ Om / 2 * W :=
    mul_le_mul (by linarith : Omlo / 2 ≤ Om / 2) hW hW_nn hOm2
  have h2 : Omlo / 2 * Wlo * sec4 ≤ Om / 2 * W * rinv2 :=
    mul_le_mul h1 hr hr_nn (mul_nonneg hOm2 hWnn)
  exact mul_le_mul h2 hg hg_nn (mul_nonneg (mul_nonneg hOm2 hWnn) hrnn)

/-- (SVFAR6B4-3) F7 反復の単調性：Wlo2 = sin + a·Wvlo_prev（a ≥ 0、
    Wvlo_prev ≥ 0、∫sec⁴ ≥ 0）なら、反復後のセル積分は反復前以上。
    診断では 7 回で収束し Wvlo[108] は ×1.0482 までしか上がらない
    （真値 ×1.2408 の天井には届かないが、単調増加は保証される）。 -/
theorem wvlo_iter_step_mono {sint wint a wprev : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ wprev) (hwi : 0 ≤ wint) :
    sint ≤ sint + a * wprev * wint := by
  have h : 0 ≤ a * wprev * wint := by positivity
  linarith

/-- (SVFAR6B4-4) Omlo の log 分解：cos θ > 0 のとき
    log (cos²θ · exp(−(v·√2·tan θ + 2·ln cosh(v/√2) + v²·N/2)))
    = 2·log(cos θ) − (v·√2·tan θ + 2·ln cosh(v/√2) + v²·N/2)。
    tan 項・ln cosh 項・NegInt 項の三つが指数部に分離する。 -/
theorem omlo_log_split {c arg : ℝ} (hc : 0 < c) :
    Real.log (c ^ 2 * Real.exp (-arg)) = 2 * Real.log c - arg := by
  rw [Real.log_mul (by positivity : c ^ 2 ≠ 0) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_pow]
  ring

/-- (SVFAR6B4-5) Omlo ゆるみの二分割：Taylor 剰余の恒等式
    log Ω_true = log cos²θ + a·q0 − 2·ln cosh(a/√2) + K を仮定すると、
    log Ω_true − log Omlo = a·(q0 + √2·tan θ) + (K + a²·N/2)。
    第一項は tan 項のゆるみ（診断では 0——(log Ω)_v(u,0) = −√2 tan
    が厳密）、第二項は Φ 項のゆるみ（診断では K > 0 かつ N > 0 で
    すべてこちら）。 -/
theorem omlo_slack_split {logOm_true logcos2 q0 K a N th : ℝ}
    (hTaylor : logOm_true = logcos2 + a * q0 - 2 * Real.log (Real.cosh (a / Real.sqrt 2)) + K)
    (hOmlo : Real.log (Real.cos th ^ 2
      * Real.exp (-(a * Real.sqrt 2 * Real.tan th
        + 2 * Real.log (Real.cosh (a / Real.sqrt 2)) + a ^ 2 * N / 2)))
      = logcos2 - (a * Real.sqrt 2 * Real.tan th
        + 2 * Real.log (Real.cosh (a / Real.sqrt 2)) + a ^ 2 * N / 2)) :
    logOm_true - Real.log (Real.cos th ^ 2
      * Real.exp (-(a * Real.sqrt 2 * Real.tan th
        + 2 * Real.log (Real.cosh (a / Real.sqrt 2)) + a ^ 2 * N / 2)))
      = a * (q0 + Real.sqrt 2 * Real.tan th) + (K + a ^ 2 * N / 2) := by
  rw [hOmlo, hTaylor]
  ring

/-- (SVFAR6B4-6) W 下界の積分形：区間 [0,a] 上で Wvlo ≤ Wv(t) なら
    a·Wvlo ≤ ∫₀^a Wv。W(s,0) = sin と合わせると
    W(s,a) ≥ sin + a·Wvlo（F7 の Wlo2）になる。区間の向きは
    a ≥ 0 を仮定する。 -/
theorem Wvlo_integral_bound {Wv : ℝ → ℝ} {Wvlo a : ℝ}
    (ha : 0 ≤ a) (hWv : ∀ t ∈ Set.Icc (0:ℝ) a, Wvlo ≤ Wv t)
    (hcont : ContinuousOn Wv (Set.uIcc 0 a)) :
    a * Wvlo ≤ ∫ t in (0:ℝ)..a, Wv t := by
  have h1 : (∫ _ in (0:ℝ)..a, Wvlo) ≤ ∫ t in (0:ℝ)..a, Wv t := by
    apply intervalIntegral.integral_mono_on ha
    · exact continuousOn_const.intervalIntegrable
    · exact hcont.intervalIntegrable
    · exact hWv
  rw [intervalIntegral.integral_const] at h1
  simpa using h1

end CFT.R2SvFar6b4
