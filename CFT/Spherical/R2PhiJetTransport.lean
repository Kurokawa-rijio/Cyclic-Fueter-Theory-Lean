import CFT.Spherical.R2PhiCapRest

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、d2b1b1b（∂_vΦ ≤ -0.85 の認定）と
  d3a1b（I' ≥ 0 の認定）は自由ジェット Ω_vv・W_vv の区間評価で止まっていた
  （8回）。本モジュールは、そのジェットが「自由」ではなく u 方向の
  輸送方程式をみたすことを Lean 化する：
  (A) W_vv の輸送：∂_u W_vv = D_v(W_uv)。右辺は 1 階ジェットのみで、
      自由ジェットを含まない（6 項の明示形）。
  (B) Ω_vv の輸送：∂_u Ω_vv = (Ω_u/Ω)·Ω_vv + S_Ω。Ω_vv に線形で、
      ソース S_Ω（11 項）は 1 階ジェットのみ（r_uvv は q_u 公式で
      下位ジェットに表示される）。
  (C) r_uvv の表示：D_v(r_uv) - ruvv_b は on-shell 残差 (r_uv - rhsR)
      に比例する。場の方程式 r_uv = rhsR のもとで D_v(r_uv) = ruvv_b。
  初期データ（u = 0 の neck 辺）は閉形式：Ω(0,v) = sech²(v/√2) は格子で
  機械精度で厳密（偏差 ≤ 1.1e-16）、よって Ω_vv(0,v) = (sech²)''(v) =
  sech²(v/√2)·(3tanh²(v/√2)-1)、W(0,v) ≡ 0 より W_vv(0,v) = 0。
  初期データの Lean 化（sech² の二階微分）は解析の葉として残す。

  記号計算（検証記録、sympy 照合）:
  - ruvv_b は q_u 公式からの r_uvv の下位表示。D_v(rhsR) との差は
    (ruv - rhsR)·(Ω·r_v - Ω_v·r)/(Ω·r) と因数分解され、on-shell で 0。
  - S_W = D_v(W_uv) は期待形と一致（6 項）。S_W・S_Ω ともに
    Ω_vv・W_vv を含まない（ジェット形で確認。rhsR 式を代入した形では
    D の写像に ru・rv の連鎖律が落ちるため、初版の S_Om は誤りだった——
    ジェット形で取り直し、格子残差 max 0.145 → 2.5e-04 に改善）。
  - a = Ω_u/Ω（D_v(Ω_uv) の Ω_vv 係数）。S_Ω は 11 項。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録 §4-§6）:
  - |∂_u W_vv(FD) - S_W|：内部で最大 1.90e-05、平均 1.46e-06。
  - |∂_u Ω_vv(FD) - ((Ω_u/Ω)Ω_vv + S_Ω)|：内部で最大 2.52e-04、
    平均 3.86e-05。対角では 4 桁一致。
  - 輸送 ODE を格子係数で u 方向に積分すると、対角のジェットが 4 桁で再現
    される：W_vv(0.87,0.87) = -0.0665、Ω_vv(0.87,0.87) = +0.3222
    （v = 0.885・0.915 でも同様）。
  - 初期データ：|Ω_vv(0,v) - (sech²)''(v)| は FD 誤差レベル（最大 3.3e-05）。
    50 桁区間：Ω_vv(0,0.87) ∈ [-0.069897277030039, -0.069897277030039]、
    Ω_vv(0,0.885) ∈ [-0.052189150582113, -0.052189150582113]。
  - 副産物（d3a1 の帳簿訂正）：列被積分関数は s = 0 で正則（r(0,v) = 1 で
    特異性なし）。「s → 0 で r → 0 で特異」は誤りで、∫_[0,0.05] =
    +0.00204（A_Ωvv のみ）。∫_[0,0.87] ∂_vΦ ds = -0.3974。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2b1b1b2 — W_vv の u-輸送恒等式。状態：PROVED（本モジュール）。
  - PHI-0.94-d2b1b1b3 — Ω_vv の u-輸送恒等式。状態：PROVED（本モジュール）。
  - PHI-0.94-d2b1b1b4 — 初期データ Ω_vv(0,v)・W_vv(0,v) の Lean 化。
    状態：OPEN（sech² の二階微分の解析が要る）。
  - PHI-0.94-d2b1b1b5 — 輸送の区間積分による対角ジェットの認定。
    状態：OPEN・重い（1 階ジェットの区間評価＋ODE の区間積分）。
  - PHI-0.94-d2b1b1b — ∂_vΦ ≤ -0.85 の認定。状態：OPEN（本体は
    d2b1b1b5・d2b1b1c に残る）。d3a1b も同様に輸送＋区間積分に帰着。
-/

namespace CFT.R2PhiJetTransport

/-- (C) D_v(r_uv) と ruvv_b の差は on-shell 残差に比例する。
    D_v(r_uv) は場の方程式の右辺 rhsR を v で微分したもの
    （r_vv は拘束 C_v、r_u の v 微分は r_uv）。ruvv_b は q_u 公式からの
    r_uvv の下位表示。-/
theorem ruvv_diff {r Om W ru rv Ov Wv ruv : ℝ} (hr : r ≠ 0) (hOm : Om ≠ 0) :
    -3*Om*W ^ 4*rv/(2*r ^ 4)
    + 2*Om*W ^ 3*Wv/r ^ 3
    + 3*Om*W ^ 2*rv/r ^ 4
    - 2*Om*W*Wv/r ^ 3
    + Om*rv/(2*r ^ 2)
    - 3*Om*rv/(2*r ^ 4)
    + Ov*W ^ 4/(2*r ^ 3)
    - Ov*W ^ 2/r ^ 3
    - Ov/(2*r)
    + Ov/(2*r ^ 3)
    + 2*Wv ^ 2*ru/r ^ 2
    - ruv*rv/r
    + ru*rv ^ 2/r ^ 2
    - Ov*ru*rv/(Om*r)
    - (-Om*W ^ 4*rv/r ^ 4 + 2*Om*W ^ 3*Wv/r ^ 3 + 2*Om*W ^ 2*rv/r ^ 4 - 2*Om*W*Wv/r ^ 3 - Om*rv/r ^ 4 + 2*Wv ^ 2*ru/r ^ 2 - 2*ruv*rv/r + Ov*ruv/Om)
    = (ruv - ((1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r))
      * (Om * rv - Ov * r) / (Om * r) := by
  field_simp
  ring


/-- (C') 場の方程式 r_uv = rhsR のもとで D_v(r_uv) = ruvv_b。
    すなわち on-shell では r_uvv は下位ジェットで表示される。-/
theorem ruvv_eq_of_ruv_eq {r Om W ru rv Ov Wv ruv : ℝ} (hr : r ≠ 0) (hOm : Om ≠ 0)
    (hruv : ruv = (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r) :
    -3*Om*W ^ 4*rv/(2*r ^ 4)
    + 2*Om*W ^ 3*Wv/r ^ 3
    + 3*Om*W ^ 2*rv/r ^ 4
    - 2*Om*W*Wv/r ^ 3
    + Om*rv/(2*r ^ 2)
    - 3*Om*rv/(2*r ^ 4)
    + Ov*W ^ 4/(2*r ^ 3)
    - Ov*W ^ 2/r ^ 3
    - Ov/(2*r)
    + Ov/(2*r ^ 3)
    + 2*Wv ^ 2*ru/r ^ 2
    - ruv*rv/r
    + ru*rv ^ 2/r ^ 2
    - Ov*ru*rv/(Om*r)
    = -Om*W ^ 4*rv/r ^ 4 + 2*Om*W ^ 3*Wv/r ^ 3 + 2*Om*W ^ 2*rv/r ^ 4 - 2*Om*W*Wv/r ^ 3 - Om*rv/r ^ 4 + 2*Wv ^ 2*ru/r ^ 2 - 2*ruv*rv/r + Ov*ruv/Om := by
  rw [hruv]
  field_simp
  ring


/-- (A) W_vv の u-輸送のソース：D_v(W_uv) の微分形は 6 項の明示形に等しい。
    右辺に自由ジェット Ω_vv・W_vv は現れない。-/
theorem wvv_transport_source {r Om W rv Ov Wv : ℝ} (hr : r ≠ 0) :
    (1 / 2) * (Ov * W * (1 - W ^ 2) / r ^ 2 + Om * Wv * (1 - W ^ 2) / r ^ 2
      - 2 * Om * W ^ 2 * Wv / r ^ 2 - 2 * Om * W * (1 - W ^ 2) * rv / r ^ 3)
    = Om*W ^ 3*rv/r ^ 3 - 3*Om*W ^ 2*Wv/(2*r ^ 2) - Om*W*rv/r ^ 3 + Om*Wv/(2*r ^ 2) - Ov*W ^ 3/(2*r ^ 2) + Ov*W/(2*r ^ 2) := by
  field_simp
  ring


/-- (B) Ω_vv の u-輸送：D_v(Ω_uv)（ジェット形）は (Ω_u/Ω)·Ω_vv + S_Ω。
    S_Ω（11 項）に自由ジェットは現れない。-/
theorem omvv_transport {r Om W ru rv Ou Ov Wv ruv Omvv : ℝ} (hr : r ≠ 0)
    (hOm : Om ≠ 0) :
    6*Om ^ 2*W ^ 4*rv/r ^ 5
    - 8*Om ^ 2*W ^ 3*Wv/r ^ 4
    - 12*Om ^ 2*W ^ 2*rv/r ^ 5
    + 8*Om ^ 2*W*Wv/r ^ 4
    + 6*Om ^ 2*rv/r ^ 5
    - 3*Om*Ov*W ^ 4/r ^ 4
    + 6*Om*Ov*W ^ 2/r ^ 4
    - 3*Om*Ov/r ^ 4
    - 4*Om*Wv ^ 2*ru/r ^ 3
    + 6*Om*ruv*rv/r ^ 2
    - 6*Ov*ruv/r
    + Omvv*Ou/Om
    = (Ou / Om) * Omvv + (6*Om ^ 2*W ^ 4*rv/r ^ 5 - 8*Om ^ 2*W ^ 3*Wv/r ^ 4 - 12*Om ^ 2*W ^ 2*rv/r ^ 5 + 8*Om ^ 2*W*Wv/r ^ 4 + 6*Om ^ 2*rv/r ^ 5 - 3*Om*Ov*W ^ 4/r ^ 4 + 6*Om*Ov*W ^ 2/r ^ 4 - 3*Om*Ov/r ^ 4 - 4*Om*Wv ^ 2*ru/r ^ 3 + 6*Om*ruv*rv/r ^ 2 - 6*Ov*ruv/r) := by
  field_simp
  ring
