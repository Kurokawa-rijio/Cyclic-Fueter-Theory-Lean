import CFT.Spherical.R2PhiDiagJoint

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
   d2b（共同比較 A + B ≥ 0）の束縛はクロスオーバー境界
  （v = 0、u → u_c⁻）で起きることが確定した。本回は d2b を
  境界レジーム d2b1 と内側レジーム d2b2 に分離する。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録。閉形式の部分のみ mpmath 50桁
  区間演算で裏づけ）:
  - d2b1（境界レジーム u ∈ [0.87, u_c)、u_c ≈ 0.88719）:
    D(u,u) は u_c へ線形に接近する。傾き D' ≈ -2.54（u = 0.885 での
    中心差分；0.88 で -2.47、0.89 で -2.62）。線形接近率
    s = D(u,u)/(u_c - u) は 2.45（0.87）・2.52（0.88）・2.56（0.885）。
    格子上で **D(u,u) ≥ 2.4·(u_c - u)（u ∈ [0.87, 0.885]、最小残差
    +0.000351）** が成立する。ただし [0.85, 0.885] では失敗する
    （最小残差 -0.003734）——線形下界は局所的で、[0.87, u_c) まで。
    傾きの分解 D' = diag' - hat'：hat' は閉形式で hat'(u_c) ≈ 3.2092
    （50桁）、diag' ≈ +0.64（格子有限差分）と整合する。
    解析的目標は D(u,u) ≥ s·(u_c - u)（s ≈ 2.4）の証明で、diag' の
    制御（Φ プロファイル）と hat' の閉形式が要る（`pos_of_linear_rate`
    がその形、`diag_hat_diff_split` が傾きの分解）。
  - d2b2（内側レジーム u ≤ 0.85）:
    最悪比は 0.7043（(0.85, 0)、A = 0.2892、B = -0.2037）で余裕は
    0.296 と十分。u ≤ 0.80 では最悪比 0.5792（(0.8, 0.795)、
    対角近傍のセル）で余裕は 0.42。すなわち内側では比の上界 ρ ≤ 0.71
    があれば十分で、全体の 0.9818 よりはるかに楽である。
    行別最小余裕は u = 0.80 で +0.001123（v = 0.795）、u = 0.85 で
    +0.000835（v = 0.845）と対角近傍で起きる——内側の束縛は対角近傍、
    境界の束縛は v = 0 線と、機構が違う。
  - 角 (0.01, 0.005) の薄い余裕 +0.000087 は比の問題ではない：
    A = 0.000037、B = +0.000050（G は対角で最大）で、D(u,u) ~ 2u²
    のスケール効果である（D(0.01) = 0.000200 = 2·0.01²）。
  - 閉形式の区間値（50桁）: A(0.885, 0) ∈ [0.30818724656213375,
    0.30818724656213415]、hat(0.885) ∈ [-0.20495491355036122,
    -0.20495491355035878]（格子 -0.204964 と整合）、u* ∈
    [0.94220484121866877, 0.94220484121866977]、hat(u*) ∋ 0
    （区間幅 ~7e-15）。
  - 回帰：値（min M +0.000087、u ≥ 0.05 で +0.000485、
    最悪比 0.9818）と完全一致。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2b1 — 境界レジームの線形接近率。状態：OPEN（定量化済み。
    解析的目標は D(u,u) ≥ 2.4·(u_c - u) on [0.87, u_c)）。
  - PHI-0.94-d2b2 — 内側レジームの一様比上界。状態：OPEN（定量化済み。
    解析的目標は ρ ≤ 0.71 on u ≤ 0.85）。
  - PHI-0.94-d2b（親）— 状態：OPEN（上記二つに分離）。
  - PHI-0.94-d3 — 対角単調性。状態：OPEN（3回のまま。参考値：
    diag' ≈ +0.64（u_c 近傍）、diag(0.885) = -0.199357 は -0.199 を
    0.000357 下回る）。
  - PHI-0.94-d4 — 定量値。状態：DIAGNOSTIC（本回の値を追加）。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiDiagSplit

/-- (A) 境界線 v = 0 での余裕は D(u,u) そのものに等しい。
    `joint_at_hat_split` の系：d2b1 の解析的内容は D(u,u) > 0 である。 -/
theorem margin_at_hat_eq_diag {PhiU Phi0 : ℝ → ℝ} {u qDiag qv0 : ℝ}
    (hU : IntervalIntegrable PhiU MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepD : qDiag = -(1 / (Real.cosh (u / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiU s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s) :
    (qDiag - qv0) - (qv0 - qv0) = Real.tanh (u / Real.sqrt 2) ^ 2
        + ((∫ s in (0:ℝ)..u, PhiU s) - (∫ s in (0:ℝ)..u, Phi0 s)) := by
  have h := CFT.R2PhiDiagJoint.joint_at_hat_split hU h0 hrepD hrep0
  linarith

/-- (B) 二レジーム組立て：内側では一様余裕 m1、境界レジームでは
    v = 0 線が最悪でその余裕が m0 ならば、全体で min m1 m0 の余裕がある。
    d2b1・d2b2 への分離の形そのものである。境界レジームでの
    「v = 0 が最悪」という入力（hBndWorst）は解析的に OPEN のまま。 -/
theorem joint_two_regime {M : ℝ → ℝ → ℝ} {u1 uc m1 m0 : ℝ}
    (hInt : ∀ u v : ℝ, u ≤ u1 → v ≤ u → m1 ≤ M u v)
    (hBndWorst : ∀ u v : ℝ, u1 ≤ u → u < uc → v ≤ u → M u 0 ≤ M u v)
    (hBnd : ∀ u : ℝ, u1 ≤ u → u < uc → m0 ≤ M u 0) :
    ∀ u v : ℝ, u < uc → v ≤ u → min m1 m0 ≤ M u v := by
  intro u v hu hvu
  by_cases hu1 : u ≤ u1
  · exact le_trans (min_le_left m1 m0) (hInt u v hu1 hvu)
  · push_neg at hu1
    exact le_trans (min_le_right m1 m0)
      (le_trans (hBnd u (le_of_lt hu1) hu)
        (hBndWorst u v (le_of_lt hu1) hu hvu))

/-- (C) 比からの定量余裕：-B ≤ ρ·A かつ ρ ≤ 1 ならば
    A + B ≥ (1 - ρ)·A。d2b2 の内側では ρ ≤ 0.71 で十分
    （余裕 (1 - ρ)·A ≥ 0.29·A）。 -/
theorem ratio_margin {A B ρ : ℝ} (hA : 0 ≤ A) (hρ : ρ ≤ 1)
    (hratio : -B ≤ ρ * A) : (1 - ρ) * A ≤ A + B := by
  have h : ρ * A ≤ A := by
    have hmul := mul_le_mul_of_nonneg_right hρ hA
    simpa using hmul
  linarith

/-- (D) 線形接近率からの正値性：f(u) ≥ s·(u_c - u)（s > 0）ならば
    u < u_c で f(u) > 0。d2b1 の解析的目標の形である。 -/
theorem pos_of_linear_rate {f : ℝ → ℝ} {uc s : ℝ} (hs : 0 < s)
    (hrate : ∀ u : ℝ, u ≤ uc → s * (uc - u) ≤ f u) {u : ℝ} (hu : u < uc) :
    0 < f u := by
  have h1 := hrate u (le_of_lt hu)
  have h2 : 0 < s * (uc - u) := mul_pos hs (sub_pos.mpr hu)
  linarith

/-- (E) 傾きの分解：対角値の差は diag の差と hat の差の差である。
    すなわち D の傾きは diag' - hat' で、hat' は閉形式
    （hat'(u_c) ≈ 3.2092）で与えられる。d2b1 の解析は diag' の
    制御に帰着する。 -/
theorem diag_hat_diff_split {d1 d2 h1 h2 : ℝ} :
    (d2 - h2) - (d1 - h1) = (d2 - d1) - (h2 - h1) := by
  ring

end CFT.R2PhiDiagSplit
