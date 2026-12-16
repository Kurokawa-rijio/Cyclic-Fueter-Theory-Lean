import CFT.Spherical.R2PhiTwoRegime
import CFT.Spherical.R2PhiHatDomination

/-
  命題帳 R2（地平線の分類の対応仮説）:
  R2-L18-leaf-B1-step-7c-P —— Φ の v 依存プロファイル評価と
  (log Ω)_vv ≤ 0 の到達上限 a* の確定（PHI-0.94）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、log Ω の v 方向の凹性
  (log Ω)_vv ≤ 0 はブートストラップ（B1-step）の 7c の条件である。
  対角支配 D(u,v) ≤ D(u,u)（v ≤ u、u ≤ 0.885）は数値的に
  確認されたが、D の v 単調性は偽である。本回は対角支配をさらに
  細分する：表現式から
    D(u,u) - D(u,v)
      = [tanh²(u/√2) - tanh²(v/√2)] + [G(u,u) - G(u,v)]
  （G(u,v) = ∫₀^u ΔΦ(s,v) ds）と分かれる（`diag_diff_split`）。
  tanh² 項は非負で Lean で証明済み（`tanh_gap_nonneg`、
  `tanh_sq_mono_scaled` を使用）。残るのは二項の共同比較
  A + B ≥ 0（`diag_dom_of_joint`）であり、これが d2 の解析的核である。

  数値診断（保存済み Picard 格子 h = 0.005、float 診断——証明ではない。
  検証記録）:
  - G は対角で最大ではない：B < 0 のセルが 7009/15753（44%）、
    min B = -0.3026（u,v) = (0.885, 0)。したがって「tanh 単調性＋
    G の端点最大」という素朴な分離は**反証**される。共同比較が
    正しい形である。
  - 最悪比 max (-B)/A = 0.9818（(u,v) = (0.885, 0)、A = 0.3082、
    B = -0.3026）。内側 (v > 0) でも 0.9785（(0.885, 0.005)）。
    比は 1 未満だが余裕は 0.018 と薄く、束縛はクロスオーバー境界
    （v = 0、u → u_c⁻）で起きる。すなわち u_c 近傍では d2 の解析的
    内容は D(u,u) > 0（u < u_c）そのものに帰着する
    （`joint_at_hat_split`：v = 0 では共同比較は D(u,u) に等しい）。
  - 余裕 min M = D(u,u) - D(u,v) は +0.000087（(0.01, 0.005)）、
    u ≥ 0.05 では +0.000485（(0.05, 0.045)）。
  - 対角値 diag(u) は [0,1] 全域で負（max -0.144783 at u = 1.0）。
    対角は正方形全体で一度も 0 を横切らないので、到達上限 a* = u*
    （≈ 0.9422、帽子横断）が格子分解能 0.005 で確定する。
  - 帽子閉形式と格子帽子の一致：max |hat_grid - hat_formula|
    = 1.04e-04（二重差分のノイズ規模と整合）。
  - クロスオーバー u_c の三次補間：0.88719（線形補間 0.88717 と
    2e-05 の範囲で一致）。

  細分（小分け帳 R2-C2.1d）:
  - PHI-0.94-d2a — tanh² ギャップの非負性。状態：PROVED（本モジュール）。
  - PHI-0.94-d2b — 共同比較 A + B ≥ 0（比の形は `diag_dom_of_ratio`）。
    状態：OPEN（上記の定量値つき）。
  - PHI-0.94-d2c — G の端点最大による分離。状態：RETRACTED（B < 0 の
    セルが 44% あるため反証）。
  - PHI-0.94-d3 — 対角単調性。状態：OPEN（3回のまま）。
  - PHI-0.94-d4 — 定量値。状態：DIAGNOSTIC（本回の値を追加）。
-/

open Real Set
open scoped Topology

namespace CFT.R2PhiDiagJoint

/-- (A) 対角差の二項分割：D(u,u) - D(u,v) は tanh² ギャップと
    ∫ΔΦ ギャップの和である。`R2PhiHatDomination.logOm_vv_diff` の
    対角版（qDiag は v = u での表示）。 -/
theorem diag_diff_split {PhiU PhiV Phi0 : ℝ → ℝ} {u v qDiag qv qv0 : ℝ}
    (hU : IntervalIntegrable PhiU MeasureTheory.volume 0 u)
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepD : qDiag = -(1 / (Real.cosh (u / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiU s)
    (hrepV : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s) :
    (qDiag - qv0) - (qv - qv0)
      = (Real.tanh (u / Real.sqrt 2) ^ 2 - Real.tanh (v / Real.sqrt 2) ^ 2)
        + ((∫ s in (0:ℝ)..u, PhiU s) - (∫ s in (0:ℝ)..u, PhiV s)) := by
  have htu := CFT.R2PhiHatDomination.tanh_sq_eq (x := u / Real.sqrt 2)
  have htv := CFT.R2PhiHatDomination.tanh_sq_eq (x := v / Real.sqrt 2)
  rw [hrepD, hrepV, hrep0, ← htu, ← htv]
  ring

/-- (B) 共同比較からの対角支配：A + B ≥ 0 ならば D(u,v) ≤ D(u,u)。
    d2 の解析的核はこの一つの不等式である。 -/
theorem diag_dom_of_joint {PhiU PhiV Phi0 : ℝ → ℝ} {u v qDiag qv qv0 : ℝ}
    (hU : IntervalIntegrable PhiU MeasureTheory.volume 0 u)
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepD : qDiag = -(1 / (Real.cosh (u / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiU s)
    (hrepV : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s)
    (hjoint : 0 ≤ (Real.tanh (u / Real.sqrt 2) ^ 2
        - Real.tanh (v / Real.sqrt 2) ^ 2)
        + ((∫ s in (0:ℝ)..u, PhiU s) - (∫ s in (0:ℝ)..u, PhiV s))) :
    qv - qv0 ≤ qDiag - qv0 := by
  have hsplit := diag_diff_split hU hV h0 hrepD hrepV hrep0
  linarith

/-- (C) tanh² ギャップの非負性：0 ≤ v ≤ u なら A ≥ 0。
    d2a はこれで PROVED。 -/
theorem tanh_gap_nonneg {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    0 ≤ Real.tanh (u / Real.sqrt 2) ^ 2 - Real.tanh (v / Real.sqrt 2) ^ 2 := by
  have hle := CFT.R2PhiTwoRegime.tanh_sq_mono_scaled hv hvu
  linarith

/-- (D) 比の形の共同比較：∫ΔΦ ギャップが -ρ·(tanh² ギャップ) 以上で
    ρ ≤ 1 ならば対角支配が従う。数値診断では最悪比 ρ = 0.9818 < 1。 -/
theorem diag_dom_of_ratio {PhiU PhiV Phi0 : ℝ → ℝ} {u v qDiag qv qv0 ρ : ℝ}
    (hU : IntervalIntegrable PhiU MeasureTheory.volume 0 u)
    (hV : IntervalIntegrable PhiV MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepD : qDiag = -(1 / (Real.cosh (u / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiU s)
    (hrepV : qv = -(1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiV s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s)
    (hρ : ρ ≤ 1)
    (hratio : (∫ s in (0:ℝ)..u, PhiU s) - (∫ s in (0:ℝ)..u, PhiV s)
      ≥ -ρ * (Real.tanh (u / Real.sqrt 2) ^ 2
        - Real.tanh (v / Real.sqrt 2) ^ 2))
    (hgap : 0 ≤ Real.tanh (u / Real.sqrt 2) ^ 2
      - Real.tanh (v / Real.sqrt 2) ^ 2) :
    qv - qv0 ≤ qDiag - qv0 := by
  apply diag_dom_of_joint hU hV h0 hrepD hrepV hrep0
  have hmul : ρ * (Real.tanh (u / Real.sqrt 2) ^ 2
        - Real.tanh (v / Real.sqrt 2) ^ 2)
      ≤ Real.tanh (u / Real.sqrt 2) ^ 2 - Real.tanh (v / Real.sqrt 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hρ hgap
    simpa using h
  linarith [hratio, hmul, hgap]

/-- (E) 束縛する場合 v = 0：共同比較は D(u,u) そのものに帰着する。
    v = 0 では qv = qv0（帽子）かつ tanh²(0) = 0 なので、
    D(u,u) = tanh²(u/√2) + ∫₀^u (PhiU - Phi0) ds。
    数値診断では最悪比がまさにこの v = 0、u → u_c⁻ で達成される。 -/
theorem joint_at_hat_split {PhiU Phi0 : ℝ → ℝ} {u qDiag qv0 : ℝ}
    (hU : IntervalIntegrable PhiU MeasureTheory.volume 0 u)
    (h0 : IntervalIntegrable Phi0 MeasureTheory.volume 0 u)
    (hrepD : qDiag = -(1 / (Real.cosh (u / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, PhiU s)
    (hrep0 : qv0 = -1 + ∫ s in (0:ℝ)..u, Phi0 s) :
    qDiag - qv0 = Real.tanh (u / Real.sqrt 2) ^ 2
        + ((∫ s in (0:ℝ)..u, PhiU s) - (∫ s in (0:ℝ)..u, Phi0 s)) := by
  have hcosh0 : Real.cosh (0 / Real.sqrt 2) = 1 := by simp
  have hrepV0 : qv0 = -(1 / (Real.cosh (0 / Real.sqrt 2)) ^ 2)
      + ∫ s in (0:ℝ)..u, Phi0 s := by
    rw [hrep0, hcosh0]
    norm_num
  have hsplit := diag_diff_split (u := u) (v := 0) hU h0 h0 hrepD hrepV0 hrep0
  have ht0 : Real.tanh (0 / Real.sqrt 2) ^ 2 = 0 := by simp
  rw [ht0] at hsplit
  linarith [hsplit]

end CFT.R2PhiDiagJoint
