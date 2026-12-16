import CFT.Spherical.WedgeUniqueness

/-
  命題帳 R2（地平線の分類の対応仮説）最終プッシュ :
  SV-Lean —— S_v ≥ 0 の組立て定理の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、ブートストラップ
  R2-L18-leaf-B1 の符号の鎖に出るソース
    S = 4·Wu·Wv·(3W²−1) − (2Ω/r²)·W²(1−W²)²
  （恒等式 (I6): e_uv = S − (Ω/r²)e の S）の v 微分 S_v ≥ 0 の話。
  S_v ≥ 0 は 'b' 変種のブートストラップの入力条件で、数値的には
  50 桁区間演算で [0,0.74]² まで自己完結に閉じている
  （検証記録 が正本）。
  このモジュールはその組立て基準を Lean で固定する：
  分解恒等式の代数形（W_uv = rhsW を代入した形、sympy で厳密照合済み）、
  各項の符号補題、共有核の恒等式 ∂_v(rhsW) = rhsW·L の代数形、
  W_vv ≤ 0 の核補題、そしてプロファイル不等式からの組立て。
  分解恒等式そのものを場の方程式から導く部分（S の HasDerivAt 連鎖）と
  数値仮説の discharge は区間演算側の仕事で、ここでは仮説として取る。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SvAssembly

/-- S_v 分解の正項 P1 = 24·W·Wu·Wv²。 -/
def svP1 (W Wu Wv : ℝ) : ℝ := 24 * W * Wu * Wv ^ 2

/-- S_v 分解の負項 N1 = −(6Ω/r²)·W·Wv·(1−W²)(1−3W²)。 -/
noncomputable def svN1 (Om W Wv r : ℝ) : ℝ :=
  -(6 * Om / r ^ 2) * W * Wv * (1 - W ^ 2) * (1 - 3 * W ^ 2)

/-- S_v 分解の正項 Mpos = −(2Ω_v/r²)·W²(1−W²)²。 -/
noncomputable def svMpos (Ov W r : ℝ) : ℝ := -(2 * Ov / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2

/-- S_v 分解の負項 Mneg = (4Ω·r_v/r³)·W²(1−W²)²。 -/
noncomputable def svMneg (Om W rv r : ℝ) : ℝ := (4 * Om * rv / r ^ 3) * W ^ 2 * (1 - W ^ 2) ^ 2

/-- S_v 分解の X 項 = 4·Wu·W_vv·(3W²−1)。S_v に現れる未決定の
    二階微分は W_vv のみ（Ω_vv も r_vv も出ない）。 -/
def svX (Wu Wvv W : ℝ) : ℝ := 4 * Wu * Wvv * (3 * W ^ 2 - 1)

/-- 分解恒等式の代数形：S の形式的 v 微分（jet の微分を
    (Wv, W_uv, W_vv, Ω_v, r_v) とし、W_uv には方程式 W_uv = rhsW を
    代入したもの）は P1 + N1 + Mpos + Mneg + X に等しい。
    sympy で厳密に照合済み（`検証記録` §3）。 -/
theorem sv_decomp_algebra {Om Ov W r Wu Wv Wvv rv : ℝ} (hr : r ≠ 0) :
    4 * (rhsW Om W r * Wv * (3 * W ^ 2 - 1) + Wu * Wvv * (3 * W ^ 2 - 1)
        + Wu * Wv * (6 * W * Wv))
      - ((2 * Ov / r ^ 2 - 4 * Om * rv / r ^ 3) * W ^ 2 * (1 - W ^ 2) ^ 2
        + (2 * Om / r ^ 2) * (2 * W * Wv * (1 - W ^ 2) ^ 2
          - 4 * W ^ 3 * Wv * (1 - W ^ 2)))
    = svP1 W Wu Wv + svN1 Om W Wv r + svMpos Ov W r + svMneg Om W rv r
      + svX Wu Wvv W := by
  simp only [rhsW, svP1, svN1, svMpos, svMneg, svX]
  field_simp
  ring

/-- 共有核の恒等式の代数形：rhsW の形式的 v 微分は rhsW·L、
    L = Ω_v/Ω + (1−3W²)W_v/(W(1−W²)) − 2r_v/r。
    この核 L は step-7 の W_uv 単調性と S_v ≥ 0 の両方を支配する。
    L 自体は W = 0 で特異だが積 rhsW·L は正則（ここでは W ≠ 0 の側で
    恒等式として固定する）。sympy で厳密に照合済み。 -/
theorem rhsW_deriv_algebra {Om Ov W r Wv rv : ℝ} (hr : r ≠ 0) (hOm : Om ≠ 0)
    (hW : W ≠ 0) (h1W : (1 : ℝ) - W ^ 2 ≠ 0) :
    (1 / 2) * (Ov * W * (1 - W ^ 2) + Om * Wv * (1 - W ^ 2)
        - 2 * Om * W ^ 2 * Wv) / r ^ 2 - 2 * rhsW Om W r * rv / r
    = rhsW Om W r * (Ov / Om + (1 - 3 * W ^ 2) * Wv / (W * (1 - W ^ 2))
      - 2 * rv / r) := by
  have hW1 : W * (1 - W ^ 2) ≠ 0 := mul_ne_zero hW h1W
  simp only [rhsW]
  field_simp
  ring

/-- P1 の符号：W, Wu ≥ 0 なら P1 ≥ 0。 -/
theorem svP1_nonneg {W Wu Wv : ℝ} (hW : 0 ≤ W) (hWu : 0 ≤ Wu) :
    0 ≤ svP1 W Wu Wv := by
  have h2 : (0 : ℝ) ≤ Wv ^ 2 := by positivity
  unfold svP1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW) hWu) h2

/-- N1 の符号：Ω, W, Wv ≥ 0 かつ 3W² ≤ 1（W ≤ 1/√3）なら N1 ≤ 0。 -/
theorem svN1_nonpos {Om W Wv r : ℝ} (hOm : 0 ≤ Om) (hW : 0 ≤ W) (hWv : 0 ≤ Wv)
    (hW3 : 3 * W ^ 2 ≤ 1) (hr : r ≠ 0) : svN1 Om W Wv r ≤ 0 := by
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have h1 : (0 : ℝ) ≤ 1 - W ^ 2 := by nlinarith
  have h2 : (0 : ℝ) ≤ 1 - 3 * W ^ 2 := by linarith
  have hP : (0 : ℝ) ≤ (6 * Om / r ^ 2) * W * Wv * (1 - W ^ 2) * (1 - 3 * W ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (by norm_num) hOm) hr2.le) hW) hWv) h1) h2
  have heq : svN1 Om W Wv r
      = -((6 * Om / r ^ 2) * W * Wv * (1 - W ^ 2) * (1 - 3 * W ^ 2)) := by
    unfold svN1
    ring
  rw [heq]
  linarith

/-- Mpos の符号：Ω_v ≤ 0 なら Mpos ≥ 0。 -/
theorem svMpos_nonneg {Ov W r : ℝ} (hOv : Ov ≤ 0) (hr : r ≠ 0) :
    0 ≤ svMpos Ov W r := by
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hW2 : (0 : ℝ) ≤ W ^ 2 := by positivity
  have hq : (0 : ℝ) ≤ (1 - W ^ 2) ^ 2 := by positivity
  have h1 : (0 : ℝ) ≤ -(2 * Ov / r ^ 2) := by
    have hle : (2 * Ov / r ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hOv) hr2.le
    linarith
  have heq : svMpos Ov W r = (-(2 * Ov / r ^ 2)) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
    unfold svMpos
    ring
  rw [heq]
  exact mul_nonneg (mul_nonneg h1 hW2) hq

/-- Mneg の符号：Ω ≥ 0、r_v ≤ 0、r > 0 なら Mneg ≤ 0（小さい負項）。 -/
theorem svMneg_nonpos {Om W rv r : ℝ} (hOm : 0 ≤ Om) (hrv : rv ≤ 0) (hr : 0 < r) :
    svMneg Om W rv r ≤ 0 := by
  have hr3 : (0 : ℝ) < r ^ 3 := by positivity
  have hW2 : (0 : ℝ) ≤ W ^ 2 := by positivity
  have hq : (0 : ℝ) ≤ (1 - W ^ 2) ^ 2 := by positivity
  have h1 : (4 * Om * rv / r ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hOm) hrv) hr3.le
  have heq : svMneg Om W rv r = (4 * Om * rv / r ^ 3) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
    unfold svMneg
    ring
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hW2) hq

/-- X の符号：Wu ≥ 0、W_vv ≤ 0、3W² ≤ 1 なら X ≥ 0。
    X の符号問題は W_vv ≤ 0 と等価で、共有核 L ≤ 0 から解ける。 -/
theorem svX_nonneg {Wu Wvv W : ℝ} (hWu : 0 ≤ Wu) (hWvv : Wvv ≤ 0)
    (hW3 : 3 * W ^ 2 ≤ 1) : 0 ≤ svX Wu Wvv W := by
  have h1 : Wu * Wvv ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hWu hWvv
  have h2 : (3 * W ^ 2 - 1) ≤ 0 := by linarith
  have heq : svX Wu Wvv W = 4 * (Wu * Wvv) * (3 * W ^ 2 - 1) := by
    unfold svX
    ring
  rw [heq]
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h1) h2

/-- 符号が決まれば |N1| = −N1（プロファイル不等式の照合形）。 -/
theorem abs_svN1 {Om W Wv r : ℝ} (hOm : 0 ≤ Om) (hW : 0 ≤ W) (hWv : 0 ≤ Wv)
    (hW3 : 3 * W ^ 2 ≤ 1) (hr : r ≠ 0) :
    |svN1 Om W Wv r| = -svN1 Om W Wv r :=
  abs_of_nonpos (svN1_nonpos hOm hW hWv hW3 hr)

/-- 符号が決まれば |Mneg| = −Mneg。 -/
theorem abs_svMneg {Om W rv r : ℝ} (hOm : 0 ≤ Om) (hrv : rv ≤ 0) (hr : 0 < r) :
    |svMneg Om W rv r| = -svMneg Om W rv r :=
  abs_of_nonpos (svMneg_nonpos hOm hrv hr)

/-- 核補題：W_vv = ∫₀^u g·L ds と書け、g ≥ 0、L ≤ 0（区間上）なら
    W_vv ≤ 0。実際の解では g = W_uv = rhsW、L は共有核で、
    W_vv(0,v) = 0（首データ W(0,·) ≡ 0）からこの表示が出る。 -/
theorem Wvv_nonpos_of_kernel {Wvv : ℝ} {g L : ℝ → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hrep : Wvv = ∫ s in (0 : ℝ)..u, g s * L s)
    (hg : ∀ s ∈ Icc (0 : ℝ) u, 0 ≤ g s) (hL : ∀ s ∈ Icc (0 : ℝ) u, L s ≤ 0) :
    Wvv ≤ 0 := by
  rw [hrep]
  have h := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hu
    (f := fun s => -(g s * L s)) (fun s hs => by
      have hgl := mul_nonpos_of_nonneg_of_nonpos (hg s hs) (hL s hs)
      show (0 : ℝ) ≤ -(g s * L s)
      linarith)
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- 組立て基準（絶対値形）：S_v = P1 + N1 + Mpos + Mneg + X と
    プロファイル不等式 P1 + Mpos + X ≥ |N1| + |Mneg| から S_v ≥ 0。
    区間演算の SV 照合（`検証記録` §4）が discharge するのは
    この hprof である。 -/
theorem sv_nonneg_of_profile {Sv P1 N1 Mpos Mneg X : ℝ}
    (hSv : Sv = P1 + N1 + Mpos + Mneg + X)
    (hprof : |N1| + |Mneg| ≤ P1 + Mpos + X) : 0 ≤ Sv := by
  have h1 : -|N1| ≤ N1 := neg_abs_le N1
  have h2 : -|Mneg| ≤ Mneg := neg_abs_le Mneg
  linarith

/-- 組立て基準（項別評価形）：正項の下界 p, m, x と負項の大きさの
    上界 n, g が n + g ≤ p + m + x をみたせば S_v ≥ 0。
    セルごとの区間評価が discharge する形はこちら。 -/
theorem sv_nonneg_of_term_bounds {Sv P1 N1 Mpos Mneg X p m x n g : ℝ}
    (hSv : Sv = P1 + N1 + Mpos + Mneg + X)
    (hp : p ≤ P1) (hm : m ≤ Mpos) (hx : x ≤ X)
    (hn : -n ≤ N1) (hg : -g ≤ Mneg) (hsum : n + g ≤ p + m + x) : 0 ≤ Sv := by
  linarith

/-- 組立て（明示形）：分解の右辺に svP1 等を代入した形の組立て。 -/
theorem sv_nonneg_assembly {Om Ov W r Wu Wv Wvv rv Sv : ℝ}
    (hSv : Sv = svP1 W Wu Wv + svN1 Om W Wv r + svMpos Ov W r
      + svMneg Om W rv r + svX Wu Wvv W)
    (hprof : |svN1 Om W Wv r| + |svMneg Om W rv r|
      ≤ svP1 W Wu Wv + svMpos Ov W r + svX Wu Wvv W) : 0 ≤ Sv :=
  sv_nonneg_of_profile hSv hprof

end CFT.R2SvAssembly
