import CFT.Spherical.R2SvFar5

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6
  :
  S_v ≥ 0 の自己完結照合、b@0.83 の壁の内訳診断と残るレバーの定量化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR-5（`R2SvFar5`、G の行プロファイル化＋
  不動点反復）で S_v の自己完結は [0,0.825]² まで伸びたが、b@0.83 は
  第3ラウンドでも SV −0.1566 と収束して FAIL した。本回はその壁の
  内訳を分解し、+0.16 をどこから稼げるかを定量化した（診断スクリプト
  `検証スクリプト`・`検証スクリプト`・`検証スクリプト`、50 桁区間演算、
  真値は B1 数値解 `検証記録` との対照——診断のみで証明ではない）。

  最悪セル (47,108)（u ∈ [0.8227, 0.8300]、v ∈ [0.8127, 0.8300]）の内訳
  （検証側の照合と完全一致）:
  - lhs_pos = 2.1935（24·wulo·Wvlo = 0.6792、mpos = 1.5143）。
  - X 罰則 = 1.4359 = 4·(W_u/W = 1.2889)·(Lh = 1.3937)·(3Whi²−1 = 0.19983)。
  - n1 = 0.5205、mneg = 0.3937（Rvprof/Wvlo = 0.3863）。合計 −0.1566。
  - Lh の内訳：Aprof = 1.3168（94.5%）、b = 2Rvprof/rlo = 0.0574（4.1%）、
    cp = 0.0195（1.4%）。Lh を 10.91% 切れば 0.83 は通る。
  - Aprof の二つの route：v-route 1.7808 に対し u-route 1.3099 が binding
    （差 0.47）。u-route の upre は Ω 項 0.5533 が支配的（Ru 項は 0.0103）。
  - 真値との対照：Aprof の真値 1.2595（u-route、v-route 真値 1.7482）で
    ゆるさは僅か 4.6%——Aprof の鋭い化だけでは最大 +0.059 で不足。
    WhiA は真値の 1.006 倍、W_u/W は真値の約 1.08 倍とほぼ tight。
    残るゆるさは Rvprof（真値の 1.56 倍）と Wvlo（真値の 0.79 倍）。
  - Rvprof を真値まで鋭くすれば b 経由で +0.021、mneg 経由で +0.142 の
    合計 +0.163（僅かに足りるが真値到達は非現実的。ゆるさ半減では +0.08）。
    Wvlo を真値まで鋭くすれば lhs_pos 経由で +0.18、mneg 経由で +0.08。
  - |W_vv/W_v| の真値 1.02（ステンシル収束で確認）は Lh = 1.3937 の下に
    あり、Lh の bound に矛盾はない。
  結論として SV-FAR-6 は三つに小分けされる：SV-FAR-6a（Rvprof の鋭い化、
  Omhi・Ebound 経由の B1-step 側）、SV-FAR-6b（Wvlo の鋭い化、Omlo の
  NegInt 経由——最有望の単独レバー）、SV-FAR-6c（Aprof の鋭い化——
  ゆるさ 4.6% のため単独では不成立と確定、記録のみ）。
  不動点反復の第3ラウンドの改善は +0.009 と小さく、ラウンドの継続では
  +0.16 は稼げないことも確定した。

  あわせて c@0.82 の第2ラウンドが PASS した（`検証スクリプト c 0.82`：
  pass4 SV −0.0340 → 第2ラウンド +0.2849、第3ラウンド +0.2936）。
  'c' ループの S_v も 0.82 で通ることが確認された。7c の無条件化は
  [0,0.82]² のまま、無条件の三照合は [0,0.795]² のまま（'a' 定数の
  到達が限界）、'b' ループの S_v 自己完結は [0,0.825]² のまま。

  本モジュールはこの診断の代数核——SV 余裕の Lh・Rvprof に対する
  感応度（`margin_gain_of_Lh_cut`・`margin_gain_of_Rvprof_cut`）と
  Lh の成分分解（`Lh_le_of_attaining`）——を形式化する。区間演算の
  照合そのものは `検証スクリプト` の側に残す（従来の流儀）。

  検証：50 桁区間演算。フロートは表示のみ。
-/

namespace CFT.R2SvFar6

/-- (SVFAR6-0) X 罰則の Lh 単調性：r = W_u/W ≥ 0、d = (3Whi²−1) ≥ 0 の
    とき、X 罰則 4·r·Lh·d は Lh について非減少。照合では
    xpen = 4·(wumax_c/wlo)·Lh[k]·(3·whia²−1)（whia > 1/√3 のセル）。 -/
theorem xpen_mono_Lh {r Lh Lh' d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : Lh' ≤ Lh) :
    4 * r * Lh' * d ≤ 4 * r * Lh * d := by
  have hrd : 0 ≤ 4 * r * d := by positivity
  calc 4 * r * Lh' * d = (4 * r * d) * Lh' := by ring
    _ ≤ (4 * r * d) * Lh := mul_le_mul_of_nonneg_left h hrd
    _ = 4 * r * Lh * d := by ring

/-- (SVFAR6-1) Lh を切った分の余裕の増加：他の項（lhs_pos・n1・mneg）を
    固定して Lh だけを Lh' ≤ Lh に下げると、SV 余裕は
    4·r·(Lh−Lh')·d だけ増える。b@0.83 では Lh を 10.91% 切れば
    +0.1566 を稼げて通る（診断値）。 -/
theorem margin_gain_of_Lh_cut {lhs xpen xpen' n1 mneg Lh Lh' r d : ℝ}
    (hx : xpen = 4 * r * Lh * d) (hx' : xpen' = 4 * r * Lh' * d) :
    lhs - xpen - n1 - mneg + 4 * r * (Lh - Lh') * d
      ≤ lhs - xpen' - n1 - mneg := by
  rw [hx, hx']
  have h1 : 4 * r * (Lh - Lh') * d = 4 * r * Lh * d - 4 * r * Lh' * d := by ring
  linarith [h1]

/-- (SVFAR6-2) mneg の Rvprof 単調性：mneg = K·Rvprof（K は他の因子を
    まとめた非負定数）のとき、Rvprof を下げれば mneg も下がる。照合では
    mneg = 4·omh·(Rvprof/Wvlo)·whia·om1w²/rlo³。 -/
theorem mneg_mono_Rvprof {K Rv Rv' : ℝ} (hK : 0 ≤ K) (h : Rv' ≤ Rv) :
    K * Rv' ≤ K * Rv :=
  mul_le_mul_of_nonneg_left h hK

/-- (SVFAR6-3) Rvprof を c 倍（0 ≤ c ≤ 1）に切ったときの余裕の増加：
    達成セルの b 項が (1−c)·b だけ下がって Lh' = Lh − (1−c)·b となり、
    mneg' = c·mneg となると、余裕は (1−c)·(4·r·b·d + mneg) だけ増える。
    b@0.83 では c = 1/1.561（真値まで）とすると +0.163 の計算
    （b 経由 +0.021、mneg 経由 +0.142）——診断値。 -/
theorem margin_gain_of_Rvprof_cut {lhs xpen xpen' n1 mneg mneg' Lh b r d c : ℝ}
    (hx : xpen = 4 * r * Lh * d)
    (hx' : xpen' = 4 * r * (Lh - (1 - c) * b) * d)
    (hm : mneg' = c * mneg) :
    lhs - xpen - n1 - mneg + (1 - c) * (4 * r * b * d + mneg)
      ≤ lhs - xpen' - n1 - mneg' := by
  rw [hx, hx', hm]
  have h1 : 4 * r * (Lh - (1 - c) * b) * d
      = 4 * r * Lh * d - (1 - c) * (4 * r * b * d) := by ring
  linarith [h1]

/-- (SVFAR6-4) Lh の成分分解：Lh が達成セルでの三項の和
    Aprof* + b* + cp* に等しく、各項がその sup 以下なら、Lh は
    三つの sup の和以下。b@0.83 では Aprof* = 1.3168 が Lh = 1.3937 の
    94.5% を占める（診断値）。 -/
theorem Lh_le_of_attaining {Lh Aprof b cp Asup Bsup Csup : ℝ}
    (h : Lh = Aprof + b + cp)
    (hA : Aprof ≤ Asup) (hB : b ≤ Bsup) (hC : cp ≤ Csup) :
    Lh ≤ Asup + Bsup + Csup := by
  rw [h]
  linarith

end CFT.R2SvFar6
