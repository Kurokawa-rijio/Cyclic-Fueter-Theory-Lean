import CFT.Spherical.R2SvFar6

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b
  :
  S_v ≥ 0 の自己完結照合、b@0.83 の壁に対する Wvlo の鋭い化——
  Omlo の NegInt の u 局所化（SV-FAR-6b）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR-6（`R2SvFar6`）で b@0.83 の壁は
  第3ラウンド SV −0.1566（最悪セル (47,108)）と定量化され、残る
  レバーは Rvprof（6a）と Wvlo（6b）に集約された。本回は 6b を解く。

  Omlo の指数部は v²·NegInt_top/2（NegInt_top = N2[NU] + Ag·N3[NU]、
  全累積・最上行の値）を全セル・全高さで使っていた。だが導出の
  NegInt は u の関数——(log Ω)_vv = −sech²(v/√2) + ∫₀^u Φ ds
  （`R2LogOmConcavity`）の Φ の負部の u までの累積——であり、
  N2・N3 は非負被積分関数の累積積分だから、辺 k での累積値
  NegInt(k) = N2[k] + Ag·N3[k] が NegInt_top 以下になる。
  これが u 局所化（6b1）で、NegInt_top と同じ正当性の仮定のもとで
  新しい仮定を要しない。行局所化（6b2、行 j の N2/N3 を使う）は
  最悪セルが最上行 (j=47) にあるため同じ値になり、追加の利得は
  ない（行合計 N2_j[NU]・N3_j[NU] が j について単調であることは
  数値で確認済み）。局所 Aprof（6b3）は +0.0006 しか増えず、
  A の単調性を要するため条件つきのまま記録のみ。

  診断値（`検証スクリプト`、50 桁区間演算、第3ラウンドの行を
  下界の入力だけを差し替えて再照合）:
  - NegInt_top = 0.108079（N2[NU] = 0.0385893、N3[NU] = 0.0527727、
    Ag = 1.31678）。u 局所値は k=108 で 94.8%（0.102463）、
    k=82 で 20.65%、k=55 で 3.14%、k=0 で 0。
  - 6b1（u 局所）: SV −0.156586 → −0.118058（**+0.038528**、生成器の
    正本値。探索時の monkeypatch（F6-off の行）は −0.118309
    （+0.038277）で、F6-on の行では +0.000251 だけ動く）。
    Wvlo 0.04807 → 0.049508（+2.99%、monkeypatch 値）、mneg 0.3937 → 0.3822、
    mpos は辺 k+1=109 の omlo を使うためほぼ不変（1.5143 → 1.5178）。
  - 6b2（行局所）: 6b1 と同一値（最悪セルが最上行のため）。
  - 6b3（局所 Aprof）: −0.117757（+0.038830）、条件つき。
  - NegInt = 0 の天井: −0.050695（+0.105891）。**NegInt 経路だけでは
    0.83 は通らない**（残り −0.0507）。6a（Rvprof）の +0.163（真値まで）
    との合算が次の候補。
  - Omlo の辺ステッピング損失は最悪セルで 1.56%（Omlo(108)/Omlo(109)）。
  - 生成器 `検証スクリプト` に SVFAR_F6 として実装し
    （`検証スクリプト` で回帰確認：b@0.83 第3ラウンド −0.118058、
    b@0.825 第2ラウンドは +0.1064 より改善、a@0.795・c@0.82
    は悪化なし）。

  本モジュールはこの鋭い化の代数核——累積 NegInt の単調性、Omlo の
  NegInt に対する反単調性、Wvlo セル被積分関数の単調性、mneg の
  Wvlo に対する反単調性と余裕の増加——を形式化する。区間演算の
  照合そのものは `検証スクリプト` の側に残す（従来の流儀）。

  検証：50 桁区間演算。フロートは表示のみ。
-/

namespace CFT.R2SvFar6b

/-- (SVFAR6B-0) 累積 NegInt の単調性：N2・N3 が非負被積分関数の
    累積積分なら、辺 k までの累積値 n2' ≤ n2、n3' ≤ n3 に対し、
    A ≥ 0 のもとで n2' + A·n3' ≤ n2 + A·n3。照合では
    NegInt(k) = N2[k] + Ag·N3[k] ≤ NegInt_top = N2[NU] + Ag·N3[NU]。 -/
theorem negInt_mono_cum {n2 n2' n3 n3' A : ℝ}
    (h2 : n2' ≤ n2) (h3 : n3' ≤ n3) (hA : 0 ≤ A) :
    n2' + A * n3' ≤ n2 + A * n3 := by
  have h := mul_le_mul_of_nonneg_left h3 hA
  linarith

/-- (SVFAR6B-1) Omlo の NegInt に対する反単調性：
    Omlo(N) = C·exp(−(T + v²·N/2)) は N について非増加。
    N' ≤ N なら Omlo(N) ≤ Omlo(N')。照合では NegInt の局所化で
    Omlo が各辺で増加する（小さい s では最大 ×1.0379）。 -/
theorem omlo_antitone_negInt {C T v N N' : ℝ} (hC : 0 ≤ C) (hN : N' ≤ N) :
    C * Real.exp (-(T + v ^ 2 * N / 2))
      ≤ C * Real.exp (-(T + v ^ 2 * N' / 2)) := by
  have hmul : v ^ 2 * N' ≤ v ^ 2 * N :=
    mul_le_mul_of_nonneg_left hN (sq_nonneg v)
  have harg : -(T + v ^ 2 * N / 2) ≤ -(T + v ^ 2 * N' / 2) := by linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC

/-- (SVFAR6B-2) Wvlo セル被積分関数の Omlo 単調性：
    (Omlo/2)·s·g は Omlo について非減少（s, g ≥ 0）。照合では
    Wvlo[k] = Σ sint·(Omlo/2)·(1−Whi²)⁺ の各項が増加し、
    b@0.83 で Wvlo 0.04807 → 0.049508（+2.99%）。 -/
theorem wvlo_cell_mono {Omlo Omlo' s g : ℝ}
    (hO : Omlo ≤ Omlo') (hs : 0 ≤ s) (hg : 0 ≤ g) :
    Omlo / 2 * s * g ≤ Omlo' / 2 * s * g := by
  have h1 : Omlo / 2 * s ≤ Omlo' / 2 * s :=
    mul_le_mul_of_nonneg_right (by linarith : Omlo / 2 ≤ Omlo' / 2) hs
  exact mul_le_mul_of_nonneg_right h1 hg

/-- (SVFAR6B-3) mneg の Wvlo に対する反単調性：
    mneg = K/Wvlo（K は他の因子をまとめた非負定数）のとき、
    0 < Wvlo ≤ Wvlo' なら K/Wvlo' ≤ K/Wvlo。照合では
    mneg = 4·omh·(Rvprof/Wvlo)·whia·om1w²/rlo³ で、Wvlo の増加が
    mneg を 0.3937 → 0.3822 に下げる。 -/
theorem mneg_antitone_wvlo {K Wvlo Wvlo' : ℝ}
    (hK : 0 ≤ K) (hWpos : 0 < Wvlo) (hW : Wvlo ≤ Wvlo') :
    K / Wvlo' ≤ K / Wvlo :=
  div_le_div_of_nonneg_left hK hWpos hW

/-- (SVFAR6B-4) Wvlo の増加による余裕の増加（lhs_pos 経由）：
    lhs = 24·wulo·Wvlo + mpos、mneg = K/Wvlo とすると、Wvlo を
    Wvlo' に上げたとき余裕は少なくとも 24·wulo·(Wvlo'−Wvlo)
    だけ増える（mneg の減少分はさらに上乗せ）。b@0.83 では
    Wvlo の +2.99% が lhs_pos +0.024 と mneg −0.011 を生み、
    合計 +0.038 の利得になる（診断値）。 -/
theorem margin_gain_of_wvlo {wulo Wvlo Wvlo' K mpos xpen n1 : ℝ}
    (hW : Wvlo ≤ Wvlo') (hWpos : 0 < Wvlo) (hK : 0 ≤ K)
    (hwl : 0 ≤ wulo) :
    24 * wulo * Wvlo + mpos - xpen - n1 - K / Wvlo
      + 24 * wulo * (Wvlo' - Wvlo)
      ≤ 24 * wulo * Wvlo' + mpos - xpen - n1 - K / Wvlo' := by
  have hdiv : K / Wvlo' ≤ K / Wvlo :=
    div_le_div_of_nonneg_left hK hWpos hW
  have h1 : 24 * wulo * Wvlo + 24 * wulo * (Wvlo' - Wvlo)
      = 24 * wulo * Wvlo' := by ring
  linarith [hdiv, h1]

/-- (SVFAR6B-5) Omlo の NegInt = 0 における天井：
    N ≥ 0 なら Omlo(N) ≤ C·exp(−T)。照合では NegInt = 0 でも
    b@0.83 の SV は −0.050695 までしか上がらず、NegInt 経路の
    利得の天井は +0.105891（診断値）。 -/
theorem omlo_le_ceiling {C T v N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) :
    C * Real.exp (-(T + v ^ 2 * N / 2)) ≤ C * Real.exp (-T) := by
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  have hv2 : 0 ≤ v ^ 2 * N / 2 := by positivity
  linarith

end CFT.R2SvFar6b
