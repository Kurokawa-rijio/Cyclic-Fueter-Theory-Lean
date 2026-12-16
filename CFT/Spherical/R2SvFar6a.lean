import CFT.Spherical.R2SvFar6b

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6a
  :
  S_v ≥ 0 の自己完結照合、b@0.83 の壁に対する Rvprof の鋭い化——
  Rvprof のゆるさの因子分解と、SprofV の符号つき精緻化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR-6（`R2SvFar6`）で b@0.83 の壁は
  第3ラウンド SV −0.1566（最悪セル (47,108)）と定量化され、6b
  （`R2SvFar6b`、Omlo の NegInt 局所化）で −0.118058 まで動いた。
  本回は残るレバー Rvprof を分解する。

  診断値（`検証スクリプト`・`検証スクリプト`・`検証スクリプト`・
  `検証スクリプト`、50 桁区間演算＋npz 真値対照）:
  - Rvprof[108] = 0.018566、真の |r_v| = 0.011853（1.566 倍）。
    積分表示 |r_v| = −(1/2r)∫₀^u Ω·e/r² ds（e = (1−W²)² − r² ≤ 0）は
    npz の trapz で比 1.000 と検証された。
  - 単因子置換：OmhiR → 真値で 0.951 倍、Ebound → 真値で 0.760 倍、
    rlo（内側）0.945 倍、外側 1/(2rlo) 0.943 倍、全真値で 0.644 倍。
    重みつきゆるさ：OmhiR 1.051、Ebound 1.317、(r_true/rlo)² 1.060。
  - OmhiR は OmhiEff が 102/109 セルで binding し k=108 で 1.08 倍と
    ほぼ tight（旧「1.9 倍」は submodular OmhiRow の話で、OmhiEff が
    既に解消済み）——Omhi 側の鋭い化は診断として閉じた。
  - Ebound は EI 側が 109/109 セルで binding（v1·Iprof は 1.55 倍大きい）
    ——鋭い化は SprofV 経由でなければならない。
  - SprofV（row 47、k=108）は 0.2440 に対し真の |e_uv| は 0.0845
    （2.89 倍）。その内訳は因子のゆるさ 1.17 倍 × 符号の相殺 2.47 倍。
    e_uv = A + B + C（sympy で恒等式を確認、npz の中心差分でも
    6 点で差 ~0.0000）で、遠角セルでは A > 0、B < 0、C > 0
    （C = −Ωe/r²、s_uv の恒等式も sympy で 0）。S = e_uv ≤ 0 は
    [0,0.83]² の格子全点で成立（max −0.00001、正の点なし）。
  - 符号つき精緻化：t1-signed drop は認定 wlo > 1/√3 のセルが
    k=106,107,108 の 3 セルのみで SprofV の 0.6% しか削れない
    （低価値・OPEN）。C-差し引きの天井は SprofV の 13.4% だが、
    認定された |e| の下界が要る（素朴な rlo²−(1−wlo²)² は k=108 で
    負——wlo・rlo の鋭い化への依存、OPEN）。
  - rlo の binding 候補は (vi) s-形 cos⁴ − Ommax/rmin²·J·v²/2
    = 0.4181（真の r² 0.4705 の 0.889 倍）。その引き算項は真値の
    6.5 倍で J 駆動（Sprof 起源）。(v) 候補は真の RvprofVal なら
    0.4672 とほぼ真値だが binding していない。
  - SV 利得（Aprof 固定の感度）：Rvprof → 真値で +0.1595
    （b 経由 +0.0213、mneg 経由 +0.1382）→ m = +0.0415 で 0.83 は
    通る。Ebound → 真値だけでは +0.1059（m = −0.0122、残り 0.012、
    Aprof のフィードバックは未計上）。OmhiR → 真値 +0.0216、
    rlo → 真値 +0.0480。

  本モジュールはこの符号つき精緻化の代数核——S ≤ 0・B ≤ 0・C ≥ 0 の
  もとでの |S| の上界、A ≥ 0 の場合の t1-drop、C の下界による
  差し引き、t1/t2 への組立て——を形式化する。区間演算の照合そのものは
  `検証スクリプト` の側に残す（従来の流儀）。

  検証：50 桁区間演算＋sympy 恒等式（e_uv 分解、s_uv、C の形はすべて 0）。
  フロートは表示のみ。
-/

namespace CFT.R2SvFar6a

/-- (SVFAR6A-0) 符号つき |S| 上界：S = A + B + C、S ≤ 0、B ≤ 0、C ≥ 0
    なら |S| ≤ |A| + |B|。−S = −A − B − C で、−B = |B|、−A ≤ |A|、
    −C ≤ 0 を使う。C 項（= −Ωe/r² ≥ 0）は |S| を助ける向きに働くため、
    t1 + t2 が C を含まなくても |S| の上界になる——SprofV の正当性の核。
    照合では S = e_uv、A = −4(1−3W²)W_uW_v、B = −4W(1−W²)W_uv、
    C = −2r_u r_v − 2r r_uv = −Ωe/r²。 -/
theorem abs_S_le_of_signs {S A B C : ℝ} (hS : S = A + B + C)
    (hS0 : S ≤ 0) (hB : B ≤ 0) (hC : 0 ≤ C) :
    |S| ≤ |A| + |B| := by
  rw [abs_of_nonpos hS0, hS]
  have hB' : |B| = -B := abs_of_nonpos hB
  have hA : -A ≤ |A| := neg_le_abs A
  linarith

/-- (SVFAR6A-1) A ≥ 0 の場合の t1-drop：S = A + B + C、S ≤ 0、A ≥ 0、
    B ≤ 0、C ≥ 0 なら |S| ≤ |B|。遠角セルでは A > 0（W² > 1/3 で
    1−3W² < 0）が認定されれば t1 項は落とせる。照合では認定 wlo > 1/√3
    のセルは k=106,107,108 の 3 セルのみで、SprofV の 0.6% しか
    削れない（低価値と定量化済み）。 -/
theorem abs_S_le_of_A_nonneg {S A B C : ℝ} (hS : S = A + B + C)
    (hS0 : S ≤ 0) (hA : 0 ≤ A) (hB : B ≤ 0) (hC : 0 ≤ C) :
    |S| ≤ |B| := by
  rw [abs_of_nonpos hS0, hS]
  have hB' : |B| = -B := abs_of_nonpos hB
  linarith

/-- (SVFAR6A-2) C の下界による差し引き：S = A + B + C、S ≤ 0、B ≤ 0、
    C ≥ c0 なら |S| ≤ |A| + |B| − c0。照合では C_true は SprofV の
    13.4%（重みつき）で天井だが、認定された |e| の下界が要るため
    未実施（素朴な rlo²−(1−wlo²)² は k=108 で負）。 -/
theorem abs_S_le_sub_C {S A B C c0 : ℝ} (hS : S = A + B + C)
    (hS0 : S ≤ 0) (hB : B ≤ 0) (hCc : c0 ≤ C) :
    |S| ≤ |A| + |B| - c0 := by
  rw [abs_of_nonpos hS0, hS]
  have hB' : |B| = -B := abs_of_nonpos hB
  have hA : -A ≤ |A| := neg_le_abs A
  linarith

/-- (SVFAR6A-3) t1/t2 への組立て：|A| ≤ t1、|B| ≤ t2 と符号条件から
    |S| ≤ t1 + t2。SprofV = t1 + t2 が |e_uv| の上界であることの
    形式的な核（t1 = 4U·Wvprof·(1−3sin²)⁺、t2 = 2·OmhiR/rlo²·w2）。 -/
theorem abs_S_le_of_t1_t2 {S A B C t1 t2 : ℝ} (hS : S = A + B + C)
    (hS0 : S ≤ 0) (hB : B ≤ 0) (hC : 0 ≤ C)
    (hA1 : |A| ≤ t1) (hB2 : |B| ≤ t2) :
    |S| ≤ t1 + t2 := by
  have h := abs_S_le_of_signs hS hS0 hB hC
  linarith

/-- (SVFAR6A-4) 符号つき t1/t2 組立て：A ≥ 0 の場合、|B| ≤ t2 と
    符号条件から |S| ≤ t2。t1 を落とした SprofV の形。 -/
theorem abs_S_le_of_t1_t2_signed {S A B C t2 : ℝ} (hS : S = A + B + C)
    (hS0 : S ≤ 0) (hA : 0 ≤ A) (hB : B ≤ 0) (hC : 0 ≤ C)
    (hB2 : |B| ≤ t2) :
    |S| ≤ t2 := by
  have h := abs_S_le_of_A_nonneg hS hS0 hA hB hC
  linarith

end CFT.R2SvFar6a
