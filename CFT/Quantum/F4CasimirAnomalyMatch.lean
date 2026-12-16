/-
  F4: 真空エネルギー（S³ のカシミール効果）とトレースアノマリーの照合
  （量子重力の命題帳 F4）

  照合の核: 共形平坦な背景では、トレースアノマリーの A 型係数 a_E だけで
  真空応力が決まる（Brown–Cassidy 1977、Herzog–Huang, arXiv:1301.5002 の式 (4),(28),(32)）:
      E_casimir = (3/4) · a_E   （単位 ħ/R、R = S³ の半径）
  これは足場 `TraceAnomalyFRWDensity` からも出る: アインシュタイン静的宇宙
  （a = 1, ȧ = 0, X = 1）では ρ_anom = 3ħa_E/(8π²) で、Vol(S³) = 2π² を掛けると
  π² が消えて (3/4)ħa_E になる（下の `f4_frw_density_to_energy` はその有理数部分）。

  入力（棚卸し。詳細は同フォルダの 検証記録）:
  * 零点エネルギー（ゼータ関数で繰り込み、単位 ħ/R。命題帳 F の節と
    `QG5bF4ZeroPoint` の冒頭）: スカラー 1/240、電磁場1本 11/120、
    SU(2) YM 3本 11/40、重力子 401/120。
  * a_E（`TraceAnomalyFRWDensity` 冒頭 (A1)。Duff 1977 の表）:
    スカラー 1/360、Weyl 11/720、ベクトル 62/360 = 31/180。
  * c_E（同じ表の標準値。足場には数値なし）: スカラー 1/120、Weyl 1/40、ベクトル 1/10。
  * Weyl のゼータ値 17/1920 は命題帳にない文献値（参考照合にのみ使う）。
  * 重力子は共形場でなく（トールマン宇宙の線形化モード ω = n、n ≥ 3。
    `QG5cGravityZeroPoint`）、ゲージ・ゴースト込みの全スピン2の a_E = 424/360 = 53/45
    （Duff の任意スピンの表）とは対象の演算子が違う。照合は「合わない」ことの記録まで。

  結論（すべて有理数の厳密計算、sympy の Rational でも照合済み）:
  * スカラー: 予測 (3/4)a_E = 1/480 に対しゼータ値は 1/240 = 2 × 予測。
    係数 2 のずれは Herzog–Huang 脚注4が指摘する既知のもので、□R 項（D 型）／
    R² 対抗項の方式依存分。つまり「a だけの関係」はゼータ方式では成り立たない。
  * ベクトル: 予測 31/240 に対し 11/120、差 −3/80。YM はその 3 倍で差 −9/80（加法性は保つ）。
  * (a, c) の2係数フィット E = (3/40)(−7a + 9c) はスカラーと Weyl ではゼータ値を
    再現するが、ベクトルでは −11/480 を出して大きく外れる。E は (a, c) の
    普遍な線形関数ではない（スペクトルの残り＝方式依存分がスピンごとに違う）。
  * YM の値の読みの食い違いを検出: 命題帳は「3本 11/40」（合計と読める）が、
    `QG5bF4ZeroPoint` は 33/40 = 3 × (11/40) を使っている。両読みの差を記録する
    （`f4_ym_book_reading_diff`, `f4_ym_qg5b_reading_diff`）。33/40 は 11/40 の3倍二重数えと確定しており、正しい読みは 11/40 側である。33/40 を使う下流の定理には警告を付け、物理的な値として引用しない。
    【訂正 （点検）】正しいのは 11/40（= 3 × 11/120、3 本の合計）。
    33/40 は 3 倍を二重にかけた誤り（`QG5bF4ZeroPoint.qg5b_f4_ym_reading_is_triple`）。

  残る部分: □R／R² 対抗項を入れた方式での再照合、重力子の演算子（TT のみか
  ゴースト込みか）の確定、YM の読みの確定。いずれも 検証記録 に記録。
-/
import CFT.Quantum.QG5bF4ZeroPoint

namespace CFT.F4

/-- ゼータ方式のカシミールエネルギー: 共形スカラー（単位 ħ/R） -/
def ecasScalar : ℚ := 1 / 240

/-- ゼータ方式のカシミールエネルギー: 電磁場1本 -/
def ecasVector : ℚ := 11 / 120

/-- ゼータ方式のカシミールエネルギー: SU(2) YM 3本（命題帳の合計の読み） -/
def ecasYM : ℚ := 11 / 40

/-- ゼータ方式のカシミールエネルギー: 重力子（トールマン宇宙、ω = n） -/
def ecasGraviton : ℚ := 401 / 120

/-- 文献値（命題帳外）: Weyl フェルミオンのカシミールエネルギー -/
def ecasWeyl : ℚ := 17 / 1920

/-- A 型アノマリー係数 a_E: スカラー（TraceAnomalyFRWDensity (A1)） -/
def aScalar : ℚ := 1 / 360

/-- A 型アノマリー係数 a_E: Weyl -/
def aWeyl : ℚ := 11 / 720

/-- A 型アノマリー係数 a_E: ベクトル。足場の 62/360 と一致する -/
def aVector : ℚ := 31 / 180

/-- Herzog–Huang 型の予測 E = (3/4)·a_E -/
def predA (a : ℚ) : ℚ := 3 / 4 * a

/-- 【F4-1】ベクトルの a_E: 足場の表記 62/360 = 31/180 -/
theorem f4_aVector_eq_scaffold : aVector = 62 / 360 := by
  norm_num [aVector]

/-- 【F4-2】FRW 密度からの換算の有理数部分: (3a/8)·2 = 3a/4（π² の相殺の骨格） -/
theorem f4_frw_density_to_energy (a : ℚ) : (3 * a / 8) * 2 = predA a := by
  unfold predA
  ring

/-- 【F4-3】スカラーの予測値: (3/4)·(1/360) = 1/480 -/
theorem f4_scalar_pred : predA aScalar = 1 / 480 := by
  norm_num [predA, aScalar]

/-- 【F4-4】スカラーは予測のちょうど2倍: ゼータ値 1/240 = 2·(1/480)（既知の □R 分のずれ） -/
theorem f4_scalar_zeta_eq_two_pred : ecasScalar = 2 * predA aScalar := by
  norm_num [ecasScalar, predA, aScalar]

/-- 【F4-5】スカラーの差: E − (3/4)a_E = 1/480（予測と同量だけずれる） -/
theorem f4_scalar_diff : ecasScalar - predA aScalar = 1 / 480 := by
  norm_num [ecasScalar, predA, aScalar]

/-- 【F4-6】スカラーの比 E/a_E = 3/2（予測の比 3/4 の2倍） -/
theorem f4_scalar_ratio : ecasScalar / aScalar = 3 / 2 := by
  norm_num [ecasScalar, aScalar]

/-- 【F4-7】Weyl の予測値: (3/4)·(11/720) = 11/960 -/
theorem f4_weyl_pred : predA aWeyl = 11 / 960 := by
  norm_num [predA, aWeyl]

/-- 【F4-8】Weyl（文献値）の差: 17/1920 − 11/960 = −1/384。予測とは一致しない -/
theorem f4_weyl_diff : ecasWeyl - predA aWeyl = -1 / 384 := by
  norm_num [ecasWeyl, predA, aWeyl]

/-- 【F4-9】Weyl（文献値）は予測と等しくない -/
theorem f4_weyl_ne_pred : ecasWeyl ≠ predA aWeyl := by
  norm_num [ecasWeyl, predA, aWeyl]

/-- 【F4-10】ベクトルの予測値: (3/4)·(31/180) = 31/240 -/
theorem f4_vector_pred : predA aVector = 31 / 240 := by
  norm_num [predA, aVector]

/-- 【F4-11】ベクトルの差: 11/120 − 31/240 = −3/80 -/
theorem f4_vector_diff : ecasVector - predA aVector = -3 / 80 := by
  norm_num [ecasVector, predA, aVector]

/-- 【F4-12】ベクトルは予測と等しくない -/
theorem f4_vector_ne_pred : ecasVector ≠ predA aVector := by
  norm_num [ecasVector, predA, aVector]

/-- 【F4-13】ベクトルの比 E/a_E = 33/62（スカラーの 3/2 とも予測の 3/4 とも違う） -/
theorem f4_vector_ratio : ecasVector / aVector = 33 / 62 := by
  norm_num [ecasVector, aVector]

/-- 【F4-14】YM の a_E 合計: 3本 × 31/180 = 31/60（加法性） -/
theorem f4_ym_a_total : 3 * aVector = 31 / 60 := by
  norm_num [aVector]

/-- 【F4-15】YM の予測値: (3/4)·(31/60) = 31/80 -/
theorem f4_ym_pred : predA (3 * aVector) = 31 / 80 := by
  norm_num [predA, aVector]

/-- 【F4-16】YM のゼータ値（命題帳の合計の読み）はベクトル1本の3倍: 11/40 = 3·(11/120) -/
theorem f4_ym_eq_three_vector : ecasYM = 3 * ecasVector := by
  norm_num [ecasYM, ecasVector]

/-- 【F4-17】YM の差（命題帳の読み）: 11/40 − 31/80 = −9/80 = 3 ×（ベクトルの差）。加法性は保つ -/
theorem f4_ym_book_reading_diff :
    ecasYM - predA (3 * aVector) = 3 * (ecasVector - predA aVector) := by
  norm_num [ecasYM, ecasVector, predA, aVector]

/-- 【警告：誤読の下流】33/40 は YM 零点 11/40 の3倍二重数えであり、本定理はその誤読が差の符号まで変えることの記録である。物理的な差として引用しないこと。正しい差は `f4_ym_book_reading_diff`（−9/80）。【F4-18】33/40 − 31/80 = 7/16 -/
theorem f4_ym_qg5b_reading_diff : (33 / 40 : ℚ) - predA (3 * aVector) = 7 / 16 := by
  norm_num [predA, aVector]

/-- 【F4-19】物質場（スカラー+電磁場+YM、命題帳の読み）の予測合計: 83/160 -/
theorem f4_matter_pred_sum :
    predA aScalar + predA aVector + predA (3 * aVector) = 83 / 160 := by
  norm_num [predA, aScalar, aVector]

/-- 【F4-20】物質場のゼータ合計と予測合計の差: 89/240 − 83/160 = −71/480 -/
theorem f4_matter_diff :
    (ecasScalar + ecasVector + ecasYM)
      - (predA aScalar + predA aVector + predA (3 * aVector)) = -71 / 480 := by
  norm_num [ecasScalar, ecasVector, ecasYM, predA, aScalar, aVector]

/-- 【F4-21】2係数フィット (3/40)(−7a + 9c) はスカラーのゼータ値を再現する
    （c_E: スカラー 1/120。2本の式で2係数を決めたフィットなので再現は構成上） -/
theorem f4_fit_scalar : (3 / 40 : ℚ) * (-7 * aScalar + 9 * (1 / 120)) = ecasScalar := by
  norm_num [aScalar, ecasScalar]

/-- 【F4-22】同じフィットは Weyl の文献値も再現する（c_E: Weyl 1/40。これも構成上） -/
theorem f4_fit_weyl : (3 / 40 : ℚ) * (-7 * aWeyl + 9 * (1 / 40)) = ecasWeyl := by
  norm_num [aWeyl, ecasWeyl]

/-- 【F4-23】同じフィットはベクトルで −11/480 を出し、ゼータ値 11/120 と 11/96 ずれる。
    E は (a, c) の普遍な線形関数ではないことの数値的な切り分け -/
theorem f4_fit_vector_fails :
    (3 / 40 : ℚ) * (-7 * aVector + 9 * (1 / 10)) = -11 / 480 ∧
    ecasVector - (3 / 40 : ℚ) * (-7 * aVector + 9 * (1 / 10)) = 11 / 96 := by
  constructor <;> norm_num [aVector, ecasVector]

/-- 【F4-24】電磁場の切断依存のずれ（命題帳: 1/4 のずれを確認）を足しても予測には届かない:
    (11/120 + 1/4) − 31/240 = 17/80。ずれの向き・大きさの確定は残る -/
theorem f4_em_cutoff_shifted_diff :
    (ecasVector + 1 / 4) - predA aVector = 17 / 80 := by
  norm_num [ecasVector, predA, aVector]

/-- 【F4-25】重力子: 全スピン2（ゴースト込み）の a_E = 53/45 を流用した予測は 53/60 で、
    本の値 401/120 とは 59/24 ずれる。ただし対象の演算子が違うため、
    これは「照合が閉じない」ことの記録であって反証ではない -/
theorem f4_graviton_pred_mismatch :
    predA (53 / 45 : ℚ) = 53 / 60 ∧ ecasGraviton - predA (53 / 45 : ℚ) = 59 / 24 := by
  constructor <;> norm_num [predA, ecasGraviton]

/-- 【F4-26】全場のゼータ合計（命題帳の YM の読み）: 1/240 + 11/120 + 11/40 + 401/120 = 297/80。
    【警告：誤読の下流】341/80 は 33/40 の誤読を含む旧合計であり、差 11/20 は誤読の大きさの記録である。物理的な合計として引用しないこと。正しい合計は本定理の 297/80 -/
theorem f4_all_zeta_sum_book_reading :
    ecasScalar + ecasVector + ecasYM + ecasGraviton = 297 / 80 ∧
    (341 / 80 : ℚ) - 297 / 80 = (33 / 40 : ℚ) - ecasYM := by
  constructor <;> norm_num [ecasScalar, ecasVector, ecasYM, ecasGraviton]

end CFT.F4
