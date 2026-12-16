import CFT.Spherical.R2SharpJointBound
import CFT.Spherical.R2WProfileFixedPoint

/-
  命題帳 R2（地平線の分類の対応仮説）第24段:
  R2-L18-leaf-B1-R(i) —— joint T1 のセル別鋭い化 (T1CELL) と fac の厳密化 (FACFIX)。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび（帽子データ cos²(u/√2)、首データ sech²(v/√2)）で、
  W ∈ [0,1] のブートストラップ（B1）の S = ((1−W²)²)_uv の上界。
  S = 4 W_u W_v (3W²−1) − (2Ω/r²) W²(1−W²)² の第1項 T1 は
  v9–v12 では pref = ∫₀^s F·G（F を v = a に凍結、G は s·a·Wuvmax、
  U は a·Wuvmax）で評価していたが、a = 0.74 では T1 joint 0.55 に対し
  真値 0.0796 と約 7 倍ゆるく、E3 → Ruv → rmin → C_prof の
  非収縮フィードバックの推進力になっていた。

  この回の監査（`検証スクリプト`、npz 解）:
  - S ≤ 0 が [0,0.84]² で成り立つ（max S = −0.0000）。恒等式
    S = T1_true − T2_true の照合は 1.77e-05。
  - v9–v12 の fac = (1−3 sin²(uk/√2))⁺ は、真の解に対しては
    各スライスで |3W²−1| を抑える（違反 ≤ +0.0032 は監査側の
    idx 丸めの人工物で、すべて W² < 1/3 の側）。ただし
    ブートストラップ類全体に対する厳密な上界ではない：
    whi = 0.68 のセルでは 3 whi²−1 = 0.39 > fac = 0.20。
    厳密な形は fac = max((1−3 sin²)⁺, (3 whi²−1)⁺)。
    S ≤ 0 のもとでは |S| = 4 W_u W_v (1−3W²) + T2 なので旧 fac でも
    |S| の上界としては正しい（S ≤ 0 が別条件になる）。

  区間演算の結論（`検証スクリプト`、50 桁、全改良、RMAX1、刻み 0.02）:
  無条件 'a' は [0,0.74]² まで it6 で閉じる（v12 は it10）：
  r ≥ 0.6364、W ≤ 0.6013、|e| ≤ 0.2056、|Ruv| ≤ 0.5231
  （v12 は r ≥ 0.6091、W ≤ 0.6444、|e| ≤ 0.3627、|Ruv| ≤ 1.1858）。
  T1 joint は 0.5498 → 0.2136、Smax は 1.3322 → 0.7226。
  'b' は [0,0.80]² のまま（0.82 は it3 で a²C = 1.446 対 限界 1.444804
  と 0.08% 差、rmin = 0.4980。FACFIX のコストはほぼゼロ：
  'b' 0.80 の定数は v12 とほぼ同一）、'c' は [0,0.78]² のまま。
  'a' 0.76 は it1 では軽い（a²C = 0.814、Ruv = 0.50）が
  Ruv が単調に育つ非収縮反復で it11 に Riemann 落下。
  0.01 刻みプローブ（`検証記録`、'b'・'c' は
  別ファイル `検証記録`・
  `検証記録`）：
  無条件 'a' は **[0,0.75]² まで it8 で閉じる**
  （r ≥ 0.6048、W ≤ 0.6259、|e| ≤ 0.2653、|Ruv| ≤ 0.8421、Ω ≥ 0.1873）。
  0.76 は 0.01 刻みでも it9 で Riemann 落下
  （it1 は a²C = 0.814・Ruv = 0.58 と軽いが Ruv が 0.58 → 4.78 と育つ）。
  'b' は [0,0.81]² のまま（0.82 は it2 で Riemann 落下）、
  'c' は [0,0.78]² のまま（0.79 は it9 で Riemann 落下）。
  0.01 プローブの初回は 3 変種まとめての実行がランタイムの
  ~5 分制限で SIGTERM され、'b'・'c' は別々に再実行した。

  本モジュールはこの解析核を仮説形で形式化する:
  (1) F = Ω/(2r²) の rlow 化（rlow ≤ r なら F ≤ C/(2 rlow⁴)）、
  (2) g の鋭い化（sinθ ≤ W ≤ Whi なら g(W) ≤ Whi·cos²θ）、
  (3) (2) と g の大域最大値の min（g ≤ min(Whi·cos²θ, 2/(3√3))）、
  (4) W_u のセル上界（W_u(s,v) ≤ cos(s/√2)/√2 + v·Wuvmax、
      積分表示は仮説）、
  (5) fac の max 形（|3W²−1| ≤ max(1−3 lo², 3 hi²−1)）、
  (6) セル T1 の組立て（|4 W_u W_v (3W²−1)| ≤ 4 U P fac）。
  pref の積分そのもの（区間の上側和）は区間演算の側に残す。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2T1Cell

/-- (T1CELL-1) F = Ω/(2r²) の rlow 化：Ωr² ≤ C、0 < rlow ≤ r なら
    Ω/(2r²) ≤ C/(2·rlow⁴)。
    v13 のセル別 pref の F 上界（`R2SharpJointBound.f_le_of_Om_r2_le` の上に
    r⁴ ≥ rlow⁴ を重ねる）。rlow は `R2CapProfiles.r_ge_cap_sub_rvmax`
    の r プロファイル（r(t,v) ≥ cos²(t/√2) − v·Rvmax_used）。 -/
theorem F_le_of_rlow {Om r C rlow : ℝ}
    (hr : 0 < r) (hOm : 0 ≤ Om) (hsub : Om * r ^ 2 ≤ C) (hC : 0 ≤ C)
    (hrlow : 0 < rlow) (hrle : rlow ≤ r) :
    Om / (2 * r ^ 2) ≤ C / (2 * rlow ^ 4) := by
  have h1 : Om / (2 * r ^ 2) ≤ C / (2 * r ^ 4) :=
    CFT.R2SharpJoint.f_le_of_Om_r2_le hr hOm hsub
  have h4 : rlow ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ hrlow.le hrle 4
  have h2 : C / (2 * r ^ 4) ≤ C / (2 * rlow ^ 4) := by
    apply div_le_div_of_nonneg_left hC (by positivity : (0:ℝ) < 2 * rlow ^ 4)
    nlinarith [h4]
  exact h1.trans h2

/-- (T1CELL-2) g の鋭い化：sinθ ≤ W ≤ Whi なら
    W(1−W²) ≤ Whi·cos²θ。
    `R2SharpJointBound.g_le_mul_cos_sq`（W(1−W²) ≤ W·cos²θ）の上に
    W ≤ Whi を重ねる。 -/
theorem g_le_whi_cos_sq {W Whi θ : ℝ}
    (hW0 : 0 ≤ W) (hs0 : 0 ≤ Real.sin θ) (hsW : Real.sin θ ≤ W)
    (hW : W ≤ Whi) :
    W * (1 - W ^ 2) ≤ Whi * Real.cos θ ^ 2 := by
  have h1 : W * (1 - W ^ 2) ≤ W * Real.cos θ ^ 2 :=
    CFT.R2SharpJoint.g_le_mul_cos_sq hW0 hs0 hsW
  exact h1.trans (mul_le_mul_of_nonneg_right hW (sq_nonneg _))

/-- (T1CELL-3) g の min 形：sinθ ≤ W ≤ Whi なら
    W(1−W²) ≤ min (Whi·cos²θ) (2/(3√3))。
    (2) と `R2WProfileFixedPoint.g_le_max`（g の大域最大値）の min。 -/
theorem g_le_cap {W Whi θ : ℝ}
    (hW0 : 0 ≤ W) (hs0 : 0 ≤ Real.sin θ) (hsW : Real.sin θ ≤ W)
    (hW : W ≤ Whi) :
    W * (1 - W ^ 2) ≤ min (Whi * Real.cos θ ^ 2) (2 / (3 * Real.sqrt 3)) := by
  apply le_min
  · exact g_le_whi_cos_sq hW0 hs0 hsW hW
  · exact CFT.R2WProfFixed.g_le_max hW0

/-- (T1CELL-4) W_u のセル上界：W_u(s,v) ≤ cos(s/√2)/√2 + v·Wuvmax。
    帽子値 Du W s 0 = cos(s/√2)/√2 と v 方向の積分表示
    Du W s v = Du W s 0 + ∫₀^v Duv W s τ dτ、W_uv ≤ Wuvmax を仮説に取る
    （`R2WuvMono.rv_le_of_ruv_le` と同じ流儀。セルでは v を vj1 で置き換える）。 -/
theorem wu_le_of_wuvmax {F : WedgeFields} {a s v Wuvmax : ℝ}
    (hs : s ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hM : 0 ≤ Wuvmax)
    (hWuv : ∀ t ∈ Icc (0:ℝ) a, Duv F.W s t ≤ Wuvmax)
    (hWuInt : Du F.W s v
      = Real.cos (s / Real.sqrt 2) / Real.sqrt 2
        + ∫ t in (0:ℝ)..v, Duv F.W s t)
    (hint : IntervalIntegrable (fun t => Duv F.W s t)
      MeasureTheory.volume (0:ℝ) v) :
    Du F.W s v ≤ Real.cos (s / Real.sqrt 2) / Real.sqrt 2 + v * Wuvmax := by
  rw [hWuInt]
  have h2 : (∫ t in (0:ℝ)..v, Duv F.W s t) ≤ v * Wuvmax := by
    have hmono := intervalIntegral.integral_mono_on hv.1 hint
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => Wuvmax) 0 v)
      (fun t ht => hWuv t ⟨ht.1, ht.2.trans hv.2⟩)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  linarith [h2]

/-- (FACFIX-1) fac の max 形：lo ≤ w ≤ hi、0 ≤ lo なら
    |3w²−1| ≤ max (1−3 lo²) (3 hi²−1)。
    |3w²−1| = max(1−3w², 3w²−1) で、1−3w² は w について減少、
    3w²−1 は増加する（sympy (T4a)(T4b) で照合）。 -/
theorem abs_three_sq_sub_one_le {w lo hi : ℝ}
    (hlo : 0 ≤ lo) (hlow : lo ≤ w) (hhi : w ≤ hi) :
    |3 * w ^ 2 - 1| ≤ max (1 - 3 * lo ^ 2) (3 * hi ^ 2 - 1) := by
  have hsq_lo : lo ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hlo hlow 2
  have hsq_hi : w ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (hlo.trans hlow) hhi 2
  rw [abs_le]
  constructor
  · -- −max ≤ 3w²−1 ⟺ 1−3w² ≤ max
    have h1 : (1:ℝ) - 3 * w ^ 2 ≤ 1 - 3 * lo ^ 2 := by nlinarith [hsq_lo]
    have h2 : (1:ℝ) - 3 * lo ^ 2 ≤ max (1 - 3 * lo ^ 2) (3 * hi ^ 2 - 1) :=
      le_max_left _ _
    linarith [h1, h2]
  · have h1 : (3:ℝ) * w ^ 2 - 1 ≤ 3 * hi ^ 2 - 1 := by nlinarith [hsq_hi]
    have h2 : (3:ℝ) * hi ^ 2 - 1 ≤ max (1 - 3 * lo ^ 2) (3 * hi ^ 2 - 1) :=
      le_max_right _ _
    linarith [h1, h2]

/-- (T1CELL-5) セル T1 の組立て：W_u ≤ U、W_v ≤ P、|3W²−1| ≤ fac（すべて非負）なら
    |4·W_u·W_v·(3W²−1)| ≤ 4·U·P·fac。
    `R2SharpJointBound.T1_profile_le`（W ≤ 1/√3 の場合の符号つき版）に対し、
    こちらは W の値域を問わない絶対値版で、fac に max 形を使う。 -/
theorem t1_cell_le {Wu Wv U P fac W : ℝ}
    (hWu0 : 0 ≤ Wu) (hWu : Wu ≤ U) (hU : 0 ≤ U)
    (hWv0 : 0 ≤ Wv) (hWv : Wv ≤ P) (hP : 0 ≤ P)
    (hfac : 0 ≤ fac) (hfacW : |3 * W ^ 2 - 1| ≤ fac) :
    |4 * Wu * Wv * (3 * W ^ 2 - 1)| ≤ 4 * U * P * fac := by
  have hprod0 : (0:ℝ) ≤ 4 * Wu * Wv :=
    mul_nonneg (mul_nonneg (by norm_num) hWu0) hWv0
  have hprod : Wu * Wv ≤ U * P := mul_le_mul hWu hWv hWv0 hU
  have hprod4 : 4 * Wu * Wv ≤ 4 * U * P := by linarith [hprod]
  have habs : |4 * Wu * Wv * (3 * W ^ 2 - 1)|
      = (4 * Wu * Wv) * |3 * W ^ 2 - 1| := by
    rw [abs_mul, abs_of_nonneg hprod0]
  rw [habs]
  exact mul_le_mul hprod4 hfacW (abs_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) hU) hP)

end CFT.R2T1Cell
