import CFT.Spherical.R2WuvMono

/-
  命題帳 R2（地平線の分類の対応仮説） 全力プッシュ:
  R2-L18-leaf-B1-sharp-3 —— Ω ≤ 1 の (V) 比較の鋭い化（劣モジュラ比較）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび（帽子データ cos²(u/√2)、首データ sech²(v/√2)）で、
  W ∈ [0,1] のブートストラップ（B1）の Ω ≤ 1 ゲート。旧来の (V) 帯比較
  （B11 の粗い sup 形）は 'a' の収束反復で a = 0.65 ですでに落ち、
  [0,0.68]² の先のボトルネックだった。

  新しい比較は恒等式 (I2)（`R2BootstrapIdentities.log_Om_r2_algebra`）
    (log(Ωr²))_uv = −2·r_u·r_v/r² − Ω(1−W²)²/r⁴
  を使う。符号の鎖（r_u·r_v ≥ 0、Ω ≥ 0、`R2SignChain`）のもとで右辺 ≤ 0、
  すなわち log(Ωr²) は劣モジュラで、境界値 Ω(u,0)r(u,0)² = cos⁶(u/√2)、
  Ω(0,v)r(0,v)² = sech²(v/√2)、Ω(0,0)r(0,0)² = 1 から
    Ω(u,v)·r(u,v)² ≤ cos⁶(u/√2)·sech²(v/√2)
  が従う。r の下側プロファイル（帽子形・首形・s 形、s 形は
  |s_v(u,t)| ≤ (Ωmax/rmin²)·J(u)·t という prof 積分の形を含む）と
  組み合わせて Ω ≤ 1 を帯 {v > a₀} ∪ {u > a₀} で certify する
  （内側 [0,a₀]² は前段の閉鎖が担う）。

  区間演算（50 桁、`検証スクリプト`、RMAX1 つき）での結果:
  無条件 joint 版 'a' は [0,0.69]²（旧 [0,0.62]²）、W_uv 単調条件つき
  'c' は [0,0.72]²（旧条件つき [0,0.68]²）、S_v ≥ 0 条件つき 'b' は
  [0,0.74]² まで閉じた。0.75 は 'b' でも Riemann 正値性
  a²C < 1.444804 の壁（a = 0.76 で a²C が 1.438 → 1.544）。
  本モジュールはこの解析核を仮説形で形式化する:
  (1) 混合積分表示からの劣モジュラ比較、(2) log 比較から積の比較、
  (3) Ωr² ≤ B と r ≥ rlow > 0 からの Ω の代数評価と Ω ≤ 1 系、
  (4) s 形下界の積分評価（|s_v| ≤ K·t ⇒ s ≥ s₀ − K·v²/2）。
-/

open Real Set
open scoped Topology

namespace CFT.R2SubOmega

/-- (1) 劣モジュラ比較：混合微分 g ≤ 0 の積分表示
    F(u,v) = F(u,0) + F(0,v) − F(0,0) + ∫∫ g があれば
    F(u,v) ≤ F(u,0) + F(0,v) − F(0,0)。
    (I2) への適用では F = log(Ωr²)、g = (log(Ωr²))_uv ≤ 0。 -/
theorem submodular_of_mixed_integral_nonpos {F g : ℝ → ℝ → ℝ} {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hrep : F u v = F u 0 + F 0 v - F 0 0
      + ∫ s in (0:ℝ)..u, ∫ t in (0:ℝ)..v, g s t)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) u, ∀ t ∈ Set.Icc (0:ℝ) v, g s t ≤ 0)
    (hint : ∀ s ∈ Set.Icc (0:ℝ) u,
      IntervalIntegrable (fun t => g s t) MeasureTheory.volume (0:ℝ) v)
    (hint2 : IntervalIntegrable (fun s => ∫ t in (0:ℝ)..v, g s t)
      MeasureTheory.volume (0:ℝ) u) :
    F u v ≤ F u 0 + F 0 v - F 0 0 := by
  have hinner : ∀ s ∈ Set.Icc (0:ℝ) u, (∫ t in (0:ℝ)..v, g s t) ≤ 0 := by
    intro s hs
    have hmono := intervalIntegral.integral_mono_on hv (hint s hs)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => (0:ℝ)) 0 v)
      (fun t ht => hg s hs t ⟨ht.1, ht.2⟩)
    rwa [intervalIntegral.integral_zero] at hmono
  have houter : (∫ s in (0:ℝ)..u, ∫ t in (0:ℝ)..v, g s t) ≤ 0 := by
    have hmono := intervalIntegral.integral_mono_on hu hint2
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun _ => (0:ℝ)) 0 u)
      (fun s hs => hinner s ⟨hs.1, hs.2⟩)
    rwa [intervalIntegral.integral_zero] at hmono
  rw [hrep]; linarith

/-- (2) log の比較から積そのものの比較へ。 -/
theorem omr2_le_of_log_le {X B : ℝ} (hX : 0 < X) (hB : 0 < B)
    (h : Real.log X ≤ Real.log B) : X ≤ B :=
  (Real.log_le_log_iff hX hB).mp h

/-- (3a) Ω·r² ≤ B と 0 < rlow ≤ r、0 ≤ Ω から Ω ≤ B/rlow²（純代数）。 -/
theorem omega_le_of_omr2_le {Om B r rlow : ℝ}
    (hOm : 0 ≤ Om) (hrlow : 0 < rlow) (hr : rlow ≤ r)
    (h : Om * r^2 ≤ B) : Om ≤ B / rlow^2 := by
  have h1 : Om * rlow^2 ≤ Om * r^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrlow.le hr 2) hOm
  exact (le_div_iff₀ (pow_pos hrlow 2)).mpr (h1.trans h)

/-- (3b) さらに B ≤ rlow² なら Ω ≤ 1。 -/
theorem omega_le_one_of_omr2_le {Om B r rlow : ℝ}
    (hOm : 0 ≤ Om) (hrlow : 0 < rlow) (hr : rlow ≤ r)
    (h : Om * r^2 ≤ B) (hB : B ≤ rlow^2) : Om ≤ 1 :=
  (omega_le_of_omr2_le hOm hrlow hr h).trans
    (div_le_one_of_le₀ hB (pow_nonneg hrlow.le 2))

/-- (4) s 形下界の積分核：|s_v(t)| ≤ K·t なら
    s₀ + ∫₀^v s_v ≥ s₀ − K·v²/2。区間演算では
    K = (Ωmax/rmin²)·J(u)（J は prof の二重積分）で使い、
    s(u,v) ≥ cos⁴(u/√2) − (Ωmax/rmin²)·J(u)·v²/2 を与える。 -/
theorem s_ge_of_sv_linear_bound {sv : ℝ → ℝ} {s0 v K S : ℝ}
    (hv : 0 ≤ v)
    (hrep : S = s0 + ∫ t in (0:ℝ)..v, sv t)
    (hsv : ∀ t ∈ Set.Icc (0:ℝ) v, |sv t| ≤ K * t)
    (hint : IntervalIntegrable sv MeasureTheory.volume (0:ℝ) v) :
    s0 - K * v^2 / 2 ≤ S := by
  have h1 : |∫ t in (0:ℝ)..v, sv t| ≤ ∫ t in (0:ℝ)..v, |sv t| :=
    intervalIntegral.abs_integral_le_integral_abs hv
  have h2 : (∫ t in (0:ℝ)..v, |sv t|) ≤ K * v^2 / 2 := by
    have hmono := intervalIntegral.integral_mono_on hv hint.abs
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun t => K * t) 0 v)
      (fun t ht => hsv t ⟨ht.1, ht.2⟩)
    have hK : (∫ t in (0:ℝ)..v, K * t) = K * v^2 / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rwa [hK] at hmono
  have h3 : -(K * v^2 / 2) ≤ ∫ t in (0:ℝ)..v, sv t :=
    neg_le_of_abs_le (h1.trans h2)
  rw [hrep]; linarith

/-- (5) 組立て：log 劣モジュラ比較（積の形）＋ r の下側プロファイル
    から Ω ≤ 1。B は境界値 cos⁶(u/√2)·sech²(v/√2) を想定し、
    B ≤ rlow² が帯での certify 条件になる。 -/
theorem omega_le_one_of_submodular {Om B r rlow : ℝ}
    (hOm : 0 ≤ Om) (hrlow : 0 < rlow) (hr : rlow ≤ r)
    (hX : 0 < Om * r^2) (hB : 0 < B)
    (hlog : Real.log (Om * r^2) ≤ Real.log B) (hB1 : B ≤ rlow^2) :
    Om ≤ 1 :=
  omega_le_one_of_omr2_le hOm hrlow hr
    (omr2_le_of_log_le hX hB hlog) hB1

end CFT.R2SubOmega
