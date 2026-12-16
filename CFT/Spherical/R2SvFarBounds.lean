import CFT.Spherical.R2T1CellBound

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR :
  S_v ≥ 0 の自己完結照合の遠角 FAIL の解消。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび（帽子データ cos²(u/√2)、首データ sech²(v/√2））で、
  ブートストラップ R2-L18-leaf-B1 の 'b' 変種（S_v ≥ 0 を仮定して閉じる）
  の仮定を、区間演算の三照合（PHI・MONO・SV）で discharge する段。
  SV の比形は S_v/(W·W_v) ≥ 0 で、X = 4·W_u·W_vv·(3W²−1) の項は
  X/(W·W_v) ≥ −4·(W_u/W)·sup|L|·(3Whi²−1)⁺ と評価される
  （`R2SvAssembly.svX`、W_vv/W_v は共有核 L の重み付き平均で |L| の
  スライス sup で抑える）。v13 定数ではこの評価が遠角セルで劣化し、
  SV は a = 0.76 までしか自己完結しなかった（b@0.77 で余裕 −0.4676、
  最悪セル (47,101)、真値 X/(W·W_v) = −0.0462 に対し bound −1.1463 と
  25 倍ゆるい）。本モジュールはその評価を鋭くする二つの核を仮説形で
  形式化する。区間演算の側（`検証スクリプト`、v13 定数、50 桁）では
  この二つで b@0.77 の SV 余裕が −0.4676 → +0.1674 となり、
  S_v ≥ 0 の自己完結範囲は [0,0.76]² から **[0,0.77]²** へ伸びた。
  b@0.78 は −0.4667 でまだ FAIL（下記「残るもの」参照）。

  (A) W_u のセル別上界（`wu_le_of_fg_profile`）:
  旧 bound W_u ≤ cos/√2 + a·Wuvmax（a·Wuvmax が真の ∫W_uv の約 3 倍）
  を、W_u(u,v) = cos(u/√2)/√2 + ∫₀^v W_uv dt と W_uv = F·G ≤ F_hi·G_hi
  の t 別評価に置き換える。最悪セルで W_u ≤ 1.027 → 0.809
  （真値 0.748）。t 部分区間での F の上界は sech² の単調減少と
  r² の v 単調減少（符号の鎖 r_v ≤ 0）による。
  (E) W_v 下界の sec⁴ 因子（`sec4_integrand_le`・`wvlo_le_of_profile`）:
  W_v = ∫₀^u (Ω/(2r²))·W·(1−W²) ds の下界で、旧 bound は 1/r² ≥ 1
  （r ≤ 1）を使っていたが、r_v ≤ 0 と帽子 r(u,0) = cos²(u/√2) から
  r ≤ cos² で 1/r² ≥ sec⁴(s/√2)。s 積分は閉形式
  ∫ sin·sec⁴ = √2·(sec³(θ1)−sec³(θ0))/3（`sin_mul_inv_cos_pow_four_integral`）。
  最悪セルで Wvlo 0.0362 → 0.0465（真値 0.0579）。
  これが wlo・n1・mneg・lhs_pos の四つの項を同時に改善する。

  否定的結果（同じく区間演算で確認、記録のみ）:
  (B) |W_vv/W_v| の重み付き平均 ∫g|L|/∫g は、W_v の上下界の比が
  約 3 倍ゆるいためスライス sup（1.563）より悪い 3.64 になる——不採用。
  (C) WhiA の Wmax キャップ外しは、最悪セルではプロファイル項
  sin + v·WvprofA が既に binding（0.6047 < Wmax 0.6311）で無効。
  (D) WhiA の v 積分化（行別 W_v プロファイルの累積）は、行 W_v 上界が
  F(v0)·G(v1) の cross bound で t によらず真値の約 1.4 倍のため、
  v·sup_t W_v とほぼ同じ値になり無効。
  残るもの（0.78 の壁）: X 罰則はなお真値の約 6.5 倍で、
  内訳は (3Whi²−1) 3.5 倍（WhiA の W_v 上界が sup_t 形——F の
  exp-Ω 比較による二段パス化が次の葉 SV-FAR-2）、|L| 1.6 倍
  （Aprof の N2/N3 経由——S/E プロファイルの鋭い化）、
  mneg の |r_v|/W_v 4 倍（Rvprof 経由——同上）。
  積分そのもの（区間の上側和・t 部分区間の max）は区間演算の側に残す
  （`R2T1CellBound` と同じ流儀）。

  検証：区間演算 `検証スクリプト`（フラグ OFF で v13 の数値と完全一致
  することを回帰確認：b@0.76 SV +0.0903075、b@0.77 SV −0.467634）。
  アブレーション：A のみ b@0.77 −0.2203、E のみ −0.0765、A+E +0.1674。
  50 桁区間演算。フロートは表示のみ。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SvFar

/-- (SVFAR-A0) F·G の積の上界：各因子の上界の積。 -/
theorem fg_le_of_bounds {F G Fhi Ghi : ℝ}
    (hF0 : 0 ≤ F) (hF : F ≤ Fhi) (hG0 : 0 ≤ G) (hG : G ≤ Ghi) :
    F * G ≤ Fhi * Ghi :=
  mul_le_mul hF hG hG0 (hF0.trans hF)

/-- (SVFAR-A) W_u のプロファイル積分上界：W_uv(s,t) ≤ F_hi(t)·G_hi(t) なら
    W_u(s,v) ≤ cos(s/√2)/√2 + ∫₀^v F_hi·G_hi dt。
    `R2T1Cell.wu_le_of_wuvmax`（定数 Wuvmax 版）の鋭い化で、
    積分表示は仮説に取る（同モジュールと同じ流儀）。 -/
theorem wu_le_of_fg_profile {F : WedgeFields} {a s v : ℝ}
    {Fhi Ghi : ℝ → ℝ}
    (hs : s ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hWuv : ∀ t ∈ Icc (0:ℝ) a, Duv F.W s t ≤ Fhi t * Ghi t)
    (hWuInt : Du F.W s v
      = Real.cos (s / Real.sqrt 2) / Real.sqrt 2
        + ∫ t in (0:ℝ)..v, Duv F.W s t)
    (hint : IntervalIntegrable (fun t => Duv F.W s t)
      MeasureTheory.volume (0:ℝ) v)
    (hintFG : IntervalIntegrable (fun t => Fhi t * Ghi t)
      MeasureTheory.volume (0:ℝ) v) :
    Du F.W s v ≤ Real.cos (s / Real.sqrt 2) / Real.sqrt 2
      + ∫ t in (0:ℝ)..v, Fhi t * Ghi t := by
  rw [hWuInt]
  have h2 : (∫ t in (0:ℝ)..v, Duv F.W s t)
      ≤ ∫ t in (0:ℝ)..v, Fhi t * Ghi t :=
    intervalIntegral.integral_mono_on hv.1 hint hintFG
      (fun t ht => hWuv t ⟨ht.1, ht.2.trans hv.2⟩)
  linarith [h2]

/-- (SVFAR-E1) W_v 被積分関数の点別下界：r ≤ cos²θ（r_v ≤ 0 と帽子
    r = cos²）から 1/r² ≥ sec⁴θ = 1/cos⁴θ を使い、
    (Ω/(2r²))·W·(1−W²) ≥ (Omlo/2)·(1/cos⁴θ)·sinθ·(1−Whi²)⁺。
    ここで (1−Whi²)⁺ = max (1−Whi²) 0。 -/
theorem sec4_integrand_le {Om Omlo W Whi r θ : ℝ}
    (hOmlo0 : 0 ≤ Omlo) (hOmlo : Omlo ≤ Om)
    (hr0 : 0 < r) (hr : r ≤ Real.cos θ ^ 2) (hcos0 : 0 < Real.cos θ)
    (hsin0 : 0 ≤ Real.sin θ) (hWlo : Real.sin θ ≤ W) (hW : W ≤ Whi)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    (Omlo / 2 * (1 / Real.cos θ ^ 4)) * Real.sin θ * max (1 - Whi ^ 2) 0
      ≤ (Om / 2 * (1 / r ^ 2)) * W * (1 - W ^ 2) := by
  have hcos4 : (0:ℝ) < Real.cos θ ^ 4 := pow_pos hcos0 4
  have hr2 : r ^ 2 ≤ Real.cos θ ^ 4 := by
    have h := pow_le_pow_left₀ hr0.le hr 2
    calc r ^ 2 ≤ (Real.cos θ ^ 2) ^ 2 := h
      _ = Real.cos θ ^ 4 := by ring
  have hinv : 1 / Real.cos θ ^ 4 ≤ 1 / r ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hr0 2) hr2
  have hOm2 : Omlo / 2 ≤ Om / 2 := by linarith
  have hOmpos : (0:ℝ) ≤ Om / 2 := by linarith [hOmlo0, hOmlo]
  have h13 : (Omlo / 2) * (1 / Real.cos θ ^ 4) ≤ (Om / 2) * (1 / r ^ 2) :=
    mul_le_mul hOm2 hinv (by positivity) hOmpos
  have h1W2 : (0:ℝ) ≤ 1 - W ^ 2 := by
    have hsq : W ^ 2 ≤ 1 := pow_le_one₀ hW0 hW1
    linarith
  have h4 : max (1 - Whi ^ 2) 0 ≤ 1 - W ^ 2 := by
    apply max_le
    · have hsq : W ^ 2 ≤ Whi ^ 2 := pow_le_pow_left₀ hW0 hW 2
      linarith
    · exact h1W2
  have h23 : ((Omlo / 2) * (1 / Real.cos θ ^ 4)) * Real.sin θ
      ≤ ((Om / 2) * (1 / r ^ 2)) * W :=
    mul_le_mul h13 hWlo hsin0
      (mul_nonneg hOmpos (by positivity))
  exact mul_le_mul h23 h4 (le_max_right _ _)
    (mul_nonneg (mul_nonneg hOmpos (by positivity)) hW0)

/-- (SVFAR-E2) sec⁴ の s 積分の閉形式：
    ∫_{s0}^{s1} sin(s/√2)·sec⁴(s/√2) ds
      = √2·(sec³(s1/√2) − sec³(s0/√2))/3。
    原始関数は √2·(cos(s/√2))⁻¹^3/3（微分は sin·cos⁻⁴）。
    `R2SharpJointBound` の注意どおり `integral_eq_sub_of_hasDerivAt` を使う。 -/
theorem sin_mul_inv_cos_pow_four_integral {s0 s1 : ℝ}
    (h01 : s0 ≤ s1)
    (hcos : ∀ s ∈ Set.uIcc s0 s1, Real.cos (s / Real.sqrt 2) ≠ 0) :
    ∫ s in s0..s1, Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4
      = Real.sqrt 2 * ((Real.cos (s1 / Real.sqrt 2))⁻¹ ^ 3
          - (Real.cos (s0 / Real.sqrt 2))⁻¹ ^ 3) / 3 := by
  have hsqrt2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2
  have hderiv : ∀ s ∈ Set.uIcc s0 s1,
      HasDerivAt (fun t => Real.sqrt 2 * (Real.cos (t / Real.sqrt 2))⁻¹ ^ 3 / 3)
        (Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4) s := by
    intro s hs
    have hc : Real.cos (s / Real.sqrt 2) ≠ 0 := hcos s hs
    have hc2 : Real.cos (s / Real.sqrt 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hlin : HasDerivAt (fun t => t / Real.sqrt 2) (1 / Real.sqrt 2) s := by
      simpa using (hasDerivAt_id s).div_const (Real.sqrt 2)
    have hcosd : HasDerivAt (fun t => Real.cos (t / Real.sqrt 2))
        (-Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2)) s := by
      have h := (Real.hasDerivAt_cos (s / Real.sqrt 2)).comp s hlin
      simpa [Function.comp] using h
    have hinv : HasDerivAt (fun t => (Real.cos (t / Real.sqrt 2))⁻¹)
        (Real.sin (s / Real.sqrt 2) / Real.sqrt 2
          / (Real.cos (s / Real.sqrt 2)) ^ 2) s := by
      have hder : -(-Real.sin (s / Real.sqrt 2) * (1 / Real.sqrt 2))
            / Real.cos (s / Real.sqrt 2) ^ 2
          = Real.sin (s / Real.sqrt 2) / Real.sqrt 2
            / (Real.cos (s / Real.sqrt 2)) ^ 2 := by
        field_simp
      exact (hcosd.inv hc).congr_deriv hder
    have hmul : HasDerivAt
        (fun t => Real.sqrt 2 * (Real.cos (t / Real.sqrt 2))⁻¹ ^ 3 / 3)
        (Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4) s := by
      have h := ((hinv.pow 3).const_mul (Real.sqrt 2)).div_const 3
      refine h.congr_deriv ?_
      field_simp
      ring
    exact hmul
  have hcont : ContinuousOn
      (fun s => Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4)
      (Set.Icc s0 s1) := by
    apply ContinuousOn.mul
    · exact (Real.continuous_sin.comp (continuous_id.div_const _)).continuousOn
    · apply ContinuousOn.pow
      apply ContinuousOn.inv₀
      · exact (Real.continuous_cos.comp (continuous_id.div_const _)).continuousOn
      · intro s hs
        exact hcos s (by rwa [Set.uIcc_of_le h01])
  have hint : IntervalIntegrable
      (fun s => Real.sin (s / Real.sqrt 2) * (Real.cos (s / Real.sqrt 2))⁻¹ ^ 4)
      MeasureTheory.volume s0 s1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h01]
    exact hcont
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  ring

/-- (SVFAR-E3) W_v 下界の組立て：首からの積分表示
    Dv F.W u v = ∫₀^u rhsW(s,v) ds（`R2BandEstimates.dv_W_eq_neck_add_source`
    を仮説に取る）と (E1) の点別評価から、sec⁴ つきの W_v 下界が出る。
    区間演算の `compute_wvlo` の (E) に対応。 -/
theorem wvlo_le_of_profile {F : WedgeFields} {a u v : ℝ}
    {Omlo Whi : ℝ → ℝ}
    (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) a)
    (hDvInt : Dv F.W u v
      = ∫ s in (0:ℝ)..u, rhsW (F.Om s v) (F.W s v) (F.r s v))
    (hOm : ∀ s ∈ Icc (0:ℝ) u, 0 ≤ Omlo s ∧ Omlo s ≤ F.Om s v)
    (hr : ∀ s ∈ Icc (0:ℝ) u, 0 < F.r s v ∧ F.r s v ≤ Real.cos (s / Real.sqrt 2) ^ 2)
    (hcos : ∀ s ∈ Icc (0:ℝ) u, 0 < Real.cos (s / Real.sqrt 2))
    (hsin : ∀ s ∈ Icc (0:ℝ) u, 0 ≤ Real.sin (s / Real.sqrt 2))
    (hW : ∀ s ∈ Icc (0:ℝ) u,
      Real.sin (s / Real.sqrt 2) ≤ F.W s v ∧ F.W s v ≤ Whi s ∧ F.W s v ≤ 1)
    (hint : IntervalIntegrable (fun s => rhsW (F.Om s v) (F.W s v) (F.r s v))
      MeasureTheory.volume (0:ℝ) u)
    (hintLo : IntervalIntegrable
      (fun s => (Omlo s / 2 * (1 / Real.cos (s / Real.sqrt 2) ^ 4))
        * Real.sin (s / Real.sqrt 2) * max (1 - Whi s ^ 2) 0)
      MeasureTheory.volume (0:ℝ) u) :
    ∫ s in (0:ℝ)..u, (Omlo s / 2 * (1 / Real.cos (s / Real.sqrt 2) ^ 4))
        * Real.sin (s / Real.sqrt 2) * max (1 - Whi s ^ 2) 0
      ≤ Dv F.W u v := by
  rw [hDvInt]
  apply intervalIntegral.integral_mono_on hu.1 hintLo hint
  intro s hs
  have hrne : F.r s v ≠ 0 := (hr s hs).1.ne'
  have hrw : rhsW (F.Om s v) (F.W s v) (F.r s v)
      = (F.Om s v / 2 * (1 / F.r s v ^ 2)) * F.W s v * (1 - F.W s v ^ 2) := by
    unfold rhsW
    field_simp
  rw [hrw]
  exact sec4_integrand_le (hOm s hs).1 (hOm s hs).2 (hr s hs).1 (hr s hs).2
    (hcos s hs) (hsin s hs) (hW s hs).1 (hW s hs).2.1
    ((hsin s hs).trans (hW s hs).1) (hW s hs).2.2

/-- (SVFAR-K) 核による |W_vv/W_v| の上界：W_vv = ∫₀^u g·L、W_v = ∫₀^u g、
    g ≥ 0、|L| ≤ Lhi、W_v > 0 なら |W_vv/W_v| ≤ Lhi。
    `R2SvAssembly.Wvv_nonpos_of_kernel`（符号版）の大きさ版で、
    照合の Lh[k]（スライス sup）の正当化。 -/
theorem wvv_div_wv_le_of_kernel {g L : ℝ → ℝ} {u Lhi Wv Wvv : ℝ}
    (hu : 0 ≤ u)
    (hWvv : Wvv = ∫ s in (0:ℝ)..u, g s * L s)
    (hWv : Wv = ∫ s in (0:ℝ)..u, g s)
    (hg0 : ∀ s ∈ Set.uIcc (0:ℝ) u, 0 ≤ g s)
    (hL : ∀ s ∈ Set.uIcc (0:ℝ) u, |L s| ≤ Lhi)
    (hLhi : 0 ≤ Lhi) (hWvpos : 0 < Wv)
    (hintg : IntervalIntegrable g MeasureTheory.volume (0:ℝ) u)
    (hintgL : IntervalIntegrable (fun s => g s * L s)
      MeasureTheory.volume (0:ℝ) u) :
    |Wvv / Wv| ≤ Lhi := by
  have hpos : (0:ℝ) < ∫ s in (0:ℝ)..u, g s := hWv ▸ hWvpos
  rw [hWvv, hWv, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∫ s in (0:ℝ)..u, g s * L s|
      ≤ ∫ s in (0:ℝ)..u, |g s * L s| :=
        intervalIntegral.abs_integral_le_integral_abs hu
    _ ≤ ∫ s in (0:ℝ)..u, g s * Lhi := by
        apply intervalIntegral.integral_mono_on hu hintgL.abs
          (hintg.mul_const Lhi)
        intro s hs
        have hs' : s ∈ Set.uIcc (0:ℝ) u := by rwa [Set.uIcc_of_le hu]
        rw [abs_mul, abs_of_nonneg (hg0 s hs')]
        exact mul_le_mul_of_nonneg_left (hL s hs') (hg0 s hs')
    _ = (∫ s in (0:ℝ)..u, g s) * Lhi :=
        intervalIntegral.integral_mul_const Lhi g
    _ = Lhi * ∫ s in (0:ℝ)..u, g s := mul_comm _ _

/-- (SVFAR-X) X 項の比形下界：X/(W·W_v) = 4·(W_u/W)·(W_vv/W_v)·(3W²−1) に対し、
    W_u/W ≤ U/Wlo、|W_vv/W_v| ≤ Lhi、3W²−1 ≤ (3Whi²−1)⁺ なら
    4·(W_u/W)·(W_vv/W_v)·(3W²−1) ≥ −4·(U/Wlo)·Lhi·(3Whi²−1)⁺。
    照合の X 罰則の代数核（`検証スクリプト` の 検証側の照合）。 -/
theorem x_ratio_lower_bound {Wu Wv Wvv W Whi U Wlo Lhi : ℝ}
    (hWv : 0 < Wv) (hWlo0 : 0 < Wlo) (hWlo : Wlo ≤ W)
    (hW0 : 0 ≤ W) (hW : W ≤ Whi) (hWhi0 : 0 ≤ Whi)
    (hWu0 : 0 ≤ Wu) (hWu : Wu ≤ U) (hU : 0 ≤ U)
    (hWvv : Wvv ≤ 0) (hL : |Wvv / Wv| ≤ Lhi) (hLhi : 0 ≤ Lhi) :
    -4 * (U / Wlo) * Lhi * max (3 * Whi ^ 2 - 1) 0
      ≤ 4 * (Wu / W) * (Wvv / Wv) * (3 * W ^ 2 - 1) := by
  have hWpos : 0 < W := hWlo0.trans_le hWlo
  have hq0 : Wvv / Wv ≤ 0 := div_nonpos_of_nonpos_of_nonneg hWvv hWv.le
  have hqlo : -Lhi ≤ Wvv / Wv := by
    have h := abs_le.mp hL
    linarith [h.1]
  have hc : 3 * W ^ 2 - 1 ≤ max (3 * Whi ^ 2 - 1) 0 := by
    have hsq : W ^ 2 ≤ Whi ^ 2 := pow_le_pow_left₀ hW0 hW 2
    have h1 : (3:ℝ) * W ^ 2 - 1 ≤ 3 * Whi ^ 2 - 1 := by linarith
    exact h1.trans (le_max_left _ _)
  have hcp : (0:ℝ) ≤ max (3 * Whi ^ 2 - 1) 0 := le_max_right _ _
  have hA0 : (0:ℝ) ≤ 4 * (Wu / W) :=
    mul_nonneg (by norm_num) (div_nonneg hWu0 hW0)
  have hA : 4 * (Wu / W) ≤ 4 * (U / Wlo) := by
    have h := div_le_div₀ hU hWu hWlo0 hWlo
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hkey : -Lhi * max (3 * Whi ^ 2 - 1) 0
      ≤ (Wvv / Wv) * (3 * W ^ 2 - 1) := by
    rcases le_or_lt (3 * W ^ 2 - 1) 0 with hc0 | hc0
    · have h1 : (0:ℝ) ≤ (Wvv / Wv) * (3 * W ^ 2 - 1) :=
        mul_nonneg_of_nonpos_of_nonpos hq0 hc0
      have h2 : -Lhi * max (3 * Whi ^ 2 - 1) 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLhi) hcp
      linarith
    · have h1 : (-Lhi) * (3 * W ^ 2 - 1)
          ≤ (Wvv / Wv) * (3 * W ^ 2 - 1) :=
        mul_le_mul_of_nonneg_right hqlo hc0.le
      have h2 : (-Lhi) * max (3 * Whi ^ 2 - 1) 0
          ≤ (-Lhi) * (3 * W ^ 2 - 1) :=
        mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr hLhi)
      linarith
  have hneg : -Lhi * max (3 * Whi ^ 2 - 1) 0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLhi) hcp
  have hfin : (4 * (Wu / W)) * (-Lhi * max (3 * Whi ^ 2 - 1) 0)
      ≤ (4 * (Wu / W)) * ((Wvv / Wv) * (3 * W ^ 2 - 1)) :=
    mul_le_mul_of_nonneg_left hkey hA0
  have hfin2 : (4 * (U / Wlo)) * (-Lhi * max (3 * Whi ^ 2 - 1) 0)
      ≤ (4 * (Wu / W)) * (-Lhi * max (3 * Whi ^ 2 - 1) 0) := by
    rw [mul_comm (4 * (U / Wlo)), mul_comm (4 * (Wu / W))]
    exact mul_le_mul_of_nonpos_left hA hneg
  have e1 : (4 * (U / Wlo)) * (-Lhi * max (3 * Whi ^ 2 - 1) 0)
      = -4 * (U / Wlo) * Lhi * max (3 * Whi ^ 2 - 1) 0 := by ring
  have e2 : (4 * (Wu / W)) * ((Wvv / Wv) * (3 * W ^ 2 - 1))
      = 4 * (Wu / W) * (Wvv / Wv) * (3 * W ^ 2 - 1) := by ring
  rw [← e1, ← e2]
  exact hfin2.trans hfin

end CFT.R2SvFar
