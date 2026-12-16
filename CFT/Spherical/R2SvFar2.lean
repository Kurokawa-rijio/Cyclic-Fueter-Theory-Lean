import CFT.Spherical.R2SvFarBounds

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-2 :
  S_v ≥ 0 の自己完結照合の遠角 FAIL の解消、第二段——F の exp-Ω 比較による
  二段パス化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR（`R2SvFarBounds`、v14 精緻化 (A)(E)）で
  S_v の自己完結は [0,0.77]² まで伸びたが、b@0.78 は SV −0.1676 で FAIL
  （最悪セル (47,102)、X 罰則が真値の約 6.5 倍）。検証記録 §4(D) の診断
  どおり律速は F の上界の submodular 由来のゆるさ（Omhi が真値の 1.9 倍）
  であった。本モジュールはその解消——検証側の照合 が既に使っている
  exp-比較 Ω 上界 OmhiEff = min(submodular, cos²·exp(−∫A_lo)) を
  F = Ω/(2r²) の側にも使う二段パス——の代数核を形式化する。
  第1パスで OmhiEff を全行について求め、第2パスで F を
  min(submodular F, OmhiEff/(2r²)) に置き換えて全プロファイルを
  作り直す。min を取る二つの Ω 上界はどちらも有効なので、min も有効で
  第1パス以下になり、F から作られる全プロファイルは改善するだけである。

  区間演算の結果（`検証スクリプト`、v15 定数、50 桁、回帰確認済み：
  SVFAR_F2=0 で b@0.78 の SV −0.167643 と v14 と完全一致）:
  - b@0.78: SV −0.1676 → **+0.6569（PASS）**、最悪セルは遠角 (47,102)
    から原点隣接セル (0,1) へ移動。遠角セル (47,102) 自体の余裕は
    −0.1676 → +0.8844。内訳：F 0.602 → 0.351、Wvprof 0.103 → 0.0738、
    |L| 1.553 → 1.332、W_u/W 1.446 → 1.357、X 罰則 1.177 → 0.926、
    mneg 0.501 → 0.277、lhs_pos 1.855 → 2.422（診断 `検証スクリプト`）。
  - PHI も改善（b@0.78: +0.1098 → +0.1671、Aprof(a,a) 1.4239 → 1.2501）。
  - 残る範囲は走査 `tug16_{b,a,c}.log` 参照（検証記録 §2）。
  積分そのもの（区間の上側和・行の再計算）は区間演算の側に残す
  （`R2SvFarBounds` と同じ流儀）。exp-比較の ODE 側
  （(log Ω)_v = −A からの Ω ≤ cos²·exp(−∫A_lo) の導出）は本モジュールでは
  積分表示を仮説に取る核（`omega_exp_le_of_A_ge`）までとし、
  場の方程式からの導出は SV-Lean 本体（R2-C2.3a）の側に残す。

  検証：50 桁区間演算。フロートは表示のみ。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SvFar2

/-- (SVFAR2-0) 二つの Ω 上界の min も Ω の上界。 -/
theorem omega_le_min_of_bounds {Om O1 O2 : ℝ}
    (h1 : Om ≤ O1) (h2 : Om ≤ O2) :
    Om ≤ min O1 O2 :=
  le_min h1 h2

/-- (SVFAR2-1) F = Ω/(2r²) の Ω 上界からの評価：Ω ≤ O、r > 0 なら
    Ω/(2r²) ≤ O/(2r²)。 -/
theorem F_le_of_omega_le {Om O r : ℝ} (h : Om ≤ O) (hr : 0 < r) :
    Om / (2 * r ^ 2) ≤ O / (2 * r ^ 2) :=
  (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2 * r ^ 2)).mpr h

/-- (SVFAR2-2) 二段パス F の核：Ω ≤ O₁ かつ Ω ≤ O₂ なら
    Ω/(2r²) ≤ min (O₁/(2r²)) (O₂/(2r²))。
    照合では O₁ = submodular Ω 上界、O₂ = exp-比較 Ω 上界 OmhiEff。 -/
theorem F_two_pass_le {Om O1 O2 r : ℝ} (h1 : Om ≤ O1) (h2 : Om ≤ O2)
    (hr : 0 < r) :
    Om / (2 * r ^ 2) ≤ min (O1 / (2 * r ^ 2)) (O2 / (2 * r ^ 2)) :=
  le_min (F_le_of_omega_le h1 hr) (F_le_of_omega_le h2 hr)

/-- (SVFAR2-3) exp-比較 Ω 上界の核：A ≥ A_lo ≥ 0 なら
    Ω₀·exp(−∫₀^v A) ≤ Ω₀·exp(−∫₀^v A_lo)。
    (log Ω)_v = −A の形からの Ω(u,v) = Ω(u,0)·exp(−∫₀^v A) の表示は
    仮説に取る（導出は SV-Lean 本体の側）。 -/
theorem omega_exp_le_of_A_ge {Om0 : ℝ} {A Alo : ℝ → ℝ} {v : ℝ}
    (hOm0 : 0 ≤ Om0) (hv : 0 ≤ v)
    (hA : ∀ t ∈ Set.Icc (0:ℝ) v, Alo t ≤ A t)
    (hintA : IntervalIntegrable A MeasureTheory.volume (0:ℝ) v)
    (hintAlo : IntervalIntegrable Alo MeasureTheory.volume (0:ℝ) v) :
    Om0 * Real.exp (-(∫ t in (0:ℝ)..v, A t))
      ≤ Om0 * Real.exp (-(∫ t in (0:ℝ)..v, Alo t)) := by
  have hle : (∫ t in (0:ℝ)..v, Alo t) ≤ ∫ t in (0:ℝ)..v, A t :=
    intervalIntegral.integral_mono_on hv hintAlo hintA hA
  have hneg : -(∫ t in (0:ℝ)..v, A t) ≤ -(∫ t in (0:ℝ)..v, Alo t) := by
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hOm0

/-- (SVFAR2-4) W_v プロファイルの単調性：F₂ ≤ F₁、G ≥ 0 なら
    ∫₀^u F₂·G ≤ ∫₀^u F₁·G。F の二段パス化で Wvprof・WvprofA が
    改善するだけであることの核。 -/
theorem Wvprof_le_of_F_le {F1 F2 G : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hG0 : ∀ s ∈ Set.Icc (0:ℝ) u, 0 ≤ G s)
    (hF : ∀ s ∈ Set.Icc (0:ℝ) u, F2 s ≤ F1 s)
    (hint2 : IntervalIntegrable (fun s => F2 s * G s)
      MeasureTheory.volume (0:ℝ) u)
    (hint1 : IntervalIntegrable (fun s => F1 s * G s)
      MeasureTheory.volume (0:ℝ) u) :
    (∫ s in (0:ℝ)..u, F2 s * G s) ≤ ∫ s in (0:ℝ)..u, F1 s * G s := by
  apply intervalIntegral.integral_mono_on hu hint2 hint1
  intro s hs
  exact mul_le_mul_of_nonneg_right (hF s hs) (hG0 s hs)

/-- (SVFAR2-5) WhiA の単調性：WhiA = min (sin + t·WvprofA) (min (s·Wumax) Wmax)
    は WvprofA について単調。WvprofA の改善が WhiA の改善に伝わる核。 -/
theorem WhiA_mono {sin0 sWumax Wmax t WvA1 WvA2 : ℝ}
    (ht : 0 ≤ t) (h : WvA2 ≤ WvA1) :
    min (sin0 + t * WvA2) (min sWumax Wmax)
      ≤ min (sin0 + t * WvA1) (min sWumax Wmax) :=
  min_le_min (by linarith [mul_le_mul_of_nonneg_left h ht]) le_rfl

/-- (SVFAR2-6) X 罰則の因子別単調性：罰則 4·(W_u/W)·|L|·(3Whi²−1)⁺ は
    各因子（W_u/W、|L|、(3Whi²−1)⁺）について単調非減少。
    三因子の改善が罰則の改善に伝わる核。 -/
theorem x_penalty_le_of_factors_le {p1 p2 q1 q2 r1 r2 : ℝ}
    (hp0 : 0 ≤ p1) (hp : p1 ≤ p2) (hq0 : 0 ≤ q1) (hq : q1 ≤ q2)
    (hr0 : 0 ≤ r1) (hr : r1 ≤ r2) :
    4 * p1 * q1 * r1 ≤ 4 * p2 * q2 * r2 := by
  have h1 : p1 * q1 ≤ p2 * q2 := mul_le_mul hp hq hq0 (hp0.trans hp)
  have h2 : (p1 * q1) * r1 ≤ (p2 * q2) * r2 :=
    mul_le_mul h1 hr hr0 (mul_nonneg (hp0.trans hp) (hq0.trans hq))
  calc 4 * p1 * q1 * r1 = 4 * ((p1 * q1) * r1) := by ring
    _ ≤ 4 * ((p2 * q2) * r2) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 4 * p2 * q2 * r2 := by ring

/-- (SVFAR2-7) mneg の単調性：mneg = 4·Omh·(Rvprof/Wvlo)·Whi·(1−Whi²)²/r³ は
    Omh・Rvprof について単調非減少、Wvlo について単調非増加
    （Whi・(1−Whi²)²・r は固定）。Rvprof・OmhiEff の改善と Wvlo の改善が
    mneg の改善に伝わる核。添字 1 が改善後（2パス）、添字 2 が改善前
    （1パス）で、Wvlo は改善で増えるため Wvlo2 ≤ Wvlo1 と置く。 -/
theorem mneg_le_of_bounds_le {Omh1 Omh2 Rv1 Rv2 Wvlo1 Wvlo2 Whi om1w r : ℝ}
    (hOmh0 : 0 ≤ Omh1) (hOmh : Omh1 ≤ Omh2)
    (hRv0 : 0 ≤ Rv1) (hRv : Rv1 ≤ Rv2)
    (hWvlo0 : 0 < Wvlo2) (hWvlo : Wvlo2 ≤ Wvlo1)
    (hWhi : 0 ≤ Whi) (hr : 0 < r) :
    4 * Omh1 * (Rv1 / Wvlo1) * Whi * om1w ^ 2 / r ^ 3
      ≤ 4 * Omh2 * (Rv2 / Wvlo2) * Whi * om1w ^ 2 / r ^ 3 := by
  have hdiv : Rv1 / Wvlo1 ≤ Rv2 / Wvlo2 :=
    div_le_div₀ (hRv0.trans hRv) hRv hWvlo0 hWvlo
  have hOmh2 : (0:ℝ) ≤ 4 * Omh2 := by
    have : (0:ℝ) ≤ Omh2 := hOmh0.trans hOmh
    positivity
  have hnum : 4 * Omh1 * (Rv1 / Wvlo1) * Whi * om1w ^ 2
      ≤ 4 * Omh2 * (Rv2 / Wvlo2) * Whi * om1w ^ 2 := by
    have step1 : 4 * Omh1 ≤ 4 * Omh2 :=
      mul_le_mul_of_nonneg_left hOmh (by norm_num)
    have step2 : (4 * Omh1) * (Rv1 / Wvlo1) ≤ (4 * Omh2) * (Rv2 / Wvlo2) :=
      mul_le_mul step1 hdiv
        (div_nonneg hRv0 (hWvlo0.trans_le hWvlo).le) hOmh2
    have step3 : ((4 * Omh1) * (Rv1 / Wvlo1)) * Whi
        ≤ ((4 * Omh2) * (Rv2 / Wvlo2)) * Whi :=
      mul_le_mul_of_nonneg_right step2 hWhi
    have step4 : (((4 * Omh1) * (Rv1 / Wvlo1)) * Whi) * om1w ^ 2
        ≤ (((4 * Omh2) * (Rv2 / Wvlo2)) * Whi) * om1w ^ 2 :=
      mul_le_mul_of_nonneg_right step3 (sq_nonneg om1w)
    calc 4 * Omh1 * (Rv1 / Wvlo1) * Whi * om1w ^ 2
        = (((4 * Omh1) * (Rv1 / Wvlo1)) * Whi) * om1w ^ 2 := by ring
      _ ≤ (((4 * Omh2) * (Rv2 / Wvlo2)) * Whi) * om1w ^ 2 := step4
      _ = 4 * Omh2 * (Rv2 / Wvlo2) * Whi * om1w ^ 2 := by ring
  exact (div_le_div_iff_of_pos_right (pow_pos hr 3)).mpr hnum

end CFT.R2SvFar2
