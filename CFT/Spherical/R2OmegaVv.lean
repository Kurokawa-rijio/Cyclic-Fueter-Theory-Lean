import CFT.Spherical.R2WuvMono

/-
  命題帳 R2（地平線の分類の対応仮説）第20段:
  R2-L18-leaf-B1-step-7c —— Ω_vv ≤ Ω_v²/Ω の証明構造（続き）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびの実際の解の内部で、ブートストラップ範囲
  [0,0.65]²（および [0,0.68]²〜[0,0.72]²）での W ∈ [0,1] の証明
  （B1-step）の話。W_uv の v 単調性 ∂_v W_uv ≤ 0 の綱引きの十分条件
  A ≥ B + C（`R2WuvMono`）のうち、A = |Ω_v|/Ω の v 単調性
  A_v ≥ 0 ⟺ Ω_vv ≤ Ω_v²/Ω ⟺ (log Ω)_vv ≤ 0 がこの葉である。

  独立な導出との関係:
  `CFT.Spherical.R2LogOmConcavity` が Φ = (q_u)_v（q = Ω_v/Ω、
  q_u = L）の6項分解 T1〜T6 と各項の符号補題・条件付き組立て基準
  `qv_nonpos_of_phi_le` を形式化した。このモジュールは同翼の残る葉
  (i)「表現式そのものの Lean 化（q の HasDerivAt 連鎖）」を、
  A = -q の側から形式化する：首の閉形式、A_u = -L の微分連鎖、
  A_v の積分表示、Volterra 形、Ω_uvv の分解の微分形、L_v の分解の
  微分形。Φ の符号補題は重複するためここには置かない。

  数値・代数（検証記録、
  `検証スクリプト`、`検証スクリプト`、全 PASS）:
  - A_u = -L、A_v の表示、Ω_uvv = H + (Ω_u/Ω)Ω_vv、L_v の6項分解、
    Volterra 形の照合は格子上で 1e-05 級で一致（診断）。
  - 首の閉形式：Ω_vv(0,v) = sech²w(2tanh²w - sech²w)、
    A_v(0,v) = sech²(v/√2)（sympy で差 0、格子で 4e-06）。
  - **符号構造の決定**：H > 0、L_v > 0、Ω_uvv > 0 が [0,0.65]² 全体で
    成り立つ（H ∈ [0.06, 2.42]、L_v ∈ [0.02, 1.29]）。よって
    「H ≤ 0 ⟹ Ω_vv ≤ 0」の符号路線は不成立と確定。Ω_vv は角の近傍で
    正になる（G = Ω_vv(0,·) + ∫H の最大 +0.36）。
  - 7c は定量問題：A_v(u,v) = sech²w - ∫₀^u L_v ds で、予算 sech²w
    に対しコスト ∫₀^u L_v ds ≤ 0.4082（[0,0.65]² での最大）。
    利用率 U(a) = max_v ∫₀^a Φ/sech² は a=0.65 で 0.491、0.68 で 0.524、
    0.72 で 0.566、0.75 で 0.596、0.8 で 0.644（最悪点は角 v=a）。
    余裕は約 2 倍ある。
  - 項別予算（∫₀^0.65 T_i ds、v ごとの最大）：T6 が +0.3885 で支配的
    （94%）、T4 が +0.0573、他は ≤ 0.0022。項ごとの最大の和は
    0.4479 で真値 0.4082 に対し 10% しか緩くない——項別区間評価
    （7c-iv）で通る見込みが高い。
  - Φ 分解との独立照合：max|Φ - L_v| = 6.4e-05、
    max|Φ - (T1+..+T6)| = 8.3e-05、r_uvv の整理形は 3.0e-05。
    ペアリング T2+T6 と自前の term4 = 2·T6 + Ω_v/r² は機械精度で一致。
  - 新しい符号の診断：Rvv ≤ 0、Ruvv ≤ 0、E > 0（E ∈ [0.531, 0.9999]）、
    Ev ≤ 0、E/r⁴ ∈ [1.0001, 1.5450]（帽子では E/r⁴ = sec⁴θ、θ=0 で 1）。

  細分（[ATOM] で止まらない——第19段の 7a〜7f の続き）:
  - 7c-i（L_v の分解と符号構造）——済（この回：L_v > 0、主項は
    -Ω_v·E/r⁴ と -Ω·E_v/r⁴、Rvv ≤ 0・Ruvv ≤ 0 の符号）。
  - 7c-ii（H > 0 の構造）——済（この回：符号による Ω_vv ≤ 0 の路線は
    不成立と確定。Ω_vv の正値化は角の近傍）。
  - 7c-iii（Volterra 形と A_v の積分表示）——済（この回：Lean 化）。
  - 7c-iv（∫₀^u L_v ds の上界、項別プロファイルによる区間評価）——次葉
    （OPEN）。予算 sech²w ≈ 0.82 に対しコスト 0.408、余裕 2 倍。
    T6 の |Ω_v| プロファイルと T4 の W_v ≤ P0 が主入力。
  - 7c-v（Rvv ≤ 0・Ruvv ≤ 0 の証明）——残る（OPEN）。Volterra 形と
    符号の綱引き。
  - 7c-vi（E > 0 と E_v ≤ 0 の符号）——残る（OPEN）。W・r のプロファイルから。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2OmegaVv

/-- 首の Ω: neckOm v = 1/cosh²(v/√2) = sech²(v/√2)。 -/
noncomputable def neckOm (v : ℝ) : ℝ := 1 / (Real.cosh (v / Real.sqrt 2)) ^ 2

/-- 首の Ω_v: neckOv v = -√2 sinh(v/√2)/cosh³(v/√2)。 -/
noncomputable def neckOv (v : ℝ) : ℝ :=
  -Real.sqrt 2 * Real.sinh (v / Real.sqrt 2) / (Real.cosh (v / Real.sqrt 2)) ^ 3

/-- 首の Ω_vv: neckOvv v = (2 sinh²(v/√2) - 1)/cosh⁴(v/√2)。 -/
noncomputable def neckOvv (v : ℝ) : ℝ :=
  (2 * Real.sinh (v / Real.sqrt 2) ^ 2 - 1) / (Real.cosh (v / Real.sqrt 2)) ^ 4

/-- (1a) 首の Ω の v 微分は neckOv（`R2CapProfiles.capP_integral` と同じ流儀の
    合成：`HasDerivAt.comp` + `convert ... using 1` + `ring`）。 -/
theorem neckOm_hasDerivAt (v : ℝ) :
    HasDerivAt neckOm (neckOv v) v := by
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) v :=
    (hasDerivAt_id v).div_const _
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (t / Real.sqrt 2))
      (Real.sinh (v / Real.sqrt 2) / Real.sqrt 2) v := by
    have h := (Real.hasDerivAt_cosh (v / Real.sqrt 2)).comp v h1
    convert h using 1
    ring
  have hcosh2 : HasDerivAt (fun t : ℝ => (Real.cosh (t / Real.sqrt 2)) ^ 2)
      (2 * Real.cosh (v / Real.sqrt 2) * (Real.sinh (v / Real.sqrt 2) / Real.sqrt 2)) v := by
    have h := hcosh.pow 2
    apply h.congr_deriv
    ring
  have hne : (Real.cosh (v / Real.sqrt 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.cosh_pos _).ne'
  have hdiv := (hasDerivAt_const v (1:ℝ)).div hcosh2 hne
  simp only [neckOm, neckOv]
  apply hdiv.congr_deriv
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hsqrt2 : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcosh0 : (Real.cosh (v / Real.sqrt 2)) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  linear_combination (-(Real.sinh (v / Real.sqrt 2)
      * Real.cosh (v / Real.sqrt 2) ^ 4)) * h22

/-- (1b) 首の Ω_v の v 微分は neckOvv。値の等式は cosh² - sinh² = 1 を使う。 -/
theorem neckOv_hasDerivAt (v : ℝ) :
    HasDerivAt neckOv (neckOvv v) v := by
  have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt 2) (1 / Real.sqrt 2) v :=
    (hasDerivAt_id v).div_const _
  have hsinh : HasDerivAt (fun t : ℝ => Real.sinh (t / Real.sqrt 2))
      (Real.cosh (v / Real.sqrt 2) / Real.sqrt 2) v := by
    have h := (Real.hasDerivAt_sinh (v / Real.sqrt 2)).comp v h1
    convert h using 1
    ring
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (t / Real.sqrt 2))
      (Real.sinh (v / Real.sqrt 2) / Real.sqrt 2) v := by
    have h := (Real.hasDerivAt_cosh (v / Real.sqrt 2)).comp v h1
    convert h using 1
    ring
  have hnum : HasDerivAt (fun t : ℝ => -Real.sqrt 2 * Real.sinh (t / Real.sqrt 2))
      (-Real.sqrt 2 * (Real.cosh (v / Real.sqrt 2) / Real.sqrt 2)) v :=
    hsinh.const_mul _
  have hden : HasDerivAt (fun t : ℝ => (Real.cosh (t / Real.sqrt 2)) ^ 3)
      (3 * (Real.cosh (v / Real.sqrt 2)) ^ 2 * (Real.sinh (v / Real.sqrt 2) / Real.sqrt 2)) v := by
    have h := hcosh.pow 3
    apply h.congr_deriv
    ring
  have hne : (Real.cosh (v / Real.sqrt 2)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Real.cosh_pos _).ne'
  have hdiv := hnum.div hden hne
  simp only [neckOv, neckOvv]
  apply hdiv.congr_deriv
  have hcs : (Real.cosh (v / Real.sqrt 2)) ^ 2
      = (Real.sinh (v / Real.sqrt 2)) ^ 2 + 1 := by
    have h := Real.cosh_sq_sub_sinh_sq (v / Real.sqrt 2)
    linarith [h]
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  have hsqrt2 : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcosh0 : (Real.cosh (v / Real.sqrt 2)) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  linear_combination (3 * (Real.cosh (v / Real.sqrt 2)) ^ 6
      * (Real.sinh (v / Real.sqrt 2)) ^ 2 - (Real.cosh (v / Real.sqrt 2)) ^ 8) * h22
    + (-2 * (Real.cosh (v / Real.sqrt 2)) ^ 6) * hcs

/-- (1c) 首での A_v の値：(Ov² - Om·Ovv)/Om² = sech²(v/√2)。
    cosh² - sinh² = 1 は要らない（分子が 1/cosh⁶ に潰れる）。 -/
theorem Av_neck_eq (v : ℝ) :
    (neckOv v ^ 2 - neckOm v * neckOvv v) / neckOm v ^ 2
      = 1 / (Real.cosh (v / Real.sqrt 2)) ^ 2 := by
  simp only [neckOm, neckOv, neckOvv]
  have hc : (Real.cosh (v / Real.sqrt 2)) ≠ 0 := (Real.cosh_pos _).ne'
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  field_simp
  linear_combination (Real.sinh (v / Real.sqrt 2) ^ 2
      * Real.cosh (v / Real.sqrt 2) ^ 12) * h22

/-- (2) A = -Ω_v/Ω の u 微分は -L。ただし Ω_uv = Ω·L + Ω_u·Ω_v/Ω
   （`R2LogOmConcavity.qu_transport` が discharge する形）を仮説に取る。
    `R2WuvMono.neg_div_hasDerivAt` と同じ流儀。 -/
theorem Au_hasDerivAt {Om Ov : ℝ → ℝ} {u Ou Ouv L : ℝ}
    (hOm : HasDerivAt Om Ou u) (hOv : HasDerivAt Ov Ouv u)
    (hOm0 : Om u ≠ 0)
    (hOuv : Ouv = Om u * L + Ou * Ov u / Om u) :
    HasDerivAt (fun s => -Ov s / Om s) (-L) u := by
  have h := (hOv.neg.div hOm hOm0)
  apply h.congr_deriv
  rw [hOuv]
  field_simp
  ring

/-- (3) A_v の積分表示：A_v(u,v) = A_v(0,v) + ∫₀^u (-L_v)。
    A_v の u 微分が -L_v であることを仮説に取る（FTC は
    `intervalIntegral.integral_eq_sub_of_hasDerivAt`、#17 の教訓どおり
    `integral_deriv_eq_sub` は使わない）。 -/
theorem Av_integral_rep {Av Lv : ℝ → ℝ → ℝ} {u v : ℝ}
    (hAv : ∀ s ∈ Set.uIcc (0:ℝ) u, HasDerivAt (fun t => Av t v) (-Lv s v) s)
    (hint : IntervalIntegrable (fun s => -Lv s v) MeasureTheory.volume (0:ℝ) u) :
    Av u v = Av 0 v + ∫ s in (0:ℝ)..u, (-Lv s v) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hAv hint
  linarith [hFTC]

/-- (4) 組立て基準：∫₀^u L_v ds ≤ sech²(v/√2) なら A_v(u,v) ≥ 0。
    `R2LogOmConcavity.qv_nonpos_of_phi_le` の A_v 版（予算が u·B ではなく
    首の厳密値 sech² の形）。 -/
theorem Av_nonneg_of_int_Lv_le {Av Lv : ℝ → ℝ → ℝ} {u v : ℝ}
    (hrep : Av u v = Av 0 v + ∫ s in (0:ℝ)..u, (-Lv s v))
    (hneck : Av 0 v = 1 / (Real.cosh (v / Real.sqrt 2)) ^ 2)
    (hdom : (∫ s in (0:ℝ)..u, Lv s v) ≤ 1 / (Real.cosh (v / Real.sqrt 2)) ^ 2) :
    0 ≤ Av u v := by
  have hneg : (∫ s in (0:ℝ)..u, (-Lv s v)) = -(∫ s in (0:ℝ)..u, Lv s v) :=
    intervalIntegral.integral_neg
  rw [hrep, hneck, hneg]
  linarith [hdom]

/-- (5) 橋：Ω_vv ≤ Ω_v²/Ω ⟺ A_v = (-Ω_vv·Ω + Ω_v²)/Ω² ≥ 0。
    順方向は `R2WuvMono.ratio_mono_condition` と同じ内容。 -/
theorem Ovv_le_iff_Av_nonneg {Om Ov Ovv : ℝ} (hOm : 0 < Om) :
    Ovv ≤ Ov ^ 2 / Om ↔ 0 ≤ (-Ovv * Om + Ov ^ 2) / Om ^ 2 := by
  have hOm2 : (0:ℝ) < Om ^ 2 := pow_pos hOm 2
  constructor
  · intro h
    apply div_nonneg _ (sq_nonneg Om)
    rw [le_div_iff₀ hOm] at h
    linarith [h]
  · intro h
    rw [le_div_iff₀ hOm]
    have h2 : (0:ℝ) ≤ -Ovv * Om + Ov ^ 2 := by
      by_contra hc
      push_neg at hc
      have hneg : (-Ovv * Om + Ov ^ 2) / Om ^ 2 < 0 :=
        div_neg_of_neg_of_pos hc hOm2
      linarith [h]
    linarith [h2]

/-- (6) Ω_vv の Volterra 形：Ω_vv(u,v) = Ω_vv(0,v) + ∫₀^u (H + k·Ω_vv)。
    H と k は (7) の分解のもの。微分表示は仮説に取る。 -/
theorem Ovv_volterra_rep {Ovv H k : ℝ → ℝ} {u : ℝ}
    (hOvv : ∀ s ∈ Set.uIcc (0:ℝ) u,
      HasDerivAt (fun t => Ovv t) (H s + k s * Ovv s) s)
    (hint : IntervalIntegrable (fun s => H s + k s * Ovv s)
      MeasureTheory.volume (0:ℝ) u) :
    Ovv u = Ovv 0 + ∫ s in (0:ℝ)..u, (H s + k s * Ovv s) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hOvv hint
  linarith [hFTC]

/-- (7) Ω_uvv の分解の微分形：Ω_uv = Ω·L + Ω_u·Ω_v/Ω を v で微分すると
    H + (Ω_u/Ω)·Ω_vv、H = Ω_v·L + Ω·L_v + Ω_uv·Ω_v/Ω - Ω_u·Ω_v²/Ω²。
    `R2WuvMono.wuv_deriv` と同じ流儀（積・商の HasDerivAt 連鎖）。
    ここで Omv は Ω の v 微分値そのものとして取る（リンク仮説は要らない）。 -/
theorem Ouvv_decomp_hasDerivAt {Om Omu Omv L : ℝ → ℝ} {v Ouv Ovv Lv : ℝ}
    (hOm : HasDerivAt Om (Omv v) v) (hOmu : HasDerivAt Omu Ouv v)
    (hOmv : HasDerivAt Omv Ovv v) (hL : HasDerivAt L Lv v)
    (hOm0 : Om v ≠ 0) :
    HasDerivAt (fun t => Om t * L t + Omu t * Omv t / Om t)
      (Omv v * L v + Om v * Lv + Ouv * Omv v / Om v
        - Omu v * Omv v ^ 2 / Om v ^ 2 + Omu v / Om v * Ovv) v := by
  have h1 := hOm.mul hL
  have h2 := (hOmu.mul hOmv).div hOm hOm0
  have h := h1.add h2
  apply h.congr_deriv
  field_simp
  ring

/-- (8) L_v の分解の微分形：L = 2·r_u·r_v/r² - Ω·E/r⁴（E = 2(1-W²)² - r²）
    を v で微分すると6項分解。r_vv を含む形（自前の分解、sympy で差 0）。
    Φ 分解（r_uvv の整理形を使う形）とは独立の導出で、
    格子上で max|Φ - L_v| = 6.4e-05 と一致する。 -/
theorem Lv_decomp_hasDerivAt {r ru rv Om W : ℝ → ℝ} {v ruv rvv Omv Wv : ℝ}
    (hr : HasDerivAt r (rv v) v) (hru : HasDerivAt ru ruv v)
    (hrv : HasDerivAt rv rvv v) (hOm : HasDerivAt Om Omv v)
    (hW : HasDerivAt W Wv v) (hr0 : r v ≠ 0) :
    HasDerivAt (fun t => 2 * (ru t * rv t) / r t ^ 2
        - Om t * (2 * (1 - W t ^ 2) ^ 2 - r t ^ 2) / r t ^ 4)
      (2 * ruv * rv v / r v ^ 2 + 2 * ru v * rvv / r v ^ 2
        - 4 * ru v * rv v ^ 2 / r v ^ 3
        - Omv * (2 * (1 - W v ^ 2) ^ 2 - r v ^ 2) / r v ^ 4
        - Om v * (-8 * W v * (1 - W v ^ 2) * Wv - 2 * r v * rv v) / r v ^ 4
        + 4 * Om v * (2 * (1 - W v ^ 2) ^ 2 - r v ^ 2) * rv v / r v ^ 5) v := by
  have hW2 : HasDerivAt (fun t => W t ^ 2) (2 * W v * Wv) v := by
    have h := hW.pow 2
    apply h.congr_deriv
    ring
  have h1mW2 : HasDerivAt (fun t => 1 - W t ^ 2) (-(2 * W v * Wv)) v := by
    have h := (hasDerivAt_const v (1:ℝ)).sub hW2
    apply h.congr_deriv
    ring
  have hq : HasDerivAt (fun t => (1 - W t ^ 2) ^ 2)
      (2 * (1 - W v ^ 2) * (-(2 * W v * Wv))) v := by
    have h := h1mW2.pow 2
    apply h.congr_deriv
    ring
  have hr2 : HasDerivAt (fun t => r t ^ 2) (2 * r v * rv v) v := by
    have h := hr.pow 2
    apply h.congr_deriv
    ring
  have hE : HasDerivAt (fun t => 2 * (1 - W t ^ 2) ^ 2 - r t ^ 2)
      (-8 * W v * (1 - W v ^ 2) * Wv - 2 * r v * rv v) v := by
    have h := (hq.const_mul 2).sub hr2
    apply h.congr_deriv
    ring
  have hN1 : HasDerivAt (fun t => 2 * (ru t * rv t))
      (2 * (ruv * rv v + ru v * rvv)) v := by
    have h := (hru.mul hrv).const_mul 2
    apply h.congr_deriv
    ring
  have ht1 := hN1.div hr2 (pow_ne_zero 2 hr0)
  have hr4 : HasDerivAt (fun t => r t ^ 4) (4 * r v ^ 3 * rv v) v := by
    have h := hr.pow 4
    apply h.congr_deriv
    ring
  have hN2 : HasDerivAt (fun t => Om t * (2 * (1 - W t ^ 2) ^ 2 - r t ^ 2))
      (Omv * (2 * (1 - W v ^ 2) ^ 2 - r v ^ 2)
        + Om v * (-8 * W v * (1 - W v ^ 2) * Wv - 2 * r v * rv v)) v :=
    hOm.mul hE
  have ht2 := hN2.div hr4 (pow_ne_zero 4 hr0)
  have hsub := ht1.sub ht2
  apply hsub.congr_deriv
  field_simp
  ring

end CFT.R2OmegaVv
