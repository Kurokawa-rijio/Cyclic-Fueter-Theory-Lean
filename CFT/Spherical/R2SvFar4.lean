import CFT.Spherical.R2SvFar2

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-4 :
  S_v ≥ 0 の自己完結照合の遠角 FAIL の解消、第四段——WhiA・WvprofA の鋭い化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR-2（`R2SvFar2`、F の二段パス化）で S_v の
  自己完結は [0,0.79]² まで伸びたが、b@0.80 は SV −0.0598 で僅差 FAIL
  （最悪セル (47,105)、(3Whi²−1) = 0.198 が支配的で、WhiA 0.6319 は真値
  約 0.59 に対し (3W²−1) で約 4〜6 倍ゆるい）。本モジュールはその解消——
  WhiA の二つの鋭い化——の代数・解析核を形式化する。
  (D) v 積分形：W(s,t) = sin(s/√2) + ∫₀^t W_v(s,τ) dτ で、行 W_v プロファイル
  （バンドごとの W_v 上界）の累積和で上から抑える。W_vv ≤ 0（MONO）のもとで
  W_v は t について非増加だが、(D) は単調性を仮定せずバンド上界の
  累積だけを使う（W_v ≥ 0 はブートストラップの符号の鎖による）。
  (ii) 行 max 形：WvprofA = sup_t W_v を行別 W_v プロファイルの行方向
  max で置き換える（各行の Wvprof はそのバンドでの W_v 上界として既に
  検証側の照合・検証側の照合 で使われているので、max は全 t での W_v 上界）。
  WhiA は有効な W 上界の min なので、min を取る二つの形はどちらも有効で、
  改善するだけである。

  区間演算の結果（`検証スクリプト`、v15 定数、50 桁、回帰確認済み：
  SVFAR_F4=0 で b@0.80 の SV −0.0598283 と v16 と完全一致）:
  - b@0.80: SV −0.0598 → **+0.6515（PASS）**、最悪セルは遠角 (47,105)
    から原点隣接セル (0,1) へ移動。遠角セル (47,105) 自体の余裕は
    −0.0598 → +0.6917。内訳：WhiA 0.6319 → 0.6139（(D) 値）、
    (3Whi²−1) 0.198 → 0.131、X 罰則 1.417 → 0.932、n1 0.499 → 0.341、
    lhs_pos 2.166 → 2.287、mneg 0.311 → 0.322（診断 `検証スクリプト`）。
  - b@0.81 も PASS（pass2 −0.5604 → pass3 **+0.2258**）。
    b@0.815 は −0.0301、b@0.82 は −0.2536 で僅差〜中程度の FAIL。
    'b' 梯子は 0.81 で止まる。
  - 無条件範囲（'a'）：a@0.795 は SV pass2 +0.0931 → pass3 +0.6465 で
    PASS。[0,0.795]² で 7c・単調性・S_v ≥ 0 はすべて無条件
    （'a' 定数の到達 0.795 が限界）。
  - 7c の無条件化（'c'）：c@0.82 の PHI は pass2 +0.0824 → pass3
    +0.0841 で PASS。[0,0.82]² で 7c が無条件化（'c' ループ）。
    （最終の梯子表は 検証記録 §2 参照。）
  積分そのもの（区間の上側和・行の再計算）は区間演算の側に残す
  （`R2SvFarBounds`・`R2SvFar2` と同じ流儀）。行 W_v プロファイル自体の
  有効性（F・G からの導出）は照合コードの側の仮定であり、本モジュールでは
  バンド上界を仮説に取る核までとする。

  検証：50 桁区間演算。フロートは表示のみ。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SvFar4

/-- (SVFAR4-0) (ii) の核：各 t ∈ [0,a] についてある行 j < NV の
    W_v 上界 B j が W_v(t) を抑えるなら、ある一つの行 j₀ < NV の
    上界がすべての t を抑える（行方向 max の存在形）。 -/
theorem row_max_bound {Wv : ℝ → ℝ} {B : ℕ → ℝ} {a : ℝ} {NV : ℕ}
    (hNV : 0 < NV)
    (h : ∀ t ∈ Set.Icc (0:ℝ) a, ∃ j, j < NV ∧ Wv t ≤ B j) :
    ∃ j₀, j₀ < NV ∧ ∀ t ∈ Set.Icc (0:ℝ) a, Wv t ≤ B j₀ := by
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range NV) B
    ⟨0, Finset.mem_range.mpr hNV⟩
  refine ⟨j₀, Finset.mem_range.mp hj₀, fun t ht => ?_⟩
  obtain ⟨j, hj, hle⟩ := h t ht
  exact hle.trans (hmax j (Finset.mem_range.mpr hj))

/-- (SVFAR4-1) (ii) の組立て：二つの sup_t W_v 上界の min も上界。
    照合では A = 旧 WvprofA、B = 行 max。 -/
theorem WvprofA_le_of_rowmax {Wv : ℝ → ℝ} {A Bmax : ℝ}
    (hA : ∀ t ∈ Set.Icc (0:ℝ) 1, Wv t ≤ A)
    (hB : ∀ t ∈ Set.Icc (0:ℝ) 1, Wv t ≤ Bmax) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, Wv t ≤ min A Bmax := by
  intro t ht
  exact le_min (hA t ht) (hB t ht)

/-- (SVFAR4-2a) バンドごとの可積分性から前半区間 [0, J·hv] での
    可積分性。`integral_le_band_sum` の分割に使う。 -/
theorem integrable_prefix {w : ℝ → ℝ} {hv : ℝ}
    (hw : ∀ j : ℕ, IntervalIntegrable w MeasureTheory.volume
      ((j : ℝ) * hv) (((j : ℝ) + 1) * hv)) :
    ∀ J : ℕ, IntervalIntegrable w MeasureTheory.volume (0:ℝ) ((J : ℝ) * hv) := by
  intro J
  induction J with
  | zero =>
    simp
  | succ J ih =>
    have e1 : (((J + 1 : ℕ) : ℝ)) * hv = (J : ℝ) * hv + hv := by
      push_cast; ring
    rw [e1]
    exact ih.trans (by
      rw [show (J : ℝ) * hv + hv = ((J : ℝ) + 1) * hv by ring]
      exact hw J)

/-- (SVFAR4-2b) (D) の核：等幅 hv のバンド分割で、バンド j 上で
    w ≤ B j なら、∫₀^{J·hv} w ≤ Σ_{j<J} hv·B j。
    照合では w = W_v(s,·)、B j = 行 j の W_v プロファイル上界、
    hv = a/NV、t = J·hv はバンドの上端。 -/
theorem integral_le_band_sum {w : ℝ → ℝ} {B : ℕ → ℝ} {hv : ℝ}
    (hhv : 0 ≤ hv)
    (hw : ∀ j : ℕ, IntervalIntegrable w MeasureTheory.volume
      ((j : ℝ) * hv) (((j : ℝ) + 1) * hv))
    (hB : ∀ j : ℕ, ∀ t ∈ Set.Icc ((j : ℝ) * hv) (((j : ℝ) + 1) * hv),
      w t ≤ B j) :
    ∀ J : ℕ, (∫ t in (0:ℝ)..((J : ℝ) * hv), w t)
      ≤ ∑ j ∈ Finset.range J, hv * B j := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    have e1 : (((J + 1 : ℕ) : ℝ)) * hv = (J : ℝ) * hv + hv := by
      push_cast; ring
    have hJ : (J : ℝ) * hv ≤ (J : ℝ) * hv + hv := by linarith [hhv]
    have hwJ : IntervalIntegrable w MeasureTheory.volume
        ((J : ℝ) * hv) ((J : ℝ) * hv + hv) := by
      rw [show (J : ℝ) * hv + hv = ((J : ℝ) + 1) * hv by ring]
      exact hw J
    have hsplit : (∫ t in (0:ℝ)..(((J + 1 : ℕ) : ℝ) * hv), w t)
        = (∫ t in (0:ℝ)..((J : ℝ) * hv), w t)
          + ∫ t in ((J : ℝ) * hv)..((J : ℝ) * hv + hv), w t := by
      rw [e1, ← intervalIntegral.integral_add_adjacent_intervals
        (integrable_prefix hw J) hwJ]
    have hband : (∫ t in ((J : ℝ) * hv)..((J : ℝ) * hv + hv), w t)
        ≤ hv * B J := by
      have hmono : (∫ t in ((J : ℝ) * hv)..((J : ℝ) * hv + hv), w t)
          ≤ ∫ _t in ((J : ℝ) * hv)..((J : ℝ) * hv + hv), B J :=
        intervalIntegral.integral_mono_on hJ hwJ
          (continuous_const.intervalIntegrable _ _)
          (fun t ht => by
            have ht' : t ∈ Set.Icc ((J : ℝ) * hv) (((J : ℝ) + 1) * hv) := by
              rw [show ((J : ℝ) + 1) * hv = (J : ℝ) * hv + hv by ring]
              exact ht
            exact hB J t ht')
      have hconst : (∫ _t in ((J : ℝ) * hv)..((J : ℝ) * hv + hv), B J)
          = hv * B J := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          add_sub_cancel_left]
      exact hmono.trans_eq hconst
    calc (∫ t in (0:ℝ)..(((J + 1 : ℕ) : ℝ) * hv), w t)
        = (∫ t in (0:ℝ)..((J : ℝ) * hv), w t)
          + ∫ t in ((J : ℝ) * hv)..((J : ℝ) * hv + hv), w t := hsplit
      _ ≤ (∑ j ∈ Finset.range J, hv * B j) + hv * B J :=
          add_le_add ih hband
      _ = ∑ j ∈ Finset.range (J + 1), hv * B j := by
          rw [Finset.sum_range_succ]

/-- (SVFAR4-3) (D) の組立て：W(t) = W(0) + ∫₀^t W_v で、バンド上界
    B j が W_v を抑えるなら、W(t) ≤ W(0) + Σ_{j<J} hv·B j。
    照合では W(0) = sin(s/√2)、t = J·hv。 -/
theorem W_le_of_band_bounds {W Wv : ℝ → ℝ} {B : ℕ → ℝ} {hv : ℝ} {J : ℕ}
    (hhv : 0 ≤ hv)
    (hw : ∀ j : ℕ, IntervalIntegrable Wv MeasureTheory.volume
      ((j : ℝ) * hv) (((j : ℝ) + 1) * hv))
    (hB : ∀ j : ℕ, ∀ t ∈ Set.Icc ((j : ℝ) * hv) (((j : ℝ) + 1) * hv),
      Wv t ≤ B j)
    (hW : W ((J : ℝ) * hv)
      = W 0 + ∫ t in (0:ℝ)..((J : ℝ) * hv), Wv t) :
    W ((J : ℝ) * hv) ≤ W 0 + ∑ j ∈ Finset.range J, hv * B j := by
  rw [hW]
  exact add_le_add_left (integral_le_band_sum hhv hw hB J) (W 0)

/-- (SVFAR4-4) WhiA 改善が X 罰則に伝わる核：(3W²−1) は W ≥ 0 で単調。
    WhiA の改善（W₂ ≤ W₁）が (3Whi²−1)⁺ の改善になる。 -/
theorem three_sub_one_mono {W1 W2 : ℝ} (h0 : 0 ≤ W2) (h : W2 ≤ W1) :
    3 * W2 ^ 2 - 1 ≤ 3 * W1 ^ 2 - 1 := by
  have hsq : W2 ^ 2 ≤ W1 ^ 2 := pow_le_pow_left₀ h0 h 2
  linarith

/-- (SVFAR4-5) (1−W²) は W ≥ 0 で反単調：WhiA の改善で (1−Whi²) は増える
    （mpos の改善と Wvlo の改善に伝わる方向）。 -/
theorem one_sub_sq_antitone {W1 W2 : ℝ} (h0 : 0 ≤ W2) (h : W2 ≤ W1) :
    1 - W1 ^ 2 ≤ 1 - W2 ^ 2 := by
  have hsq : W2 ^ 2 ≤ W1 ^ 2 := pow_le_pow_left₀ h0 h 2
  linarith

end CFT.R2SvFar4
