import CFT.Spherical.R2SvFar4

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-5
  :
  S_v ≥ 0 の自己完結照合の遠角 FAIL の解消、第五段——G の W_v 行プロファイル化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、ブートストラップ R2-L18-leaf-B1 の 'b' 変種
  （S_v ≥ 0 を仮定して閉じる）の仮定を、区間演算の三照合（PHI・MONO・SV）
  で discharge する段。SV-FAR-4（`R2SvFar4`、WhiA の鋭い化）で S_v の
  自己完結は [0,0.81]² まで伸びたが、b@0.815 は SV −0.0301 で僅差 FAIL
  （最悪セル (47,106)）。本モジュールはその解消——G の W 上界の
  行プロファイル化——の代数・解析核を形式化する。
  G の粗い W 上界 sin(s/√2) + t·s·Wuvmax を、pass-3 で凍結した WhiA
  （行 W_v プロファイルの v 積分 (D) を含む有効な W 上界）との min に
  置き換える。W はブートストラップの符号の鎖（W_u ≥ 0、W_v ≥ 0）のもとで
  s・v について非減少なので、セル右端・バンド上端での凍結 WhiA は
  セル内のすべての (s,t) での W の有効な上界であり、min は有効で
  粗い形以下になる。行 W_v プロファイルは F・Gint だけに依存するので
  新しい G で作り直すと Wvprof・WvprofA・WhiA・Sprof・Aprof の連鎖が
  改善し、凍結表は有効な W 上界のまま残る——不動点反復である。
  第2ラウンド（pass-4 の行から _cumWv・_Wtab を作り直して pass-3・
  pass-4 を繰り返す）も同じ理由で有効な反復である。

  区間演算の結果（`検証スクリプト`、v15 定数、50 桁、回帰確認済み：
  SVFAR_F5=0 で b@0.815 の pass3 SV −0.0301351 と v17 と完全一致）:
  - b@0.815: SV −0.0301 → **+0.2537（PASS）**、最悪セル (47,106)。
  - b@0.82: SV −0.2536 → **+0.0236（PASS）**、最悪セル (47,107)。
  - b@0.825: pass4 −0.2021 だが第2ラウンド（pass-4 の行から
    _cumWv・_Wtab を作り直して pass-3・pass-4 を繰り返す不動点反復、
    `検証スクリプト`）で **+0.1064（PASS）**。
  - b@0.83: 第2ラウンド −0.1657、第3ラウンド −0.1566 と収束して FAIL。
    'b' 梯子は 0.825 で止まる（S_v の自己完結は [0,0.825]²）。
  - 無条件範囲（'a'）：a@0.795 の SV は pass3 +0.6465 → pass4
    **+0.6848** で PASS（[0,0.795]² のまま、'a' 定数の到達が限界）。
  - 7c の無条件化（'c'）：c@0.82 の PHI は pass3 +0.0841 → pass4
    **+0.1060** で PASS（[0,0.82]² のまま）。c@0.82 の SV は
    −0.3220 → −0.0340 と改善（2ラウンド未試行）。
  診断 `検証スクリプト`：Wvprof 増分の比 new/crude は全体で 0.918、
  最良バンドで 0.862（凍結 WhiA / 粗い W 上界の比は遠角で 0.69〜0.83、
  cap 2/(3√3) が縛る大 s セルを除く）。
  積分そのもの（区間の上側和・行の再計算）は区間演算の側に残す
  （`R2SvFarBounds`・`R2SvFar2`・`R2SvFar4` と同じ流儀）。行 W_v プロファイル
  自体の有効性（F・G からの導出）は照合コードの側の仮定であり、
  本モジュールでは二変数単調性による上界の輸送と min・積分の単調性を
  核までとする。

  検証：50 桁区間演算。フロートは表示のみ。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2SvFar5

/-- (SVFAR5-0) 二変数単調性による上界の輸送：W が s・v について
    非減少で、B が右端・上端 (s₁,t₁) での W の上界なら、セル内の
    すべての (s,t)（s ≤ s₁、t ≤ t₁）で W s t ≤ B。照合では
    B = 凍結 WhiA、(s₁,t₁) = (セル右端 se[k+1], バンド上端 v1)。
    W_u ≥ 0、W_v ≥ 0 はブートストラップの符号の鎖による。 -/
theorem W_le_of_mono_bound {W : ℝ → ℝ → ℝ} {B s₁ t₁ : ℝ}
    (hmono_s : ∀ t : ℝ, Monotone (fun s => W s t))
    (hmono_t : ∀ s : ℝ, Monotone (fun t => W s t))
    (hB : W s₁ t₁ ≤ B) {s t : ℝ} (hs : s ≤ s₁) (ht : t ≤ t₁) :
    W s t ≤ B :=
  (hmono_s t hs).trans ((hmono_t s₁ ht).trans hB)

/-- (SVFAR5-1) 二つの W 上界の min も W 上界。照合では粗い形
    sin + t·s·Wuvmax と凍結 WhiA の min が G の新しい W 上界。 -/
theorem Wbound_min {W : ℝ} {C₁ C₂ : ℝ} (h₁ : W ≤ C₁) (h₂ : W ≤ C₂) :
    W ≤ min C₁ C₂ :=
  le_min h₁ h₂

/-- (SVFAR5-2) G 上界の改善：0 ≤ c のとき
    min (min crude frozen * c) cap ≤ min (crude * c) cap。
    照合では crude = sin + t·s·Wuvmax、frozen = 凍結 WhiA、
    c = cos²(s/√2)、cap = 2/(3√3)。 -/
theorem g_bound_improves {crude frozen c cap : ℝ} (hc : 0 ≤ c) :
    min (min crude frozen * c) cap ≤ min (crude * c) cap := by
  apply min_le_min _ le_rfl
  exact mul_le_mul_of_nonneg_right (min_le_left crude frozen) hc

/-- (SVFAR5-3) W_v プロファイルの改善：0 ≤ F で Gnew ≤ Gold なら
    ∫₀^u F·Gnew ≤ ∫₀^u F·Gold。不動点反復で新しい行 W_v プロファイルが
    古いもの以下になる核。 -/
theorem Wvprof_le_of_G_le {F Gnew Gold : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hF : ∀ s ∈ Set.Icc (0:ℝ) u, 0 ≤ F s)
    (hG : ∀ s ∈ Set.Icc (0:ℝ) u, Gnew s ≤ Gold s)
    (hGi : IntervalIntegrable (fun s => F s * Gnew s) MeasureTheory.volume
      (0:ℝ) u)
    (hGo : IntervalIntegrable (fun s => F s * Gold s) MeasureTheory.volume
      (0:ℝ) u) :
    (∫ s in (0:ℝ)..u, F s * Gnew s)
      ≤ ∫ s in (0:ℝ)..u, F s * Gold s := by
  apply intervalIntegral.integral_mono_on hu hGi hGo
  intro s hs
  exact mul_le_mul_of_nonneg_left (hG s hs) (hF s hs)

/-- (SVFAR5-4) 有効性と改善の両立：W_v ≤ F·Gnew かつ Gnew ≤ Gold なら
    ∫₀^u W_v ≤ ∫₀^u F·Gnew ≤ ∫₀^u F·Gold。新しい G が有効な g 上界で
    あれば新しい W_v プロファイルは有効な W_v 上界で、かつ古いもの以下。 -/
theorem integral_Wv_le_of_G {Wv F Gnew Gold : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hF : ∀ s ∈ Set.Icc (0:ℝ) u, 0 ≤ F s)
    (hvalid : ∀ s ∈ Set.Icc (0:ℝ) u, Wv s ≤ F s * Gnew s)
    (hG : ∀ s ∈ Set.Icc (0:ℝ) u, Gnew s ≤ Gold s)
    (hwi : IntervalIntegrable Wv MeasureTheory.volume (0:ℝ) u)
    (hGi : IntervalIntegrable (fun s => F s * Gnew s) MeasureTheory.volume
      (0:ℝ) u)
    (hGo : IntervalIntegrable (fun s => F s * Gold s) MeasureTheory.volume
      (0:ℝ) u) :
    (∫ s in (0:ℝ)..u, Wv s)
      ≤ ∫ s in (0:ℝ)..u, F s * Gnew s
        ∧ (∫ s in (0:ℝ)..u, F s * Gnew s)
          ≤ ∫ s in (0:ℝ)..u, F s * Gold s := by
  refine ⟨?_, Wvprof_le_of_G_le hu hF hG hGi hGo⟩
  apply intervalIntegral.integral_mono_on hu hwi hGi
  intro s hs
  exact hvalid s hs

end CFT.R2SvFar5
