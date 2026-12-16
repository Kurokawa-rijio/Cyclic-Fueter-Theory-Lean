import CFT.Spherical.R2SvFar6b4a

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4a3
  :
  Φ ≥ 0 の認定——輸送ソース S₃ ≤ 0 は偽なので、修正子つきの比較を試す。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、S_v ≥ 0 の自己完結照合（b@0.83）の
  Omlo 側の残り。6b4（11回）で F7 不動点（+0.0590）と NegInt = 0
  の組み合わせで b@0.83 は SV +0.0092 と通ることが確認済みで、
  Φ ≥ 0 だけが残る段。Φ の三対表示で T1+T3 ≤ 0・T2+T6 ≥ 0 は
  G₃ ≤ 0・G₆ ≤ 0 と同値。G_k の輸送は G_k,u = (Ou/Ω)·G_k + S_k
  だが S₃ ≤ 0 は偽（格子で最大 +0.2336、[0,0.83]² の 20%）。
  修正子 D ≥ 0（首 u = 0 で消える）を足して H = G₃ + D と置くと
  H_u = (Ou/Ω)·H + [S₃ + (D_u − (Ou/Ω)·D)] となり、
  補正項が S₃ の正の部分を打ち消せれば比較が閉じる。

  診断（`検証スクリプト`・`検証スクリプト`、B1 数値解 検証記録
  との対照。npz 値は診断のみ）:
  - 冪型修正子族 D = α·W^p·Ω^a·(1−W²)^b·r^c（p ≥ 1 で首で消える）
    を格子上で全探索（p ∈ {1,2,3}、a ∈ {1,2,3,4}、b ∈ {0,…,4}、
    c ∈ {0,1,2}、α は 0〜60 を走査）。最良は (p,a,b,c) = (1,1,3,0)
    で max(S₃ + αC₀) = +0.0942（α = 0.95、遠角 (0.83,0.83)）。
    S₃ 自体の最大 +0.2336 からは下がるが 0 には届かない。
  - 失敗の機構：遠角では S₃ = +0.2247 に対し補正は C₀ = −0.1374
    と小さく、α ≈ 1.64 が要るが、同じ v = 0.83 での首で
    C₀ ≈ +0.51〜0.71 に対し |S₃| ≈ 0.52 しかなく α ≲ 1.0 で
    頭打ちになる。首の汚染と遠角の補正不足の綱引きで、
    v-因子では分離できない（両方とも v = 0.83）。
  - (−rv) 因子つき族 D = α·W^p·(−rv)^q·Ω^a·(1−W²)^b·r^c は
    無利得（最適 α = 0）。二項修正子の LP（scipy HiGHS）でも
    最良 +0.0905（P1140 + P2131）までで、やはり 0 に届かない。
  - すなわちこの族での修正子つき比較は通らない（診断的否決）。
    残る手は別の量の輸送（新葉 6b4a3d）か区分修正子（新葉 6b4a3e）。

  本モジュールはこの解析の代数核——三つの代表修正子（最良単独
  (1,1,3,0)、LP 対の二項 (1,1,4,0)・(2,1,3,1)）について、
  連鎖律の値 D_u に対する補正恒等式 D_u − (Ou/Ω)·D = D·[括弧]、
  首での消滅、括弧の非正性の閾値（W² ≥ 1/7、W ≥ 1/3、W ≥ 1/2）、
  補正項の非正性——を形式化する。比較原理そのもの（u 方向の
  ODE 比較）は解析の段として残る。
  検証：sympy による三恒等式の照合（検証スクリプト、
  全チェック True）。フロートは表示と診断のみ。
-/

namespace CFT.R2SvFar6b4a3

/-- (SVFAR6B4A3-0) 修正子 A：D = W·Ω·(1−W²)³ の補正恒等式。
    最良の単独修正子（格子で max(S₃+αC₀) = +0.0942、α = 0.95）。 -/
theorem modifier_du_A {W Om Wu Ou : ℝ} (hW : W ≠ 0) (hOm : Om ≠ 0)
    (h1 : 1 - W ^ 2 ≠ 0) :
    (Wu * Om * (1 - W ^ 2) ^ 3 + W * Ou * (1 - W ^ 2) ^ 3
      + W * Om * (3 * (1 - W ^ 2) ^ 2 * (-2 * W * Wu)))
      - (Ou / Om) * (W * Om * (1 - W ^ 2) ^ 3)
      = (W * Om * (1 - W ^ 2) ^ 3) * (Wu / W - 6 * W * Wu / (1 - W ^ 2)) := by
  field_simp
  ring

/-- (SVFAR6B4A3-1) 修正子 A は首（W = 0）で消える。 -/
theorem modifier_neck_A {W Om : ℝ} (hW : W = 0) :
    W * Om * (1 - W ^ 2) ^ 3 = 0 := by
  simp [hW]

/-- (SVFAR6B4A3-2) 修正子 A の括弧は W² ≥ 1/7 なら非正。
    括弧 = (Wu/W)·(1 − 6W²/(1−W²))。 -/
theorem modifier_bracket_nonpos_A {W Wu : ℝ} (hW : 0 < W) (hWu : 0 ≤ Wu)
    (h1 : 0 < 1 - W ^ 2) (hW2 : (1 : ℝ) / 7 ≤ W ^ 2) :
    Wu / W - 6 * W * Wu / (1 - W ^ 2) ≤ 0 := by
  have hfac : Wu / W - 6 * W * Wu / (1 - W ^ 2)
      = (Wu / W) * (1 - 6 * W ^ 2 / (1 - W ^ 2)) := by
    field_simp
    ring
  rw [hfac]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact div_nonneg hWu (le_of_lt hW)
  · have hge : (1 : ℝ) ≤ 6 * W ^ 2 / (1 - W ^ 2) := by
      rw [le_div_iff₀ h1]
      nlinarith [hW2]
    linarith

/-- (SVFAR6B4A3-3) 修正子 A の補正項 D·[括弧] は W² ≥ 1/7 なら非正。 -/
theorem modifier_corr_nonpos_A {W Om Wu : ℝ} (hW : 0 < W) (hW1 : W ≤ 1)
    (hOm : 0 ≤ Om) (hWu : 0 ≤ Wu) (h1 : 0 < 1 - W ^ 2)
    (hW2 : (1 : ℝ) / 7 ≤ W ^ 2) :
    (W * Om * (1 - W ^ 2) ^ 3) * (Wu / W - 6 * W * Wu / (1 - W ^ 2)) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos
  · apply mul_nonneg
    · apply mul_nonneg (le_of_lt hW) hOm
    · exact pow_nonneg (le_of_lt h1) 3
  · exact modifier_bracket_nonpos_A hW hWu h1 hW2

/-- (SVFAR6B4A3-4) 修正子 B：D = W·Ω·(1−W²)⁴ の補正恒等式。
    LP 対の一項（P1140）。 -/
theorem modifier_du_B {W Om Wu Ou : ℝ} (hW : W ≠ 0) (hOm : Om ≠ 0)
    (h1 : 1 - W ^ 2 ≠ 0) :
    (Wu * Om * (1 - W ^ 2) ^ 4 + W * Ou * (1 - W ^ 2) ^ 4
      + W * Om * (4 * (1 - W ^ 2) ^ 3 * (-2 * W * Wu)))
      - (Ou / Om) * (W * Om * (1 - W ^ 2) ^ 4)
      = (W * Om * (1 - W ^ 2) ^ 4) * (Wu / W - 8 * W * Wu / (1 - W ^ 2)) := by
  field_simp
  ring

/-- (SVFAR6B4A3-5) 修正子 B は首（W = 0）で消える。 -/
theorem modifier_neck_B {W Om : ℝ} (hW : W = 0) :
    W * Om * (1 - W ^ 2) ^ 4 = 0 := by
  simp [hW]

/-- (SVFAR6B4A3-6) 修正子 B の括弧は W ≥ 1/3 なら非正。
    括弧 = (Wu/W)·(1 − 8W²/(1−W²))。 -/
theorem modifier_bracket_nonpos_B {W Wu : ℝ} (hW : 0 < W) (hWu : 0 ≤ Wu)
    (h1 : 0 < 1 - W ^ 2) (hW3 : (1 : ℝ) / 3 ≤ W) :
    Wu / W - 8 * W * Wu / (1 - W ^ 2) ≤ 0 := by
  have hfac : Wu / W - 8 * W * Wu / (1 - W ^ 2)
      = (Wu / W) * (1 - 8 * W ^ 2 / (1 - W ^ 2)) := by
    field_simp
    ring
  rw [hfac]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact div_nonneg hWu (le_of_lt hW)
  · have hge : (1 : ℝ) ≤ 8 * W ^ 2 / (1 - W ^ 2) := by
      rw [le_div_iff₀ h1]
      nlinarith [hW3, hW]
    linarith

/-- (SVFAR6B4A3-7) 修正子 B の補正項 D·[括弧] は W ≥ 1/3 なら非正。 -/
theorem modifier_corr_nonpos_B {W Om Wu : ℝ} (hW : 0 < W) (hW1 : W ≤ 1)
    (hOm : 0 ≤ Om) (hWu : 0 ≤ Wu) (h1 : 0 < 1 - W ^ 2)
    (hW3 : (1 : ℝ) / 3 ≤ W) :
    (W * Om * (1 - W ^ 2) ^ 4) * (Wu / W - 8 * W * Wu / (1 - W ^ 2)) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos
  · apply mul_nonneg
    · apply mul_nonneg (le_of_lt hW) hOm
    · exact pow_nonneg (le_of_lt h1) 4
  · exact modifier_bracket_nonpos_B hW hWu h1 hW3

/-- (SVFAR6B4A3-8) 修正子 C：D = W²·Ω·(1−W²)³·r の補正恒等式。
    LP 対の一項（P2131）。ru/r 項がさらに負に寄与する。 -/
theorem modifier_du_C {W Om r Wu Ou ru : ℝ} (hW : W ≠ 0) (hOm : Om ≠ 0)
    (h1 : 1 - W ^ 2 ≠ 0) (hr : r ≠ 0) :
    (2 * W * Wu * Om * (1 - W ^ 2) ^ 3 * r
      + W ^ 2 * Ou * (1 - W ^ 2) ^ 3 * r
      + W ^ 2 * Om * (3 * (1 - W ^ 2) ^ 2 * (-2 * W * Wu)) * r
      + W ^ 2 * Om * (1 - W ^ 2) ^ 3 * ru)
      - (Ou / Om) * (W ^ 2 * Om * (1 - W ^ 2) ^ 3 * r)
      = (W ^ 2 * Om * (1 - W ^ 2) ^ 3 * r)
        * (2 * Wu / W - 6 * W * Wu / (1 - W ^ 2) + ru / r) := by
  field_simp
  ring

/-- (SVFAR6B4A3-9) 修正子 C は首（W = 0）で消える。 -/
theorem modifier_neck_C {W Om r : ℝ} (hW : W = 0) :
    W ^ 2 * Om * (1 - W ^ 2) ^ 3 * r = 0 := by
  simp [hW]

/-- (SVFAR6B4A3-10) 修正子 C の括弧は W ≥ 1/2（かつ ru ≤ 0）なら非正。
    括弧 = (Wu/W)·(2 − 6W²/(1−W²)) + ru/r。 -/
theorem modifier_bracket_nonpos_C {W r Wu ru : ℝ} (hW : 0 < W)
    (hWu : 0 ≤ Wu) (hr : 0 < r) (hru : ru ≤ 0) (h1 : 0 < 1 - W ^ 2)
    (hW2 : (1 : ℝ) / 2 ≤ W) :
    2 * Wu / W - 6 * W * Wu / (1 - W ^ 2) + ru / r ≤ 0 := by
  have hfac : 2 * Wu / W - 6 * W * Wu / (1 - W ^ 2)
      = (Wu / W) * (2 - 6 * W ^ 2 / (1 - W ^ 2)) := by
    field_simp
    ring
  have hfirst : 2 * Wu / W - 6 * W * Wu / (1 - W ^ 2) ≤ 0 := by
    rw [hfac]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact div_nonneg hWu (le_of_lt hW)
    · have hge : (2 : ℝ) ≤ 6 * W ^ 2 / (1 - W ^ 2) := by
        rw [le_div_iff₀ h1]
        nlinarith [hW2, hW]
      linarith
  have hsecond : ru / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hru (le_of_lt hr)
  linarith

/-- (SVFAR6B4A3-11) 修正子 C の補正項 D·[括弧] は W ≥ 1/2（かつ ru ≤ 0）
    なら非正。 -/
theorem modifier_corr_nonpos_C {W Om r Wu ru : ℝ} (hW : 0 < W) (hW1 : W ≤ 1)
    (hOm : 0 ≤ Om) (hr : 0 < r) (hWu : 0 ≤ Wu) (hru : ru ≤ 0)
    (h1 : 0 < 1 - W ^ 2) (hW2 : (1 : ℝ) / 2 ≤ W) :
    (W ^ 2 * Om * (1 - W ^ 2) ^ 3 * r)
      * (2 * Wu / W - 6 * W * Wu / (1 - W ^ 2) + ru / r) ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (pow_nonneg (le_of_lt hW) 2) hOm
      · exact pow_nonneg (le_of_lt h1) 3
    · exact le_of_lt hr
  · exact modifier_bracket_nonpos_C hW hWu hr hru h1 hW2

end CFT.R2SvFar6b4a3
