import CFT.Spherical.R2SvFar6b4a

/-
  命題帳 R2（地平線の分類の対応仮説）細かい残り SV-FAR-6b4a3d
  :

  Φ ≥ 0 の認定——別の量の輸送（k 族の走査と新しい組み直し）。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、S_v ≥ 0 の自己完結照合（b@0.83）の
  Omlo 側の残り。6b4（11回）で F7 不動点（+0.0590）と NegInt = 0
  の組み合わせで b@0.83 は SV +0.0092 と通ることが確認済みで、
  Φ ≥ 0 だけが残る段。（6b4a）で Φ を三対
  Φ = (T1+T3)+(T2+T6)+(T4+T5) に組み直し、T4+T5 ≥ 0 と境界の
  正値性は PROVED になったが、G₃ ≤ 0・G₆ ≤ 0 の認定は輸送ソース
  S₃ ≤ 0 が偽（格子で最大 +0.2336）のため残った。（6b4a3）
  で冪型修正子族・(−rv) 因子族・二項修正子 LP も否決された
  （最良 +0.0905）。本回は「別の量の輸送」を調べる。

  診断（`検証スクリプト`・`検証スクリプト`・`検証スクリプト`、
  B1 数値解 検証記録 との対照。npz 値は診断のみ）:
  - k 族の走査：S_k は k ∈ [0,6] のすべてで正の部分を持つ。
    最良は k = 0（最大 +0.1763、正の領域 17.1%）で、k が増えるほど
    悪化する（k = 3：+0.2336・20.3%、k = 6：+0.2967・23.0%）。
    G_k ≤ 0 が G₃ ≤ 0 を含意するのは k > 3 だが、そちらはさらに
    悪い。すなわち G_k の u-輸送はどの k でも通らない（診断的否決）。
  - 線形結合 H = G₃ + λG₆：最良は λ = 0（純粋な G₃）。G₆ を混ぜると
    単調に悪化する（λ = 1 で +0.5292）。組み合わせも否決。
  - G₃ の v-輸送（FD 診断）：G₃,v は [0,0.83]² の 46% で正
    （最大 +0.3351）。v 方向の比較も通らない（診断的否決）。
  - 境界データは全 k で良好：首・帽子で rv = 0（格子で max|rv| = 0・
    4.76e-18）のため G_k(0,v) = Ov(0,v) ≤ 0、G_k(u,0) = r·Ov(u,0)
    ≤ 0。比較の設定は正しいが、ソースが通らない。
  - 【新しい組み直し】Φ の六項を (T1+T2)+(T3+T6)+(T4+T5) と
    組み直すと、場の方程式を代入して
      T3+T6 = −Ov·[Ω(2(1−W²)²−r²) − 2r²·ru·rv]/(Ω·r⁴),
      T1+T2 = 6·rv·[Ω(3(1−W²)²−r²)/2 − r²·ru·rv]/r⁵
    と書ける。格子では bracket36 = Ω(2(1−W²)²−r²) − 2r²·ru·rv
    の最小値 +0.0666（遠角 (0.83,0.83)、6b4a4 の十分条件と同一）、
    bracket12 = Ω(3(1−W²)²−r²)/2 − r²·ru·rv の最小値 +0.0852
    （同じく遠角）で、T3+T6 ≥ 0（最小 −0.0、角で 0）・T1+T2 ≤ 0
    （範囲 [−0.0693, +1.0e-17]）が成り立つ。新しい比
    |T1+T2|/((T3+T6)+(T4+T5)) の最大は **0.0632**（遠角、
    |T1+T2| = 0.0399、分母 0.6317）で、(T3+T6) だけでも比は
    最大 0.1112——正の対が負の対を 9〜16 倍で支配する。
    すなわち Φ ≥ 0 は二つの点別代数不等式（bracket36 ≥ 0・
    bracket12 ≥ 0）と比の bound に帰着し、**輸送問題は迂回される**。
    残るのはこれらの区間認定（生成器側）で、6b4a3 の輸送ルートは
    不要になる。角では比 → 0（T1+T2 = O(uv)、T3+T6 = O(u+v)）。
  - 副産物（D7、量の段の別形）：G₃ ≤ 0 だけでも Φ ≥ 0 が従う——
    (T2+T6) ≥ −(1−W²)²·3Ω|rv|/r⁵（G₆ ≤ 3Ω|rv|）と
    (T1+T3)+(T4+T5)−penalty ≥ 0（格子で最小 +0.0000、角で 0、
    比 |T1+T3|/((T4+T5)−penalty) の最大 0.7790）。ただし G₃ ≤ 0
    自体が未認定のため、新しい組み直しが主ルート。

  本モジュールはこの解析の代数核——二つの対の恒等式と符号補題、
  S_k の閉形式と末項の非正性の閾値、G_k の境界値と G₃ への含意、
  組み直しの組立て、(T2+T6) の罰則下界——を形式化する。
  検証：sympy による恒等式の照合（`検証スクリプト` (D1)・
  `検証スクリプト` (E6a)(E6b)、全チェック PASS；格子上の恒等式の
  残差は最大 4.4e-16）。フロートは表示と診断のみ。
-/

namespace CFT.R2SvFar6b4a3d

/-- (SVFAR6B4A3D-0) 新しい対 (T3+T6) の恒等式。ruv に場の方程式を
    代入すると、6b4a4 の十分条件の括弧が出る。 -/
theorem t3t6_identity {r Om W ru rv Ov ruv : ℝ}
    (hr : r ≠ 0) (hOm : Om ≠ 0)
    (hruv : ruv = 1 / 2 * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r) :
    -2 * (Ov / Om) * ruv / r + (-Ov * (1 - W ^ 2) ^ 2 / r ^ 4)
      = -Ov * (Om * (2 * (1 - W ^ 2) ^ 2 - r ^ 2) - 2 * r ^ 2 * ru * rv)
        / (Om * r ^ 4) := by
  subst hruv
  field_simp
  ring

/-- (SVFAR6B4A3D-1) 新しい対 (T1+T2) の恒等式。 -/
theorem t1t2_identity {r Om W ru rv ruv : ℝ}
    (hr : r ≠ 0)
    (hruv : ruv = 1 / 2 * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r) :
    6 * ruv * rv / r ^ 2 + 6 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5
      = 6 * rv * (Om * (3 * (1 - W ^ 2) ^ 2 - r ^ 2) / 2
          - r ^ 2 * ru * rv) / r ^ 5 := by
  subst hruv
  field_simp
  ring

/-- (SVFAR6B4A3D-2) T3+T6 ≥ 0：Ov ≤ 0 と bracket36 ≥ 0 から。
    格子での bracket36 の最小値 +0.0666（遠角）。 -/
theorem t3t6_nonneg {r Om W ru rv Ov ruv : ℝ}
    (hr : 0 < r) (hOm : 0 < Om) (hOv : Ov ≤ 0)
    (hruv : ruv = 1 / 2 * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (hbracket : 0 ≤ Om * (2 * (1 - W ^ 2) ^ 2 - r ^ 2)
      - 2 * r ^ 2 * ru * rv) :
    0 ≤ -2 * (Ov / Om) * ruv / r + (-Ov * (1 - W ^ 2) ^ 2 / r ^ 4) := by
  rw [t3t6_identity (ne_of_gt hr) (ne_of_gt hOm) hruv]
  exact div_nonneg (mul_nonneg (neg_nonneg.mpr hOv) hbracket)
    (le_of_lt (mul_pos hOm (pow_pos hr 4)))

/-- (SVFAR6B4A3D-3) T1+T2 ≤ 0：rv ≤ 0 と bracket12 ≥ 0 から。
    格子での bracket12 の最小値 +0.0852（遠角）。 -/
theorem t1t2_nonpos {r Om W ru rv ruv : ℝ}
    (hr : 0 < r) (hrv : rv ≤ 0)
    (hruv : ruv = 1 / 2 * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r
      - ru * rv / r)
    (hbracket : 0 ≤ Om * (3 * (1 - W ^ 2) ^ 2 - r ^ 2) / 2
      - r ^ 2 * ru * rv) :
    6 * ruv * rv / r ^ 2 + 6 * Om * (1 - W ^ 2) ^ 2 * rv / r ^ 5 ≤ 0 := by
  rw [t1t2_identity (ne_of_gt hr) hruv]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hbracket)
    (le_of_lt (pow_pos hr 5))

/-- (SVFAR6B4A3D-4) 輸送ソース S_k の閉形式（正の二項と末項の分離）。
    左辺は `CFT.R2SvFar6b4a.transport_Gk` の S_k の形。 -/
theorem sk_closed_form {k r Om W ru rv Ov : ℝ} (hr : r ≠ 0) :
    (Om ^ 2 * ((k + 2) * r ^ 2 - (k + 4) * (1 - W ^ 2) ^ 2)
      + 2 * Om * (k + 2) * r ^ 2 * ru * rv + 2 * Ov * r ^ 3 * ru)
      / (2 * r ^ 3)
      = ru * Ov + (k + 2) * Om * ru * rv / r
        + (k + 2) * Om ^ 2 / (2 * r)
        - (k + 4) * Om ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 3) := by
  field_simp
  ring

/-- (SVFAR6B4A3D-5) S_k の末項の非正性：(k+2)r² ≤ (k+4)(1−W²)²
    なら末項 ≤ 0。すなわち r²/(1−W²)² ≤ (k+4)/(k+2) が閾値
    （k = 0：2、k = 3：7/5、k = 5：9/7、k = 6：5/4。格子最大 1.2846
    のため k = 6 では末項も角でわずかに正になる）。 -/
theorem sk_last_term_nonpos {k r Om W : ℝ} (hr : 0 < r)
    (hle : (k + 2) * r ^ 2 ≤ (k + 4) * (1 - W ^ 2) ^ 2) :
    (k + 2) * Om ^ 2 / (2 * r)
      - (k + 4) * Om ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 3) ≤ 0 := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have heq : (k + 2) * Om ^ 2 / (2 * r)
      - (k + 4) * Om ^ 2 * (1 - W ^ 2) ^ 2 / (2 * r ^ 3)
      = Om ^ 2 * ((k + 2) * r ^ 2 - (k + 4) * (1 - W ^ 2) ^ 2)
        / (2 * r ^ 3) := by
    field_simp
    ring
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Om) (by linarith))
    (by positivity)

/-- (SVFAR6B4A3D-6) rv = 0 なら G_k = r·Ov（k によらない）。 -/
theorem Gk_of_rv_zero {k r Om Ov rv : ℝ} (h : rv = 0) :
    r * Ov - k * Om * rv = r * Ov := by
  rw [h]
  ring

/-- (SVFAR6B4A3D-7) 境界値：rv = 0・r > 0・Ov ≤ 0 なら G_k ≤ 0。
    首（u = 0）でも帽子（v = 0）でも rv = 0（格子で max|rv| = 0・
    4.76e-18）なので、全 k で境界データは非正。 -/
theorem Gk_boundary_nonpos {k r Om Ov rv : ℝ} (h : rv = 0)
    (hr : 0 < r) (hOv : Ov ≤ 0) :
    r * Ov - k * Om * rv ≤ 0 := by
  rw [Gk_of_rv_zero h]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hOv

/-- (SVFAR6B4A3D-8) G₃ = G_k + (k−3)·Ω·rv。 -/
theorem G3_eq_Gk_add {k r Om Ov rv : ℝ} :
    r * Ov - 3 * Om * rv
      = (r * Ov - k * Om * rv) + (k - 3) * Om * rv := by
  ring

/-- (SVFAR6B4A3D-9) k ≥ 3 なら G_k ≤ 0 は G₃ ≤ 0 を含意する
    （rv ≤ 0 のもと）。ただし格子では k > 3 のソースは k = 3 より
    悪く、この含意は使えない（診断的否決）。 -/
theorem G3_nonpos_of_Gk_nonpos {k r Om Ov rv : ℝ}
    (hk : 3 ≤ k) (hOm : 0 ≤ Om) (hrv : rv ≤ 0)
    (hGk : r * Ov - k * Om * rv ≤ 0) :
    r * Ov - 3 * Om * rv ≤ 0 := by
  rw [G3_eq_Gk_add]
  have hterm : (k - 3) * Om * rv ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) hOm) hrv
  linarith

/-- (SVFAR6B4A3D-10) Φ の組み直しは項の並べ替え（結合法則）。 -/
theorem phi_regroup {T1 T2 T3 T4 T5 T6 : ℝ} :
    T1 + T2 + T3 + T4 + T5 + T6
      = (T1 + T2) + (T3 + T6) + (T4 + T5) := by
  ring

/-- (SVFAR6B4A3D-11) 組み直しの組立て：負の対が正の二対に支配されれば
    Φ ≥ 0。 -/
theorem phi_regroup_assembly {t12 t36 t45 : ℝ}
    (hdom : |t12| ≤ t36 + t45) : 0 ≤ t12 + t36 + t45 := by
  have h1 : -|t12| ≤ t12 := neg_abs_le t12
  linarith

/-- (SVFAR6B4A3D-12) 組み直しの組立て（1/10 形）。格子での比の最大は
    0.0632 < 1/10 なので、この形で十分。 -/
theorem phi_regroup_assembly_tenth {t12 t36 t45 : ℝ}
    (h36 : 0 ≤ t36) (h45 : 0 ≤ t45)
    (hdom : |t12| ≤ (t36 + t45) / 10) : 0 ≤ t12 + t36 + t45 := by
  have hle : |t12| ≤ t36 + t45 := by linarith
  exact phi_regroup_assembly hle

/-- (SVFAR6B4A3D-13) (T2+T6) の罰則下界（D7、量の段の別形）：
    G₃ ≤ 0 なら G₆ ≤ 3Ω|rv|（rv ≤ 0 のもと）で、
    (T2+T6) = −(1−W²)²G₆/r⁵ ≥ −(1−W²)²·3Ω|rv|/r⁵。 -/
theorem pair26_ge_neg_penalty {r Om W rv Ov : ℝ}
    (hr : 0 < r) (hOm : 0 < Om) (hrv : rv ≤ 0)
    (hG3 : r * Ov - 3 * Om * rv ≤ 0) :
    -(1 - W ^ 2) ^ 2 * (r * Ov - 6 * Om * rv) / r ^ 5
      ≥ -(1 - W ^ 2) ^ 2 * (3 * Om * |rv|) / r ^ 5 := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have habs : |rv| = -rv := abs_of_nonpos hrv
  have hG6 : r * Ov - 6 * Om * rv ≤ 3 * Om * |rv| := by
    have heq : r * Ov - 6 * Om * rv
        = (r * Ov - 3 * Om * rv) + 3 * Om * |rv| := by
      rw [habs]
      ring
    rw [heq]
    have h3 : (0:ℝ) ≤ 3 * Om * |rv| :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hOm)) (abs_nonneg rv)
    linarith
  have hdiff : -(1 - W ^ 2) ^ 2 * (r * Ov - 6 * Om * rv) / r ^ 5
      - (-(1 - W ^ 2) ^ 2 * (3 * Om * |rv|) / r ^ 5)
      = (1 - W ^ 2) ^ 2 * (3 * Om * |rv| - (r * Ov - 6 * Om * rv))
        / r ^ 5 := by
    field_simp
    ring
  have hnonneg : (0:ℝ) ≤ (1 - W ^ 2) ^ 2
      * (3 * Om * |rv| - (r * Ov - 6 * Om * rv)) / r ^ 5 := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · exact le_of_lt (pow_pos hr 5)
  linarith

end CFT.R2SvFar6b4a3d
