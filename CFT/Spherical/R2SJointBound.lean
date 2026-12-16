import CFT.Spherical.R2WeightedSourceBound

/-
  命題帳 R2（地平線の分類の対応仮説）第15段:
  R2-L18-leaf-B1-step-2 —— S = ((1−W²)²)_uv の joint bound。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、W ∈ [0,1] の証明（B1-step）のための帯の見積もり。
  e = (1−W²)² − r² の方程式 e_uv + (Ω/r²)e = S の右辺 S の上界が、
  前段までの粗い評価（Smax ≈ 1.05）では帯の反復写像の固定点を殺していた
  （Volterra 形の判別式 < 0）。joint bound は S の二つの項の符号構造を使う。

  訂正（この回で確定）:
  前段の「真値 |S| ≤ ~0.027」は誤り。数値解を正しい軸で読むと
  [0,0.6]² での max |S| は 0.3609（帽子 u = 0.6 での値。帽子級数
  S(u,0) = −(3/2)u² + (25/16)u⁴ − (511/960)u⁶ + … と 5 桁一致）。
  粗い Smax ≈ 1.05 は 3 倍弱ゆるいだけで、20 倍ではない。
  正しい joint bound は Smax ≈ 0.55–0.83（区間演算 v3）で、
  d = 0.05 の stepping と合わせて [0,0.6]² が閉じる。

  このモジュールの内容（すべて sympy で厳密に照合済み。
  数値の照合は 検証記録）:
  * (J1) 符号定理：W ≤ 1/√3、W_u, W_v ≥ 0、Ω ≥ 0 なら S ≤ 0。
    (I4) S = 4W_uW_v(3W²−1) − (2Ω/r²)W²(1−W²)² の二つの項がともに ≤ 0。
    これが e ≤ 0（Riemann 関数の正値性と合わせて）の出発点で、
    e ≤ 0 から r_uv ≤ 0、r_v, r_u ≤ 0、r ≤ 1 が出る符号の鎖の起点。
  * (J2) joint 二項上界：|S| ≤ 4W_uW_v(1−3W²) + (2Ω/r²)W²(1−W²)²。
    sup の積ではなく点ごとの値の和で、(1−3W²) の因子が W の値と
    W_u·W_v の積の相関を捉える。数値解では [0,0.6]² で
    |T1| ≤ 0.0796、|T2| ≤ 0.2815（粗い sup 積の T1 ≤ 0.51 に対し約 6 倍鋭い）。
  * (J3) sup 版：W ≥ Wlo なら (1−3W²) ≤ (1−3Wlo²) を使い、
    |S| ≤ 4Wumax·WvBnd·(1−3Wlo²) + (2Ommax/rmin²)W²(1−W²)²。
    H 帯では W ≥ sin(a₀/√2) が使える（W_v ≥ 0 より W(u,v) ≥ W(u,0)）。
  * (J4) 帽子での閉形式：W = sinθ、W_u = cosθ/√2、
    W_v = (1−cosθ)/√2、Ω = r = cos²θ のとき
    T1 = 2cosθ(1−cosθ)(3sin²θ−1)、T2 = −2sin²θcos²θ = −(1/2)sin²(2θ)。
    したがって S(u,0) = −2·d/dθ[sinθ(1−cosθ)cos²θ]（微分形は sympy で照合。
    このモジュールは代数形のみを固定し、微分形は Lean 化していない）。
  * (J5) joint 積の補題：W_v ≤ u·M、W_u ≤ C + v·M なら
    W_u·W_v ≤ (C + v·M)(u·M)。積分表示（R2BandEstimates）から来る
    joint 構造の代数形。

  区間演算の結論:
  v3（joint Smax + Ommax の健全性修正 + d = 0.05）で [0,0.55]²（3 回）、
  [0,0.6]²（4 回）が閉じる：r ≥ 0.7783、W ≤ 0.4950、|e| ≤ 0.1262、
  |Ruv| ≤ 0.2941、Ω ≥ 0.3675。0.6 → 0.65 は it1 で r の三つ組が発散
  （E3 ≈ 0.22 > 0.167。Emax0 = 0.127 の蓄積が主因）。
  次葉 B1-step-3：帯積分のプロファイル化（sup×面積ではなく ∫Smax(u)du）
  と r ≤ 1 の符号の鎖。
-/

namespace CFT.R2SJoint

/-- (J1) 符号定理：W ≤ 1/√3、W_u, W_v ≥ 0、Ω ≥ 0 なら (I4) の S ≤ 0。
    第 1 項は 4W_uW_v ≥ 0 と (3W²−1) ≤ 0 の積で ≤ 0、
    第 2 項は (2Ω/r²)W²(1−W²)² ≥ 0 にマイナスがついて ≤ 0。 -/
theorem S_nonpos {Om W r Wu Wv : ℝ}
    (hr : r ≠ 0)
    (hW0 : 0 ≤ W) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWu : 0 ≤ Wu) (hWv : 0 ≤ Wv) (hOm : 0 ≤ Om) :
    4 * Wu * Wv * (3 * W ^ 2 - 1)
      - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 ≤ 0 := by
  have hr2 : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero hr
  have hW2 : W ^ 2 ≤ 1 / 3 := by
    have h1 : W ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hW0 hW13 2
    have h2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1
    exact h1
  have hterm1 : 4 * Wu * Wv * (3 * W ^ 2 - 1) ≤ 0 := by
    have h1 : (0 : ℝ) ≤ 4 * Wu * Wv := by positivity
    have h2 : 3 * W ^ 2 - 1 ≤ 0 := by nlinarith [hW2]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hterm2 : (0 : ℝ) ≤ (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
    apply mul_nonneg (mul_nonneg _ (sq_nonneg _)) (sq_nonneg _)
    exact div_nonneg (mul_nonneg (by norm_num) hOm) hr2.le
  linarith [hterm1, hterm2]

/-- (J2) joint 二項上界：符号定理のもとで |S| は二つの非負の項の和に等しい。
    4W_uW_v(1−3W²) は (1−3W²) の因子が W の値と W_u·W_v の相関を捉える。 -/
theorem S_abs_le_joint {Om W r Wu Wv : ℝ}
    (hr : r ≠ 0)
    (hW0 : 0 ≤ W) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWu : 0 ≤ Wu) (hWv : 0 ≤ Wv) (hOm : 0 ≤ Om) :
    |4 * Wu * Wv * (3 * W ^ 2 - 1)
      - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2|
      ≤ 4 * Wu * Wv * (1 - 3 * W ^ 2)
        + (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
  have hS := S_nonpos hr hW0 hW13 hWu hWv hOm
  rw [abs_of_nonpos hS]
  have heq : -(4 * Wu * Wv * (3 * W ^ 2 - 1)
      - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2)
      = 4 * Wu * Wv * (1 - 3 * W ^ 2)
        + (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by ring
  rw [heq]

/-- (J3) joint 二項上界の sup 版：W ≥ Wlo なら (1−3W²) ≤ (1−3Wlo²) を使う。
    H 帯では Wlo = sin(a₀/√2) が取れる（W_v ≥ 0 より W(u,v) ≥ W(u,0)）。
    T2 は Ω ≤ Ommax、rmin ≤ r から (2Ommax/rmin²) で抑える。 -/
theorem S_abs_le_joint_bnd {Om Ommax W Wlo r rmin Wu Wv Wumax WvBnd : ℝ}
    (hr : r ≠ 0) (hrmin : 0 < rmin) (hrle : rmin ≤ r)
    (hOm : 0 ≤ Om) (hOmmax : Om ≤ Ommax)
    (hW0 : 0 ≤ W) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWlo0 : 0 ≤ Wlo) (hWlo : Wlo ≤ W)
    (hWu0 : 0 ≤ Wu) (hWu : Wu ≤ Wumax)
    (hWv0 : 0 ≤ Wv) (hWv : Wv ≤ WvBnd)
    (hWumax : 0 ≤ Wumax) (hWvBnd : 0 ≤ WvBnd) :
    |4 * Wu * Wv * (3 * W ^ 2 - 1)
      - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2|
      ≤ 4 * Wumax * WvBnd * (1 - 3 * Wlo ^ 2)
        + (2 * Ommax / rmin ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
  have h1 := S_abs_le_joint hr hW0 hW13 hWu0 hWv0 hOm
  have hW2 : W ^ 2 ≤ 1 / 3 := by
    have h1' : W ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hW0 hW13 2
    have h2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1'
    exact h1'
  have hfac : (1 : ℝ) - 3 * W ^ 2 ≤ 1 - 3 * Wlo ^ 2 := by
    have hsq : Wlo ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hWlo0 hWlo 2
    nlinarith [hsq]
  have hfac0 : (0 : ℝ) ≤ 1 - 3 * W ^ 2 := by nlinarith [hW2]
  have hprod : Wu * Wv ≤ Wumax * WvBnd :=
    mul_le_mul hWu hWv hWv0 hWumax
  have hterm1 : 4 * Wu * Wv * (1 - 3 * W ^ 2)
      ≤ 4 * Wumax * WvBnd * (1 - 3 * Wlo ^ 2) := by
    have h2 : (4 * Wu * Wv) * (1 - 3 * W ^ 2)
        ≤ (4 * Wumax * WvBnd) * (1 - 3 * Wlo ^ 2) := by
      apply mul_le_mul _ hfac hfac0 (by positivity)
      have h3 : 4 * Wu * Wv ≤ 4 * Wumax * WvBnd := by nlinarith [hprod]
      exact h3
    have heq1 : 4 * Wu * Wv * (1 - 3 * W ^ 2) = (4 * Wu * Wv) * (1 - 3 * W ^ 2) := by ring
    have heq2 : 4 * Wumax * WvBnd * (1 - 3 * Wlo ^ 2)
        = (4 * Wumax * WvBnd) * (1 - 3 * Wlo ^ 2) := by ring
    rw [heq1, heq2]
    exact h2
  have hr2 : (0 : ℝ) < r ^ 2 := sq_pos_of_ne_zero hr
  have hrmin2 : (0 : ℝ) < rmin ^ 2 := sq_pos_of_pos hrmin
  have hrr : rmin ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hrmin.le hrle 2
  have hterm2 : (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2
      ≤ (2 * Ommax / rmin ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
    have h2 : Om / r ^ 2 ≤ Ommax / rmin ^ 2 := by
      have h2a : Om / r ^ 2 ≤ Ommax / r ^ 2 :=
        (div_le_div_iff_of_pos_right hr2).mpr hOmmax
      have h2b : Ommax / r ^ 2 ≤ Ommax / rmin ^ 2 :=
        div_le_div_of_nonneg_left (le_trans hOm hOmmax) hrmin2 hrr
      exact le_trans h2a h2b
    have ha : 2 * Om / r ^ 2 ≤ 2 * Ommax / rmin ^ 2 := by
      have h2' := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 by norm_num)
      have heq : 2 * Om / r ^ 2 = 2 * (Om / r ^ 2) := by ring
      have heq' : 2 * Ommax / rmin ^ 2 = 2 * (Ommax / rmin ^ 2) := by ring
      rw [heq, heq']
      exact h2'
    have hb : (0 : ℝ) ≤ W ^ 2 * (1 - W ^ 2) ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2
        = (2 * Om / r ^ 2) * (W ^ 2 * (1 - W ^ 2) ^ 2) := by ring
      _ ≤ (2 * Ommax / rmin ^ 2) * (W ^ 2 * (1 - W ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_right ha hb
      _ = (2 * Ommax / rmin ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by ring
  exact le_trans h1 (add_le_add hterm1 hterm2)

/-- (J4a) 帽子での T1 の閉形式：W = sinθ、W_u = cosθ/√2、
    W_v = (1−cosθ)/√2 のとき 4W_uW_v(3W²−1) = 2cosθ(1−cosθ)(3sin²θ−1)。 -/
theorem S_cap_T1 {θ : ℝ} :
    4 * (Real.cos θ / Real.sqrt 2) * ((1 - Real.cos θ) / Real.sqrt 2)
      * (3 * Real.sin θ ^ 2 - 1)
      = 2 * Real.cos θ * (1 - Real.cos θ) * (3 * Real.sin θ ^ 2 - 1) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (Real.cos θ / Real.sqrt 2) * ((1 - Real.cos θ) / Real.sqrt 2)
      = Real.cos θ * (1 - Real.cos θ) / 2 := by
    rw [div_mul_div_comm, ← pow_two, hsq2]
  calc 4 * (Real.cos θ / Real.sqrt 2) * ((1 - Real.cos θ) / Real.sqrt 2)
        * (3 * Real.sin θ ^ 2 - 1)
      = (4 * ((Real.cos θ / Real.sqrt 2) * ((1 - Real.cos θ) / Real.sqrt 2)))
        * (3 * Real.sin θ ^ 2 - 1) := by ring
    _ = (4 * (Real.cos θ * (1 - Real.cos θ) / 2))
        * (3 * Real.sin θ ^ 2 - 1) := by rw [hprod]
    _ = 2 * Real.cos θ * (1 - Real.cos θ) * (3 * Real.sin θ ^ 2 - 1) := by ring

/-- (J4b) 帽子での T2 の閉形式：Ω = r = cos²θ（cosθ ≠ 0）のとき
    (2Ω/r²)W²(1−W²)² = 2sin²θcos²θ。 -/
theorem S_cap_T2 {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    (2 * Real.cos θ ^ 2 / (Real.cos θ ^ 2) ^ 2) * Real.sin θ ^ 2
      * (1 - Real.sin θ ^ 2) ^ 2
      = 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by
  have hcos2 : (1 : ℝ) - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    linarith [h]
  rw [hcos2]
  have hc2 : (Real.cos θ ^ 2) ≠ 0 := pow_ne_zero 2 hcos
  field_simp
  ring

/-- (J4c) T2 の帽子値は −(1/2)sin²(2θ)：2sin²θcos²θ = (1/2)sin(2θ)²。 -/
theorem S_cap_T2_half_sin {θ : ℝ} :
    2 * Real.sin θ ^ 2 * Real.cos θ ^ 2
      = (1 / 2) * Real.sin (2 * θ) ^ 2 := by
  rw [Real.sin_two_mul]
  ring

/-- (J5) joint 積の補題：W_v ≤ u·M、W_u ≤ C + v·M（すべて非負）なら
    W_u·W_v ≤ (C + v·M)(u·M)。積分表示から来る joint 構造の代数形。 -/
theorem WuWv_le_of_integral_bounds {u v C M Wu Wv : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hWv0 : 0 ≤ Wv) (hWv : Wv ≤ u * M)
    (hWu0 : 0 ≤ Wu) (hWu : Wu ≤ C + v * M) :
    Wu * Wv ≤ (C + v * M) * (u * M) :=
  mul_le_mul hWu hWv hWv0 (by positivity)

end CFT.R2SJoint
