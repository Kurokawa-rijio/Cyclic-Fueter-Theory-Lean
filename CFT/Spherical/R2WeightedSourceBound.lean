import CFT.Spherical.R2BootstrapIdentities

/-
  命題帳 R2（地平線の分類の対応仮説）第13段:
  R2-L18-leaf-B1-sharp —— W ∈ [0,1] のブートストラップの重みつき評価。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびで、実際の解の W が開領域の上で止まることはない、
  という主張（R2-L18-leaf）は、蓄積ソース恒等式 (★) により
  「W ∈ [0,1] on the square」に帰着した（R2StationarySource）。
  W ∈ [0,1] の証明は r ≥ 1/2・Ω ≤ 1 の連立ブートストラップで、
  第12段 (R2BootstrapIdentities) の代数核と区間演算により [0,0.4]² まで
  閉じていた。このモジュールはその鋭い版（B1-sharp）の代数核を固定する。

  新しい材料（すべて sympy で厳密に照合済み、
  検証記録）:
  * (J1) g(w) = w(1−w²) は [0, 1/√3] で単調増加なので、
    [0, Wmax] 上の sup は大域の最大値 2/(3√3) ではなく g(Wmax)。
    鍵は因数分解
    Wmax(1−Wmax²) − W(1−W²) = (Wmax−W)(1 − (Wmax²+Wmax·W+W²))。
  * (J2) W_v(s,0) = (√2/6)(1−cos³(s/√2))（帽子での rhsW の積分）。
    1−cos³x ≤ 3x²/2 から W_v(s,0) ≤ √2·s²/8。
  * (J3) |S| の重みつき上界 P(s,t) の [0,a]² 上の二重積分の閉形式
    （単項式 s², s·t, s·t², s²·t, s²·t² の積分の和）。
  * (J4) φ = J₀(2√(Cuv)) は φ_uv + Cφ = 0 をみたす
    （定数係数の Riemann 関数。sympy が直接確認）。
    変数係数 c ≤ C への比較（粗い下界 R ≥ 1−(I₀−J₀)/2 を起点とする
    ブートストラップ）により、R ≥ J₀(2√(Cuv)) > 0 が
    uv < 1.444804/C で成り立つ（FND-171 の J₀ の第1零点の評価つき）。
    これが鋭い Riemann 正値性で、粗い正値性の a = 0.5 での崩壊を越える。
  * (J5) 粗い下界の閾値 a₀(C=4) ≈ 0.4935（比較論法の起点）。

  解析の結論:
  重みつき |e| 評価と鋭い Riemann 正値性により、反復写像は [0,0.48]² まで
  閉じる。さらに Riemann 関数を点ごとに評価する級数版（I₀ の Neumann
  級数を項別積分）で [0,0.5]² まで閉じる。a = 0.52 は Ω ≤ 1 の比較で止まり、
  a ≥ 0.55 は W の符号で止まる（stepping が要る）。
  このモジュールは代数核のみを Lean で固定し、解析のブートストラップ
  本体（積分表示・Riemann 関数・反復）は Lean 化していない。
-/

open Real Set
open scoped Topology
open CFT.Wedge

namespace CFT.R2Weighted

/-- (J1) g(w) = w(1−w²) は [0, 1/√3] で単調：
    0 ≤ w ≤ Wmax ≤ 1/√3 なら w(1−w²) ≤ Wmax(1−Wmax²)。
    鍵は因数分解 (Wmax−W)(1 − (Wmax²+Wmax·W+W²)) ≥ 0。 -/
theorem W_source_mono {w Wmax : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ Wmax)
    (hWmax : Wmax ≤ 1 / Real.sqrt 3) :
    w * (1 - w ^ 2) ≤ Wmax * (1 - Wmax ^ 2) := by
  have hWmax0 : 0 ≤ Wmax := le_trans hw0 hw
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hWmax2 : Wmax ^ 2 ≤ 1 / 3 := by
    have h1 : Wmax ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 :=
      pow_le_pow_left₀ hWmax0 hWmax 2
    have h2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, hsq3]
    rw [h2] at h1
    exact h1
  have hkey : Wmax * (1 - Wmax ^ 2) - w * (1 - w ^ 2)
      = (Wmax - w) * (1 - (Wmax ^ 2 + Wmax * w + w ^ 2)) := by ring
  have hfac : (0 : ℝ) ≤ 1 - (Wmax ^ 2 + Wmax * w + w ^ 2) := by
    have hw2 : w ^ 2 ≤ Wmax ^ 2 := pow_le_pow_left₀ hw0 hw 2
    have hww : Wmax * w ≤ Wmax ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hw hWmax0
      rwa [← pow_two] at h
    nlinarith [hWmax2, hw2, hww]
  have hnn : (0 : ℝ) ≤ (Wmax - w) * (1 - (Wmax ^ 2 + Wmax * w + w ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr hw) hfac
  linarith [hkey, hnn]

/-- (J3) の核：(I4) の右辺の絶対値の上界。
    |4·Wu·Wv·(3W²−1) − (2Ω/r²)·W²(1−W²)²|
      ≤ 4·Wumax·WvBnd + 2·(1/rmin²)·W²。
    ここで W ≤ 1/√3 なので |3W²−1| ≤ 1、Ω ≤ 1、r ≥ rmin、(1−W²)² ≤ 1 を使う。
    WvBnd は |Wv| の点ごとの上界（重みつき評価では
    WvBnd = √2·s²/8 + fmax·(s·t/√2 + s·t²·Wuvmax/2) の形）。 -/
theorem S_abs_le {Om W r Wu Wv Wumax WvBnd rmin : ℝ}
    (hr : r ≠ 0) (hrmin : 0 < rmin) (hrle : rmin ≤ r)
    (hOm : 0 ≤ Om) (hOm1 : Om ≤ 1)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWu : |Wu| ≤ Wumax) (hWv : |Wv| ≤ WvBnd)
    (hWumax : 0 ≤ Wumax) (hWvBnd : 0 ≤ WvBnd) :
    |4 * Wu * Wv * (3 * W ^ 2 - 1)
      - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2|
      ≤ 4 * Wumax * WvBnd + 2 * (1 / rmin ^ 2) * W ^ 2 := by
  have hr2 : (0 : ℝ) < r ^ 2 := lt_of_le_of_ne' (sq_nonneg r) (pow_ne_zero 2 hr)
  have hrmin2 : (0 : ℝ) < rmin ^ 2 := sq_pos_of_pos hrmin
  have hrr : rmin ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hrmin.le hrle 2
  have hinv : (1 : ℝ) / r ^ 2 ≤ 1 / rmin ^ 2 := one_div_le_one_div_of_le hrmin2 hrr
  have hW2 : W ^ 2 ≤ 1 / 3 := by
    have h1 : W ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := pow_le_pow_left₀ hW0 hW13 2
    have h2 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2] at h1
    exact h1
  have h3 : |3 * W ^ 2 - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg W, hW2]
  have hterm1 : |4 * Wu * Wv * (3 * W ^ 2 - 1)| ≤ 4 * Wumax * WvBnd := by
    have h1 : |4 * Wu * Wv * (3 * W ^ 2 - 1)|
        = (4 * |Wu| * |Wv|) * |3 * W ^ 2 - 1| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)]
    rw [h1]
    have h2 : 4 * |Wu| * |Wv| ≤ 4 * Wumax * WvBnd := by
      have h3a : |Wu| * |Wv| ≤ Wumax * WvBnd :=
        mul_le_mul hWu hWv (abs_nonneg _) hWumax
      nlinarith [h3a]
    have h3b : (4 * |Wu| * |Wv|) * |3 * W ^ 2 - 1| ≤ (4 * Wumax * WvBnd) * 1 := by
      apply mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    simpa using h3b
  have hterm2 : |(2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2|
      ≤ 2 * (1 / rmin ^ 2) * W ^ 2 := by
    have hnn : (0 : ℝ) ≤ (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2 := by
      apply mul_nonneg (mul_nonneg _ (sq_nonneg _)) (sq_nonneg _)
      exact div_nonneg (mul_nonneg (by norm_num) hOm) hr2.le
    rw [abs_of_nonneg hnn]
    have h1 : (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2
        ≤ 2 * (1 / rmin ^ 2) * W ^ 2 := by
      have h2 : Om / r ^ 2 ≤ 1 / rmin ^ 2 := by
        calc Om / r ^ 2 ≤ 1 / r ^ 2 := (div_le_div_iff_of_pos_right hr2).mpr hOm1
          _ ≤ 1 / rmin ^ 2 := hinv
      have ha : 2 * Om / r ^ 2 ≤ 2 * (1 / rmin ^ 2) := by
        have h2' := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 by norm_num)
        have heq : 2 * Om / r ^ 2 = 2 * (Om / r ^ 2) := by ring
        rw [heq]; exact h2'
      have hb : (0 : ℝ) ≤ W ^ 2 := sq_nonneg _
      have hb2 : (0 : ℝ) ≤ 2 * (1 / rmin ^ 2) :=
        mul_nonneg (by norm_num) (one_div_nonneg.mpr hrmin2.le)
      have hc : (1 - W ^ 2) ^ 2 ≤ 1 := by
        have h4 : (0 : ℝ) ≤ 1 - W ^ 2 := by nlinarith [hW1, hW0]
        have h5 : 1 - W ^ 2 ≤ 1 := by nlinarith [sq_nonneg W]
        exact pow_le_one₀ h4 h5
      calc (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2
          = (2 * Om / r ^ 2) * (W ^ 2 * (1 - W ^ 2) ^ 2) := by ring
        _ ≤ (2 * (1 / rmin ^ 2)) * (W ^ 2 * 1) :=
            mul_le_mul ha (mul_le_mul_of_nonneg_left hc hb)
              (by positivity) hb2
        _ = 2 * (1 / rmin ^ 2) * W ^ 2 := by ring
    exact h1
  calc |4 * Wu * Wv * (3 * W ^ 2 - 1) - (2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2|
      ≤ |4 * Wu * Wv * (3 * W ^ 2 - 1)|
        + |(2 * Om / r ^ 2) * W ^ 2 * (1 - W ^ 2) ^ 2| := abs_sub _ _
    _ ≤ 4 * Wumax * WvBnd + 2 * (1 / rmin ^ 2) * W ^ 2 := add_le_add hterm1 hterm2

/-- (I4) の左辺（((1−W²)²) の混合微分）の形での同じ上界。
    q_uv_algebra で右辺の形に書き換えて S_abs_le を使う。 -/
theorem q_uv_abs_le {Om W r Wu Wv Wumax WvBnd rmin : ℝ}
    (hr : r ≠ 0) (hrmin : 0 < rmin) (hrle : rmin ≤ r)
    (hOm : 0 ≤ Om) (hOm1 : Om ≤ 1)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hW13 : W ≤ 1 / Real.sqrt 3)
    (hWu : |Wu| ≤ Wumax) (hWv : |Wv| ≤ WvBnd)
    (hWumax : 0 ≤ Wumax) (hWvBnd : 0 ≤ WvBnd) :
    |-4 * (Wv * Wu * (1 - W ^ 2) + W * rhsW Om W r * (1 - W ^ 2)
        + W * Wu * (-2 * W * Wv))|
      ≤ 4 * Wumax * WvBnd + 2 * (1 / rmin ^ 2) * W ^ 2 := by
  rw [CFT.R2Bootstrap.q_uv_algebra hr]
  exact S_abs_le hr hrmin hrle hOm hOm1 hW0 hW1 hW13 hWu hWv hWumax hWvBnd

/-- (J3) の単項式の二重積分：[0,a]² 上の s^m·t^n の反復積分は分離する。 -/
theorem double_integral_monomial {a : ℝ} (m n : ℕ) :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ m * t ^ n)
      = a ^ (m + 1) / (m + 1) * (a ^ (n + 1) / (n + 1)) := by
  have hinner : ∀ t : ℝ, (∫ s in (0:ℝ)..a, s ^ m * t ^ n)
      = (a ^ (m + 1) / (m + 1)) * t ^ n := by
    intro t
    rw [intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero m), sub_zero]
  rw [intervalIntegral.integral_congr (fun t _ => hinner t),
    intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

/-- 係数つき単項式の二重積分（重みつき評価の各項の形）。 -/
theorem integral_monomial_scaled {a : ℝ} (p q : ℕ) (c : ℝ) :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, c * (s ^ p * t ^ q))
      = c * (a ^ (p + 1) / (p + 1) * (a ^ (q + 1) / (q + 1))) := by
  have hinner : ∀ t : ℝ, (∫ s in (0:ℝ)..a, c * (s ^ p * t ^ q))
      = (c * (a ^ (p + 1) / (p + 1))) * t ^ q := by
    intro t
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      integral_pow, zero_pow (Nat.succ_ne_zero p), sub_zero]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => hinner t),
    intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero q), sub_zero]
  ring

/-- (J3m) 重みつき上界 P の五つの単項式の二重積分（個別の形）。 -/
theorem double_integral_s_sq {a : ℝ} :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2) = a ^ 4 / 3 := by
  have h := double_integral_monomial (a := a) 2 0
  rw [show (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2)
      = ∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t ^ 0 by simp, h]
  ring

theorem double_integral_s_t {a : ℝ} :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s * t) = a ^ 4 / 4 := by
  have h := double_integral_monomial (a := a) 1 1
  rw [show (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s * t)
      = ∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 1 * t ^ 1 by simp, h]
  ring

theorem double_integral_s_t_sq {a : ℝ} :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s * t ^ 2) = a ^ 5 / 6 := by
  have h := double_integral_monomial (a := a) 1 2
  rw [show (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s * t ^ 2)
      = ∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 1 * t ^ 2 by simp, h]
  ring

theorem double_integral_s_sq_t {a : ℝ} :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t) = a ^ 5 / 6 := by
  have h := double_integral_monomial (a := a) 2 1
  rw [show (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t)
      = ∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t ^ 1 by simp, h]
  ring

theorem double_integral_s_sq_t_sq {a : ℝ} :
    (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t ^ 2) = a ^ 6 / 9 := by
  have h := double_integral_monomial (a := a) 2 2
  rw [show (∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t ^ 2)
      = ∫ t in (0:ℝ)..a, ∫ s in (0:ℝ)..a, s ^ 2 * t ^ 2 by simp, h]
  ring

end CFT.R2Weighted
