import CFT.Spherical.R2SubmodularOmega

/-
  命題帳 R2（地平線の分類の対応仮説） 全力プッシュ:
  R2-L18-leaf-B1-Riemann —— a = 0.75 の Riemann 正値性の壁の突破。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび（帽子データ cos²(u/√2)、首データ sech²(v/√2)）で、
  W ∈ [0,1] のブートストラップ（B1）の e 評価。e は
    e_uv + c·e = S,  c = Ω/r² ≥ 0
  をみたし、その Riemann 関数の正値性（J₀ の第1零点、FND-171 で
  j₀,₁ ∈ (2.404, 2.405) を認定）から a²·sup c < 1.444804 が要る。

  v9 の壁: sup c を粗い対 pairing C = Ωmax/rmin²（Ω の最大と r の最小を
  別々の点で取る）で評価すると、'b'（S_v ≥ 0 条件つき）は a = 0.76 で
  a²C が 1.438 → 1.544 と育って落ちた（[0,0.74]² が限界）。

  v10 の突破（区間演算 50 桁、`検証スクリプト`、RMAX1 つき）:
  (1a) 点wise 評価: 劣モジュラ bound Ω·r² ≤ cos⁶(u/√2)·sech²(v/√2) は
       同じ点で読むので c = Ω/r² ≤ cos⁶·sech²/r⁴ ≤ cos⁶·sech²/rlow⁴
       （rlow は r の下側プロファイル）。C_prof は粗い C の約 0.6 倍。
  (1b) prof の v 二段階化（[0,a/2] と [a/2,a] で F を分ける）。
  (2)  E3 の u プロファイル化: |r_v| の Volterra/s 形で分子 a·E3(a) を
       ∫₀^a E3(s) ds（E3(s) は [0,s]² での e 評価で増大）に置き換える。
  相乗効果が本質: C_prof 単独では a = 0.76 で a²C = 1.456、E3 プロファイル
  単独では 1.454 とどちらも僅差で落ち、併用で初めて閉じる
  （Ruvmax が小さい → rlow プロファイルが鋭い → C_prof が小さい）。
  結果: 無条件 'a' は [0,0.70]²（刻み 0.01 では [0,0.71]²）、
  'c' は [0,0.78]²、'b' は [0,0.80]² まで閉じた。
  新しい壁は a ≈ 0.8 の Wmax → 1（Wvmax の profile 分母
  1 − fmax·a² の退化）と rmin → 1/2 の複合。

  本モジュールはこの解析核を仮説形で形式化する:
  (1) 点wise c 評価 c ≤ B/rlow⁴、(2) 粗い対 pairing の評価、
  (3) 両者の min、(4) Riemann ゲートへの系、
  (5) プロファイル積分 ≤ sup × 長さ（E3int ≤ a·E3(a) の比較方向）、
  (6) Volterra 放電（Rv ≤ I + q·Rv, q < 1 ⇒ Rv ≤ I/(1−q)）。
-/

open Real Set
open scoped Topology

namespace CFT.R2ProfRiemann

/-- (1) 点wise Riemann 定数評価：Ω·r² ≤ B（劣モジュラ bound を同じ点で）
    と 0 < rlow ≤ r、0 ≤ Ω から c = Ω/r² ≤ B/rlow⁴。
    v9 の粗い対 pairing Ωmax/rmin² と違い、Ω と r を同じ点で読む。 -/
theorem c_le_of_submodular_profile {Om B r rlow : ℝ}
    (hOm : 0 ≤ Om) (hrlow : 0 < rlow) (hr : rlow ≤ r)
    (h : Om * r ^ 2 ≤ B) : Om / r ^ 2 ≤ B / rlow ^ 4 := by
  have hr0 : 0 < r := hrlow.trans_le hr
  have h1 : Om * rlow ^ 4 ≤ B * r ^ 2 := by
    calc Om * rlow ^ 4 ≤ Om * r ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrlow.le hr 4) hOm
      _ = (Om * r ^ 2) * r ^ 2 := by ring
      _ ≤ B * r ^ 2 := mul_le_mul_of_nonneg_right h (pow_nonneg hr0.le 2)
  exact (div_le_div_iff₀ (pow_pos hr0 2) (pow_pos hrlow 4)).mpr h1

/-- (2) 粗い対 pairing の評価（v9 の C = Ωmax/rmin²）：
    Ω ≤ Ωmax、0 < rmin ≤ r から Ω/r² ≤ Ωmax/rmin²。 -/
theorem c_le_crude_pairing {Om Ommax r rmin : ℝ}
    (hOmmax : 0 ≤ Ommax) (hOm : Om ≤ Ommax)
    (hrmin : 0 < rmin) (hr : rmin ≤ r) : Om / r ^ 2 ≤ Ommax / rmin ^ 2 := by
  have hr0 : 0 < r := hrmin.trans_le hr
  have h1 : Om / r ^ 2 ≤ Ommax / r ^ 2 :=
    (div_le_div_iff_of_pos_right (pow_pos hr0 2)).mpr hOm
  have h2 : Ommax / r ^ 2 ≤ Ommax / rmin ^ 2 := by
    have h3 : Ommax * rmin ^ 2 ≤ Ommax * r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrmin.le hr 2) hOmmax
    exact (div_le_div_iff₀ (pow_pos hr0 2) (pow_pos hrmin 2)).mpr h3
  exact h1.trans h2

/-- (3) 両方の評価の min：c は粗い対 pairing と点wise プロファイル
    評価の小さい方以下。Riemann ゲートはこの min で判定してよい。 -/
theorem c_le_min_pairing_profile {Om Ommax B r rmin rlow : ℝ}
    (hOm : 0 ≤ Om) (hOmmax : 0 ≤ Ommax) (hOmle : Om ≤ Ommax)
    (hrmin : 0 < rmin) (hrr : rmin ≤ r)
    (hrlow : 0 < rlow) (hrl : rlow ≤ r)
    (h : Om * r ^ 2 ≤ B) :
    Om / r ^ 2 ≤ min (Ommax / rmin ^ 2) (B / rlow ^ 4) :=
  le_min (c_le_crude_pairing hOmmax hOmle hrmin hrr)
    (c_le_of_submodular_profile hOm hrlow hrl h)

/-- (4) Riemann ゲートへの系：点wise プロファイル評価で
    a²·(B/rlow⁴) < 1.444804 なら a²·c < 1.444804
    （1.444804 = (2.404/2)²、FND-171 の J₀ 第1零点の認定値）。 -/
theorem riemann_gate_of_profile {Om B r rlow a : ℝ}
    (hOm : 0 ≤ Om) (hrlow : 0 < rlow) (hr : rlow ≤ r)
    (h : Om * r ^ 2 ≤ B) (ha : 0 ≤ a)
    (hgate : a ^ 2 * (B / rlow ^ 4) < 1.444804) :
    a ^ 2 * (Om / r ^ 2) < 1.444804 :=
  lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (c_le_of_submodular_profile hOm hrlow hr h) (pow_nonneg ha 2)) hgate

/-- (5) プロファイル積分 ≤ sup × 長さ：E ≤ M（[0,a] 上）なら
    ∫₀^a E ≤ a·M。E3 の u プロファイル化で ∫₀^a E3(s) ds ≤ a·E3(a)
    の比較方向を与え、プロファイル化が sup 形より悪くならない
    ことを保証する。 -/
theorem integral_le_of_bound {E : ℝ → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (hE : ∀ s ∈ Set.Icc (0 : ℝ) a, E s ≤ M)
    (hint : IntervalIntegrable E MeasureTheory.volume (0 : ℝ) a) :
    (∫ s in (0 : ℝ)..a, E s) ≤ a * M := by
  have hconst : (∫ s in (0 : ℝ)..a, (M : ℝ)) = a * M := by
    rw [intervalIntegral.integral_const]
    simp
  rw [← hconst]
  exact intervalIntegral.integral_mono_on ha hint intervalIntegrable_const hE

/-- (6) Volterra 放電：Rv ≤ I + q·Rv かつ q < 1 なら Rv ≤ I/(1−q)。
    E3 プロファイル化では I = ∫₀^a E3(s) ds、q = a·Rumax/rmin として
    |r_v| の s 形・Volterra 形の固定点を放電する。 -/
theorem volterra_discharge {Rv I q : ℝ}
    (hq : q < 1) (h : Rv ≤ I + q * Rv) : Rv ≤ I / (1 - q) := by
  have h2 : Rv * (1 - q) ≤ I := by
    have h3 : Rv * (1 - q) = Rv - q * Rv := by ring
    rw [h3]; linarith
  exact (le_div_iff₀ (by linarith : (0 : ℝ) < 1 - q)).mpr h2

end CFT.R2ProfRiemann
