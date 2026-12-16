import CFT.Spherical.R2ProfiledRiemann

/-
  命題帳 R2（地平線の分類の対応仮説）第22段:
  R2-L18-leaf-B1-W1a —— a ≈ 0.8 の複合壁の Wmax → 1 側の解消。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび（帽子データ cos²(u/√2)、首データ sech²(v/√2)）で、
  W ∈ [0,1] のブートストラップ（B1）の W_v 評価。W_v(u,v) = ∫₀^u F·g(W) ds、
  F = Ω/(2r²)、g(w) = w(1−w²)。旧 B13 は F ≤ fmax（大域）、g' ≤ 1（大域）
  で Wvmax ≤ fmax·∫g_cap/(1 − fmax·a²) としたが、分母 1 − fmax·a² は
  rmin ≈ 0.55 で a ≳ 0.78 から退化する（a = 0.80 'b' では fmax·a² ≈ 1.046
  で既に負）。W1a は F を点wise プロファイル
  （C_prof と同じセル上界 cos⁶·sech²/(2·rlow²)）に、g' を帽子での接線
  勾配 (1−3sin²θ)⁺ に置き換え、Wvmax ≤ N + K·Wvmax（K < 1）から
  Wvmax ≤ N/(1−K) を放電する。

  区間演算 v11（50 桁、`検証スクリプト`、RMAX1 つき）の結果:
  a = 0.8 'b'（S_v ≥ 0 条件つき）の最終反復で N = 0.1337、K = 0.2741、
  Wvmax ≤ 0.1842、Wmax ≤ 0.6833（v10 の 0.9386 から大幅改善）。
  手計算見込み（K ≈ 0.22、N ≈ 0.16、Wvmax ≈ 0.205、Wmax ≈ 0.70）
  は大枠で確認された（K は手計算より 20% 大きく、N は 20% 小さい）。
  Wmax → 1 の壁は解消したが、到達限界は動かない
  （無条件 'a' は [0,0.70]²、'c' は [0,0.78]²、'b' は [0,0.80]² のまま）:
  新しい壁は E3 → Ruv → rmin → C_prof のフィードバックで、Riemann ゲート
  a²C < 1.444804 が先に触れる（'b' 0.82 では it3 で a²C = 1.536 かつ
  rmin = 0.4979 < 1/2）。次葉は B1-Riemann-3（rlow の遠角細分・
  Ruvmax の u プロファイル）。

  本モジュールは W1a の解析核を仮説形で形式化する:
  (1) g の凹性（接線による上界、差は −(w−w0)²(w+2w0) と因数分解）、
  (2) 帽子値まわりの正の部分つき接線評価、
  (3) g の最大値 2/(3√3)（差は (√3·w−1)²(√3·w+2)/(3√3) と因数分解）、
  (4) 帽子プロファイル g_cap = sinθ·cos²θ の同じ最大値、
  (5) プロファイル不等式からの Wvmax の放電（IsLUB 版）、
  (6) 二つの固定点評価の min（B13 と W1a の併用）、
  (7) W ≤ sinθ + a·Wvmax への波及。
  プロファイル積分 N・K そのものの区間評価は数値スクリプトの仕事で、
  ここでは仮説として受ける（`qv_nonpos_of_phi_le` と同じ流儀）。
-/

open Real Set
open scoped Topology

namespace CFT.R2WProfFixed

/-- (1) g(w) = w(1−w²) の凹性：w, w0 ≥ 0 なら g は接線の下にある。
    差は (w−w0)²(w+2w0) ≥ 0 とちょうど因数分解される。 -/
theorem g_tangent_le {w w0 : ℝ} (hw : 0 ≤ w) (hw0 : 0 ≤ w0) :
    w * (1 - w ^ 2) ≤ w0 * (1 - w0 ^ 2) + (1 - 3 * w0 ^ 2) * (w - w0) := by
  have h : w0 * (1 - w0 ^ 2) + (1 - 3 * w0 ^ 2) * (w - w0) - w * (1 - w ^ 2)
      = (w - w0) ^ 2 * (w + 2 * w0) := by ring
  have h2 : 0 ≤ (w - w0) ^ 2 * (w + 2 * w0) := by positivity
  linarith

/-- (2) 帽子値まわりの接線評価：w0 ≤ w ≤ w0 + d なら
    g(w) ≤ g(w0) + (1−3w0²)⁺·d。勾配が負の側では接線項は落とせる。 -/
theorem g_le_cap_add {w w0 d : ℝ} (hw : 0 ≤ w) (hw0 : 0 ≤ w0)
    (h1 : w0 ≤ w) (h2 : w ≤ w0 + d) (hd : 0 ≤ d) :
    w * (1 - w ^ 2) ≤ w0 * (1 - w0 ^ 2) + max (1 - 3 * w0 ^ 2) 0 * d := by
  have ht := g_tangent_le hw hw0
  have hwd : 0 ≤ w - w0 := by linarith
  have hwd2 : w - w0 ≤ d := by linarith
  by_cases hs : (1 : ℝ) - 3 * w0 ^ 2 ≤ 0
  · have h3 : (1 - 3 * w0 ^ 2) * (w - w0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs hwd
    have h4 : 0 ≤ max (1 - 3 * w0 ^ 2) 0 * d := mul_nonneg (le_max_right _ _) hd
    linarith
  · push_neg at hs
    have h3 : (1 - 3 * w0 ^ 2) * (w - w0) ≤ (1 - 3 * w0 ^ 2) * d :=
      mul_le_mul_of_nonneg_left hwd2 hs.le
    have h4 : max (1 - 3 * w0 ^ 2) 0 = 1 - 3 * w0 ^ 2 := max_eq_left hs.le
    rw [h4]
    linarith

/-- (3) g の最大値：w ≥ 0 なら w(1−w²) ≤ 2/(3√3)。
    2 − 3√3·g(w) = (√3·w−1)²(√3·w+2) ≥ 0 と因数分解される。 -/
theorem g_le_max {w : ℝ} (hw : 0 ≤ w) :
    w * (1 - w ^ 2) ≤ 2 / (3 * Real.sqrt 3) := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    have h3 : (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
    rw [h3, hs2]
  have hfac : (Real.sqrt 3 * w - 1) ^ 2 * (Real.sqrt 3 * w + 2)
      = 2 - 3 * Real.sqrt 3 * (w * (1 - w ^ 2)) := by
    linear_combination w ^ 3 * key
  have hnonneg : 0 ≤ (Real.sqrt 3 * w - 1) ^ 2 * (Real.sqrt 3 * w + 2) := by
    apply mul_nonneg (sq_nonneg _)
    have hsw : 0 ≤ Real.sqrt 3 * w := mul_nonneg hs.le hw
    linarith
  have hle : 3 * Real.sqrt 3 * (w * (1 - w ^ 2)) ≤ 2 := by linarith
  have hpos : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
  rw [le_div_iff₀ hpos]
  have heq : w * (1 - w ^ 2) * (3 * Real.sqrt 3)
      = 3 * Real.sqrt 3 * (w * (1 - w ^ 2)) := by ring
  rw [heq]
  exact hle

/-- (4) 帽子プロファイルの最大値：θ ∈ [0, π/2] なら
    sinθ·cos²θ ≤ 2/(3√3)。cos²θ = 1 − sin²θ で (3) に帰着する。 -/
theorem gcap_le_max {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.sin θ * (Real.cos θ) ^ 2 ≤ 2 / (3 * Real.sqrt 3) := by
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩
  have hcos : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    linarith
  rw [hcos]
  exact g_le_max hsin

/-- (5) プロファイル不等式からの Wvmax の放電：Wv の各点が
    N + K·Wvmax 以下で、Wvmax がその上限（IsLUB）なら、
    Wvmax ≤ N + K·Wvmax が出て、K < 1 で Wvmax ≤ N/(1−K) に放電する。
    N・K はプロファイル積分の区間評価を仮説として受ける。 -/
theorem wvmax_le_of_profile_bound {Wv : ℝ → ℝ → ℝ} {Wvmax N K : ℝ}
    (hLUB : IsLUB (Set.range fun p : ℝ × ℝ => Wv p.1 p.2) Wvmax)
    (hbound : ∀ u v, Wv u v ≤ N + K * Wvmax)
    (hK : K < 1) : Wvmax ≤ N / (1 - K) := by
  have hub : N + K * Wvmax ∈
      upperBounds (Set.range fun p : ℝ × ℝ => Wv p.1 p.2) := by
    intro y hy
    obtain ⟨⟨u, v⟩, rfl⟩ := hy
    exact hbound u v
  have hle : Wvmax ≤ N + K * Wvmax := hLUB.2 hub
  exact CFT.R2ProfRiemann.volterra_discharge hK hle

/-- (6) 二つの固定点評価の min：B13 形と W1a 形の両方が成り立てば、
    Wvmax は両方の放電値の小さい方以下。スクリプトは三つの上界
    （a·Wuvmax・B13・W1a）の min を取る。 -/
theorem wvmax_le_min_of_two_bounds {Wvmax N K M L : ℝ}
    (h1 : Wvmax ≤ N + K * Wvmax) (h2 : Wvmax ≤ M + L * Wvmax)
    (hK : K < 1) (hL : L < 1) :
    Wvmax ≤ min (N / (1 - K)) (M / (1 - L)) :=
  le_min (CFT.R2ProfRiemann.volterra_discharge hK h1)
    (CFT.R2ProfRiemann.volterra_discharge hL h2)

/-- (7) W ≤ sinθ + a·Wvmax への波及：Wvmax の放電値を入れると
    W ≤ sinθ + a·N/(1−K)。 -/
theorem W_le_of_wvmax_le {W sinθ a Wvmax N K : ℝ}
    (hW : W ≤ sinθ + a * Wvmax) (hK : K < 1)
    (h : Wvmax ≤ N / (1 - K)) (ha : 0 ≤ a) :
    W ≤ sinθ + a * (N / (1 - K)) := by
  have h2 := mul_le_mul_of_nonneg_left h ha
  linarith

end CFT.R2WProfFixed
