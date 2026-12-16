import CFT.Spherical.R2PhiAuxAFwBand

/-
  PHI-0.94-d2b1b1b5b1a2a1a2a / a3a: 区間認定本体（a1a2a の W bound 6個、a1a3a の
  プロファイル bound 12個）の単調性による辺への帰着。

  診断（帯 u ∈ [0.87, 0.885]、v ≤ u、格子 float は証明ではない）:
  全量が u について単調——W・W_v・T3・−2r_v/r は増加、
  Ω_v/Ω・W_v(1−3W²)/(W(1−W²)) は減少。v については Ω_v/Ω・T3・W_v
  が減少、残り2項は v 単調でない。とくに W の増分は u 増加
  （W_uv = ΩW(1−W²)/(2r²) > 0 の超モジュラ性）ゆえ、a1a2a の
  6 bound は u = 0.885 の辺の4値 W(0.885, 0/0.3/0.6/0.885) の認定に
  帰着する。a1a3a の12 bound は u = 0.87 の辺（Ω_v/Ω・第3項の最大、
  T3 の最小）と u = 0.885 の辺（−2r_v/r の最大）の1次元プロファイル
  認定に帰着する。

  否定的結果: W_v の一様減衰 route は帯1で既に届かない。必要な
  減衰率 c は帯ごとに 0.5607 / 0.7847 / 0.9208（50桁）だが、診断
  (log W_v)_v の帯内最大は −0.5605。隅の差 W(0.885,v₂)−W(0.87,v₁)
  で増分を抑える route も 0.008〜0.010 の損失で不可。減衰なしでは
  (27/200)(3/10) = 81/2000 > 37/1000（有理数厳密）。
  検証 検証記録 全 PASS。
-/

namespace CFT.R2PhiAuxAMonoReduce

/-- W_uv の符号: Ω, W, 1−W² > 0、r ≠ 0 なら ΩW(1−W²)/(2r²) > 0。
    これが W の増分の u 単調性（超モジュラ性）の源。 -/
theorem wuv_pos {Om W r : ℝ} (hOm : 0 < Om) (hW : 0 < W)
    (hs : 0 < 1 - W ^ 2) (hr : r ≠ 0) :
    0 < Om * W * (1 - W ^ 2) / (2 * r ^ 2) := by
  positivity

/-- u 増加な量は帯の右辺 u = b で最大（W の帯右端 bound の帰着）。 -/
theorem le_right_edge {f : ℝ → ℝ → ℝ} {a b v : ℝ}
    (hmono : MonotoneOn (fun u => f u v) (Set.Icc a b))
    {u : ℝ} (hu : u ∈ Set.Icc a b) (hb : b ∈ Set.Icc a b) :
    f u v ≤ f b v :=
  hmono hu hb hu.2

/-- 超モジュラ性（W_uv ≥ 0 の積分形）のもと、v 増分は u について
    増加し、帯の右辺 u = b で最大。隅の差による bound と違い
    損失がない。 -/
theorem increment_le_right_edge {W : ℝ → ℝ → ℝ} {b v₁ v₂ : ℝ}
    (hsuper : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ →
      W u₁ v₂ - W u₁ v₁ ≤ W u₂ v₂ - W u₂ v₁)
    {u : ℝ} (hu : u ≤ b) :
    W u v₂ - W u v₁ ≤ W b v₂ - W b v₁ :=
  hsuper u b hu

/-- u 減少な量は帯の左辺 u = a で最大（Ω_v/Ω・第3項の帰着）。 -/
theorem le_left_edge {f : ℝ → ℝ → ℝ} {a b v : ℝ}
    (hanti : AntitoneOn (fun u => f u v) (Set.Icc a b))
    {u : ℝ} (hu : u ∈ Set.Icc a b) (ha : a ∈ Set.Icc a b) :
    f u v ≤ f a v :=
  hanti ha hu hu.1

/-- u 増加な量は帯の左辺 u = a で最小（T3 の下界の帰着）。 -/
theorem left_edge_le {f : ℝ → ℝ → ℝ} {a b v : ℝ}
    (hmono : MonotoneOn (fun u => f u v) (Set.Icc a b))
    {u : ℝ} (hu : u ∈ Set.Icc a b) (ha : a ∈ Set.Icc a b) :
    f a v ≤ f u v :=
  hmono ha hu hu.1

/-- v 減少な量は帯の左端で最大・右端で最小（Ω_v/Ω の帯最大と
    T3 の帯最小の帰着）。 -/
theorem band_extremes_of_antitone {f : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hanti : AntitoneOn f (Set.Icc v₁ v₂))
    {v : ℝ} (hv : v ∈ Set.Icc v₁ v₂)
    (h₁ : v₁ ∈ Set.Icc v₁ v₂) (h₂ : v₂ ∈ Set.Icc v₁ v₂) :
    f v ≤ f v₁ ∧ f v₂ ≤ f v :=
  ⟨hanti h₁ hv hv.1, hanti hv h₂ hv.2⟩

/-- 減衰なしの増分 bound は帯1で既に不足（有理数厳密）:
    帽子 W_v ≤ 27/200 に帯幅 3/10 を掛けても 37/1000 に届かない。 -/
theorem no_decay_band1_fails : (37 : ℝ) / 1000 < 27 / 200 * (3 / 10) := by
  norm_num

/-- a1a2a の組立て: u = b の辺の4値 bound（帯右端3値＋増分3値が
    辺の値で書ける形）と u 単調性・超モジュラ性から、帯内の全 u で
    6 bound が従う。辺の4値の区間認定が残る本体（新葉 a1a2a1）。 -/
theorem strip_bounds_of_edge {W : ℝ → ℝ → ℝ} {a b : ℝ}
    (hmono : ∀ v : ℝ, MonotoneOn (fun u => W u v) (Set.Icc a b))
    (hsuper : ∀ u₁ u₂ v₁ v₂ : ℝ, u₁ ≤ u₂ →
      W u₁ v₂ - W u₁ v₁ ≤ W u₂ v₂ - W u₂ v₁)
    (hb : b ∈ Set.Icc a b)
    (h1 : W b (3 / 10) ≤ 623 / 1000)
    (h2 : W b (3 / 5) ≤ 652 / 1000)
    (h3 : W b (177 / 200) ≤ 673 / 1000)
    (d1 : W b (3 / 10) - W b 0 ≤ 37 / 1000)
    (d2 : W b (3 / 5) - W b (3 / 10) ≤ 293 / 10000)
    (d3 : W b (177 / 200) - W b (3 / 5) ≤ 213 / 10000)
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    W u (3 / 10) ≤ 623 / 1000 ∧ W u (3 / 5) ≤ 652 / 1000
      ∧ W u (177 / 200) ≤ 673 / 1000
      ∧ W u (3 / 10) - W u 0 ≤ 37 / 1000
      ∧ W u (3 / 5) - W u (3 / 10) ≤ 293 / 10000
      ∧ W u (177 / 200) - W u (3 / 5) ≤ 213 / 10000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_right_edge (hmono _) hu hb) h1
  · exact le_trans (le_right_edge (hmono _) hu hb) h2
  · exact le_trans (le_right_edge (hmono _) hu hb) h3
  · exact le_trans (increment_le_right_edge (v₁ := 0) (v₂ := 3 / 10)
      (fun u₁ u₂ h => hsuper u₁ u₂ 0 (3 / 10) h) hu.2) d1
  · exact le_trans (increment_le_right_edge (v₁ := 3 / 10) (v₂ := 3 / 5)
      (fun u₁ u₂ h => hsuper u₁ u₂ (3 / 10) (3 / 5) h) hu.2) d2
  · exact le_trans (increment_le_right_edge (v₁ := 3 / 5) (v₂ := 177 / 200)
      (fun u₁ u₂ h => hsuper u₁ u₂ (3 / 5) (177 / 200) h) hu.2) d3

end CFT.R2PhiAuxAMonoReduce
