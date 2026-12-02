/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (a) (E2-2a)
  (2026-11-23 夜間): 接合点での W = r′ の崩れの定量化

  命題帳 E2: スピン接続型でないデータでのハミルトン拘束。E2-1 で
  一般のデータでは拘束は r″ について一次式で、接合の点 (ℓ, 0)、
  K = 2ℓ² では r″ = (1 − (1 − W²)² − 2ℓ²W′²)/(2ℓ) となり、
  二つの古典値 r″ = 0 (首) と r″ = −1/ℓ (帽子) は W′ = 0 と
  W′ = −1/ℓ の二つのデータに対応することが分かった。

  この段の問い: その二つの枝で、W = r′ は時間発展で保たれるか。
  EYMInitialData.sector_delta によれば、時間対称な瞬間での
  2 階の時間微分の差は
    Δ := W_tt − (r′)_tt
       = κN²r′(rr″ + 1 − r′²)²/r⁴
         − N′(κNr(1 − r′²)² + Nr³(2rr″ + 2r′² − 2) + r⁴N′r′)/r⁴
  である (κ = K = 8πG/g²、N は lapse、N′ はその s 微分)。
  三つの相 (平坦・S³(ℓ)・S²×ℝ(ℓ)) の上では Δ = 0 だが、その外では
  一般に Δ ≠ 0。

  この段の結論 (接合点での定量化):
  接合の点 (r, r′) = (ℓ, 0)、K = 2ℓ² では
    * 首の枝 (r″ = 0): Δ = 0。任意の lapse で保たれる
      (EYMInitialData.neck_any_lapse と一致)。
    * 帽子の枝 (r″ = −1/ℓ): Δ = 2NN′/ℓ。N′ ≠ 0 なら Δ ≠ 0 で、
      帽子側では測地的な時間 (N′ = 0) でない限り W = r′ は崩れる。
  すなわち接合点では、崩れは帽子側だけに局在する。測地的な時間では
  両枝とも Δ = 0 (r′ = 0 のため) だが、lapse の傾きが入ると帽子側
  だけが崩れる。測地的な時間での符号は Δ の符号 = r′ の符号で、
  一般のデータでは下界 |Δ| ≥ κN²ab²/R⁴ も付ける。
  具体例: K = 2、N = 1、r = 1、r′ = 1/2、r″ = 0 (測地的な時間) では
  Δ = 9/16。

  残り (E2-2b): 接合部の影響が届く領域 (接合から出る光円錐の内側)
  で W = r′ が保たれるか。数値計算が要る (EYMInitialData の頭注)。
-/
import CFT.Unification.EYMInitialData
import CFT.Junction.E2GeneralConstraint

namespace CFT.E2

open Real

/-- sector_delta の右辺: W_tt − (r′)_tt の差 Δ。
    K = κ = 8πG/g²、r0 = r、r1 = r′、r2 = r″、n0 = N、n1 = N′。 -/
noncomputable def e2Delta (K r0 r1 r2 n0 n1 : ℝ) : ℝ :=
  K * n0 ^ 2 * r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 / r0 ^ 4
    - n1 * (K * n0 * r0 * (1 - r1 ^ 2) ^ 2 + n0 * r0 ^ 3 * (2 * r0 * r2 + 2 * r1 ^ 2 - 2)
      + r0 ^ 4 * n1 * r1) / r0 ^ 4

/-- e2Delta は sector_delta の右辺そのもの -/
theorem e2_delta_eq_sector_delta (K r0 r1 r2 r3 n0 n1 n2 : ℝ) (hr : r0 ≠ 0) :
    e2Delta K r0 r1 r2 n0 n1 =
      CFT.EYM.Wtt r0 r1 r2 r3 n0 n1 -
        (((K * n0 ^ 2 * r1 * (-r1 ^ 4 + 2 * r1 ^ 2 - 1)
          + K * n0 * r0 * (2 * n0 * r1 ^ 3 * r2 - 2 * n0 * r1 * r2 + n1 * r1 ^ 4 - 2 * n1 * r1 ^ 2 + n1)
          + n0 ^ 2 * r0 ^ 2 * r1 * (-K * r2 ^ 2 - r1 ^ 2 + 1) + 2 * n0 * n1 * r0 ^ 3 * (r1 ^ 2 - 1)
          + r0 ^ 4 * (n0 ^ 2 * r3 + 3 * n0 * n1 * r2 + n1 ^ 2 * r1)) / r0 ^ 4
          + r1 * CFT.EYM.Att K r0 r1 r2 n0 n2) - r1 * CFT.EYM.Att K r0 r1 r2 n0 n2) := by
  simp only [e2Delta]
  exact (CFT.EYM.sector_delta K r0 r1 r2 r3 n0 n1 n2 hr).symm

/-- 測地的な時間 (N′ = 0): Δ = κN²r′(rr″ + 1 − r′²)²/r⁴ -/
theorem e2_delta_geodesic (K r0 r1 r2 n0 : ℝ) :
    e2Delta K r0 r1 r2 n0 0 = K * n0 ^ 2 * r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 / r0 ^ 4 := by
  simp [e2Delta]

/-- 接合点・首の枝 (r″ = 0): Δ = 0。任意の lapse で保たれる -/
theorem e2_delta_junction_neck (l n0 n1 : ℝ) (hl : l ≠ 0) :
    e2Delta (2 * l ^ 2) l 0 0 n0 n1 = 0 := by
  simp only [e2Delta]
  field_simp
  ring

/-- 接合点・帽子の枝 (r″ = −1/ℓ): Δ = 2NN′/ℓ -/
theorem e2_delta_junction_cap (l n0 n1 : ℝ) (hl : l ≠ 0) :
    e2Delta (2 * l ^ 2) l 0 (-1 / l) n0 n1 = 2 * n0 * n1 / l := by
  simp only [e2Delta]
  field_simp
  ring

/-- 帽子の枝では N ≠ 0 かつ N′ ≠ 0 なら Δ ≠ 0 -/
theorem e2_delta_junction_cap_ne_zero (l n0 n1 : ℝ) (hl : l ≠ 0) (hn0 : n0 ≠ 0)
    (hn1 : n1 ≠ 0) :
    e2Delta (2 * l ^ 2) l 0 (-1 / l) n0 n1 ≠ 0 := by
  rw [e2_delta_junction_cap l n0 n1 hl]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn0) hn1) hl

/-- 測地的な時間・三つの相の外では、Δ の符号 = r′ の符号 -/
theorem e2_delta_sign_geodesic (K r0 r1 r2 n0 : ℝ) (hK : 0 < K) (hn0 : n0 ≠ 0)
    (hr : r0 ≠ 0) (hX : r0 * r2 + 1 - r1 ^ 2 ≠ 0) :
    0 < e2Delta K r0 r1 r2 n0 0 ↔ 0 < r1 := by
  rw [e2_delta_geodesic]
  have hc : 0 < K * n0 ^ 2 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 / r0 ^ 4 := by
    have h1 : 0 < n0 ^ 2 := by positivity
    have h2 : 0 < (r0 * r2 + 1 - r1 ^ 2) ^ 2 := by positivity
    have h3 : 0 < r0 ^ 4 := by positivity
    positivity
  have e : K * n0 ^ 2 * r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 / r0 ^ 4
      = (K * n0 ^ 2 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 / r0 ^ 4) * r1 := by ring
  rw [e]
  exact mul_pos_iff_of_pos_left hc

/-- 測地的な時間での下界: |r′| ≥ a > 0、|rr″ + 1 − r′²| ≥ b、|r| ≤ R なら
    Δ ≥ κN²ab²/R⁴ -/
theorem e2_delta_lower_bound (K r0 r1 r2 n0 a b R : ℝ)
    (hK : 0 < K) (hn0 : n0 ≠ 0) (hr0 : r0 ≠ 0) (hR : 0 < R) (hrR : |r0| ≤ R)
    (hr1 : a ≤ r1) (ha : 0 < a) (hX : b ≤ |r0 * r2 + 1 - r1 ^ 2|) (hb : 0 ≤ b) :
    K * n0 ^ 2 * a * b ^ 2 / R ^ 4 ≤ e2Delta K r0 r1 r2 n0 0 := by
  rw [e2_delta_geodesic]
  have hr04 : 0 < r0 ^ 4 := by positivity
  have hR4 : 0 < R ^ 4 := by positivity
  have hleR4 : r0 ^ 4 ≤ R ^ 4 := by
    have e : r0 ^ 4 = |r0| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [e]; exact pow_le_pow_left₀ (abs_nonneg _) hrR 4
  have hX2 : b ^ 2 ≤ (r0 * r2 + 1 - r1 ^ 2) ^ 2 := by
    have e : (r0 * r2 + 1 - r1 ^ 2) ^ 2 = |r0 * r2 + 1 - r1 ^ 2| ^ 2 := by
      rw [← sq_abs]
    rw [e]; exact pow_le_pow_left₀ hb hX 2
  have hnum : a * b ^ 2 ≤ r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 :=
    mul_le_mul hr1 hX2 (sq_nonneg _) (le_trans (le_of_lt ha) hr1)
  have hK2 : 0 < K * n0 ^ 2 := by positivity
  have hnumK : (K * n0 ^ 2) * (a * b ^ 2) ≤ (K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2) :=
    mul_le_mul_of_nonneg_left hnum (le_of_lt hK2)
  have hnonneg : 0 ≤ (K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2) :=
    mul_nonneg (le_of_lt hK2) (mul_nonneg (le_trans (le_of_lt ha) hr1) (sq_nonneg _))
  calc K * n0 ^ 2 * a * b ^ 2 / R ^ 4
      = (K * n0 ^ 2) * (a * b ^ 2) / R ^ 4 := by ring
    _ ≤ (K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2) / R ^ 4 :=
        (div_le_div_iff_of_pos_right hR4).mpr hnumK
    _ ≤ (K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2) / r0 ^ 4 := by
        have h1 : (1 : ℝ) / R ^ 4 ≤ 1 / r0 ^ 4 := one_div_le_one_div_of_le hr04 hleR4
        calc (K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2) / R ^ 4
            = ((K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2)) * (1 / R ^ 4) :=
              div_eq_mul_one_div _ _
          _ ≤ ((K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2)) * (1 / r0 ^ 4) :=
              mul_le_mul_of_nonneg_left h1 hnonneg
          _ = (K * n0 ^ 2) * (r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2) / r0 ^ 4 :=
              (div_eq_mul_one_div _ _).symm
    _ = K * n0 ^ 2 * r1 * (r0 * r2 + 1 - r1 ^ 2) ^ 2 / r0 ^ 4 := by ring

/-- 具体例 (測地的な時間): K = 2、N = 1、r = 1、r′ = 1/2、r″ = 0 では Δ = 9/16 -/
theorem e2_delta_example :
    e2Delta 2 1 (1 / 2) 0 1 0 = 9 / 16 := by
  rw [e2_delta_geodesic]; norm_num

/-- 具体例 (接合点・帽子の枝): N = N′ = 1 では Δ = 2/ℓ -/
theorem e2_delta_cap_example (l : ℝ) (hl : l ≠ 0) :
    e2Delta (2 * l ^ 2) l 0 (-1 / l) 1 1 = 2 / l := by
  rw [e2_delta_junction_cap l 1 1 hl]; norm_num

/-- まとめ: 接合点では首の枝は任意の lapse で保たれ、帽子の枝は N′ ≠ 0 で崩れる -/
theorem e2_delta_summary (l n0 n1 : ℝ) (hl : l ≠ 0) :
    e2Delta (2 * l ^ 2) l 0 0 n0 n1 = 0 ∧
    e2Delta (2 * l ^ 2) l 0 (-1 / l) n0 n1 = 2 * n0 * n1 / l ∧
    (n0 ≠ 0 → n1 ≠ 0 → e2Delta (2 * l ^ 2) l 0 (-1 / l) n0 n1 ≠ 0) := by
  refine ⟨e2_delta_junction_neck l n0 n1 hl, e2_delta_junction_cap l n0 n1 hl,
    fun hn0 hn1 => ?_⟩
  exact e2_delta_junction_cap_ne_zero l n0 n1 hl hn0 hn1

end CFT.E2
