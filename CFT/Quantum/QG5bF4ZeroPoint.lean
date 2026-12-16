/-
  QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第2段 (c) :
  F4 の零点エネルギーの寄与

  【訂正 （点検）】SU(2) YM の零点は 11/40 である。11/40 は
  すでに 3 本分（3 × 11/120）なので、下の「3 本 × 11/40 = 33/40」は
  3 倍を二重にかけている。正しい和は EYM のみ 11/40 + 401/120 = 217/60、

  【訂正 （段2）】下の仮定 A の「Σ を E に足して c₀ = β·E_tot」は単位が合わない。
  c₀ は H_η（η の並進の生成子）の固有値で、E = H_η/β。F4 の Σ（単位 ħ/R）は η の単位の
  エネルギーなので c₀ に直接加わり、ずれは β·Σ ではなく Σ（一様モードの二重数えを除くと Σ − 1）。
  一様モードの調和零点が H_η で 1、F3 のモード和で ½·2 = 1 と一致することで確かめた
  （`CFT.QZ.uniform_zero_point`）。この下の β·Σ を使う定理は算術としては正しいが、物理の読みと
  しては引用しないこと。
  全場 1/240 + 11/120 + 11/40 + 401/120 = 297/80（末尾の
  `qg5b_f4_ym_value_corrected`・`qg5b_f4_eym_sum_corrected`・
  `qg5b_f4_all_sum_corrected`）。33/40 を使う既存の定理は算術としては
  正しいが、物理の値としては誤りなので引用しないこと。

  命題帳 QG5b-2c: F4 で計算済みの S³ 上の零点エネルギー（単位 ħ/R、
  ゼータ関数で繰り込み）を、c₀ = βE（β := ℓ²/ħ、QG5b-2a）の形の
  繰り込み条件に入れると何が変わるか。F4 の値そのものは命題帳から
  取る（F4 の値の再導出はこの段の範囲外）:
    スカラー 1/240、電磁場 11/120、SU(2) YM 3 本 × 11/40、重力子 401/120。

  仮定 A（η 単位での加法性）: 零点エネルギーは共形時間 η の単位
  （E_zp·R/ħ、R = a は S³ の半径。R = a のため η 単位では定数）で
  無次元の YM エネルギー E に加わる。すなわち全エネルギー
  E_tot = E_YM + Σ（Σ は下の和）に対して c₀ = β·E_tot と置く。
  この仮定のもとで、F4 の寄与による c₀ のずれは Δc₀ = β·Σ。

  結論:
  * EYM のみ（理論に入る場）の和 Σ = 33/40 + 401/120 = 25/6
    （`qg5b_f4_eym_sum`）。全場の和は 341/80（`qg5b_f4_all_sum`）。
  * β = n + 1/2 なら、ずれ β·Σ は整数にも半整数にもならない
    （`qg5b_f4_shift_eym_not_int`、`qg5b_f4_shift_eym_not_half_int`、
    全場版も同様）。端数は n ごとに 1/12, 1/4, 5/12, 7/12, 3/4,
    11/12 を巡回する（EYM の場合）。
  * 古典の E_YM = 1（トールマンにピークする波束）と合わせた全 c₀
    = β·(1 + Σ) も、整数にも半整数にもならない
    （`qg5b_f4_total_eym_not_int`、`qg5b_f4_total_eym_not_half_int`、
    全場版も同様）。よって一周期の位相は 1 にも −1 にもならない
    （`qg5b_f4_total_phase_eym_not_one`、
    `qg5b_f4_total_phase_eym_not_neg_one`、全場版も同様）。
    すなわち F4 の零点を仮定 A の形で入れると、QG5b-1 の二分岐
    （恒等写像 ⟺ c₀ ∈ ℤ、スピノル的 ⟺ c₀ ∈ ℤ+1/2）のどちらも
    古典の β = n+1/2 では成り立たない。
  * n = 3（β = 7/2）の数値: EYM のずれ 175/12 ≈ 14.583、全 c₀
    217/12 ≈ 18.083（端数 1/12）。全場のずれ 2387/160、全 c₀
    2947/160。

  未決定・注意点（この段では決めない）:
  * どちらの量子化（古典 β = n+1/2 か、修正 βE_tot = n+1/2 か）を
    採用するかは未決定。修正を課せば c₀ = n+1/2 となって一周期の
    位相は −1（スピノル的な場合）に固定されるが、修正された β は
    (n+1/2)/(1+Σ) となり、QG5b-2b と同じく古典値から大きくずれる。
    選択は未決定である。QG5b は引き続き「着手」。
  * F4 の値の端数は切断の仕方で変わる（命題帳：電磁場で 1/4 の
    ずれを確認）。したがって上の「整数・半整数にならない」という
    結論も、命題帳の F4 の値のもとでの条件付きのものである。
    端数の方式依存性が消えるかどうかは F4 のアノマリー照合
    の照合に委ねる。
  * 均一モードの二重数えの可能性: F4 の YM 11/40 は自由場の
    カシミール和で、均一モードの調和的な零点を含む可能性がある。
    一方 QG5b-2a の E₀ ≈ 1.138 は相互作用のある均一モードの
    基底エネルギーである。E₀ と F4 の YM 値を両方足すと均一モード
    を二重に数えるおそれがあるため、この段では E₀ と F4 の和を
    同時に取ることはせず、E₀ 版（2b）と F4 版（2c）を別々の条件付き
    の評価として記録する。
  * 仮定 A 自体も仮定である。零点エネルギーがミニ超空間の
    ハミルトニアンにどう入るか（ℓ²Ĥ_YM への加法の形）は、F4 の
    量子化（F1〜F3）と WDW 方程式の接続が決まってからでないと
    確定しない。
-/
import CFT.Quantum.QG5bBouncePhase

open Real Complex

namespace CFT.QG5b

/-- 【警告：誤読】33/40 は YM 零点 11/40（3 本分合計）の 3 倍の二重数えであり、正しい和は訂正版定理を参照。本定理は算術の記録として残すもので、物理的な零点の和として引用しないこと。 旧読み: 33/40 + 401/120 = 25/6（訂正版は `qg5b_f4_eym_sum_corrected` 系を参照） -/
theorem qg5b_f4_eym_sum : (33 / 40 : ℝ) + 401 / 120 = 25 / 6 := by norm_num

/-- 【警告：誤読】33/40 は YM 零点 11/40（3 本分合計）の 3 倍の二重数えであり、正しい和は訂正版定理を参照。本定理は算術の記録として残すもので、物理的な零点の和として引用しないこと。 旧読み（全場）: 1/240 + 11/120 + 33/40 + 401/120 = 341/80 -/
theorem qg5b_f4_all_sum : (1 / 240 : ℝ) + 11 / 120 + 33 / 40 + 401 / 120 = 341 / 80 := by
  norm_num

/-- 奇数 × 25 は 12 の倍数にならない（奇数と偶数のパリティ） -/
theorem qg5b_int_25_ne_mul_12 (n m : ℤ) : (2 * n + 1) * 25 ≠ m * 12 := by
  intro h; omega

/-- 奇数 × 25 は 12m + 6 の形にもならない -/
theorem qg5b_int_25_ne_mul_12_add_6 (n m : ℤ) : (2 * n + 1) * 25 ≠ m * 12 + 6 := by
  intro h; omega

/-- 奇数 × 31 は 12 の倍数にならない -/
theorem qg5b_int_31_ne_mul_12 (n m : ℤ) : (2 * n + 1) * 31 ≠ m * 12 := by
  intro h; omega

/-- 奇数 × 31 は 12m + 6 の形にもならない -/
theorem qg5b_int_31_ne_mul_12_add_6 (n m : ℤ) : (2 * n + 1) * 31 ≠ m * 12 + 6 := by
  intro h; omega

/-- 奇数 × 341 は 160 の倍数にならない -/
theorem qg5b_int_341_ne_mul_160 (n m : ℤ) : (2 * n + 1) * 341 ≠ m * 160 := by
  intro h; omega

/-- 奇数 × 341 は 160m + 80 の形にもならない -/
theorem qg5b_int_341_ne_mul_160_add_80 (n m : ℤ) : (2 * n + 1) * 341 ≠ m * 160 + 80 := by
  intro h; omega

/-- 奇数 × 421 は 160 の倍数にならない -/
theorem qg5b_int_421_ne_mul_160 (n m : ℤ) : (2 * n + 1) * 421 ≠ m * 160 := by
  intro h; omega

/-- 奇数 × 421 は 160m + 80 の形にもならない -/
theorem qg5b_int_421_ne_mul_160_add_80 (n m : ℤ) : (2 * n + 1) * 421 ≠ m * 160 + 80 := by
  intro h; omega

/-- F4（EYM）の寄与による c₀ のずれ β·(25/6) は、β = n+1/2 なら整数にならない -/
theorem qg5b_f4_shift_eym_not_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (25 / 6 : ℝ) ≠ (m : ℝ) := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 25 = m * 12 := by
    have h1 : (((2 * n + 1) * 25 : ℤ) : ℝ) = ((m * 12 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_25_ne_mul_12 n m hZ

/-- F4（EYM）の寄与による c₀ のずれ β·(25/6) は、β = n+1/2 なら半整数にもならない -/
theorem qg5b_f4_shift_eym_not_half_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (25 / 6 : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 25 = m * 12 + 6 := by
    have h1 : (((2 * n + 1) * 25 : ℤ) : ℝ) = ((m * 12 + 6 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_25_ne_mul_12_add_6 n m hZ

/-- F4（全場）の寄与による c₀ のずれ β·(341/80) は、β = n+1/2 なら整数にならない -/
theorem qg5b_f4_shift_all_not_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (341 / 80 : ℝ) ≠ (m : ℝ) := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 341 = m * 160 := by
    have h1 : (((2 * n + 1) * 341 : ℤ) : ℝ) = ((m * 160 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_341_ne_mul_160 n m hZ

/-- F4（全場）の寄与による c₀ のずれ β·(341/80) は、β = n+1/2 なら半整数にもならない -/
theorem qg5b_f4_shift_all_not_half_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (341 / 80 : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 341 = m * 160 + 80 := by
    have h1 : (((2 * n + 1) * 341 : ℤ) : ℝ) = ((m * 160 + 80 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_341_ne_mul_160_add_80 n m hZ

/-- 古典の E_YM = 1 と F4（EYM）を合わせた全 c₀ = β·(31/6) は、β = n+1/2 なら整数にならない -/
theorem qg5b_f4_total_eym_not_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (1 + 25 / 6 : ℝ) ≠ (m : ℝ) := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 31 = m * 12 := by
    have h1 : (((2 * n + 1) * 31 : ℤ) : ℝ) = ((m * 12 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_31_ne_mul_12 n m hZ

/-- 古典の E_YM = 1 と F4（EYM）を合わせた全 c₀ = β·(31/6) は、β = n+1/2 なら半整数にもならない -/
theorem qg5b_f4_total_eym_not_half_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (1 + 25 / 6 : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 31 = m * 12 + 6 := by
    have h1 : (((2 * n + 1) * 31 : ℤ) : ℝ) = ((m * 12 + 6 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_31_ne_mul_12_add_6 n m hZ

/-- 古典の E_YM = 1 と F4（全場）を合わせた全 c₀ = β·(421/80) は、β = n+1/2 なら整数にならない -/
theorem qg5b_f4_total_all_not_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (1 + 341 / 80 : ℝ) ≠ (m : ℝ) := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 421 = m * 160 := by
    have h1 : (((2 * n + 1) * 421 : ℤ) : ℝ) = ((m * 160 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_421_ne_mul_160 n m hZ

/-- 古典の E_YM = 1 と F4（全場）を合わせた全 c₀ = β·(421/80) は、β = n+1/2 なら半整数にもならない -/
theorem qg5b_f4_total_all_not_half_int (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) (m : ℤ) :
    β * (1 + 341 / 80 : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  intro h
  rw [hβ] at h
  have hZ : (2 * n + 1) * 421 = m * 160 + 80 := by
    have h1 : (((2 * n + 1) * 421 : ℤ) : ℝ) = ((m * 160 + 80 : ℤ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h1
  exact qg5b_int_421_ne_mul_160_add_80 n m hZ

/-- n = 3（β = 7/2）の場合、F4（EYM）のずれは 175/12 -/
theorem qg5b_f4_shift_eym_n3 : (7 / 2 : ℝ) * (25 / 6) = 175 / 12 := by norm_num

/-- n = 3（β = 7/2）の場合、古典 E_YM = 1 と F4（EYM）を合わせた全 c₀ は 217/12 -/
theorem qg5b_f4_total_eym_n3 : (7 / 2 : ℝ) * (31 / 6) = 217 / 12 := by norm_num

/-- n = 3（β = 7/2）の場合、F4（全場）のずれは 2387/160 -/
theorem qg5b_f4_shift_all_n3 : (7 / 2 : ℝ) * (341 / 80) = 2387 / 160 := by norm_num

/-- n = 3（β = 7/2）の場合、古典 E_YM = 1 と F4（全場）を合わせた全 c₀ は 2947/160 -/
theorem qg5b_f4_total_all_n3 : (7 / 2 : ℝ) * (421 / 80) = 2947 / 160 := by norm_num

/-- F4（EYM）を入れた全 c₀ では、一周期の位相は 1 にならない（恒等写像の場合が外れる） -/
theorem qg5b_f4_total_phase_eym_not_one (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * ↑(β * (31 / 6 : ℝ))) ≠ 1 := by
  intro h
  rw [qg5b_full_period_id_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [hβ] at hm
  have hZ : (2 * n + 1) * 31 = m * 12 := by
    have h1 : (((2 * n + 1) * 31 : ℤ) : ℝ) = ((m * 12 : ℤ) : ℝ) := by
      push_cast
      linarith [hm]
    exact_mod_cast h1
  exact qg5b_int_31_ne_mul_12 n m hZ

/-- F4（EYM）を入れた全 c₀ では、一周期の位相は −1 にもならない（スピノル的な場合も外れる） -/
theorem qg5b_f4_total_phase_eym_not_neg_one (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * ↑(β * (31 / 6 : ℝ))) ≠ -1 := by
  intro h
  rw [qg5b_full_period_neg_one_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [hβ] at hm
  have hZ : (2 * n + 1) * 31 = m * 12 + 6 := by
    have h1 : (((2 * n + 1) * 31 : ℤ) : ℝ) = ((m * 12 + 6 : ℤ) : ℝ) := by
      push_cast
      linarith [hm]
    exact_mod_cast h1
  exact qg5b_int_31_ne_mul_12_add_6 n m hZ

/-- F4（全場）を入れた全 c₀ では、一周期の位相は 1 にならない -/
theorem qg5b_f4_total_phase_all_not_one (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * ↑(β * (421 / 80 : ℝ))) ≠ 1 := by
  intro h
  rw [qg5b_full_period_id_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [hβ] at hm
  have hZ : (2 * n + 1) * 421 = m * 160 := by
    have h1 : (((2 * n + 1) * 421 : ℤ) : ℝ) = ((m * 160 : ℤ) : ℝ) := by
      push_cast
      linarith [hm]
    exact_mod_cast h1
  exact qg5b_int_421_ne_mul_160 n m hZ

/-- F4（全場）を入れた全 c₀ では、一周期の位相は −1 にもならない -/
theorem qg5b_f4_total_phase_all_not_neg_one (n : ℤ) (β : ℝ) (hβ : β = n + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * ↑(β * (421 / 80 : ℝ))) ≠ -1 := by
  intro h
  rw [qg5b_full_period_neg_one_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [hβ] at hm
  have hZ : (2 * n + 1) * 421 = m * 160 + 80 := by
    have h1 : (((2 * n + 1) * 421 : ℤ) : ℝ) = ((m * 160 + 80 : ℤ) : ℝ) := by
      push_cast
      linarith [hm]
    exact_mod_cast h1
  exact qg5b_int_421_ne_mul_160_add_80 n m hZ

/-! ### 【訂正】正しい YM の零点 11/40 による和 -/

/-- SU(2) YM の零点（自由場の近似）は電磁場 3 本分：3 × 11/120 = 11/40 -/
theorem qg5b_f4_ym_value_corrected : (3 : ℝ) * (11 / 120) = 11 / 40 := by norm_num

/-- 正しい和（EYM のみ）: 11/40 + 401/120 = 217/60 -/
theorem qg5b_f4_eym_sum_corrected : (11 / 40 : ℝ) + 401 / 120 = 217 / 60 := by norm_num

/-- 正しい和（全場）: 1/240 + 11/120 + 11/40 + 401/120 = 297/80 -/
theorem qg5b_f4_all_sum_corrected :
    (1 / 240 : ℝ) + 11 / 120 + 11 / 40 + 401 / 120 = 297 / 80 := by norm_num

/-- 既存の読み 33/40 は正しい値 11/40 のちょうど 3 倍（二重の 3 倍） -/
theorem qg5b_f4_ym_reading_is_triple : (33 / 40 : ℝ) = 3 * (11 / 40) := by norm_num

/-- 訂正後のずれ（EYM のみ）: 一様モードの二重数えを除く読みでは
    c₀ への寄与は Σ − 1 = 217/60 − 1 = 157/60 -/
theorem qg5b_f4_shift_eym_corrected : (217 / 60 : ℝ) - 1 = 157 / 60 := by norm_num

/-- 訂正後のずれ（全場）: Σ − 1 = 297/80 − 1 = 217/80 -/
theorem qg5b_f4_shift_all_corrected : (297 / 80 : ℝ) - 1 = 217 / 80 := by norm_num

/-- 訂正後のずれ 157/60 は整数でも半整数でもない
    （2 < 157/60 < 3 かつ 2 < 157/60 − 1/2 < 3）。
    旧読みのずれについての非整数性と違い、こちらが訂正値での結論である。 -/
theorem qg5b_f4_shift_eym_corrected_not_int_or_half (m : ℤ) :
    (157 / 60 : ℝ) ≠ (m : ℝ) ∧ (157 / 60 : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  constructor <;> intro h
  · have h1 : (2 : ℝ) < (m : ℝ) := by linarith [h]
    have h2 : (m : ℝ) < 3 := by linarith [h]
    have h1' : 2 < m := by exact_mod_cast h1
    have h2' : m < 3 := by exact_mod_cast h2
    omega
  · have h1 : (2 : ℝ) < (m : ℝ) := by linarith [h]
    have h2 : (m : ℝ) < 3 := by linarith [h]
    have h1' : 2 < m := by exact_mod_cast h1
    have h2' : m < 3 := by exact_mod_cast h2
    omega

/-- 訂正後のずれ 217/80 は整数でも半整数でもない
    （2 < 217/80 < 3 かつ 2 < 217/80 − 1/2 < 3） -/
theorem qg5b_f4_shift_all_corrected_not_int_or_half (m : ℤ) :
    (217 / 80 : ℝ) ≠ (m : ℝ) ∧ (217 / 80 : ℝ) ≠ (m : ℝ) + 1 / 2 := by
  constructor <;> intro h
  · have h1 : (2 : ℝ) < (m : ℝ) := by linarith [h]
    have h2 : (m : ℝ) < 3 := by linarith [h]
    have h1' : 2 < m := by exact_mod_cast h1
    have h2' : m < 3 := by exact_mod_cast h2
    omega
  · have h1 : (2 : ℝ) < (m : ℝ) := by linarith [h]
    have h2 : (m : ℝ) < 3 := by linarith [h]
    have h1' : 2 < m := by exact_mod_cast h1
    have h2' : m < 3 := by exact_mod_cast h2
    omega

end CFT.QG5b
