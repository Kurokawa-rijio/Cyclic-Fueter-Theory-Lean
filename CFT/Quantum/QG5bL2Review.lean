/-
  QG5b 跳ね返りの位相 α の物理的な繰り込み条件・第2段 (b) (2026-11-22 夜間):
  L2 の見直し —— ConformalFrameOmega の量子化 3π²/g² = n + 1/2 に
  YM の零点を入れると何が変わるか

  【訂正 2026-11-25（点検）】交換関係の規格化の誤り。作用の規格化
  （命題帳 QG5：ħ_eff = 4Għ/(3π)、β = ℓ²/ħ_eff = 3π²/g²）からは
  [f, π] = i/(2β) であり、YM の準位 ε_n は β によって変わる。下の
  E₀ ≈ 1.1378 は [f, π] = i（β = 1/2 に相当）の値で、他の β には使えない。
  正しくは β = 7/2 で β·ε₀ ≈ 0.960、最低二準位は ε ≈ 0.2743 と 0.2747 で
  ほぼ縮退する（二つの真空 f = ±1 の間のトンネル分裂）。弱結合 β → ∞ で
  β·ε_n → 1, 1, 3, 3, 5, 5, …（数値で確認）。この段の数値と、それを仮定に
  した定理は算術としては正しいが、物理の値としては使わないこと。

  命題帳 QG5b-2b / L2: `ConformalFrameOmega.quantized` は仮定
  `h : 3 * π ^ 2 / g ^ 2 = n + 1 / 2`（すなわち β = n + 1/2）を
  前提にしているが、その仮定は YM エネルギーを古典の帽子の値
  E_YM = 3π²/g²（ε = 1、トールマン）のまま置いたものである。
  モジュールの頭注にも「演算子の順序で ½ はずれうる、YM の量子化は
  していない、ミニ超空間への切り詰め」と明記されている。
  ここでは一様モードの YM ハミルトニアン Ĥ_YM = π² + (1−f²)² の
  基底エネルギー E₀ ∈ (1.1377, 1.1379)（QG5b-2a の数値診断による
  区間。区間そのものは Lean での証明ではなく、以下の定理はすべて
  この区間を仮定として条件付きで述べる）を入れた場合の、量子化条件
  の変化を形式化する。

  結論:
  * 量子化条件は β·E₀ = n + 1/2 となり、β = (n + 1/2)/E₀ < n + 1/2。
    すなわち古典の β = n + 1/2 は成り立たず、β は 1/E₀ ≈ 0.879 倍
    にずれる（`qg5b_quantum_constraint_beta`、
    `qg5b_beta_below_half_int`、`qg5b_beta_ne_half_int`）。
  * 古典の β = n + 1/2 を保ったままでは c₀ = βE₀ は (n+1/2) から
    (n+1/2)·0.1377〜(n+1/2)·0.1379 だけずれ、n = 3 では 0.48 ほど
    ずれる（`qg5b_classical_c0_shift`）。これが L2 の言う「YM の
    零点を入れると古典極限と整合しない」の定量化である。
  * 長さの関係も ℓ² = 4πG/g² から ℓ² = E₀·(4πG/g²) にずれる
    （`qg5b_length_shift`、`energy_balance` の E₀ 版）。
  * 修正された量子化 βE₀ = n + 1/2 を課せば、c₀ = n + 1/2 となって
    一周期の位相は −1（スピノル的な場合）になる
    （`qg5b_corrected_phase_neg_one`）。すなわち零点を入れて条件を
    保つなら、選択はスピノル的な場合に固定される。
  * n = 3 の場合、修正された β ∈ (3.0758, 3.0765)
    （`qg5b_n3_corrected_beta`）。

  未決定の点（この段では決めない）:
  * どちらの量子化（古典 β = n+1/2 か、修正 βE₀ = n+1/2 か）を採用
    するかは、QG5b-2c（F4 の全場の零点エネルギーの寄与）との照合と
    本人の判断に委ねる。QG5b は引き続き「着手」。
  * ½ 自体の演算子順序によるずれ（頭注の注意）は、この段では扱って
    いない。順序のモデルを決めてからでないと形式化できない。
  * 全場の零点エネルギー（F4: SU(2) YM 11/40 など）は均一モードの
    E₀ とは別の寄与であり混同しない（QG5b-2c に回す）。
-/
import CFT.Quantum.QG5bCouplingChoice

open Real Complex

namespace CFT.QG5b

/-- YM の零点を入れた量子化条件 β·E₀ = n + 1/2 から、β の値と範囲 -/
theorem qg5b_quantum_constraint_beta (E0 β n : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hn : 0 ≤ n)
    (h : β * E0 = n + 1 / 2) :
    β = (n + 1 / 2) / E0 ∧ (n + 1 / 2) / 1.1379 < β ∧ β < (n + 1 / 2) / 1.1377 := by
  have hE0pos : 0 < E0 := by linarith
  have hpos : 0 < n + 1 / 2 := by linarith
  have hβ : β = (n + 1 / 2) / E0 := by
    rw [← h]; field_simp
  refine ⟨hβ, ?_, ?_⟩
  · rw [hβ]
    exact div_lt_div_of_pos_left hpos hE0pos hE0.2
  · rw [hβ]
    exact div_lt_div_of_pos_left hpos (by norm_num) hE0.1

/-- 修正された量子化のもとでは β < n + 1/2（古典の値は上から外れる） -/
theorem qg5b_beta_below_half_int (E0 β n : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hn : 0 ≤ n)
    (h : β * E0 = n + 1 / 2) :
    β < n + 1 / 2 := by
  have hpos : 0 < n + 1 / 2 := by linarith
  have hβpos : 0 < β := by
    have hE0pos : 0 < E0 := by linarith
    nlinarith [h, hpos, hE0pos]
  have hE0gt1 : (1 : ℝ) < E0 := by linarith
  have h1 : β * 1 < β * E0 := mul_lt_mul_of_pos_left hE0gt1 hβpos
  rw [mul_one, h] at h1
  exact h1

/-- 修正された量子化のもとでは古典の β = n + 1/2 は成り立たない -/
theorem qg5b_beta_ne_half_int (E0 β n : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hn : 0 ≤ n)
    (h : β * E0 = n + 1 / 2) :
    β ≠ n + 1 / 2 := by
  have hlt := qg5b_beta_below_half_int E0 β n hE0 hn h
  exact ne_of_lt hlt

/-- 古典の β = n + 1/2 を保ったままでは、c₀ = βE₀ は (n+1/2) から
    (n+1/2)·0.1377〜(n+1/2)·0.1379 だけずれる（L2 の「古典極限と
    整合しない」の定量化）。n = 3 ではずれは 0.48195〜0.48265。 -/
theorem qg5b_classical_c0_shift (E0 β n : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (hn : 0 ≤ n)
    (hβ : β = n + 1 / 2) :
    (n + 1 / 2) * 1.1377 < β * E0 ∧ β * E0 < (n + 1 / 2) * 1.1379
      ∧ (n + 1 / 2) * 0.1377 < β * E0 - (n + 1 / 2)
      ∧ β * E0 - (n + 1 / 2) < (n + 1 / 2) * 0.1379 := by
  have hpos : 0 < n + 1 / 2 := by linarith
  have hlo : (n + 1 / 2) * 1.1377 < β * E0 := by
    rw [hβ]; exact mul_lt_mul_of_pos_left hE0.1 hpos
  have hhi : β * E0 < (n + 1 / 2) * 1.1379 := by
    rw [hβ]; exact mul_lt_mul_of_pos_left hE0.2 hpos
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [hβ]
    nlinarith [mul_pos hpos (show (0 : ℝ) < E0 - 1 - 0.1377 by linarith)]
  · rw [hβ]
    nlinarith [mul_pos hpos (show (0 : ℝ) < 1.1379 - E0 by linarith)]

/-- YM の零点を入れたハミルトン拘束:−(3π/4G)ℓ² + E₀·(3π²/g²) = 0
    ⟺ ℓ² = E₀·(4πG/g²)。古典の ℓ² = 4πG/g² は E₀ 倍にずれる。 -/
theorem qg5b_length_shift (G g l E0 : ℝ) (hG : G ≠ 0) (hg : g ≠ 0) :
    -(3 * π / (4 * G)) * l ^ 2 + E0 * (3 * π ^ 2 / g ^ 2) = 0
      ↔ l ^ 2 = E0 * (4 * π * G / g ^ 2) := by
  have hπ := pi_pos.ne'
  have hc : 3 * π / (4 * G) ≠ 0 :=
    div_ne_zero (mul_ne_zero three_ne_zero hπ) (mul_ne_zero four_ne_zero hG)
  have e : -(3 * π / (4 * G)) * l ^ 2 + E0 * (3 * π ^ 2 / g ^ 2)
      = (3 * π / (4 * G)) * (E0 * (4 * π * G / g ^ 2) - l ^ 2) := by
    field_simp; ring
  rw [e, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hc
    · linarith
  · intro h; right; linarith

/-- n = 3 の場合、修正された β ∈ (3.0758, 3.0765)（古典の 7/2 ではない） -/
theorem qg5b_n3_corrected_beta (E0 β : ℝ)
    (hE0 : (1.1377 : ℝ) < E0 ∧ E0 < 1.1379) (h : β * E0 = 7 / 2) :
    (3.0758 : ℝ) < β ∧ β < 3.0765 := by
  have hβpos : 0 < β := by
    have hE0pos : 0 < E0 := by linarith
    nlinarith [h, hE0pos]
  have h1 : β * E0 < β * 1.1379 := mul_lt_mul_of_pos_left hE0.2 hβpos
  have h2 : β * 1.1377 < β * E0 := mul_lt_mul_of_pos_left hE0.1 hβpos
  rw [h] at h1 h2
  constructor
  · have hn1 : (3.0758 : ℝ) * 1.1379 < 7 / 2 := by norm_num
    linarith
  · have hn2 : (7 : ℝ) / 2 < 3.0765 * 1.1377 := by norm_num
    linarith

/-- 修正された量子化 βE₀ = n + 1/2 を課せば c₀ = n + 1/2 となり、
    一周期の位相は −1（スピノル的な場合）。零点を入れて条件を保つ
    なら、選択はスピノル的な場合に固定される。 -/
theorem qg5b_corrected_phase_neg_one (l hbar E0 : ℝ) (hh : hbar ≠ 0) (n : ℤ)
    (h : qg5bBeta l hbar * E0 = (n : ℝ) + 1 / 2) :
    Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * (qg5bC0 l E0 hbar : ℂ)) = -1 := by
  have hc0 : qg5bC0 l E0 hbar = qg5bBeta l hbar * E0 := qg5b_c0_eq_beta_mul_E l E0 hbar hh
  rw [qg5b_full_period_neg_one_iff]
  refine ⟨n, ?_⟩
  rw [hc0, h]
  push_cast
  ring

end CFT.QG5b
