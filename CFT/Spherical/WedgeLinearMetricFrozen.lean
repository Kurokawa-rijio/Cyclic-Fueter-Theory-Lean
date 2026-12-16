import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
  小分け帳 A2-4.2.1 / A2-4.2.2（計量のみ部分系 W ≡ 0 の凍結表 K = 6〜8
  への拡張と η 依存 IVP（K = 2, 4）の比較）の厳密な代数核の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびでトールマン背景まわりの線形摂動（A1）を
  S³ 調和関数 f_k(χ) = U_k(cos χ) でモード分解した射影系（A2）で、
  YM モードを W ≡ 0 と置いた計量のみ部分系（参照系。全系の解ではない）
  の η = 0 凍結行列 A（Y'' = A Y、Y = (R_0..R_K, O_0..O_K)）は
    R ブロック: 対角のみ、A^RR_jj = -j² - 2j - 2
      （下方結合 +4(j+1) と d 行列の寄与 -4(j+1) の相殺による）
    O ブロック: A^OO_jj = -j² + 4j - 2、
      j < k 同パリティで 8(j+1)（下方結合 4(j+1) + 2·mOmOm の
      2·2(j+1)）、j > k 同パリティで 4(k+1)、逆パリティで 0
    R↔O 結合: 同パリティのみ（重なり積分のパリティ選択則）
  よって凍結系は偶数モードと奇数モードに分離する。
  凍結成長率（max Re √λ）の数値表 K = 1..8 と η 依存 IVP の値は
  数値診断であり、本モジュールには入れない
  （検証記録、検証 `a2_4_2/検証スクリプト`。
  行列成分は有理数・1/π の厳密値で組み、K = 1..5 の既記録値を再現。
  K = 6, 7, 8 の成長率は 4.981161・5.845120・6.673189 と増大が続き、
  Re λ > 0 の数は 2・2・2。K 非収束のため成長率の主張には使わない）。
  本モジュールは成分公式・パリティ分離・トレースの閉形式を形式化する。
  重なり積分の評価そのものは範囲外。
-/

namespace CFT.WedgeLinear

open Finset

set_option maxHeartbeats 0

/-- 計量のみ凍結行列の R ブロック成分 A^RR[j,k]（η = 0）。 -/
def metricFrozenRR (j k : ℕ) : ℝ :=
  if j = k then -(j : ℝ) ^ 2 - 2 * j - 2 else 0

/-- 計量のみ凍結行列の O ブロック成分 A^OO[j,k]（η = 0）。 -/
def metricFrozenOO (j k : ℕ) : ℝ :=
  if j = k then -(j : ℝ) ^ 2 + 4 * j - 2
  else if Odd (j + k) then 0
  else if j < k then 8 * (j + 1)
  else 4 * (k + 1)

theorem metricFrozenRR_diag (j : ℕ) :
    metricFrozenRR j j = -(j : ℝ) ^ 2 - 2 * j - 2 := by
  simp [metricFrozenRR]

theorem metricFrozenRR_offdiag {j k : ℕ} (h : j ≠ k) :
    metricFrozenRR j k = 0 := by
  simp [metricFrozenRR, h]

/-- R 対角は全 j で負（R ブロック単独では成長なし）。 -/
theorem metricFrozenRR_diag_neg (j : ℕ) : metricFrozenRR j j < 0 := by
  rw [metricFrozenRR_diag]
  have h1 : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
  have h2 : (0 : ℝ) ≤ 2 * j := by positivity
  linarith

theorem metricFrozenOO_diag (j : ℕ) :
    metricFrozenOO j j = -(j : ℝ) ^ 2 + 4 * j - 2 := by
  simp [metricFrozenOO]

/-- O ブロック上三角（j < k、同パリティ）は 8(j+1)：
    下方結合 4(j+1) と 2·mOmOm = 4(j+1) の和。これが凍結固有値の
    K 増大の源（A2-6.2・A2-7.3.4a）。 -/
theorem metricFrozenOO_upper {j k : ℕ} (hjk : j < k) (hpar : Even (j + k)) :
    metricFrozenOO j k = 8 * (j + 1) := by
  have hne : j ≠ k := ne_of_lt hjk
  have hodd : ¬ Odd (j + k) := Nat.not_odd_iff_even.mpr hpar
  simp [metricFrozenOO, hne, hodd, hjk]

/-- O ブロック下三角（j > k、同パリティ）は 4(k+1) = 2·mOmOm のみ
    （下方結合は上三角側にのみ入る）。 -/
theorem metricFrozenOO_lower {j k : ℕ} (hjk : k < j) (hpar : Even (j + k)) :
    metricFrozenOO j k = 4 * (k + 1) := by
  have hne : j ≠ k := ne_of_gt hjk
  have hodd : ¬ Odd (j + k) := Nat.not_odd_iff_even.mpr hpar
  have hnot : ¬ j < k := not_lt.mpr (le_of_lt hjk)
  simp [metricFrozenOO, hne, hodd, hnot]

/-- O ブロックは逆パリティで消える（偶奇分離）。 -/
theorem metricFrozenOO_odd {j k : ℕ} (hpar : Odd (j + k)) :
    metricFrozenOO j k = 0 := by
  by_cases h : j = k
  · subst h
    obtain ⟨m, hm⟩ := hpar
    omega
  · simp [metricFrozenOO, h, hpar]

/-- O 対角は j = 1, 2, 3 で正（1, 2, 1）、j = 0 と j ≥ 4 で負。
    対角の正値だけでは成長は決まらない（非対角 min 型結合が主因）。 -/
theorem metricFrozenOO_diag_one : metricFrozenOO 1 1 = 1 := by
  norm_num [metricFrozenOO]

theorem metricFrozenOO_diag_two : metricFrozenOO 2 2 = 2 := by
  norm_num [metricFrozenOO]

theorem metricFrozenOO_diag_three : metricFrozenOO 3 3 = 1 := by
  norm_num [metricFrozenOO]

theorem metricFrozenOO_diag_zero : metricFrozenOO 0 0 = -2 := by
  norm_num [metricFrozenOO]

theorem metricFrozenOO_diag_neg_of_ge_four {j : ℕ} (hj : 4 ≤ j) :
    metricFrozenOO j j ≤ -2 := by
  rw [metricFrozenOO_diag]
  have hjr : (4 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [sq_nonneg ((j : ℝ) - 2)]

/-- 上三角成分は下三角の対応成分のちょうど 2 倍（非対称性）。
    j < k 同パリティで A^OO[j,k] = 2 · A^OO[k,j]。 -/
theorem metricFrozenOO_upper_eq_two_lower {j k : ℕ} (hjk : j < k)
    (hpar : Even (j + k)) :
    metricFrozenOO j k = 2 * metricFrozenOO k j := by
  rw [metricFrozenOO_upper hjk hpar,
    metricFrozenOO_lower hjk (by rwa [add_comm k j])]
  push_cast
  ring

/-- 凍結行列のトレース（R 対角 + O 対角、j = 0..K）の閉形式。
    成長率の K 増大はトレースではなく非対角結合による。 -/
theorem metricFrozen_trace (K : ℕ) :
    (∑ j ∈ range (K + 1), (metricFrozenRR j j + metricFrozenOO j j))
      = -2 * (K + 1) * ((K : ℝ) ^ 2 - K + 6) / 3 := by
  induction K with
  | zero => norm_num [metricFrozenRR, metricFrozenOO]
  | succ K ih =>
    rw [sum_range_succ, ih]
    rw [metricFrozenRR_diag, metricFrozenOO_diag]
    push_cast
    ring

end CFT.WedgeLinear
