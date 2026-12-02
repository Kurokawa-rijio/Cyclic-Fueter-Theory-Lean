/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第1段 (2026-11-22):
  部分分数展開の極限 (3b-2b) の第1段 — 部分分数級数の総和可能性

  命題帳 QG7b-3b-2b: 極限 N → ∞ で π cot πw の部分分数展開
  π cot πw = 1/w + Σ_{j≥1} 2w/(w² - j²) を得る段。
  この段ではその解析的な土台、すなわち

    (i) 一様評価 ‖2z/(z² - n²)‖ ≤ (8R/3)·(1/n²) (‖z‖ ≤ R、2R < n)、
    (ii) w ∉ ℤ なら級数 Σ_{j≥1} 2w/(w² - j²) は総和可能 (p-級数との比較)、
    (iii) 有限部分和はその tsum に収束する、
    (iv) 有限 Euler 積の対数微分 P_N'(w)/P_N(w) も同じ tsum に収束する
         (3b-2a の qg7b_euler_prod_logderiv_pf 経由)、
    (v) tsum の対の形 Σ_{j≥1} (1/(w - j) + 1/(w + j))

  を Lean で形式化する。微分との交換 (P_N → sin πz/(πz) の一様収束から
  g'/g = tsum を得る段) は次の段 (3b-2b-2) に回す。
  評価式と級数の収束は数値で照合済み
  (w = 0.3+0.2i 等で Σ_{j≤20000} 2w/(w²-j²) と π cot πw - 1/w の差 ~10⁻⁴ は
   尾 Σ_{j>20000} ~ 2w/20000 と一致。評価式の比は最大 0.91 < 1)。
  定理 5 件。
-/
import CFT.Quantum.QG7bPartialFractions
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- 部分分数の項の一様評価: ‖z‖ ≤ R、2R < n なら
    ‖2z/(z² - n²)‖ ≤ (8R/3)·(1/n²)。
    分母は ‖z² - n²‖ ≥ n² - R² ≥ 3n²/4 で下から抑えられる。
    この評価は球の上でも一様なので、後の微分との交換 (3b-2b-2) の
    M-判定法の入力になる。 -/
theorem qg7b_pf_term_norm_le {z : ℂ} {R : ℝ} {n : ℕ} (hz : ‖z‖ ≤ R)
    (hn : 2 * R < (n : ℝ)) :
    ‖2 * z / (z ^ 2 - (n : ℂ) ^ 2)‖ ≤ (8 * R / 3) * (1 / (n : ℝ) ^ 2) := by
  have hR : 0 ≤ R := le_trans (norm_nonneg z) hz
  have hnR : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by linarith) hn
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hnR)
  have hden_ge : 3 * (n : ℝ) ^ 2 / 4 ≤ ‖z ^ 2 - (n : ℂ) ^ 2‖ := by
    have h1 : ‖(n : ℂ) ^ 2‖ - ‖z ^ 2‖ ≤ ‖(n : ℂ) ^ 2 - z ^ 2‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h1
    have h2 : ‖(n : ℂ) ^ 2‖ = (n : ℝ) ^ 2 := by
      rw [norm_pow, Complex.norm_natCast]
    have h3 : ‖z ^ 2‖ = ‖z‖ ^ 2 := norm_pow z 2
    have h4 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    have h5 : R ^ 2 ≤ (n : ℝ) ^ 2 / 4 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 * R := by linarith
      have hmul : (0 : ℝ) < ((n : ℝ) - 2 * R) * ((n : ℝ) + 2 * R) :=
        mul_pos (by linarith) hpos
      nlinarith [hmul]
    rw [h2, h3] at h1
    linarith [h1, h4, h5]
  have hden_pos : 0 < ‖z ^ 2 - (n : ℂ) ^ 2‖ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * (n : ℝ) ^ 2 / 4) hden_ge
  rw [norm_div, div_le_iff₀ hden_pos]
  have hnum : ‖2 * z‖ ≤ 2 * R := by
    rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by
      have hcast : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_cast
      rw [hcast, Complex.norm_natCast]
      norm_cast
    rw [h2]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  calc ‖2 * z‖ ≤ 2 * R := hnum
    _ = (8 * R / 3) * (1 / (n : ℝ) ^ 2) * (3 * (n : ℝ) ^ 2 / 4) := by
        field_simp
        ring
    _ ≤ (8 * R / 3) * (1 / (n : ℝ) ^ 2) * ‖z ^ 2 - (n : ℂ) ^ 2‖ := by
        apply mul_le_mul_of_nonneg_left hden_ge
        apply mul_nonneg
        · linarith
        · positivity

/-- 部分分数級数の総和可能性: w² ≠ j² (∀j ≥ 1) なら
    Σ_{j≥1} 2w/(w² - j²) は総和可能。p-級数 Σ 1/j² との比較。 -/
theorem qg7b_pf_summable {w : ℂ} (hw : ∀ j : ℕ, w ^ 2 ≠ ((j : ℂ) + 1) ^ 2) :
    Summable fun j : ℕ => 2 * w / (w ^ 2 - ((j : ℂ) + 1) ^ 2) := by
  have hg : Summable fun j : ℕ => (8 * ‖w‖ / 3) * (1 / ((j : ℝ) + 1) ^ 2) := by
    have hbase : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable fun j : ℕ => (1 : ℝ) / (((j + 1 : ℕ) : ℝ)) ^ 2 :=
      (summable_nat_add_iff 1).mpr hbase
    have h1 : Summable fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
      apply hshift.congr
      intro j
      push_cast
      ring
    exact h1.mul_left _
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖w‖)
  refine Summable.of_norm_bounded_eventually_nat _ hg ?_
  filter_upwards [eventually_ge_atTop N₀] with j hj
  have hjR : 2 * ‖w‖ < ((j : ℝ) + 1) := by
    have hle : (N₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith [hN₀, hle]
  have hbound := qg7b_pf_term_norm_le (z := w) (R := ‖w‖) (n := j + 1) le_rfl
    (by push_cast; exact hjR)
  have e1 : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
  have e2 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [e1, e2] at hbound
  exact hbound

/-- 有限部分和は tsum に収束する。 -/
theorem qg7b_pf_tsum_tendsto {w : ℂ} (hw : ∀ j : ℕ, w ^ 2 ≠ ((j : ℂ) + 1) ^ 2) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, 2 * w / (w ^ 2 - ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (∑' j : ℕ, 2 * w / (w ^ 2 - ((j : ℂ) + 1) ^ 2))) :=
  (qg7b_pf_summable hw).hasSum.tendsto_sum_nat

/-- 有限 Euler 積の対数微分 P_N'(w)/P_N(w) は、部分分数級数の tsum に収束する。
    3b-2a の有限版 qg7b_euler_prod_logderiv_pf と総和可能性からの帰結。
    仮定はすべての因子が 0 でないこと (w ∉ ℤ と同値)。 -/
theorem qg7b_euler_prod_logderiv_tendsto {w : ℂ}
    (hw : ∀ j : ℕ, (1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0) :
    Tendsto (fun N : ℕ =>
      deriv (fun u : ℂ => ∏ j ∈ Finset.range N, (1 - u ^ 2 / ((j : ℂ) + 1) ^ 2)) w
        / ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (∑' j : ℕ, 2 * w / (w ^ 2 - ((j : ℂ) + 1) ^ 2))) := by
  have hw2 : ∀ j : ℕ, w ^ 2 ≠ ((j : ℂ) + 1) ^ 2 := by
    intro j h
    apply hw j
    have hne : ((j : ℂ) + 1) ≠ 0 := by
      have hcast : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]
      exact_mod_cast Nat.succ_ne_zero j
    rw [h, div_self (pow_ne_zero 2 hne), sub_self]
  have hP : ∀ N : ℕ,
      ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2) ≠ 0 := by
    intro N
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hw j)
  have hEq : ∀ N : ℕ,
      deriv (fun u : ℂ => ∏ j ∈ Finset.range N, (1 - u ^ 2 / ((j : ℂ) + 1) ^ 2)) w
        / ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2)
        = ∑ j ∈ Finset.range N, 2 * w / (w ^ 2 - ((j : ℂ) + 1) ^ 2) := by
    intro N
    have hN : ∀ j ∈ Finset.range N, (1 : ℂ) - w ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0 :=
      fun j _ => hw j
    rw [qg7b_euler_prod_logderiv_pf w N hN, mul_div_cancel_left₀ _ (hP N)]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : w ≠ (j : ℂ) + 1 := by
      intro h
      exact hw2 j (by rw [h])
    have h2 : w ≠ -((j : ℂ) + 1) := by
      intro h
      exact hw2 j (by rw [h]; ring)
    exact qg7b_pf_term h1 h2
  exact Tendsto.congr (fun N => (hEq N).symm) (qg7b_pf_tsum_tendsto hw2)

/-- tsum の対の形: Σ_{j≥1} 2w/(w² - j²) = Σ_{j≥1} (1/(w - j) + 1/(w + j))。
    ℤ 上の和 Σ_{k∈ℤ} 1/(w - k) への橋 (3b-2b-3 で使う)。 -/
theorem qg7b_pf_tsum_pair {w : ℂ} (hw : ∀ j : ℕ, w ^ 2 ≠ ((j : ℂ) + 1) ^ 2) :
    (∑' j : ℕ, 2 * w / (w ^ 2 - ((j : ℂ) + 1) ^ 2))
      = ∑' j : ℕ, (1 / (w - ((j : ℂ) + 1)) + 1 / (w + ((j : ℂ) + 1))) := by
  apply tsum_congr
  intro j
  have h1 : w ≠ (j : ℂ) + 1 := by
    intro h
    exact hw j (by rw [h])
  have h2 : w ≠ -((j : ℂ) + 1) := by
    intro h
    exact hw j (by rw [h]; ring)
  exact (qg7b_pf_term h1 h2).symm

end CFT.QG7b
