/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段 (2026-11-22):
  部分分数展開の極限 (3b-2b) の第2段の第1段 — 部分分数級数の一様収束 (M-判定法)

  命題帳 QG7b-3b-2b-2: 微分との交換 (P_N → sin πz/(πz) の一様収束から
  g'/g = tsum を得る段) の第1段として、部分分数級数
  Σ_{j≥1} 2z/(z² - j²) の部分和が、整数を避ける閉球の上で一様に tsum に
  収束することを Lean で形式化する。道具は Mathlib の M-判定法
  `tendstoUniformlyOn_tsum_nat`。

  構成:
    (i) qg7b_dist_nonzero_int_pos: w が 0 でない整数でないなら、
        w から 0 でない整数までの距離は正 (δ > 0)。
        有限集合 {k : ℤ | |k| ≤ N} (N = ⌈‖w‖⌉₊ + 1) 上の最小値と、
        遠い整数に対する下界 1 による。
    (ii) qg7b_pf_term_norm_le_ball: 球の上の項の一様評価 (小さい j 用)。
        球が整数から δ/2 以上離れていれば ‖2z/(z² - j²)‖ ≤ 8R/δ²
        (R = ‖w‖ + r)。分母は ‖z - j‖·‖z + j‖ ≥ (δ/2)²。
    (iii) qg7b_pf_series_tendstoUniformlyOn: 主定理。優関数を
        u j = (j+1 ≤ 2R なら 8R/δ²、そうでなければ (8R/3)·(1/(j+1)²))
        と置く。小さい j には (ii)、大きい j には前段の
        qg7b_pf_term_norm_le を使う。u の総和可能性は p-級数への
        シフト (summable_nat_add_iff) による。

  評価式と一様収束は数値で照合済み
  (w = 0.3+0.2i、δ ≈ 0.728、r = δ/2 で、小さい j の評価 8R/δ² ≈ 10.94 は
   球上の最大値 2.19 を抑え、大きい j の評価 (8R/3)/j² も j ≥ 2 で有効。
   sup|S_N - S| は M-判定法の尾の評価の範囲内)。
  微分との交換の残り (Euler 積 P_N の一様収束と組立て) は次の段に回す。
  定理 3 件。
-/
import CFT.Quantum.QG7bPartialFractionsLimit
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- w が 0 でない整数でないなら、w から 0 でない整数までの距離は正。
    有限集合 {k : ℤ | |k| ≤ N} (N = ⌈‖w‖⌉₊ + 1) 上の最小値と、
    遠い整数に対する下界 1 による。 -/
theorem qg7b_dist_nonzero_int_pos {w : ℂ}
    (hw : ∀ j : ℕ, w ^ 2 ≠ ((j : ℂ) + 1) ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖ := by
  classical
  -- w は 0 でない整数と一致しない
  have hne : ∀ k : ℤ, k ≠ 0 → w ≠ (k : ℂ) := by
    intro k hk h
    have hm : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hsq : (k : ℂ) ^ 2 = (((k.natAbs - 1 : ℕ) : ℂ) + 1) ^ 2 := by
      have h1 : ((k.natAbs : ℤ) : ℂ) = ((k.natAbs - 1 : ℕ) : ℂ) + 1 := by
        have hsub : (k.natAbs - 1) + 1 = k.natAbs := Nat.sub_add_cancel hm
        have h2 : ((k.natAbs - 1 : ℕ) : ℂ) + 1 = ((k.natAbs : ℕ) : ℂ) := by
          have hsub' : ((k.natAbs - 1 : ℕ) : ℤ) + 1 = (k.natAbs : ℤ) := by omega
          exact_mod_cast hsub'
        rw [h2]
        exact Int.cast_natCast _
      have h2 : (k : ℂ) ^ 2 = ((k.natAbs : ℤ) : ℂ) ^ 2 := by
        rw [pow_two, pow_two]
        have h3 := Int.natAbs_mul_self (a := k)
        have h4 : (((k.natAbs * k.natAbs : ℕ) : ℤ) : ℂ)
            = ((k.natAbs : ℤ) : ℂ) * ((k.natAbs : ℤ) : ℂ) := by
          push_cast
          ring
        rw [← h4]
        exact_mod_cast h3.symm
      rw [h2, h1]
    exact hw (k.natAbs - 1) (by rw [h, hsq])
  -- N := ⌈‖w‖⌉₊ + 1
  set N : ℕ := ⌈‖w‖⌉₊ + 1 with hNdef
  have hNge : ‖w‖ + 1 ≤ (N : ℝ) := by
    have h1 : ‖w‖ ≤ (⌈‖w‖⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈‖w‖⌉₊ : ℕ) : ℝ) + 1 = (N : ℝ) := by
      simp only [hNdef]
      push_cast
      ring
    linarith
  have hN1 : (1 : ℤ) ≤ (N : ℤ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by linarith [norm_nonneg w]
    exact_mod_cast h1
  set S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k => k ≠ 0) with hSdef
  have hSne : S.Nonempty := by
    refine ⟨1, ?_⟩
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hN1⟩, one_ne_zero⟩
  obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S (fun k : ℤ => ‖w - (k : ℂ)‖) hSne
  have ha0 : a ≠ 0 := (Finset.mem_filter.mp haS).2
  have hδ0 : 0 < ‖w - (a : ℂ)‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr (hne a ha0)
  refine ⟨min 1 ‖w - (a : ℂ)‖, lt_min (by norm_num) hδ0, min_le_left _ _, ?_⟩
  intro k hk
  by_cases hkS : k ∈ S
  · exact le_trans (min_le_right _ _) (hamin k hkS)
  · have hkIcc : k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro hmem
      exact hkS (Finset.mem_filter.mpr ⟨hmem, hk⟩)
    rw [Finset.mem_Icc] at hkIcc
    have hkR : (N : ℝ) < |(k : ℝ)| := by
      have hcases : k < -(N : ℤ) ∨ (N : ℤ) < k := by omega
      rcases hcases with h | h
      · have hcast : (k : ℝ) < -(N : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith : (k : ℝ) < 0)]
        linarith
      · have hcast : (N : ℝ) < (k : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ))]
        linarith
    have h1 : |(k : ℝ)| - ‖w‖ ≤ ‖w - (k : ℂ)‖ := by
      have h := norm_sub_norm_le (k : ℂ) w
      rw [Complex.norm_intCast, norm_sub_rev] at h
      exact h
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| - ‖w‖ := by linarith [hkR, hNge]
    exact le_trans (min_le_left _ _) (le_trans h2 h1)

/-- 球の上の項の一様評価 (小さい j 用): 球が整数から δ/2 以上離れていれば
    ‖2z/(z² - j²)‖ ≤ 8R/δ² (R = ‖w‖ + r)。
    分母は ‖z² - j²‖ = ‖z - j‖·‖z + j‖ ≥ (δ/2)²。 -/
theorem qg7b_pf_term_norm_le_ball {w z : ℂ} {r δ : ℝ}
    (hz : z ∈ Metric.closedBall w r) (hr0 : 0 < r) (hδ : 0 < δ) (hr : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) (j : ℕ) :
    ‖2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2)‖ ≤ 8 * (‖w‖ + r) / δ ^ 2 := by
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hzR : ‖z‖ ≤ ‖w‖ + r := by
    have hdist := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hdist
    have h := norm_sub_norm_le z w
    linarith
  have hzw : ‖z - w‖ ≤ r := by
    have hdist := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm] at hdist
  -- 三角不等式: ‖z - c‖ ≥ ‖w - c‖ - ‖z - w‖
  have htri : ∀ c : ℂ, ‖w - c‖ - ‖z - w‖ ≤ ‖z - c‖ := by
    intro c
    have hrev : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
    have hle : ‖w - c‖ ≤ ‖z - w‖ + ‖z - c‖ := by
      have heq : w - c = (w - z) + (z - c) := by abel
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [heq]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ = ‖z - w‖ + ‖z - c‖ := by rw [hrev]
    linarith
  have h1 : δ / 2 ≤ ‖z - ((j : ℂ) + 1)‖ := by
    have h := hsep ((j : ℤ) + 1) (by omega)
    have e : (((j : ℤ) + 1 : ℤ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
    rw [e] at h
    have := htri ((j : ℂ) + 1)
    linarith
  have h2 : δ / 2 ≤ ‖z + ((j : ℂ) + 1)‖ := by
    have h := hsep (-((j : ℤ) + 1)) (by omega)
    have e : (((-((j : ℤ) + 1) : ℤ)) : ℂ) = -((j : ℂ) + 1) := by push_cast; ring
    rw [e] at h
    have hsub : z + ((j : ℂ) + 1) = z - (-((j : ℂ) + 1)) := by abel
    rw [hsub]
    have := htri (-((j : ℂ) + 1))
    linarith
  have hden : δ ^ 2 / 4 ≤ ‖z ^ 2 - ((j : ℂ) + 1) ^ 2‖ := by
    rw [sq_sub_sq, norm_mul]
    have hmul := mul_le_mul h2 h1 (by linarith : (0 : ℝ) ≤ δ / 2) (norm_nonneg _)
    have heq : (δ / 2) * (δ / 2) = δ ^ 2 / 4 := by ring
    rw [heq] at hmul
    exact hmul
  have hdenpos : 0 < ‖z ^ 2 - ((j : ℂ) + 1) ^ 2‖ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < δ ^ 2 / 4) hden
  rw [norm_div, div_le_iff₀ hdenpos]
  have hnum : ‖2 * z‖ ≤ 2 * (‖w‖ + r) := by
    rw [norm_mul]
    have h2c : ‖(2 : ℂ)‖ = 2 := by
      have hcast : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_cast
      rw [hcast, Complex.norm_natCast]
      norm_cast
    rw [h2c]
    exact mul_le_mul_of_nonneg_left hzR (by norm_num)
  calc ‖2 * z‖ ≤ 2 * (‖w‖ + r) := hnum
    _ = (8 * (‖w‖ + r) / δ ^ 2) * (δ ^ 2 / 4) := by
        field_simp
        ring
    _ ≤ (8 * (‖w‖ + r) / δ ^ 2) * ‖z ^ 2 - ((j : ℂ) + 1) ^ 2‖ := by
        have hnn : (0 : ℝ) ≤ 8 * (‖w‖ + r) / δ ^ 2 := by
          apply div_nonneg
          · exact mul_nonneg (by norm_num) (by linarith [norm_nonneg w, hr0])
          · exact sq_nonneg δ
        exact mul_le_mul_of_nonneg_left hden hnn

/-- 部分分数級数の部分和は、整数を避ける閉球の上で一様に tsum に収束する
    (M-判定法)。優関数は u j = (j+1 ≤ 2R なら 8R/δ²、そうでなければ
    (8R/3)·(1/(j+1)²))。小さい j には球の評価、大きい j には前段の
    qg7b_pf_term_norm_le を使う。 -/
theorem qg7b_pf_series_tendstoUniformlyOn {w : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) :
    TendstoUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∑ j ∈ Finset.range N, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      (fun z : ℂ => ∑' j : ℕ, 2 * z / (z ^ 2 - ((j : ℂ) + 1) ^ 2))
      atTop (Metric.closedBall w r) := by
  classical
  set R : ℝ := ‖w‖ + r with hRdef
  have hR : 0 < R := by
    have : (0 : ℝ) ≤ ‖w‖ := norm_nonneg w
    simp only [hRdef]
    linarith
  -- 優関数
  set u : ℕ → ℝ := fun j => if (j : ℝ) + 1 ≤ 2 * R then 8 * R / δ ^ 2
    else (8 * R / 3) * (1 / ((j : ℝ) + 1) ^ 2) with hudef
  have hu : Summable u := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R)
    have hshift : Summable fun j : ℕ => u (j + N₀) := by
      have hEq : (fun j : ℕ => u (j + N₀))
          = fun j : ℕ => (8 * R / 3) * (1 / (((j : ℝ) + (N₀ : ℝ)) + 1) ^ 2) := by
        funext j
        have hj : ¬ (((j + N₀ : ℕ) : ℝ) + 1 ≤ 2 * R) := by
          have hle : (2 * R) < (N₀ : ℝ) := hN₀
          have hcast : ((j + N₀ : ℕ) : ℝ) = (j : ℝ) + (N₀ : ℝ) := by push_cast; ring
          rw [hcast]
          have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        simp only [hudef, if_neg hj]
        push_cast
        ring
      rw [hEq]
      have hbase : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have hshift2 : Summable fun j : ℕ => (1 : ℝ) / ((j : ℝ) + (N₀ : ℝ) + 1) ^ 2 := by
        apply ((summable_nat_add_iff (N₀ + 1)).mpr hbase).congr
        intro j
        push_cast
        ring
      exact hshift2.mul_left _
    exact (summable_nat_add_iff N₀).mp hshift
  apply tendstoUniformlyOn_tsum_nat hu
  intro j z hz
  by_cases hj : (j : ℝ) + 1 ≤ 2 * R
  · simp only [hudef, if_pos hj]
    exact qg7b_pf_term_norm_le_ball hz hr hδ hrδ hsep j
  · have hjR : 2 * R < ((j : ℝ) + 1) := lt_of_not_ge hj
    have hzR : ‖z‖ ≤ R := by
      have hdist := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at hdist
      have htri := norm_sub_norm_le z w
      simp only [hRdef]
      linarith
    have hbound := qg7b_pf_term_norm_le (z := z) (R := R) (n := j + 1) hzR
      (by push_cast; exact hjR)
    have e1 : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [e1, e2] at hbound
    simp only [hudef, if_neg hj]
    exact hbound

end CFT.QG7b
