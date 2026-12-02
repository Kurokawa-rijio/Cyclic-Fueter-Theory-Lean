/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第2段の第2段 (2026-11-22):
  部分分数展開の極限 (3b-2b) の第2段の第2段 — Euler 積 P_N の一様収束の第1段:
  log 級数の一様収束と P_N = exp(部分和)

  命題帳 QG7b-3b-2b-2b: Euler 積 P_N の一様収束 (球の上で、Weierstrass 積の
  議論が要る)。この段では log への移行を行う:
    (i) qg7b_ball_sep: 球の点は ±(j+1) から δ/2 以上離れている。
    (ii) qg7b_euler_factor_ne_zero: 因子 1 - z²/(j+1)² は球の上で 0 でない。
    (iii) qg7b_log_tail_norm_le: 尾の log 項の一様評価
        ‖log(1 - z²/(J+j+1)²)‖ ≤ (3/2)R²/(J+j+1)²
        (Mathlib の Complex.norm_log_one_add_half_le_self による)。
    (iv) qg7b_log_majorant_summable: 優関数の総和可能性 (p-級数への帰着)。
    (v) qg7b_log_series_summable: 球の上の各点で log 級数は総和可能。
    (vi) qg7b_log_series_tendstoUniformlyOn: 主定理。log 級数の部分和が
        整数を避ける閉球の上で一様に tsum に収束する (M-判定法 + 有限頭部
        と尾への分割)。
    (vii) qg7b_euler_prod_eq_exp_log_sum: P_N(z) = exp(∑ log(1 - z²/(j+1)²))
        (球の上)。
  exp との合成と sin πz/(πz) との同一視は次の段 (3b-2b-2b-2) に回す。

  評価式と一様収束は数値で照合済み
  (w = 0.3+0.2i で exp(S_N) = P_N は機械精度、S_N の尾は ~R²/N。
   log の評価 ‖log(1+u)‖/‖u‖ ≤ 1.37 < 3/2)。
  定理 7 件。
-/
import CFT.Quantum.QG7bPartialFractionsUniform
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Tactic

open Finset Filter Topology

namespace CFT.QG7b

/-- 球の点は ±(j+1) から δ/2 以上離れている
    (qg7b_pf_term_norm_le_ball の分母の評価と同じ議論)。 -/
theorem qg7b_ball_sep {w z : ℂ} {r δ : ℝ}
    (hz : z ∈ Metric.closedBall w r) (hrδ : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) (j : ℕ) :
    δ / 2 ≤ ‖z - ((j : ℂ) + 1)‖ ∧ δ / 2 ≤ ‖z + ((j : ℂ) + 1)‖ := by
  have hzw : ‖z - w‖ ≤ r := by
    have hdist := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm] at hdist
  have htri : ∀ c : ℂ, ‖w - c‖ - ‖z - w‖ ≤ ‖z - c‖ := by
    intro c
    have hrev : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
    have hle : ‖w - c‖ ≤ ‖z - w‖ + ‖z - c‖ := by
      have heq : w - c = (w - z) + (z - c) := by abel
      calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by rw [heq]
        _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
        _ = ‖z - w‖ + ‖z - c‖ := by rw [hrev]
    linarith
  constructor
  · have h := hsep ((j : ℤ) + 1) (by omega)
    have e : (((j : ℤ) + 1 : ℤ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
    rw [e] at h
    have := htri ((j : ℂ) + 1)
    linarith
  · have h := hsep (-((j : ℤ) + 1)) (by omega)
    have e : (((-((j : ℤ) + 1) : ℤ)) : ℂ) = -((j : ℂ) + 1) := by push_cast; ring
    rw [e] at h
    have hsub : z + ((j : ℂ) + 1) = z - (-((j : ℂ) + 1)) := by abel
    rw [hsub]
    have := htri (-((j : ℂ) + 1))
    linarith

/-- Euler 積の因子 1 - z²/(j+1)² は球の上で 0 でない。 -/
theorem qg7b_euler_factor_ne_zero {w z : ℂ} {r δ : ℝ}
    (hz : z ∈ Metric.closedBall w r) (hδ : 0 < δ) (hrδ : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) (j : ℕ) :
    1 - z ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := qg7b_ball_sep hz hrδ hsep j
  have hD : ((j : ℂ) + 1) ≠ 0 := by
    have hnorm : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
      have e : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← norm_pos_iff, hnorm]
    positivity
  intro hzero
  have hsq : z ^ 2 = ((j : ℂ) + 1) ^ 2 := by
    have h1 : z ^ 2 / ((j : ℂ) + 1) ^ 2 = 1 := (sub_eq_zero.mp hzero).symm
    rwa [div_eq_one_iff_eq (pow_ne_zero 2 hD)] at h1
  have hmul : (z - ((j : ℂ) + 1)) * (z + ((j : ℂ) + 1)) = 0 := by
    have h : (z - ((j : ℂ) + 1)) * (z + ((j : ℂ) + 1))
        = z ^ 2 - ((j : ℂ) + 1) ^ 2 := by
      rw [sq_sub_sq]; ring
    rw [h, hsq, sub_self]
  rcases mul_eq_zero.mp hmul with h | h
  · have h0 : ‖z - ((j : ℂ) + 1)‖ = 0 := by
      rw [sub_eq_zero.mp h, sub_self, norm_zero]
    linarith
  · have hzD : z = -((j : ℂ) + 1) := add_eq_zero_iff_eq_neg.mp h
    have h0 : ‖z + ((j : ℂ) + 1)‖ = 0 := by rw [hzD, neg_add_cancel, norm_zero]
    linarith

/-- 尾の log 項の一様評価: J+j+1 > 2R なら
    ‖log(1 - z²/(J+j+1)²)‖ ≤ (3/2)R²/(J+j+1)²。
    分母は ‖z²/D²‖ ≤ R²/D² ≤ R²/(2R)² = 1/4 ≤ 1/2 から
    Complex.norm_log_one_add_half_le_self を使う。 -/
theorem qg7b_log_tail_norm_le {w : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.closedBall w r) {J : ℕ} (hJ : 2 * (‖w‖ + r) < (J : ℝ)) (j : ℕ) :
    ‖Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2)‖
      ≤ (3 / 2) * (‖w‖ + r) ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2 := by
  have hR : (0 : ℝ) < ‖w‖ + r := by linarith [norm_nonneg w]
  have hzR : ‖z‖ ≤ ‖w‖ + r := by
    have hdist := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hdist
    have h := norm_sub_norm_le z w
    linarith
  have hDpos : (0 : ℝ) < (J : ℝ) + (j : ℝ) + 1 := by
    have h1 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hDge : 2 * (‖w‖ + r) < (J : ℝ) + (j : ℝ) + 1 := by
    have h2 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hDnorm : ‖(((J + j : ℕ) : ℂ) + 1) ^ 2‖ = ((J : ℝ) + (j : ℝ) + 1) ^ 2 := by
    rw [norm_pow]
    have e : (((J + j : ℕ) : ℂ) + 1) = (((J : ℝ) + (j : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hDpos.le]
  have hu_le : ‖-(z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2)‖ ≤ (1 : ℝ) / 4 := by
    rw [norm_neg, norm_div, norm_pow, hDnorm]
    calc ‖z‖ ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2
        ≤ (‖w‖ + r) ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2 := by
          rw [div_le_div_iff_of_pos_right
            (by positivity : (0 : ℝ) < ((J : ℝ) + (j : ℝ) + 1) ^ 2)]
          exact pow_le_pow_left₀ (norm_nonneg z) hzR 2
      _ ≤ (‖w‖ + r) ^ 2 / (2 * (‖w‖ + r)) ^ 2 := by
          apply div_le_div_of_nonneg_left (sq_nonneg _)
            (by positivity : (0 : ℝ) < (2 * (‖w‖ + r)) ^ 2)
          exact pow_le_pow_left₀ (by linarith [hR.le]) hDge.le 2
      _ = 1 / 4 := by
          rw [div_eq_iff (by positivity : (2 * (‖w‖ + r)) ^ 2 ≠ 0)]
          ring
  have hlog := Complex.norm_log_one_add_half_le_self
    (z := -(z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2)) (by linarith [hu_le])
  have e1 : (1 : ℂ) + -(z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2)
      = 1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2 := by ring
  rw [e1] at hlog
  calc ‖Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2)‖
      ≤ (3 / 2) * ‖-(z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2)‖ := hlog
    _ ≤ (3 / 2) * ((‖w‖ + r) ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [norm_neg, norm_div, norm_pow, hDnorm]
        rw [div_le_div_iff_of_pos_right
          (by positivity : (0 : ℝ) < ((J : ℝ) + (j : ℝ) + 1) ^ 2)]
        exact pow_le_pow_left₀ (norm_nonneg z) hzR 2
    _ = (3 / 2) * (‖w‖ + r) ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2 := by
        rw [mul_div_assoc]

/-- 優関数 (3/2)R²/(J+j+1)² の総和可能性 (p-級数へのシフトによる)。 -/
theorem qg7b_log_majorant_summable {w : ℂ} {r : ℝ} (J : ℕ) :
    Summable fun j : ℕ => (3 / 2) * (‖w‖ + r) ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2 := by
  have hbase : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable fun j : ℕ => (1 : ℝ) / (((j + (J + 1) : ℕ) : ℝ)) ^ 2 := by
    apply ((summable_nat_add_iff (J + 1)).mpr hbase).congr
    intro j
    rfl
  have hEq : (fun j : ℕ => (3 / 2) * (‖w‖ + r) ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2)
      = fun j : ℕ => (3 / 2) * (‖w‖ + r) ^ 2 * (1 / (((j + (J + 1) : ℕ) : ℝ)) ^ 2) := by
    funext j
    rw [mul_one_div]
    congr 1
    push_cast
    ring
  rw [hEq]
  exact hshift.mul_left _

/-- 球の上の各点で log 級数 Σ log(1 - z²/(j+1)²) は総和可能。 -/
theorem qg7b_log_series_summable {w : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.closedBall w r) :
    Summable fun j : ℕ => Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2) := by
  set R : ℝ := ‖w‖ + r with hRdef
  have hR : 0 < R := by simp only [hRdef]; linarith [norm_nonneg w]
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * R)
  have htail_sum : Summable fun j : ℕ =>
      Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2) :=
    Summable.of_norm_bounded _ (qg7b_log_majorant_summable J)
      (fun j => qg7b_log_tail_norm_le hr hz hJ j)
  have htail_sum' : Summable fun j : ℕ =>
      Complex.log (1 - z ^ 2 / (((j + J : ℕ) : ℂ) + 1) ^ 2) :=
    htail_sum.congr (fun j => by rw [add_comm J j])
  exact (summable_nat_add_iff J).mp htail_sum'

/-- log 級数の部分和は、整数を避ける閉球の上で一様に tsum に収束する。
    尾の部分は M-判定法、頭部は有限和として分離する。 -/
theorem qg7b_log_series_tendstoUniformlyOn {w : ℂ} {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn
      (fun N : ℕ => fun z : ℂ =>
        ∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      (fun z : ℂ => ∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (Metric.closedBall w r) := by
  set R : ℝ := ‖w‖ + r with hRdef
  have hR : 0 < R := by simp only [hRdef]; linarith [norm_nonneg w]
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * R)
  set u : ℕ → ℝ := fun j => (3 / 2) * R ^ 2 / ((J : ℝ) + (j : ℝ) + 1) ^ 2 with hudef
  have hu : Summable u := qg7b_log_majorant_summable J
  have htail : TendstoUniformlyOn
      (fun M : ℕ => fun z : ℂ => ∑ j ∈ Finset.range M,
        Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2))
      (fun z : ℂ => ∑' j : ℕ,
        Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2))
      atTop (Metric.closedBall w r) := by
    apply tendstoUniformlyOn_tsum_nat hu
    intro j z hz
    exact qg7b_log_tail_norm_le hr hz hJ j
  rw [Metric.tendstoUniformlyOn_iff] at htail ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htail ε hε)
  refine eventually_atTop.mpr ⟨J + M₀, fun N hN z hz => ?_⟩
  have hJN : J ≤ N := le_trans (Nat.le_add_right J M₀) hN
  have hsplit : (∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      = (∑ j ∈ Finset.range J, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        + ∑ j ∈ Finset.range (N - J),
          Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hJN]
    rw [Finset.sum_range_add]
  have htsum : (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      = (∑ j ∈ Finset.range J, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        + ∑' j : ℕ, Complex.log (1 - z ^ 2 / (((J + j : ℕ) : ℂ) + 1) ^ 2) := by
    have h := sum_add_tsum_nat_add J (qg7b_log_series_summable hr hz)
    rw [← h]
    congr 1
    apply tsum_congr
    intro j
    rw [add_comm j J]
  show dist (∑' j : ℕ, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
      (∑ j ∈ Finset.range N, Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) < ε
  rw [htsum, hsplit, dist_add_left]
  exact hM₀ (N - J) (by omega) z hz

/-- Euler 積は log 級数の部分和の exp に等しい (球の上)。 -/
theorem qg7b_euler_prod_eq_exp_log_sum {w : ℂ} {r δ : ℝ}
    (hδ : 0 < δ) (hrδ : r ≤ δ / 2)
    (hsep : ∀ k : ℤ, k ≠ 0 → δ ≤ ‖w - (k : ℂ)‖) (N : ℕ) (z : ℂ)
    (hz : z ∈ Metric.closedBall w r) :
    qg7bEulerProd N z
      = Complex.exp (∑ j ∈ Finset.range N,
          Complex.log (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) := by
  unfold qg7bEulerProd
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl (fun j _ =>
    (Complex.exp_log (qg7b_euler_factor_ne_zero hz hδ hrδ hsep j)).symm)

end CFT.QG7b
