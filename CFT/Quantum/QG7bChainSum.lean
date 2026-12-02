/-
  QG7b 't Hooft 型の YM 場・第3段 (a) (2026-11-22): 鎖の和の収束と尾の評価

  命題帳 QG7b-3: U_β の鎖の和と β → 0 / ∞ の極限。
  鎖の項は 1/(ρ² + (z - kβ)²) (k ∈ ℤ)。この段では
  (i) 項の非負性・正値性、
  (ii) |z - kβ| ≥ |k|β/2 (kβ ≥ 2|z| のとき) からの比較評価
       1/(ρ²+(z-kβ)²) ≤ 4/(k²β²)、
  (iii) 伸縮和 ∑_{k=0}^{M-1} 1/(k+K+1)² ≤ 1/K - 1/(K+M) と
       有限尾の評価 (4/β²)(1/K) (数値確認済みの尾 2/(β²K) の厳密版:
       両側で 8/(β²K))、
  (iv) ℤ 上の総和可能性 (p-級数との比較)、
  (v) tsum の尾の評価 ≤ 8/(β²K) を Lean で形式化する。
  Poisson の公式そのものと β → 0 / ∞ の極限は次段 (QG7b-3b・3c) に回す。
  (Poisson の公式は数値で確認済み:
   Σ_k 1/(ρ²+(z-kβ)²) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β)-cos(2πz/β))。
   β = π/2 で係数 π/β = 2 となり U_BR = ℓ/ρ と一致。)
  定理 17 件。
-/
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open Finset

namespace CFT.QG7b

/-- 鎖の項: 1/(ρ² + (z - kβ)²)。ρ > 0、β > 0 のもとで使う。 -/
noncomputable def qg7bChainTerm (ρ z β : ℝ) (k : ℤ) : ℝ :=
  (ρ ^ 2 + (z - (k : ℝ) * β) ^ 2)⁻¹

/-- 鎖の項は非負。 -/
theorem qg7b_chain_term_nonneg {ρ z β : ℝ} (k : ℤ) :
    0 ≤ qg7bChainTerm ρ z β k := by
  unfold qg7bChainTerm
  exact inv_nonneg.mpr (add_nonneg (sq_nonneg ρ) (sq_nonneg _))

/-- 鎖の項は正 (ρ > 0 のとき)。 -/
theorem qg7b_chain_term_pos {ρ z β : ℝ} (hρ : 0 < ρ) (k : ℤ) :
    0 < qg7bChainTerm ρ z β k := by
  unfold qg7bChainTerm
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hρ 2) (sq_nonneg _))

/-- 変位の比較評価: 2|z| ≤ |t|、t ≠ 0 なら (ρ² + (z-t)²)⁻¹ ≤ 4/t²。
    |z - t| ≥ |t| - |z| ≥ |t|/2 から。 -/
theorem qg7b_chain_term_le_of_displacement {ρ z : ℝ}
    {t : ℝ} (ht : 2 * |z| ≤ |t|) (ht0 : t ≠ 0) :
    (ρ ^ 2 + (z - t) ^ 2)⁻¹ ≤ 4 / t ^ 2 := by
  have ht2 : (0:ℝ) < t ^ 2 := sq_pos_of_ne_zero ht0
  have h1 : |t| - |z| ≤ |z - t| := by
    have h := abs_sub_abs_le_abs_sub t z
    rwa [abs_sub_comm t z] at h
  have h2 : |t| / 2 ≤ |z - t| := by linarith
  have h3 : (|t| / 2) ^ 2 ≤ (z - t) ^ 2 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ |t| / 2 by positivity) h2 2
    rwa [sq_abs] at h
  have hsq : (|t| / 2) ^ 2 = t ^ 2 / 4 := by
    rw [div_pow, sq_abs]; ring
  have h4 : t ^ 2 / 4 ≤ ρ ^ 2 + (z - t) ^ 2 := by
    linarith [h3, hsq, sq_nonneg ρ]
  have h5 : (0:ℝ) < t ^ 2 / 4 := div_pos ht2 (by norm_num)
  calc (ρ ^ 2 + (z - t) ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ h5 h4
    _ = 4 / t ^ 2 := by rw [inv_div]

/-- 正の側の項の比較評価: n ≥ 1、2|z| ≤ nβ なら項 ≤ 4/(n²β²)。 -/
theorem qg7b_chain_term_le {ρ z β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : 1 ≤ n) (h : 2 * |z| ≤ (n : ℝ) * β) :
    qg7bChainTerm ρ z β (n : ℤ) ≤ 4 / ((n : ℝ) ^ 2 * β ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have habs : 2 * |z| ≤ |(n : ℝ) * β| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)), abs_of_pos hβ]
    exact h
  have hdis : (ρ ^ 2 + (z - (n : ℝ) * β) ^ 2)⁻¹ ≤ 4 / ((n : ℝ) * β) ^ 2 :=
    qg7b_chain_term_le_of_displacement (t := (n : ℝ) * β) habs
      (mul_ne_zero hn0 (ne_of_gt hβ))
  unfold qg7bChainTerm
  simp only [Int.cast_natCast]
  refine le_trans hdis ?_
  rw [mul_pow]

/-- 負の側の項の比較評価: n ≥ 1、2|z| ≤ nβ なら項 ≤ 4/(n²β²)。 -/
theorem qg7b_chain_term_neg_le {ρ z β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : 1 ≤ n) (h : 2 * |z| ≤ (n : ℝ) * β) :
    qg7bChainTerm ρ z β (-(n : ℤ)) ≤ 4 / ((n : ℝ) ^ 2 * β ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have habs : 2 * |z| ≤ |-((n : ℝ) * β)| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)),
      abs_of_pos hβ]
    exact h
  have hdis : (ρ ^ 2 + (z - -((n : ℝ) * β)) ^ 2)⁻¹ ≤ 4 / (-((n : ℝ) * β)) ^ 2 :=
    qg7b_chain_term_le_of_displacement (t := -((n : ℝ) * β)) habs
      (neg_ne_zero.mpr (mul_ne_zero hn0 (ne_of_gt hβ)))
  unfold qg7bChainTerm
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
  refine le_trans hdis ?_
  have hsq : (-((n : ℝ) * β)) ^ 2 = (n : ℝ) ^ 2 * β ^ 2 := by ring
  rw [hsq]

/-- 伸縮の一段: m ≥ 1 なら 1/(m+1)² ≤ 1/m - 1/(m+1)。 -/
theorem qg7b_one_div_sq_step {m : ℕ} (hm : 1 ≤ m) :
    (1:ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
  have hm0 : (0:ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm0' : (m : ℝ) ≠ 0 := ne_of_gt hm0
  have hm1' : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (1:ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : (1:ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) = 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
    rw [div_sub_div _ _ hm0' hm1']
    congr 1
    ring
  rw [h2] at h1
  exact h1

/-- 伸縮和: K ≥ 1 なら ∑_{k=0}^{M-1} 1/(k+K+1)² ≤ 1/K - 1/(K+M)。 -/
theorem qg7b_sum_inv_sq_le {K M : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range M, (1:ℝ) / (((k + (K + 1) : ℕ)) : ℝ) ^ 2
      ≤ 1 / (K : ℝ) - 1 / (((K + M : ℕ)) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hstep2 : (1:ℝ) / (((K + M : ℕ) : ℝ) + 1) ^ 2
        ≤ 1 / (((K + M : ℕ) : ℝ)) - 1 / (((K + M : ℕ) : ℝ) + 1) :=
      qg7b_one_div_sq_step (m := K + M) (by omega)
    have hcast1 : (((M + (K + 1) : ℕ)) : ℝ) = ((K + M : ℕ) : ℝ) + 1 := by
      push_cast; ring
    have hcast2 : (((K + (M + 1) : ℕ)) : ℝ) = ((K + M : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast1, hcast2]
    linarith [ih, hstep2]

/-- 正の側の有限尾: K ≥ 1、2|z| ≤ Kβ なら
    ∑_{k=0}^{M-1} 1/(ρ²+(z-(k+K+1)β)²) ≤ (4/β²)(1/K)。 -/
theorem qg7b_chain_tail_range {ρ z β : ℝ} (hβ : 0 < β)
    {K M : ℕ} (hK : 1 ≤ K) (h : 2 * |z| ≤ (K : ℝ) * β) :
    ∑ k ∈ Finset.range M, qg7bChainTerm ρ z β ((k + (K + 1) : ℕ) : ℤ)
      ≤ (4 / β ^ 2) * (1 / (K : ℝ)) := by
  calc ∑ k ∈ Finset.range M, qg7bChainTerm ρ z β ((k + (K + 1) : ℕ) : ℤ)
      ≤ ∑ k ∈ Finset.range M, (4 / β ^ 2) * (1 / (((k + (K + 1) : ℕ)) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        have hk1 : 1 ≤ k + (K + 1) := by omega
        have hk2 : 2 * |z| ≤ (((k + (K + 1) : ℕ)) : ℝ) * β := by
          have hle : (K : ℝ) ≤ (((k + (K + 1) : ℕ)) : ℝ) := by
            have hkk : K ≤ k + (K + 1) := by omega
            exact_mod_cast hkk
          calc 2 * |z| ≤ (K : ℝ) * β := h
            _ ≤ (((k + (K + 1) : ℕ)) : ℝ) * β :=
              mul_le_mul_of_nonneg_right hle hβ.le
        have hb := qg7b_chain_term_le (ρ := ρ) hβ hk1 hk2
        have he : (4 / β ^ 2) * (1 / (((k + (K + 1) : ℕ)) : ℝ) ^ 2)
            = 4 / ((((k + (K + 1) : ℕ)) : ℝ) ^ 2 * β ^ 2) := by
          rw [div_mul_div_comm, mul_one,
            mul_comm (β ^ 2) ((((k + (K + 1) : ℕ)) : ℝ) ^ 2)]
        rw [he]
        exact hb
    _ = (4 / β ^ 2) * ∑ k ∈ Finset.range M, (1:ℝ) / (((k + (K + 1) : ℕ)) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (4 / β ^ 2) * (1 / (K : ℝ) - 1 / (((K + M : ℕ)) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (qg7b_sum_inv_sq_le hK) (by positivity)
    _ ≤ (4 / β ^ 2) * (1 / (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hnn : (0:ℝ) ≤ 1 / (((K + M : ℕ)) : ℝ) := by positivity
        linarith

/-- 負の側の有限尾: K ≥ 1、2|z| ≤ Kβ なら
    ∑_{k=0}^{M-1} 1/(ρ²+(z+(k+K+1)β)²) ≤ (4/β²)(1/K)。 -/
theorem qg7b_chain_tail_range_neg {ρ z β : ℝ} (hβ : 0 < β)
    {K M : ℕ} (hK : 1 ≤ K) (h : 2 * |z| ≤ (K : ℝ) * β) :
    ∑ k ∈ Finset.range M, qg7bChainTerm ρ z β (-((k + (K + 1) : ℕ) : ℤ))
      ≤ (4 / β ^ 2) * (1 / (K : ℝ)) := by
  calc ∑ k ∈ Finset.range M, qg7bChainTerm ρ z β (-((k + (K + 1) : ℕ) : ℤ))
      ≤ ∑ k ∈ Finset.range M, (4 / β ^ 2) * (1 / (((k + (K + 1) : ℕ)) : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro k _
        have hk1 : 1 ≤ k + (K + 1) := by omega
        have hk2 : 2 * |z| ≤ (((k + (K + 1) : ℕ)) : ℝ) * β := by
          have hle : (K : ℝ) ≤ (((k + (K + 1) : ℕ)) : ℝ) := by
            have hkk : K ≤ k + (K + 1) := by omega
            exact_mod_cast hkk
          calc 2 * |z| ≤ (K : ℝ) * β := h
            _ ≤ (((k + (K + 1) : ℕ)) : ℝ) * β :=
              mul_le_mul_of_nonneg_right hle hβ.le
        have hb := qg7b_chain_term_neg_le (ρ := ρ) hβ hk1 hk2
        have he : (4 / β ^ 2) * (1 / (((k + (K + 1) : ℕ)) : ℝ) ^ 2)
            = 4 / ((((k + (K + 1) : ℕ)) : ℝ) ^ 2 * β ^ 2) := by
          rw [div_mul_div_comm, mul_one,
            mul_comm (β ^ 2) ((((k + (K + 1) : ℕ)) : ℝ) ^ 2)]
        rw [he]
        exact hb
    _ = (4 / β ^ 2) * ∑ k ∈ Finset.range M, (1:ℝ) / (((k + (K + 1) : ℕ)) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (4 / β ^ 2) * (1 / (K : ℝ) - 1 / (((K + M : ℕ)) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (qg7b_sum_inv_sq_le hK) (by positivity)
    _ ≤ (4 / β ^ 2) * (1 / (K : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hnn : (0:ℝ) ≤ 1 / (((K + M : ℕ)) : ℝ) := by positivity
        linarith

/-- シフトした項の比較評価 (正の側): N₀ ≥ 1、2|z|/β ≤ N₀ なら
    項 (n+N₀) ≤ (4/β²)(1/(n+1)²)。 -/
theorem qg7b_chain_term_le_shift {ρ z β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hN₀' : 2 * |z| / β ≤ (N₀ : ℝ)) {n : ℕ} :
    qg7bChainTerm ρ z β ((n + N₀ : ℕ) : ℤ)
      ≤ (4 / β ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn1 : 1 ≤ n + N₀ := by omega
  have hn2 : 2 * |z| ≤ ((n + N₀ : ℕ) : ℝ) * β := by
    have hle : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by
      have hnn : N₀ ≤ n + N₀ := by omega
      exact_mod_cast hnn
    have h1 : (2 * |z| / β) * β ≤ (N₀ : ℝ) * β :=
      mul_le_mul_of_nonneg_right hN₀' hβ.le
    rw [div_mul_cancel₀ _ (ne_of_gt hβ)] at h1
    calc 2 * |z| ≤ (N₀ : ℝ) * β := h1
      _ ≤ ((n + N₀ : ℕ) : ℝ) * β := mul_le_mul_of_nonneg_right hle hβ.le
  have hb := qg7b_chain_term_le (ρ := ρ) hβ hn1 hn2
  have hcast : (((n + N₀ : ℕ)) : ℝ) = (n : ℝ) + (N₀ : ℝ) := by push_cast; ring
  rw [hcast] at hb
  have hle : ((n : ℝ) + 1) ^ 2 * β ^ 2 ≤ ((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg β)
    apply pow_le_pow_left₀ (by positivity) _ 2
    have h1N : (1:ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    linarith
  have hpos : (0:ℝ) < ((n : ℝ) + 1) ^ 2 * β ^ 2 := by positivity
  calc qg7bChainTerm ρ z β ((n + N₀ : ℕ) : ℤ)
      ≤ 4 / (((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2) := hb
    _ ≤ 4 / (((n : ℝ) + 1) ^ 2 * β ^ 2) := by
        have e1 : (4:ℝ) / (((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2)
            = 4 * (1 / (((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2)) := by
          rw [mul_one_div]
        have e2 : (4:ℝ) / (((n : ℝ) + 1) ^ 2 * β ^ 2)
            = 4 * (1 / (((n : ℝ) + 1) ^ 2 * β ^ 2)) := by
          rw [mul_one_div]
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos hle)
          (by norm_num)
    _ = (4 / β ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [div_mul_div_comm, mul_one, mul_comm (β ^ 2) (((n : ℝ) + 1) ^ 2)]

/-- シフトした項の比較評価 (負の側): N₀ ≥ 1、2|z|/β ≤ N₀ なら
    項 -(n+N₀) ≤ (4/β²)(1/(n+1)²)。 -/
theorem qg7b_chain_term_neg_le_shift {ρ z β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀) (hN₀' : 2 * |z| / β ≤ (N₀ : ℝ)) {n : ℕ} :
    qg7bChainTerm ρ z β (-((n + N₀ : ℕ) : ℤ))
      ≤ (4 / β ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn1 : 1 ≤ n + N₀ := by omega
  have hn2 : 2 * |z| ≤ ((n + N₀ : ℕ) : ℝ) * β := by
    have hle : (N₀ : ℝ) ≤ ((n + N₀ : ℕ) : ℝ) := by
      have hnn : N₀ ≤ n + N₀ := by omega
      exact_mod_cast hnn
    have h1 : (2 * |z| / β) * β ≤ (N₀ : ℝ) * β :=
      mul_le_mul_of_nonneg_right hN₀' hβ.le
    rw [div_mul_cancel₀ _ (ne_of_gt hβ)] at h1
    calc 2 * |z| ≤ (N₀ : ℝ) * β := h1
      _ ≤ ((n + N₀ : ℕ) : ℝ) * β := mul_le_mul_of_nonneg_right hle hβ.le
  have hb := qg7b_chain_term_neg_le (ρ := ρ) hβ hn1 hn2
  have hcast : (((n + N₀ : ℕ)) : ℝ) = (n : ℝ) + (N₀ : ℝ) := by push_cast; ring
  rw [hcast] at hb
  have hle : ((n : ℝ) + 1) ^ 2 * β ^ 2 ≤ ((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg β)
    apply pow_le_pow_left₀ (by positivity) _ 2
    have h1N : (1:ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
    linarith
  have hpos : (0:ℝ) < ((n : ℝ) + 1) ^ 2 * β ^ 2 := by positivity
  calc qg7bChainTerm ρ z β (-((n + N₀ : ℕ) : ℤ))
      ≤ 4 / (((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2) := hb
    _ ≤ 4 / (((n : ℝ) + 1) ^ 2 * β ^ 2) := by
        have e1 : (4:ℝ) / (((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2)
            = 4 * (1 / (((n : ℝ) + (N₀ : ℝ)) ^ 2 * β ^ 2)) := by
          rw [mul_one_div]
        have e2 : (4:ℝ) / (((n : ℝ) + 1) ^ 2 * β ^ 2)
            = 4 * (1 / (((n : ℝ) + 1) ^ 2 * β ^ 2)) := by
          rw [mul_one_div]
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos hle)
          (by norm_num)
    _ = (4 / β ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [div_mul_div_comm, mul_one, mul_comm (β ^ 2) (((n : ℝ) + 1) ^ 2)]

/-- 鎖の項は ℕ 上で総和可能 (正の側)。p-級数 ∑ 1/n² との比較。 -/
theorem qg7b_chain_summable_nat {ρ z β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => qg7bChainTerm ρ z β (n : ℤ)) := by
  set N₀ := ⌈2 * |z| / β⌉₊ + 1 with hN₀def
  have hN₀ : 1 ≤ N₀ := by omega
  have hN₀' : 2 * |z| / β ≤ (N₀ : ℝ) := by
    have h1 := Nat.le_ceil (2 * |z| / β)
    have h2 : ((⌈2 * |z| / β⌉₊ : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      rw [hN₀def]
      have hle : ⌈2 * |z| / β⌉₊ ≤ ⌈2 * |z| / β⌉₊ + 1 := by omega
      exact_mod_cast hle
    exact le_trans h1 h2
  have hdom : Summable (fun n : ℕ => (4 / β ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1:ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (1:ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff 1).mpr h1
      refine h.congr (fun n => ?_)
      simp only [Nat.cast_add, Nat.cast_one]
    exact h2.mul_left _
  have hshift : Summable (fun n : ℕ => qg7bChainTerm ρ z β ((n + N₀ : ℕ) : ℤ)) := by
    apply Summable.of_nonneg_of_le (fun n => qg7b_chain_term_nonneg _)
      (fun n => qg7b_chain_term_le_shift hβ hN₀ hN₀')
    exact hdom
  exact (summable_nat_add_iff N₀).mp hshift

/-- 鎖の項は ℕ 上で総和可能 (負の側)。 -/
theorem qg7b_chain_summable_nat_neg {ρ z β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => qg7bChainTerm ρ z β (-(n : ℤ))) := by
  set N₀ := ⌈2 * |z| / β⌉₊ + 1 with hN₀def
  have hN₀ : 1 ≤ N₀ := by omega
  have hN₀' : 2 * |z| / β ≤ (N₀ : ℝ) := by
    have h1 := Nat.le_ceil (2 * |z| / β)
    have h2 : ((⌈2 * |z| / β⌉₊ : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      rw [hN₀def]
      have hle : ⌈2 * |z| / β⌉₊ ≤ ⌈2 * |z| / β⌉₊ + 1 := by omega
      exact_mod_cast hle
    exact le_trans h1 h2
  have hdom : Summable (fun n : ℕ => (4 / β ^ 2) * (1 / ((n : ℝ) + 1) ^ 2)) := by
    have h1 : Summable (fun n : ℕ => (1:ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (1:ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff 1).mpr h1
      refine h.congr (fun n => ?_)
      simp only [Nat.cast_add, Nat.cast_one]
    exact h2.mul_left _
  have hshift : Summable (fun n : ℕ => qg7bChainTerm ρ z β (-((n + N₀ : ℕ) : ℤ))) := by
    apply Summable.of_nonneg_of_le (fun n => qg7b_chain_term_nonneg _)
      (fun n => qg7b_chain_term_neg_le_shift hβ hN₀ hN₀')
    exact hdom
  exact (summable_nat_add_iff N₀).mp hshift

/-- 鎖の項は ℤ 上で総和可能。 -/
theorem qg7b_chain_summable {ρ z β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℤ => qg7bChainTerm ρ z β k) :=
  Summable.of_nat_of_neg (qg7b_chain_summable_nat hβ)
    (qg7b_chain_summable_nat_neg hβ)

/-- tsum の正の側の尾: K ≥ 1、2|z| ≤ Kβ なら
    ∑'_{n} 項 (n+K+1) ≤ (4/β²)(1/K)。 -/
theorem qg7b_chain_tsum_tail_pos {ρ z β : ℝ} (hβ : 0 < β)
    {K : ℕ} (hK : 1 ≤ K) (h : 2 * |z| ≤ (K : ℝ) * β) :
    ∑' n : ℕ, qg7bChainTerm ρ z β ((n + (K + 1) : ℕ) : ℤ)
      ≤ (4 / β ^ 2) * (1 / (K : ℝ)) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    exact qg7b_chain_term_nonneg _
  · intro N
    exact qg7b_chain_tail_range hβ hK h

/-- tsum の負の側の尾: K ≥ 1、2|z| ≤ Kβ なら
    ∑'_{n} 項 -(n+K+1) ≤ (4/β²)(1/K)。 -/
theorem qg7b_chain_tsum_tail_neg {ρ z β : ℝ} (hβ : 0 < β)
    {K : ℕ} (hK : 1 ≤ K) (h : 2 * |z| ≤ (K : ℝ) * β) :
    ∑' n : ℕ, qg7bChainTerm ρ z β (-((n + (K + 1) : ℕ) : ℤ))
      ≤ (4 / β ^ 2) * (1 / (K : ℝ)) := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    exact qg7b_chain_term_nonneg _
  · intro N
    exact qg7b_chain_tail_range_neg hβ hK h

/-- tsum の両側の尾: K ≥ 1、2|z| ≤ Kβ なら、対称部分和からのずれは
    0 以上 8/(β²K) 以下。すなわち切断の尾は 8/(β²K) で抑えられる。 -/
theorem qg7b_chain_tsum_tail_le {ρ z β : ℝ} (hβ : 0 < β)
    {K : ℕ} (hK : 1 ≤ K) (h : 2 * |z| ≤ (K : ℝ) * β) :
    0 ≤ ∑' k : ℤ, qg7bChainTerm ρ z β k
        - ((∑ n ∈ Finset.range (K + 1), qg7bChainTerm ρ z β (n : ℤ))
          + (∑ n ∈ Finset.range (K + 1), qg7bChainTerm ρ z β (-(n : ℤ)))
          - qg7bChainTerm ρ z β 0)
      ∧ ∑' k : ℤ, qg7bChainTerm ρ z β k
        - ((∑ n ∈ Finset.range (K + 1), qg7bChainTerm ρ z β (n : ℤ))
          + (∑ n ∈ Finset.range (K + 1), qg7bChainTerm ρ z β (-(n : ℤ)))
          - qg7bChainTerm ρ z β 0) ≤ 8 / (β ^ 2 * (K : ℝ)) := by
  have hpos : Summable (fun n : ℕ => qg7bChainTerm ρ z β (n : ℤ)) :=
    qg7b_chain_summable_nat hβ
  have hneg : Summable (fun n : ℕ => qg7bChainTerm ρ z β (-(n : ℤ))) :=
    qg7b_chain_summable_nat_neg hβ
  have hT := tsum_of_nat_of_neg hpos hneg
  have hP := sum_add_tsum_nat_add (K + 1) hpos
  have hN := sum_add_tsum_nat_add (K + 1) hneg
  have htailP : ∑' n : ℕ, qg7bChainTerm ρ z β ((n + (K + 1) : ℕ) : ℤ)
      ≤ (4 / β ^ 2) * (1 / (K : ℝ)) :=
    qg7b_chain_tsum_tail_pos hβ hK h
  have htailN : ∑' n : ℕ, qg7bChainTerm ρ z β (-((n + (K + 1) : ℕ) : ℤ))
      ≤ (4 / β ^ 2) * (1 / (K : ℝ)) :=
    qg7b_chain_tsum_tail_neg hβ hK h
  have hnnP : 0 ≤ ∑' n : ℕ, qg7bChainTerm ρ z β ((n + (K + 1) : ℕ) : ℤ) :=
    tsum_nonneg (fun n => qg7b_chain_term_nonneg _)
  have hnnN : 0 ≤ ∑' n : ℕ, qg7bChainTerm ρ z β (-((n + (K + 1) : ℕ) : ℤ)) :=
    tsum_nonneg (fun n => qg7b_chain_term_nonneg _)
  have hdiff : ∑' k : ℤ, qg7bChainTerm ρ z β k
      - ((∑ n ∈ Finset.range (K + 1), qg7bChainTerm ρ z β (n : ℤ))
        + (∑ n ∈ Finset.range (K + 1), qg7bChainTerm ρ z β (-(n : ℤ)))
        - qg7bChainTerm ρ z β 0)
      = (∑' n : ℕ, qg7bChainTerm ρ z β ((n + (K + 1) : ℕ) : ℤ))
        + (∑' n : ℕ, qg7bChainTerm ρ z β (-((n + (K + 1) : ℕ) : ℤ))) := by
    rw [hT]
    linarith [hP, hN]
  constructor
  · rw [hdiff]
    linarith [hnnP, hnnN]
  · rw [hdiff]
    have h8 : (4 / β ^ 2) * (1 / (K : ℝ)) + (4 / β ^ 2) * (1 / (K : ℝ))
        = 8 / (β ^ 2 * (K : ℝ)) := by
      have e : (4 / β ^ 2) * (1 / (K : ℝ)) = 4 / (β ^ 2 * (K : ℝ)) := by
        rw [div_mul_div_comm, mul_one]
      rw [e, ← two_mul, ← mul_div_assoc]
      norm_num
    linarith [htailP, htailN, h8]

end CFT.QG7b
