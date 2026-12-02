/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第1段 (2026-11-22): Poisson の公式の両辺の計算部分

  命題帳 QG7b-3: U_β の鎖の和と β → 0 / ∞ の極限。Poisson の公式
    Σ_{k∈ℤ} 1/(ρ² + (z - kβ)²) = (π/(βρ))·sinh(2πρ/β)/(cosh(2πρ/β) - cos(2πz/β))
  の Lean への形式化は、部分分数展開 Σ_k 1/(w - k) = π cot πw (重い解析の核心) を
  除いて、次の三つの計算に分かれる。この段ではその三つを形式化する。
  (A) 双対の幾何級数和: 0 ≤ r < 1 のとき
      Σ_{n∈ℤ} r^|n|·e^{inθ} = (1 - r²)/(1 - 2r cos θ + r²)。
      (Poisson の公式のフーリエ側。|r e^{iθ}| = r < 1 の幾何級数二つに分ける。)
  (B) cot の差: v > 0、w₊ = u + iv、w₋ = u - iv、r = e^{-2πv} とすると
      π(cot πw₊ - cot πw₋) = -2πi·(1 - r²)/(1 - 2r cos(2πu) + r²)。
      (Mathlib の `Complex.cot_pi_eq_exp_ratio` (指数表示) からの純粋な代数。
      (A) と同じ右辺が出ることが、Poisson の公式の両辺の一致の計算部分。)
  (C) sinh/cosh への書き換え: a > 0、r = e^{-a} のとき
      (1 - r²)/(1 - 2r cos θ + r²) = sinh a/(cosh a - cos θ)。
  残り: (3b-2) 部分分数展開 (Euler の sin 積からの対数微分。重く、複数回に分かれる
  可能性あり)、(3b-3) 鎖の和への組立て、(3c) β → 0 / ∞ の極限。
  定理 10 件。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Finset

namespace CFT.QG7b

/-- 双対の幾何級数の項: r^|n|·e^{inθ} (n ∈ ℤ)。 -/
noncomputable def qg7bDualTerm (r θ : ℝ) (n : ℤ) : ℂ :=
  (r : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * θ * Complex.I)

/-- 正の側の項は幾何級数の項。 -/
theorem qg7b_dual_term_pos {r θ : ℝ} (n : ℕ) :
    qg7bDualTerm r θ (n : ℤ)
      = ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n := by
  unfold qg7bDualTerm
  have hnat : Int.natAbs ((n : ℤ)) = n := by simp
  have hcast : (((n : ℤ) : ℂ)) = (n : ℂ) := by norm_cast
  rw [hnat, hcast]
  have h2 : (n : ℂ) * (θ : ℂ) * Complex.I = (n : ℂ) * ((θ : ℂ) * Complex.I) := by ring
  rw [h2, Complex.exp_nat_mul, mul_pow]

/-- 負の側の項は幾何級数の項 (n+1 乗)。 -/
theorem qg7b_dual_term_neg {r θ : ℝ} (n : ℕ) :
    qg7bDualTerm r θ (-((n : ℤ) + 1))
      = ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ (n + 1) := by
  unfold qg7bDualTerm
  have h1 : Int.natAbs (-((n : ℤ) + 1)) = n + 1 := by omega
  have hcast : (((-((n : ℤ) + 1)) : ℤ) : ℂ) = -((n : ℂ) + 1) := by push_cast; ring
  rw [h1, hcast]
  have h3 : (-((n : ℂ) + 1)) * (θ : ℂ) * Complex.I
      = ((n + 1 : ℕ) : ℂ) * (-((θ : ℂ) * Complex.I)) := by push_cast; ring
  rw [h3, Complex.exp_nat_mul, mul_pow]

/-- 正の側の総和可能性。 -/
theorem qg7b_dual_geom_summable_pos {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => qg7bDualTerm r θ (n : ℤ)) := by
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, _root_.abs_of_nonneg hr0]
    exact hr1
  have hsum : Summable (fun n : ℕ => ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n) :=
    summable_geometric_of_norm_lt_one hnorm
  exact hsum.congr (fun n => (qg7b_dual_term_pos n).symm)

/-- 負の側の総和可能性。 -/
theorem qg7b_dual_geom_summable_neg {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => qg7bDualTerm r θ (-((n : ℤ) + 1))) := by
  have hnorm : ‖(r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))‖ < 1 := by
    have h1 : Complex.exp (-((θ : ℂ) * Complex.I))
        = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, _root_.abs_of_nonneg hr0]
    exact hr1
  have hsum : Summable (fun n : ℕ => ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ (n + 1)) :=
    (_root_.summable_nat_add_iff 1).mpr (summable_geometric_of_norm_lt_one hnorm)
  exact hsum.congr (fun n => (qg7b_dual_term_neg n).symm)

/-- 正の側の和は幾何級数。 -/
theorem qg7b_dual_geom_sum_pos {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, qg7bDualTerm r θ (n : ℤ)
      = (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, _root_.abs_of_nonneg hr0]
    exact hr1
  rw [tsum_congr (fun n => qg7b_dual_term_pos n)]
  exact tsum_geometric_of_norm_lt_one hnorm

/-- 負の側の和は幾何級数 (初項 r·e^{-iθ})。 -/
theorem qg7b_dual_geom_sum_neg {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, qg7bDualTerm r θ (-((n : ℤ) + 1))
      = (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
        * (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))⁻¹ := by
  have hnorm : ‖(r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))‖ < 1 := by
    have h1 : Complex.exp (-((θ : ℂ) * Complex.I))
        = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, _root_.abs_of_nonneg hr0]
    exact hr1
  rw [tsum_congr (fun n => qg7b_dual_term_neg n)]
  have hstep : ∀ n : ℕ, ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ (n + 1)
      = ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
        * (((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) ^ n) := fun n => pow_succ' _ _
  rw [tsum_congr hstep, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]

/-- (A) 双対の幾何級数和: Σ_{n∈ℤ} r^|n|·e^{inθ} = (1 - r²)/(1 - 2r cos θ + r²)。 -/
theorem qg7b_dual_geom_sum {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℤ, qg7bDualTerm r θ n
      = ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) : ℂ) := by
  have hpos := qg7b_dual_geom_summable_pos (θ := θ) hr0 hr1
  have hneg := qg7b_dual_geom_summable_neg (θ := θ) hr0 hr1
  rw [tsum_of_nat_of_neg_add_one hpos hneg, qg7b_dual_geom_sum_pos hr0 hr1,
    qg7b_dual_geom_sum_neg hr0 hr1]
  have hee : Complex.exp ((θ : ℂ) * Complex.I)
      * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hee2 : Complex.exp ((θ : ℂ) * Complex.I)
      + Complex.exp (-((θ : ℂ) * Complex.I)) = 2 * ((Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  have h1 : (1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hr1e : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = 1 :=
      (eq_of_sub_eq_zero h).symm
    have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ‖(1 : ℂ)‖ :=
      congrArg (fun z : ℂ => ‖z‖) hr1e
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, _root_.abs_of_nonneg hr0, norm_one] at hnorm
    linarith
  have h2 : (1 : ℂ) - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have hr1e : (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 :=
      (eq_of_sub_eq_zero h).symm
    have hnorm : ‖(r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))‖ = ‖(1 : ℂ)‖ :=
      congrArg (fun z : ℂ => ‖z‖) hr1e
    have hnorme : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
      have h1 : Complex.exp (-((θ : ℂ) * Complex.I))
          = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorme, mul_one, Complex.norm_real, Real.norm_eq_abs,
      _root_.abs_of_nonneg hr0, norm_one] at hnorm
    linarith
  have hnum : (1 : ℂ) * (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
      + (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
      = 1 - (r : ℂ) ^ 2 := by
    have hmul : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) = (r : ℂ) ^ 2 := by
      calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
          = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I)
              * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
        _ = (r : ℂ) ^ 2 * 1 := by rw [hee]
        _ = (r : ℂ) ^ 2 := by ring
    have hexp : (1 : ℂ) * (1 - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
        + (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
        = 1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
    rw [hexp, hmul]
  have hden : ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      * ((1 : ℂ) - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
      = 1 - 2 * (r : ℂ) * ((Real.cos θ : ℝ) : ℂ) + (r : ℂ) ^ 2 := by
    have hmul2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) = (r : ℂ) ^ 2 := by
      calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
          = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I)
              * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
        _ = (r : ℂ) ^ 2 * 1 := by rw [hee]
        _ = (r : ℂ) ^ 2 := by ring
    have hsum : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        + (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
        = 2 * (r : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by
      calc (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            + (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))
          = (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I)
              + Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
        _ = (r : ℂ) * (2 * ((Real.cos θ : ℝ) : ℂ)) := by rw [hee2]
        _ = 2 * (r : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by ring
    have hexp : ((1 : ℂ) - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        * ((1 : ℂ) - (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
        = 1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            + (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))
          + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            * ((r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
    rw [hexp, hsum, hmul2]
  rw [← one_div, ← one_div, mul_one_div, div_add_div _ _ h1 h2]
  rw [hnum, hden]

/-- (B) の代数の核心: u = c + si (|u| = 1)、rR = 1 のとき
    (ur+1)/(1-ur) - (uR+1)/(1-uR) = 2(1-r²)/(1-2rc+r²)。
    鍵は u² = 2cu - 1 (c²+s² = 1 から)。 -/
theorem qg7b_cot_alg {c s r R : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hrR : r * R = 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ((((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ) + 1)
        / (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ))
      - (((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ) + 1)
        / (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ)))
      = 2 * ((1 : ℂ) - (r : ℂ) ^ 2)
        / ((1 : ℂ) - 2 * (r : ℂ) * (c : ℂ) + (r : ℂ) ^ 2) := by
  have hrR' : (r : ℂ) * (R : ℂ) = 1 := by exact_mod_cast hrR
  have hR0 : 0 < R := by
    by_contra h
    push_neg at h
    have hle : r * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le h
    linarith
  have hR1 : 1 < R := by
    by_contra h
    push_neg at h
    have hle : r * R ≤ r * 1 := mul_le_mul_of_nonneg_left h hr0.le
    rw [hrR] at hle
    linarith
  have habs : Complex.abs (((c : ℂ) + (s : ℂ) * Complex.I)) = 1 := by
    have h : Complex.normSq (((c : ℂ) + (s : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero]
      linear_combination hcs
    rw [Complex.abs_apply, h, Real.sqrt_one]
  have hq : (1 : ℂ) - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ) ≠ 0 := by
    intro h
    have h1 : ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ) = 1 :=
      (eq_of_sub_eq_zero h).symm
    have habs2 := congrArg Complex.abs h1
    rw [map_mul Complex.abs, habs, one_mul, Complex.abs_ofReal,
      _root_.abs_of_nonneg hr0.le, map_one Complex.abs] at habs2
    linarith
  have hQ : (1 : ℂ) - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ) ≠ 0 := by
    intro h
    have h1 : ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ) = 1 :=
      (eq_of_sub_eq_zero h).symm
    have habs2 := congrArg Complex.abs h1
    rw [map_mul Complex.abs, habs, one_mul, Complex.abs_ofReal,
      _root_.abs_of_nonneg hR0.le, map_one Complex.abs] at habs2
    linarith
  have hc1 : c ≤ 1 := by
    have hcs2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    nlinarith [sq_nonneg (c - 1)]
  have hDpos : (0 : ℝ) < 1 - 2 * r * c + r ^ 2 := by
    have h1 : (0 : ℝ) < (1 - r) ^ 2 :=
      sq_pos_of_ne_zero (by linarith : (1 : ℝ) - r ≠ 0)
    have h2 : (0 : ℝ) ≤ 2 * r * (1 - c) :=
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r) (by linarith : (0 : ℝ) ≤ 1 - c)
    nlinarith [h1, h2]
  have hD : ((1 : ℂ) - 2 * (r : ℂ) * (c : ℂ) + (r : ℂ) ^ 2) ≠ 0 := by
    have hcast : ((1 : ℂ) - 2 * (r : ℂ) * (c : ℂ) + (r : ℂ) ^ 2)
        = ((1 - 2 * r * c + r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hDpos)
  have hu2 : (((c : ℂ) + (s : ℂ) * Complex.I) ^ 2)
      = 2 * (c : ℂ) * (((c : ℂ) + (s : ℂ) * Complex.I)) - 1 := by
    have hcs' : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
    have h1 : (((c : ℂ) + (s : ℂ) * Complex.I) ^ 2)
        = (c : ℂ) ^ 2 - (s : ℂ) ^ 2 + 2 * (c : ℂ) * (s : ℂ) * Complex.I := by
      rw [pow_two]
      have h2 : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -((s : ℂ) ^ 2) := by
        calc ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I)
            = (s : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
          _ = (s : ℂ) ^ 2 * (-1) := by rw [Complex.I_mul_I]
          _ = -((s : ℂ) ^ 2) := by ring
      calc ((c : ℂ) + (s : ℂ) * Complex.I) * ((c : ℂ) + (s : ℂ) * Complex.I)
          = (c : ℂ) ^ 2 + (c : ℂ) * ((s : ℂ) * Complex.I)
            + ((s : ℂ) * Complex.I) * (c : ℂ)
            + ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) := by ring
        _ = (c : ℂ) ^ 2 - (s : ℂ) ^ 2 + 2 * (c : ℂ) * (s : ℂ) * Complex.I := by
            rw [h2]; ring
    rw [h1]
    linear_combination (-1 : ℂ) * hcs'
  have hnum : ((((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ) + 1)
        * (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ))
      - (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ))
        * (((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ) + 1))
      = 2 * (((c : ℂ) + (s : ℂ) * Complex.I)) * ((r : ℂ) - (R : ℂ)) := by ring
  have hden2 : (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ))
      * (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ))
      = 1 - (((c : ℂ) + (s : ℂ) * Complex.I)) * ((r : ℂ) + (R : ℂ))
        + (((c : ℂ) + (s : ℂ) * Complex.I) ^ 2) * ((r : ℂ) * (R : ℂ)) := by ring
  have hcross : ((((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ) + 1)
        * (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ))
      - (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ))
        * (((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ) + 1))
      * ((1 : ℂ) - 2 * (r : ℂ) * (c : ℂ) + (r : ℂ) ^ 2)
      = 2 * ((1 : ℂ) - (r : ℂ) ^ 2)
        * ((1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ))
          * (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ))) := by
    rw [hnum, hden2, hrR', hu2]
    linear_combination (-4 * (((c : ℂ) + (s : ℂ) * Complex.I)) * ((r : ℂ) - (c : ℂ))) * hrR'
  have hden_ne : (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (r : ℂ))
      * (1 - ((c : ℂ) + (s : ℂ) * Complex.I) * (R : ℂ)) ≠ 0 := mul_ne_zero hq hQ
  rw [div_sub_div _ _ hq hQ, div_eq_div_iff hden_ne hD]
  exact hcross

/-- (B) cot の差: π(cot π(u+iv) - cot π(u-iv)) = -2πi·(1-r²)/(1-2r cos(2πu)+r²)、
    r = e^{-2πv}。 -/
theorem qg7b_cot_diff {u v : ℝ} (hv : 0 < v) :
    Real.pi * (Complex.cot (Real.pi * ((u : ℂ) + (v : ℂ) * Complex.I))
      - Complex.cot (Real.pi * ((u : ℂ) - (v : ℂ) * Complex.I)))
    = -2 * Real.pi * Complex.I
      * ((1 - (Real.exp (-2 * Real.pi * v)) ^ 2)
        / (1 - 2 * Real.exp (-2 * Real.pi * v) * Real.cos (2 * Real.pi * u)
          + (Real.exp (-2 * Real.pi * v)) ^ 2) : ℂ) := by
  set θ : ℝ := 2 * Real.pi * u with hθ
  set r : ℝ := Real.exp (-2 * Real.pi * v) with hr
  set R : ℝ := Real.exp (2 * Real.pi * v) with hR
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpos : 0 < Real.pi * v := mul_pos hpi hv
    linarith
  have hrR : r * R = 1 := by
    rw [hr, hR, ← Real.exp_add,
      show (-2 * Real.pi * v + 2 * Real.pi * v) = 0 by ring, Real.exp_zero]
  have hcs : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hexp_arg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I)
      = ((θ : ℝ) : ℂ) * Complex.I - ((2 * Real.pi * v : ℝ) : ℂ) := by
    have h1 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I)
        = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ)
          + (2 : ℂ) * (Real.pi : ℂ) * (v : ℂ) * (Complex.I * Complex.I) := by ring
    rw [h1, Complex.I_mul_I, hθ]
    push_cast; ring
  have hexp_arg_neg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ) * Complex.I)
      = ((θ : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * v : ℝ) : ℂ) := by
    have h1 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ) * Complex.I)
        = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (u : ℂ)
          - (2 : ℂ) * (Real.pi : ℂ) * (v : ℂ) * (Complex.I * Complex.I) := by ring
    rw [h1, Complex.I_mul_I, hθ]
    push_cast; ring
  have hexp_pos : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I))
      = (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) * (r : ℂ) := by
    have hr' : Real.exp (-(2 * Real.pi * v)) = r := by rw [hr]; congr 1; ring
    rw [hexp_arg, sub_eq_add_neg, Complex.exp_add, Complex.exp_mul_I,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hr']
  have hexp_neg : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u : ℂ) - (v : ℂ) * Complex.I))
      = (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) * (R : ℂ) := by
    have hR' : Real.exp (2 * Real.pi * v) = R := hR.symm
    rw [hexp_arg_neg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hR']
  have hIdiv : ∀ w : ℂ, (w + 1) / (Complex.I * (1 - w))
      = -Complex.I * ((w + 1) / (1 - w)) := by
    intro w
    have h1 : (w + 1) / Complex.I = -(w + 1) * Complex.I := by
      rw [div_eq_mul_inv, Complex.inv_I]; ring
    rw [div_mul_eq_div_div, h1, ← mul_div_assoc]
    congr 1
    ring
  rw [Complex.cot_pi_eq_exp_ratio, Complex.cot_pi_eq_exp_ratio, hexp_pos, hexp_neg,
    hIdiv, hIdiv, ← mul_sub, qg7b_cot_alg hcs hrR hr0 hr1]
  push_cast
  ring

/-- (C) sinh/cosh への書き換え: (1-r²)/(1-2r cos θ+r²) = sinh a/(cosh a - cos θ)、
    r = e^{-a}、a > 0。 -/
theorem qg7b_rat_to_sinh_cosh {a θ : ℝ} (ha : 0 < a) :
    (1 - (Real.exp (-a)) ^ 2)
      / (1 - 2 * Real.exp (-a) * Real.cos θ + (Real.exp (-a)) ^ 2)
      = Real.sinh a / (Real.cosh a - Real.cos θ) := by
  have hE : Real.exp a ≠ 0 := Real.exp_ne_zero a
  have hpos2 : (0 : ℝ) < Real.cosh a - Real.cos θ := by
    have h1 : (1 : ℝ) < Real.cosh a := Real.one_lt_cosh.mpr (ne_of_gt ha)
    have h2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    linarith
  have hden : Real.cosh a - Real.cos θ ≠ 0 := ne_of_gt hpos2
  have hden2 : (Real.exp a + (Real.exp a)⁻¹) / 2 - Real.cos θ ≠ 0 := by
    have h : (Real.exp a + (Real.exp a)⁻¹) / 2 - Real.cos θ
        = Real.cosh a - Real.cos θ := by
      rw [Real.cosh_eq, Real.exp_neg]
    rw [h]; exact hden
  have hden1 : 1 - 2 * (Real.exp a)⁻¹ * Real.cos θ + ((Real.exp a)⁻¹) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 - 2 * (Real.exp a)⁻¹ * Real.cos θ + ((Real.exp a)⁻¹) ^ 2 := by
      have h : 1 - 2 * (Real.exp a)⁻¹ * Real.cos θ + ((Real.exp a)⁻¹) ^ 2
          = (2 * (Real.cosh a - Real.cos θ)) / Real.exp a := by
        rw [Real.cosh_eq, Real.exp_neg]
        field_simp
        ring
      rw [h]
      exact div_pos (by linarith : (0 : ℝ) < 2 * (Real.cosh a - Real.cos θ)) (Real.exp_pos a)
    exact ne_of_gt hpos
  rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, div_eq_div_iff hden1 hden2]
  field_simp
  ring

end CFT.QG7b
