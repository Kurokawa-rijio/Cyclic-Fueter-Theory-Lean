/-
  QG7b 't Hooft 型の YM 場・第3段 (b) の第2段の第1段 (2026-11-22): 部分分数展開の有限版

  命題帳 QG7b-3b-2: 部分分数展開 Σ_k 1/(w - k) = π cot πw (Euler の sin 積からの
  対数微分。重い解析の核心)。この段ではその有限版、すなわち Euler の sin 積の
  有限部分積 P_N(z) = ∏_{j=1}^N (1 - z²/j²) の対数微分が有限部分分数和に等しい
  ことを Lean で形式化する:

    P_N'(z)/P_N(z) = Σ_{j=1}^N 2z/(z² - j²) = Σ_{j=1}^N (1/(z - j) + 1/(z + j))。

  極限 N → ∞ (sin 積への収束と剰余の比 → 1) は次の段 (3b-2b) に回す。
  恒等式は sympy で照合済み (1/(z-n) + 1/(z+n) - 2z/(z²-n²) = 0、
  (-2z/n²)/(1 - z²/n²) - 2z/(z²-n²) = 0、N = 4 での積の対数微分 = 0)。
  定理 9 件。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

open Finset

namespace CFT.QG7b

/-- Euler の sin 積の有限部分積 P_N(z) = ∏_{j=1}^N (1 - z²/j²)。 -/
noncomputable def qg7bEulerProd (N : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)

/-- P_0 = 1。 -/
theorem qg7b_euler_prod_zero (z : ℂ) : qg7bEulerProd 0 z = 1 := by
  simp [qg7bEulerProd]

/-- P_{N+1} = P_N · (1 - z²/(N+1)²)。 -/
theorem qg7b_euler_prod_succ (N : ℕ) (z : ℂ) :
    qg7bEulerProd (N + 1) z
      = qg7bEulerProd N z * (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2) := by
  simp [qg7bEulerProd, Finset.prod_range_succ]

/-- 部分分数の1項: 1/(z-n) + 1/(z+n) = 2z/(z²-n²)。 -/
theorem qg7b_pf_term {z n : ℂ} (hzn : z ≠ n) (hzneg : z ≠ -n) :
    1 / (z - n) + 1 / (z + n) = 2 * z / (z ^ 2 - n ^ 2) := by
  have h1 : z - n ≠ 0 := sub_ne_zero.mpr hzn
  have h2 : z + n ≠ 0 := by
    have h3 : z + n = z - (-n) := by ring
    rw [h3]
    exact sub_ne_zero.mpr hzneg
  have hden : z ^ 2 - n ^ 2 ≠ 0 := by
    intro h
    have h' : (z - n) * (z + n) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h4 | h4
    · exact hzn (sub_eq_zero.mp h4)
    · exact hzneg (eq_neg_of_add_eq_zero_left h4)
  field_simp
  ring

/-- 因子の対数微分: (-2z/n²)/(1 - z²/n²) = 2z/(z²-n²)。 -/
theorem qg7b_factor_logderiv {z n : ℂ} (hn : n ≠ 0)
    (hfac : (1 : ℂ) - z ^ 2 / n ^ 2 ≠ 0) :
    (-2 * z / n ^ 2) / (1 - z ^ 2 / n ^ 2) = 2 * z / (z ^ 2 - n ^ 2) := by
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hden : z ^ 2 - n ^ 2 ≠ 0 := by
    intro h
    apply hfac
    have hz2 : z ^ 2 = n ^ 2 := sub_eq_zero.mp h
    rw [hz2, div_self hn2]
    simp
  rw [div_eq_div_iff hfac hden]
  field_simp
  ring

/-- 因子 1 - w²/(n+1)² の微分。 -/
theorem qg7b_factor_hasDerivAt (z : ℂ) (n : ℕ) :
    HasDerivAt (fun w : ℂ => 1 - w ^ 2 / ((n : ℂ) + 1) ^ 2)
      (-2 * z / ((n : ℂ) + 1) ^ 2) z := by
  have hpow : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have hdiv := hpow.div_const (((n : ℂ) + 1) ^ 2)
  have hsub := (hasDerivAt_const z (1 : ℂ)).sub hdiv
  have heq : (0 : ℂ) - 2 * z / ((n : ℂ) + 1) ^ 2 = -2 * z / ((n : ℂ) + 1) ^ 2 := by
    ring
  rw [heq] at hsub
  exact hsub

/-- 有限 Euler 積の対数微分 (微分形): P_N'(z) = P_N(z) · Σ_{j=1}^N (-2z/j²)/(1 - z²/j²)。
    因子が 0 でないことが仮定 (z が ±1, ..., ±N のいずれでもないことと同値)。 -/
theorem qg7b_euler_prod_hasDerivAt (z : ℂ) (N : ℕ)
    (h : ∀ j ∈ Finset.range N, (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0) :
    HasDerivAt (fun w : ℂ => ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2))
      ((∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        * ∑ j ∈ Finset.range N, (-2 * z / ((j : ℂ) + 1) ^ 2)
            / (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) z := by
  revert h
  induction N with
  | zero =>
    intro h
    simpa using hasDerivAt_const z (1 : ℂ)
  | succ N ih =>
    intro h
    have hN : ∀ j ∈ Finset.range N, (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0 :=
      fun j hj => h j (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_succ N)))
    have hfac : (1 : ℂ) - z ^ 2 / ((N : ℂ) + 1) ^ 2 ≠ 0 :=
      h N (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have ih' := ih hN
    have hprod := ih'.mul (qg7b_factor_hasDerivAt z N)
    simp only [Finset.prod_range_succ, Finset.sum_range_succ]
    have hEq : ((∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
          * ∑ j ∈ Finset.range N, (-2 * z / ((j : ℂ) + 1) ^ 2)
              / (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
          * (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2)
          + (∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
            * (-2 * z / ((N : ℂ) + 1) ^ 2)
        = ((∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
            * (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2))
          * (∑ j ∈ Finset.range N, (-2 * z / ((j : ℂ) + 1) ^ 2)
              / (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)
            + (-2 * z / ((N : ℂ) + 1) ^ 2)
              / (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2)) := by
      have key : ((∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
            * (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2))
            * ((-2 * z / ((N : ℂ) + 1) ^ 2)
              / (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2))
          = (∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
            * (-2 * z / ((N : ℂ) + 1) ^ 2) := by
        rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hfac]
      rw [mul_add, key]
      ring
    rw [← hEq]
    exact hprod

/-- 有限 Euler 積の対数微分 (deriv 形)。 -/
theorem qg7b_euler_prod_deriv (z : ℂ) (N : ℕ)
    (h : ∀ j ∈ Finset.range N, (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0) :
    deriv (fun w : ℂ => ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2)) z
      = (∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        * ∑ j ∈ Finset.range N, (-2 * z / ((j : ℂ) + 1) ^ 2)
            / (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2) :=
  (qg7b_euler_prod_hasDerivAt z N h).deriv

/-- 有限 Euler 積の対数微分 = 有限部分分数和:
    P_N'(z) = P_N(z) · Σ_{j=1}^N (1/(z - j) + 1/(z + j))。 -/
theorem qg7b_euler_prod_logderiv_pf (z : ℂ) (N : ℕ)
    (h : ∀ j ∈ Finset.range N, (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2 ≠ 0) :
    deriv (fun w : ℂ => ∏ j ∈ Finset.range N, (1 - w ^ 2 / ((j : ℂ) + 1) ^ 2)) z
      = (∏ j ∈ Finset.range N, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2))
        * ∑ j ∈ Finset.range N,
            (1 / (z - ((j : ℂ) + 1)) + 1 / (z + ((j : ℂ) + 1))) := by
  rw [qg7b_euler_prod_deriv z N h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hn : ((j : ℂ) + 1) ≠ 0 := by
    have h2 : ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h2]
    exact_mod_cast Nat.succ_ne_zero j
  have hfac := h j hj
  have hzn : z ≠ (j : ℂ) + 1 := by
    intro hz
    apply hfac
    rw [hz, div_self (pow_ne_zero 2 hn)]
    simp
  have hzneg : z ≠ -((j : ℂ) + 1) := by
    intro hz
    apply hfac
    rw [hz, neg_sq, div_self (pow_ne_zero 2 hn)]
    simp
  rw [qg7b_factor_logderiv hn hfac, ← qg7b_pf_term hzn hzneg]

/-- 有限 Euler 積と sin の関係 (Mathlib の有限形 `EulerSine.sin_pi_mul_eq` の書き直し)。
    極限 N → ∞ では右辺の積分の比は 1 に近づく (`Complex.tendsto_euler_sin_prod` の証明)。 -/
theorem qg7b_sin_pi_mul_eq (z : ℂ) (N : ℕ) :
    Complex.sin (Real.pi * z)
      = ((Real.pi * z * ∏ j ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2)) *
          ∫ x in (0 : ℝ)..Real.pi / 2, Complex.cos (2 * z * x) * (Real.cos x : ℂ) ^ (2 * N)) /
        (∫ x in (0 : ℝ)..Real.pi / 2, Real.cos x ^ (2 * N) : ℝ) :=
  EulerSine.sin_pi_mul_eq z N

end CFT.QG7b
