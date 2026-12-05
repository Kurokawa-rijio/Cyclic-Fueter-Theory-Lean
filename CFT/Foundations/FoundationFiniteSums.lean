/-
  土台リスト D 群（FND-071・072・083・084）: 有限和の閉形式（2026-12-02）

  命題帳の各所（F1・F2・F3・R3 の殻和、QG7b の鎖の尾の評価、QG14(a) の鎖の和、
  F2 の配位空間の次元 2^N）が入力として使う、有限和の閉形式の独立な再導出。
  一般の N に対する恒等式を Lean で証明し、小さい N での値は例として併記する
  （土台リストの「N = 1..5 で照合」は一般定理の特殊化として含まれる）。

  * FND-071: Σ_{k=1}^N k² = N(N+1)(2N+1)/6
  * FND-072: Σ_{k=1}^N k³ = (N(N+1)/2)²（F1 の切断和 Z(N) の部品）
  * FND-083: Σ_{k=0}^N C(N,k) = 2^N（F2 の配位空間の次元 2^N の部品）
  * FND-084: Σ_{k=1}^N (1/k − 1/(k+1)) = 1 − 1/(N+1)、
    Σ_{k=1}^N 1/(k(k+1)) = N/(N+1)（QG7b の尾の評価の部品）

  証明の方針はすべて N についての帰納法＋ `Finset.sum_range_succ` ＋ `ring`
  （伸縮和は `field_simp` を挟む）。ℕ での割り算を避けるため平方和・立方和・
  伸縮和は ℚ 上で述べる。二項係数の和は Mathlib の `Nat.sum_range_choose`。
-/
import Mathlib

open Finset

namespace CFT.Foundation

/-- FND-071: 平方和の閉形式 Σ_{k=1}^N k² = N(N+1)(2N+1)/6。-/
theorem foundation_sum_sq (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℚ) ^ 2
      = (N : ℚ) * ((N : ℚ) + 1) * (2 * (N : ℚ) + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- FND-072: 立方和の閉形式 Σ_{k=1}^N k³ = (N(N+1)/2)²。-/
theorem foundation_sum_cube (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℚ) ^ 3
      = ((N : ℚ) * ((N : ℚ) + 1) / 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- FND-083: 二項係数の和 Σ_{k=0}^N C(N,k) = 2^N。-/
theorem foundation_sum_choose (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), Nat.choose N k = 2 ^ N :=
  Nat.sum_range_choose N

/-- FND-084 (a): 伸縮和 Σ_{k=1}^N (1/k − 1/(k+1)) = 1 − 1/(N+1)。-/
theorem foundation_telescoping_inv (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 2))
      = 1 - 1 / ((N : ℚ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((N : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- FND-084 (b): Σ_{k=1}^N 1/(k(k+1)) = N/(N+1)。-/
theorem foundation_telescoping_prod (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / (((k : ℚ) + 1) * ((k : ℚ) + 2))
      = (N : ℚ) / ((N : ℚ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((N : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℚ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- FND-071 の小さい場合: N = 5 で Σ_{k=1}^5 k² = 55。-/
example : ∑ k ∈ Finset.range 6, (k : ℚ) ^ 2 = 55 := by
  norm_num [Finset.sum_range_succ]

/-- FND-072 の小さい場合: N = 5 で Σ_{k=1}^5 k³ = 225。-/
example : ∑ k ∈ Finset.range 6, (k : ℚ) ^ 3 = 225 := by
  norm_num [Finset.sum_range_succ]

/-- FND-083 の小さい場合: N = 5 で Σ_{k=0}^5 C(5,k) = 32。-/
example : ∑ k ∈ Finset.range 6, Nat.choose 5 k = 32 := by decide

/-- FND-084 (a) の小さい場合: N = 5 で 1 − 1/6 = 5/6。-/
example : ∑ k ∈ Finset.range 5, ((1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 2))
    = 5 / 6 := by
  norm_num [Finset.sum_range_succ]

/-- FND-084 (b) の小さい場合: N = 5 で 5/6。-/
example : ∑ k ∈ Finset.range 5, (1 : ℚ) / (((k : ℚ) + 1) * ((k : ℚ) + 2))
    = 5 / 6 := by
  norm_num [Finset.sum_range_succ]

end CFT.Foundation
