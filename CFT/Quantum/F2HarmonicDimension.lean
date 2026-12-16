/-
  F2-1.2 / F3-1.2：
  N = 4 への特殊化 d_{k,4} = (k+1)² の純粋な代数計算。

  Axler–Bourdon–Ramey『Harmonic Function Theory』第2版 命題 5.8 の
  一般の次元公式は d_{m,N} = C(m+N-1, N-1) - C(m+N-3, N-1)。
  N = 4、m = k と置くと d_{k,4} = C(k+3,3) - C(k+1,3)。
  このモジュールはその差が (k+1)² に等しいことだけを示す
  （`harmonic_dim_quartic`、ℚ版と ℕ版）。

  残るもの：F2-1.1（一般の N・次数 m での次元公式そのもの。
  斉次多項式空間上のラプラシアンの全射性が要る）は OPEN のまま。
  F2-1.2 / F3-1.2 の葉が求めるのは F2-1.1 からの純粋な代数計算であり、
  その部分はここで閉じる。F3-1.2（dim H_k = (k+1)²、S³ 上の球面調和関数）
  も同じ恒等式で閉じる。

  証明の方針：二項係数の閉形式を帰納法で示し（`choose_two`、
  `choose_three_closed`、Pascal 則 `Nat.choose_succ_succ` の一段）、
  差を `ring` で評価する。フロートは使わない。sympy による照合は
  検証（C(k+3,3) - C(k+1,3) - (k+1)² の展開は 0、k = 0..5 でも確認）。
-/
import Mathlib

namespace CFT.F2HarmonicDim

/-- 2-choose の閉形式（ℚ版）。-/
theorem choose_two (n : ℕ) : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero =>
    have h0 : Nat.choose 0 2 = 0 := by decide
    rw [h0]
    norm_num
  | succ n ih =>
    have h := Nat.choose_succ_succ n 1
    rw [Nat.choose_one_right] at h
    -- `Nat.choose_succ_succ` gives `n.choose 1 + n.choose 2` order;
    -- keep that order and let defeq bridge `1 + 1` vs `2`.
    have h2 : (n + 1).choose 2 = n + n.choose 2 := h
    have hc : (((n + 1).choose 2 : ℕ) : ℚ) = (n : ℚ) + (n.choose 2 : ℚ) := by
      exact_mod_cast h2
    rw [hc, ih]
    push_cast
    ring

/-- Pascal 則の 3-choose への一段（`Nat.choose_succ_succ` の項の順のまま）。-/
theorem choose_three_step (n : ℕ) :
    ((n + 1).choose 3 : ℚ) = (n.choose 2 : ℚ) + (n.choose 3 : ℚ) := by
  have h := Nat.choose_succ_succ n 2
  have h2 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := h
  exact_mod_cast h2

/-- 3-choose の閉形式（ℚ版）。-/
theorem choose_three_closed (n : ℕ) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  induction n with
  | zero =>
    have h0 : Nat.choose 0 3 = 0 := by decide
    rw [h0]
    norm_num
  | succ n ih =>
    rw [choose_three_step n, ih, choose_two n]
    push_cast
    ring

/-- F2-1.2 / F3-1.2：N = 4 の特殊化 d_{k,4} = (k+1)²（ℚ版）。-/
theorem harmonic_dim_quartic (k : ℕ) :
    ((k + 3).choose 3 : ℚ) - ((k + 1).choose 3 : ℚ) = (k + 1) ^ 2 := by
  rw [choose_three_closed (k + 3), choose_three_closed (k + 1)]
  push_cast
  ring

/-- F2-1.2 / F3-1.2：N = 4 の特殊化 d_{k,4} = (k+1)²（ℕ版、切断引き算）。-/
theorem harmonic_dim_quartic_nat (k : ℕ) :
    (k + 3).choose 3 - (k + 1).choose 3 = (k + 1) ^ 2 := by
  have hadd : (k + 3).choose 3 = (k + 1).choose 3 + (k + 1) ^ 2 := by
    have h := harmonic_dim_quartic k
    have h2 : ((k + 3).choose 3 : ℚ) = ((k + 1).choose 3 : ℚ) + (k + 1 : ℚ) ^ 2 := by
      linear_combination h
    exact_mod_cast h2
  omega

end CFT.F2HarmonicDim
