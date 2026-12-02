/-
  ζ の値の定理化（2026-11-25、計画の第 2 段）

  これまで F3・F4・R3 では ζ(−1) = −1/12、ζ(−3) = 1/120 を「引用した値」
  （仮定または定義した有理数）として置いていた。この段では
  (A) Mathlib のリーマン ζ 関数 `riemannZeta` の負の整数での値
      ζ(−k) = (−1)^k B_{k+1}/(k+1)（Bernoulli 数）から、二つの値を定理として導く。
  (B) 零点エネルギーの「ζ 正規化」が何を意味するかを形式化する。
      S³ 上の場のスペクトル（振動数 ω = n と縮退）から作るスペクトル ζ 関数
          E(s) = ½ Σ (縮退)·ω^{−s}
      は、Re s が十分大きいところで本当に収束し、そこでリーマン ζ の組合せに等しい：
        スカラー（縮退 n²）           ½ Σ n²·n^{−s}           = ½ζ(s − 2)
        ベクトル（縮退 2(n² − 1)）     Σ (n² − 1)·n^{−s}       = ζ(s − 2) − ζ(s)
        重力子（縮退 2(n² − 4)、n ≥ 3） Σ_{n≥3}(n² − 4)·n^{−s}  = ζ(s − 2) − 4ζ(s) + 3
      右辺は s = −1 まで解析接続されており、そこでの値が零点エネルギー
      ½ Σ (縮退)·ω である。
  (C) s = −1 での値：1/240、11/120、11/40（YM）、401/120、合計 297/80。
      F3・F4・R3 で置いていた値が、すべて Mathlib の ζ から出ることを示す。

  解析接続の一意性（収束域で一致する解析関数は接続先でも一致する）は
  Mathlib の一致の定理の範囲で、ここでは右辺の関数そのものを正規化の定義とする。
-/
import Mathlib
import CFT.Quantum.F4CasimirAnomalyMatch
import CFT.Quantum.F3MaxwellYMQuantization
import CFT.Quantum.R3GravitonRenormalized

namespace CFT.ZetaValues

/-! ### (A) ζ(−1)、ζ(−3) を Bernoulli 数から -/

/-- 【Z-1】ζ(−1) = −1/12。ζ(−1) = (−1)¹·B₂/2、B₂ = 1/6 から -/
theorem riemannZeta_neg_one_val : riemannZeta (-1) = -1 / 12 := by
  first
  | (convert riemannZeta_neg_nat_eq_bernoulli 1 using 1 <;>
      norm_num [bernoulli, bernoulli'_two])
  | (convert riemannZeta_neg_nat_eq_bernoulli' 1 using 1 <;>
      norm_num [bernoulli'_two])

/-- 【Z-2】ζ(−3) = 1/120。ζ(−3) = (−1)³·B₄/4、B₄ = −1/30 から -/
theorem riemannZeta_neg_three_val : riemannZeta (-3) = 1 / 120 := by
  first
  | (convert riemannZeta_neg_nat_eq_bernoulli 3 using 1 <;>
      norm_num [bernoulli, bernoulli'_four])
  | (convert riemannZeta_neg_nat_eq_bernoulli' 3 using 1 <;>
      norm_num [bernoulli'_four])

/-- 【Z-3】有理数の形：これまで置いていた値と同じ -/
theorem riemannZeta_neg_one_rat : riemannZeta (-1) = ((-1 / 12 : ℚ) : ℂ) := by
  rw [riemannZeta_neg_one_val]; norm_num

/-- 【Z-4】有理数の形：ζ(−3) -/
theorem riemannZeta_neg_three_rat : riemannZeta (-3) = ((1 / 120 : ℚ) : ℂ) := by
  rw [riemannZeta_neg_three_val]; norm_num

/-! ### (B) スペクトル ζ 関数とリーマン ζ の一致（収束域） -/

/-- 【Z-5】一つの項の書き換え：(n+1)^k/(n+1)^s = 1/(n+1)^{s−k} -/
theorem term_eq (k : ℕ) (s : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) ^ k / ((n : ℂ) + 1) ^ s = 1 / ((n : ℂ) + 1) ^ (s - k) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_natCast, one_div_div]

set_option maxHeartbeats 800000 in
/-- 【Z-6】収束：k + 1 < Re s なら Σ (n+1)^k/(n+1)^s は収束する -/
theorem summable_term (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1) ^ k / ((n : ℂ) + 1) ^ s) := by
  have h1 : 1 < (s - (k : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]; linarith
  have hsum : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ (s - (k : ℂ))) :=
    (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr h1)
  refine hsum.congr (fun n => ?_)
  rw [term_eq, Nat.cast_add, Nat.cast_one]

/-- 【Z-7】基本の一致：k + 1 < Re s なら Σ_{n≥1} n^k·n^{−s} = ζ(s − k) -/
theorem tsum_pow_div_cpow (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    ∑' n : ℕ, ((n : ℂ) + 1) ^ k / ((n : ℂ) + 1) ^ s = riemannZeta (s - k) := by
  have h1 : 1 < (s - (k : ℂ)).re := by
    rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
  exact tsum_congr (term_eq k s)

/-- 【Z-8】スカラー（共形結合、ω = n、縮退 n²）：Re s > 3 で ½ Σ n²·n^{−s} = ½ζ(s − 2) -/
theorem scalar_spectral_zeta {s : ℂ} (hs : 3 < s.re) :
    (1 / 2 : ℂ) * ∑' n : ℕ, ((n : ℂ) + 1) ^ 2 / ((n : ℂ) + 1) ^ s
      = (1 / 2) * riemannZeta (s - 2) := by
  have h2 : ((2 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  rw [tsum_pow_div_cpow 2 h2]
  norm_num

/-- 【Z-9】ベクトル 1 本（ω = n、縮退 2(n² − 1)）：Re s > 3 で
    ½ Σ 2(n² − 1)·n^{−s} = Σ (n² − 1)·n^{−s} = ζ(s − 2) − ζ(s) -/
theorem vector_spectral_zeta {s : ℂ} (hs : 3 < s.re) :
    ∑' n : ℕ, (((n : ℂ) + 1) ^ 2 - 1) / ((n : ℂ) + 1) ^ s
      = riemannZeta (s - 2) - riemannZeta s := by
  have h2 : ((2 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have h0 : ((0 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have e : ∀ n : ℕ, (((n : ℂ) + 1) ^ 2 - 1) / ((n : ℂ) + 1) ^ s
      = ((n : ℂ) + 1) ^ 2 / ((n : ℂ) + 1) ^ s - ((n : ℂ) + 1) ^ 0 / ((n : ℂ) + 1) ^ s := by
    intro n; rw [pow_zero, sub_div]
  rw [tsum_congr e, tsum_sub (summable_term 2 h2) (summable_term 0 h0),
    tsum_pow_div_cpow 2 h2, tsum_pow_div_cpow 0 h0]
  norm_num

/-- 重力子の項（全域 n ≥ 1 で書いたもの）：f(n) = ((n+1)² − 4)/(n+1)^s -/
noncomputable def gravTerm (s : ℂ) (n : ℕ) : ℂ :=
  (((n : ℂ) + 1) ^ 2 - 4) / ((n : ℂ) + 1) ^ s

/-- 【Z-10】全域（n ≥ 1）の重力子の和：Re s > 3 で Σ (n² − 4)·n^{−s} = ζ(s − 2) − 4ζ(s) -/
theorem grav_full_spectral_zeta {s : ℂ} (hs : 3 < s.re) :
    ∑' n : ℕ, gravTerm s n = riemannZeta (s - 2) - 4 * riemannZeta s := by
  have h2 : ((2 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have h0 : ((0 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have e : ∀ n : ℕ, gravTerm s n
      = ((n : ℂ) + 1) ^ 2 / ((n : ℂ) + 1) ^ s
        - 4 * (((n : ℂ) + 1) ^ 0 / ((n : ℂ) + 1) ^ s) := by
    intro n; rw [gravTerm, pow_zero]; ring
  rw [tsum_congr e, tsum_sub (summable_term 2 h2) ((summable_term 0 h0).mul_left 4),
    tsum_mul_left, tsum_pow_div_cpow 2 h2, tsum_pow_div_cpow 0 h0]
  norm_num

/-- 【Z-11】重力子の和は収束する（Re s > 3） -/
theorem grav_summable {s : ℂ} (hs : 3 < s.re) : Summable (gravTerm s) := by
  have h2 : ((2 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have h0 : ((0 : ℕ) : ℝ) + 1 < s.re := by norm_num; linarith
  have e : gravTerm s = fun n : ℕ => ((n : ℂ) + 1) ^ 2 / ((n : ℂ) + 1) ^ s
        - 4 * (((n : ℂ) + 1) ^ 0 / ((n : ℂ) + 1) ^ s) := by
    funext n; rw [gravTerm, pow_zero]; ring
  rw [e]
  exact (summable_term 2 h2).sub ((summable_term 0 h0).mul_left 4)

/-- 【Z-12】n = 1 の項は (1 − 4)/1^s = −3 -/
theorem gravTerm_zero (s : ℂ) : gravTerm s 0 = -3 := by
  rw [gravTerm]; norm_num

/-- 【Z-13】n = 2 の項は (4 − 4)/2^s = 0（縮退 2(2² − 4) = 0） -/
theorem gravTerm_one (s : ℂ) : gravTerm s 1 = 0 := by
  rw [gravTerm]; norm_num

/-- 【Z-14】物理的な重力子（横波・トレースなし、n ≥ 3）：Re s > 3 で
    Σ_{n≥3}(n² − 4)·n^{−s} = ζ(s − 2) − 4ζ(s) + 3 -/
theorem grav_physical_spectral_zeta {s : ℂ} (hs : 3 < s.re) :
    ∑' i : ℕ, gravTerm s (i + 2) = riemannZeta (s - 2) - 4 * riemannZeta s + 3 := by
  have h := sum_add_tsum_nat_add 2 (grav_summable hs)
  rw [grav_full_spectral_zeta hs, Finset.sum_range_succ, Finset.sum_range_one,
    gravTerm_zero, gravTerm_one] at h
  linear_combination h

/-! ### (C) s = −1 での値（零点エネルギー） -/

/-- 【Z-15】スカラー：½ζ(−3) = 1/240（`CFT.F4.ecasScalar`） -/
theorem scalar_zp : (1 / 2 : ℂ) * riemannZeta (-1 - 2) = ((CFT.F4.ecasScalar : ℚ) : ℂ) := by
  rw [show (-1 - 2 : ℂ) = -3 by norm_num, riemannZeta_neg_three_val]
  norm_num [CFT.F4.ecasScalar]

/-- 【Z-16】ベクトル 1 本：ζ(−3) − ζ(−1) = 11/120（`CFT.F4.ecasVector`） -/
theorem vector_zp :
    riemannZeta (-1 - 2) - riemannZeta (-1) = ((CFT.F4.ecasVector : ℚ) : ℂ) := by
  rw [show (-1 - 2 : ℂ) = -3 by norm_num, riemannZeta_neg_three_val, riemannZeta_neg_one_val]
  norm_num [CFT.F4.ecasVector]

/-- 【Z-17】SU(2) YM（ベクトル 3 本）：3(ζ(−3) − ζ(−1)) = 11/40（`CFT.F4.ecasYM`） -/
theorem ym_zp :
    3 * (riemannZeta (-1 - 2) - riemannZeta (-1)) = ((CFT.F4.ecasYM : ℚ) : ℂ) := by
  rw [show (-1 - 2 : ℂ) = -3 by norm_num, riemannZeta_neg_three_val, riemannZeta_neg_one_val]
  norm_num [CFT.F4.ecasYM]

/-- 【Z-18】重力子：ζ(−3) − 4ζ(−1) + 3 = 401/120（`CFT.F4.ecasGraviton`、`CFT.R3.r3renGravitonZP`） -/
theorem graviton_zp :
    riemannZeta (-1 - 2) - 4 * riemannZeta (-1) + 3 = ((CFT.F4.ecasGraviton : ℚ) : ℂ) := by
  rw [show (-1 - 2 : ℂ) = -3 by norm_num, riemannZeta_neg_three_val, riemannZeta_neg_one_val]
  norm_num [CFT.F4.ecasGraviton]

/-- 【Z-19】全場の和：1/240 + 11/120 + 11/40 + 401/120 = 297/80 -/
theorem all_fields_zp :
    (1 / 2 : ℂ) * riemannZeta (-3) + (riemannZeta (-3) - riemannZeta (-1))
      + 3 * (riemannZeta (-3) - riemannZeta (-1))
      + (riemannZeta (-3) - 4 * riemannZeta (-1) + 3) = 297 / 80 := by
  rw [riemannZeta_neg_three_val, riemannZeta_neg_one_val]
  norm_num

/-! ### 既存の「引用した値」との接続 -/

/-- 【Z-20】R3 の定義値 ζ(−1) は Mathlib の ζ(−1) に等しい -/
theorem r3_zeta_neg_one_is_riemann :
    ((CFT.R3.r3renZetaNegOne : ℚ) : ℂ) = riemannZeta (-1) := by
  rw [riemannZeta_neg_one_val]; norm_num [CFT.R3.r3renZetaNegOne]

/-- 【Z-21】R3 の定義値 ζ(−3) は Mathlib の ζ(−3) に等しい -/
theorem r3_zeta_neg_three_is_riemann :
    ((CFT.R3.r3renZetaNegThree : ℚ) : ℂ) = riemannZeta (-3) := by
  rw [riemannZeta_neg_three_val]; norm_num [CFT.R3.r3renZetaNegThree]

/-- 【Z-22】F3 の `f3_zp_from_zeta` の仮定は Mathlib の ζ でみたされる：
    ζ(−3) = ↑(1/120)、ζ(−1) = ↑(−1/12) なので、その結論 11/120 が無条件に成り立つ -/
theorem f3_hypotheses_discharged :
    riemannZeta (-3) = ((1 / 120 : ℚ) : ℂ) ∧ riemannZeta (-1) = ((-1 / 12 : ℚ) : ℂ) ∧
    (1 / 120 : ℚ) - (-1 / 12) = 11 / 120 :=
  ⟨riemannZeta_neg_three_rat, riemannZeta_neg_one_rat,
    CFT.F3.f3_zp_from_zeta _ _ rfl rfl⟩

end CFT.ZetaValues
