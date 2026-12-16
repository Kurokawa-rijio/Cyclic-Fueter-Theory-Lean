/-
  B1-2（SO(4) 作用の書き下しと積分条件の分離）の代数核。

  結論：
  - A1 の摂動 (δr, δΩ, δW) は χ のみの関数（帯状・zonal）であり、
    S³ 調和関数 H_k（次元 (k+1)²、SU(2)×SU(2) のスピン (k/2, k/2)）の
    うち帯状部分空間は 1 次元（f_k = U_k(cos χ)）だけである。
    SO(4) の作用は帯状部分空間を保たない（軸を回すと非帯状になる）。
    背景 W₀ = cos χ が SO(4) を安定化部分群 SO(3) に破る。
  - したがって三条件の二次形式 Q は k ごとにブロック対角にはならない。
    dχ 測度での重なりは同パリティで遠方まで非零の尾を持つ：
      (1/π)∫f_j f_k dχ = min(j,k)+1（同パリティ）、
      (1/π)∫V₀f_j f_k dχ → (j+1)/4（k→∞、同パリティ）、
      (1/π)∫((1−3cos²χ)/2)f_j f_k dχ → −(j+1)。
    混合項 V₀′ の重なりだけが最近接（|j−k|=1 で π/4）である。
  - 帯状部門で厳密に残る分離はパリティ（χ → π−χ と W → −W の Z₂）：
    V₀・ポテンシャル係数は偶、V₀′ は奇、f_k は (−1)^k。
  本モジュールはその代数核（f_k の漸化式・パリティ・係数のパリティ・
  次元の対照・尾の非零性・微分項の重なりの具体値）を形式化する。
  積分の閉形式そのものは sympy の有理モーメント計算で厳密に照合済み。
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CFT.B1SO4Separation

/-- 帯状モード f_k(x) = U_k(x)（x = cos χ）。漸化式で定義する。 -/
def f : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * f (k + 1) x - f k x

theorem f_zero (x : ℝ) : f 0 x = 1 := rfl

theorem f_one (x : ℝ) : f 1 x = 2 * x := rfl

theorem f_succ_succ (k : ℕ) (x : ℝ) :
    f (k + 2) x = 2 * x * f (k + 1) x - f k x := rfl

/-- 乗算規則：x·f_k = (f_{k+1} + f_{k−1})/2（k ≥ 1）。
    （解説：sin²χ 測度ではこれが帯状性（|j−k| ≤ 次数）を与え、
    dχ 測度では尾が残る。この定理が示すのは乗算規則だけ。） -/
theorem mul_f (k : ℕ) (x : ℝ) :
    x * f (k + 1) x = (f (k + 2) x + f k x) / 2 := by
  rw [f_succ_succ]
  ring

/-- f_k のパリティ：f_k(−x) = (−1)^k f_k(x)。 -/
theorem f_parity : ∀ k : ℕ, ∀ x : ℝ, f k (-x) = (-1) ^ k * f k x := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => intro x; simp [f_zero]
  | one => intro x; simp [f_one]
  | more k ih0 ih1 =>
    intro x
    rw [f_succ_succ, f_succ_succ, ih0, ih1]
    have h : (-1 : ℝ) ^ (k + 2) = (-1) ^ k := by
      rw [pow_add]; norm_num
    rw [h]
    have h1 : (-1 : ℝ) ^ (k + 1) = -(-1) ^ k := by
      rw [pow_succ]; ring
    rw [h1]
    ring

/-- 背景ポテンシャル V₀ = x²(2−x²)/4（x = cos χ）は偶関数。 -/
theorem v0_even (x : ℝ) :
    (-x) ^ 2 * (2 - (-x) ^ 2) / 4 = x ^ 2 * (2 - x ^ 2) / 4 := by ring

/-- 混合係数 V₀′ = x(1−x²) は奇関数。 -/
theorem vp_odd (x : ℝ) :
    (-x) * (1 - (-x) ^ 2) = -(x * (1 - x ^ 2)) := by ring

/-- W 部門ポテンシャル係数 (1−3x²)/2 は偶関数。 -/
theorem pot_even (x : ℝ) :
    (1 - 3 * (-x) ^ 2) / 2 = (1 - 3 * x ^ 2) / 2 := by ring

/-- 全調和空間 H_k の次元 (k+1)² と帯状部分空間の次元 1 の対照：
    k ≥ 1 では帯状は真部分空間。 -/
theorem zonal_lt_full (k : ℕ) (hk : 1 ≤ k) : 1 < (k + 1) ^ 2 := by
  calc 1 < 2 ^ 2 := by norm_num
    _ ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2

/-- スピン表示：SU(2)×SU(2) の (k/2, k/2) の次元は (k+1)²。
    葉の旧文言「(k,k) 型」はスピン表示では (k/2,k/2) が正しい。 -/
theorem spin_dim (k : ℕ) :
    (2 * ((k : ℚ) / 2) + 1) ^ 2 = ((k : ℚ) + 1) ^ 2 := by ring

/-- 数 (j+1)/4 はすべての j で非零（計算・軽）。
    （解説：V₀ 重なりの尾が (j+1)π/4 になることは sympy の照合によるもので、
    Lean ではここで示していない。この定理はその値が 0 でないことだけ。） -/
theorem v0_tail_ne_zero (j : ℕ) : ((j : ℝ) + 1) / 4 ≠ 0 := by
  positivity

/-- 素の重なりの尾 min(j,k)+1（同パリティ）は非零。 -/
theorem plain_tail_ne_zero (j k : ℕ) : (min j k : ℝ) + 1 ≠ 0 := by
  positivity

/-- 微分項の被積分多項式の展開（反対パリティ・遠方結合の具体例）：
    x(1−x²)·U₁′(x)·U₄′(x) = −128x⁶ + 176x⁴ − 48x²
    （U₁′ = 2、U₄′ = 64x³ − 24x）。その [−1,1] 積分は 64/35 ≠ 0
    （sympy 厳密照合。j=1, k=4 は |j−k| = 3 の遠方対）。 -/
theorem deriv_integrand_expand (x : ℝ) :
    x * (1 - x ^ 2) * 2 * (64 * x ^ 3 - 24 * x)
      = -128 * x ^ 6 + 176 * x ^ 4 - 48 * x ^ 2 := by ring

/-- 数 64/35 は非零（数値・軽）。重なりの値が 64/35 になることは
    上の展開式と sympy の照合によるもので、Lean では積分を示していない。 -/
theorem deriv_overlap_value_ne_zero : (64 : ℝ) / 35 ≠ 0 := by norm_num

/-- 算術の対照（計算・軽）：j=0, k=4 は |j−k| ≥ 2 の対で、(0+1)/4 ≠ 0。
    （解説：この対での V₀ 重なりが π/4 になることは sympy の照合によるもので、
    Lean ではここで示していない。） -/
theorem far_pair_contrast :
    (0 : ℕ) + 4 ≥ 2 ∧ ((0 : ℝ) + 1) / 4 ≠ 0 := by
  constructor
  · norm_num
  · norm_num

end CFT.B1SO4Separation
