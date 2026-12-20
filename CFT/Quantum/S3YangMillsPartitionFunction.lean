/-
  S³ の上の Yang–Mills 場の 1 粒子分配関数。

  エネルギー準位 m = 2, 3, … に縮退度 2(m² − 1) のモードがあるとき、
  x = e^{−β}（0 ≤ x < 1）に対して
    z(x) = Σ_{m≥2} 2(m² − 1)x^m = (6x² − 2x³)/(1 − x)³
  である。証明は二項係数の幾何級数
  Σ_{n≥0} C(n + k, k)x^n = 1/(1 − x)^{k+1} への帰着による：
  2((n + 2)² − 1) = 4C(n + 2, 2) + 2C(n + 1, 1)。

  モードのエネルギーと縮退度 2(m² − 1) の同定（S³ 上の調和関数の
  スペクトル）は入力として仮定に残る。ここで証明するのは、
  その縮退度から分配関数の閉じた式への級数の和である。
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

namespace CFT.S3Partition

/-- 縮退度 2(m² − 1)（m ≥ 2）のモードの分配関数は
    (6x² − 2x³)/(1 − x)³ に等しい。
    種類: 定理（級数の和）／ 強さ: 0 ≤ x < 1 の全体 ／
    仮定: 準位と縮退度の同定は級数の形として入力 -/
theorem partition_function_of_degeneracy (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (2 * (((n : ℝ) + 2) ^ 2 - 1)) * x ^ (n + 2))
      ((6 * x ^ 2 - 2 * x ^ 3) / (1 - x) ^ 3) := by
  have hx : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg hx0]
    exact hx1
  have h1x : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hx
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hx
  have h := (h2.mul_left (4 * x ^ 2)).add (h1.mul_left (2 * x ^ 2))
  convert h using 1
  · ext n
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  · field_simp <;> ring

/-- 同じ内容の tsum の形。
    種類: 系 ／ 強さ: 0 ≤ x < 1 の全体 ／ 仮定: 同上 -/
theorem partition_function_tsum (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' n : ℕ, (2 * (((n : ℝ) + 2) ^ 2 - 1)) * x ^ (n + 2)
      = (6 * x ^ 2 - 2 * x ^ 3) / (1 - x) ^ 3 :=
  (partition_function_of_degeneracy x hx0 hx1).tsum_eq

/-- 分配関数が 1 になるのは 6x² − 2x³ = (1 − x)³ のときに限る。
    この方程式の (0, 1) での解が x = 2 − √3 であることは
    既存の定理が与える。
    種類: 系 ／ 強さ: 同値 ／ 仮定: 0 ≤ x < 1 -/
theorem partition_function_eq_one_iff (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' n : ℕ, (2 * (((n : ℝ) + 2) ^ 2 - 1)) * x ^ (n + 2)) = 1
      ↔ 6 * x ^ 2 - 2 * x ^ 3 = (1 - x) ^ 3 := by
  have h1x : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by linarith))
  rw [partition_function_tsum x hx0 hx1]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    exact div_self (pow_ne_zero 3 h1x)

end CFT.S3Partition
