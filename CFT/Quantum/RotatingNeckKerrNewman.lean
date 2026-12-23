/-
  鍵 C（XV.24）：極限 Kerr–Newman の地平線の近くの計量（回転する首）は Einstein–Maxwell の解である。

  r₀² = a² + Q²、Σ = r₀² + a²cos²θ、B = r₀² + a²、k = 2ar₀/B、Γ = B² sin²θ/Σ として
    ds² = Σ(−ρ²dt² + dρ²/ρ² + dθ²) + Γ(dφ + kρ dt)²、
    A = E₀ρ dt + Φ(θ)(dφ + kρ dt)、E₀ = Q³/B、Φ = Q a r₀ sin²θ/Σ。
  Φ と E₀ は方程式から決めたもので、両極 sin θ = 0 で Φ = 0（正則なゲージ）。
  * `kn_einstein`：R_ij = 2T_ij（T_ij = F_ik F_j^k − ¼g_ij F²）の 16 成分。F = dA も実際の偏微分。
  * `kn_einstein_tensor`：スカラー曲率が 0 なので G_ij = 2T_ij。
  * `kn_maxwell`：∂_j(√(−g) F^ij) = 0 の 4 成分。
  定義域は ρ ≠ 0、sin θ ≠ 0（座標の特異点を除く）。仮定は r₀ > 0（a, Q のどちらかが 0 でない）。
-/
import CFT.Quantum.RotatingNeckCurvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace CFT.RotatingNeck

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.NullSplit Real Filter Topology

/-! ### 電磁場の応力（一点での値） -/

/-- 電磁場の応力 T_ij = F_ik F_j^k − ¼ g_ij F²（定義）。gi は逆計量 -/
noncomputable def emT (gm gi F : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (∑ m, ∑ n, gi m n * F i m * F j n)
    - 1 / 4 * gm i j * ∑ b, ∑ d, gi b d * ∑ m, ∑ n, gi m n * F b m * F d n

/-- 場の強さの表（定義）：F_ρt = e、F_θt = khρ、F_θφ = h -/
def fTab (e h k r : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, -e, -k*h*r, 0], ![e, 0, 0, 0], ![k*h*r, 0, 0, h], ![0, 0, -h, 0]]

theorem fTab_00 (e h k r : ℝ) : fTab e h k r 0 0 = 0 := rfl
theorem fTab_01 (e h k r : ℝ) : fTab e h k r 0 1 = -e := rfl
theorem fTab_02 (e h k r : ℝ) : fTab e h k r 0 2 = -k*h*r := rfl
theorem fTab_03 (e h k r : ℝ) : fTab e h k r 0 3 = 0 := rfl
theorem fTab_10 (e h k r : ℝ) : fTab e h k r 1 0 = e := rfl
theorem fTab_11 (e h k r : ℝ) : fTab e h k r 1 1 = 0 := rfl
theorem fTab_12 (e h k r : ℝ) : fTab e h k r 1 2 = 0 := rfl
theorem fTab_13 (e h k r : ℝ) : fTab e h k r 1 3 = 0 := rfl
theorem fTab_20 (e h k r : ℝ) : fTab e h k r 2 0 = k*h*r := rfl
theorem fTab_21 (e h k r : ℝ) : fTab e h k r 2 1 = 0 := rfl
theorem fTab_22 (e h k r : ℝ) : fTab e h k r 2 2 = 0 := rfl
theorem fTab_23 (e h k r : ℝ) : fTab e h k r 2 3 = h := rfl
theorem fTab_30 (e h k r : ℝ) : fTab e h k r 3 0 = 0 := rfl
theorem fTab_31 (e h k r : ℝ) : fTab e h k r 3 1 = 0 := rfl
theorem fTab_32 (e h k r : ℝ) : fTab e h k r 3 2 = -h := rfl
theorem fTab_33 (e h k r : ℝ) : fTab e h k r 3 3 = 0 := rfl

/-- F_ik F_j^k の表（定義） -/
noncomputable def kTab (e h r p Si Gi k : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![Si*e^2*r^2 + Si*k^2*h^2*r^2, 0, 0, Si*k*h^2*r],
    ![0, -Si*e^2*p^2, 0, 0],
    ![0, 0, Gi*h^2, 0],
    ![Si*k*h^2*r, 0, 0, Si*h^2]]

theorem kTab_00 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 0 0 = Si*e^2*r^2 + Si*k^2*h^2*r^2 := rfl
theorem kTab_01 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 0 1 = 0 := rfl
theorem kTab_02 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 0 2 = 0 := rfl
theorem kTab_03 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 0 3 = Si*k*h^2*r := rfl
theorem kTab_10 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 1 0 = 0 := rfl
theorem kTab_11 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 1 1 = -Si*e^2*p^2 := rfl
theorem kTab_12 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 1 2 = 0 := rfl
theorem kTab_13 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 1 3 = 0 := rfl
theorem kTab_20 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 2 0 = 0 := rfl
theorem kTab_21 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 2 1 = 0 := rfl
theorem kTab_22 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 2 2 = Gi*h^2 := rfl
theorem kTab_23 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 2 3 = 0 := rfl
theorem kTab_30 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 3 0 = Si*k*h^2*r := rfl
theorem kTab_31 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 3 1 = 0 := rfl
theorem kTab_32 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 3 2 = 0 := rfl
theorem kTab_33 (e h r p Si Gi k : ℝ) : kTab e h r p Si Gi k 3 3 = Si*h^2 := rfl

/-- 計算（重）：回転する首の形の計量の上の応力。2T_ij = (e²/S² + h²/(SG))·ĝ_ij、
    ĝ は (t, ρ) の部分の符号を変えた計量。仮定：r p = S Si = G Gi = 1 -/
theorem emT_neck (e h r p S Si G Gi k : ℝ) (hr : r * p = 1) (hS : S * Si = 1) (hG : G * Gi = 1)
    (i j : Fin 4) :
    2 * emT (sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G)
        (sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si)) (fTab e h k r) i j
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G i j := by
  have c00 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 0 m
      * fTab e h k r 0 n) = kTab e h r p Si Gi k 0 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_00, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c01 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 0 m
      * fTab e h k r 1 n) = kTab e h r p Si Gi k 0 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_01, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c02 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 0 m
      * fTab e h k r 2 n) = kTab e h r p Si Gi k 0 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_02, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c03 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 0 m
      * fTab e h k r 3 n) = kTab e h r p Si Gi k 0 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_03, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c10 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 1 m
      * fTab e h k r 0 n) = kTab e h r p Si Gi k 1 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c11 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 1 m
      * fTab e h k r 1 n) = kTab e h r p Si Gi k 1 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c12 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 1 m
      * fTab e h k r 2 n) = kTab e h r p Si Gi k 1 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si*e*k*p*h) * hr
  have c13 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 1 m
      * fTab e h k r 3 n) = kTab e h r p Si Gi k 1 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c20 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 2 m
      * fTab e h k r 0 n) = kTab e h r p Si Gi k 2 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_20, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c21 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 2 m
      * fTab e h k r 1 n) = kTab e h r p Si Gi k 2 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_21, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si*e*k*p*h) * hr
  have c22 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 2 m
      * fTab e h k r 2 n) = kTab e h r p Si Gi k 2 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_22, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si*k^2*p*h^2*r + Si*k^2*h^2) * hr
  have c23 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 2 m
      * fTab e h k r 3 n) = kTab e h r p Si Gi k 2 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_23, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c30 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 3 m
      * fTab e h k r 0 n) = kTab e h r p Si Gi k 3 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_30, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c31 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 3 m
      * fTab e h k r 1 n) = kTab e h r p Si Gi k 3 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_31, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c32 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 3 m
      * fTab e h k r 2 n) = kTab e h r p Si Gi k 3 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_32, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c33 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r 3 m
      * fTab e h k r 3 n) = kTab e h r p Si Gi k 3 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, kTab_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have hK : ∀ i j, (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) m n * fTab e h k r i m
      * fTab e h k r j n) = kTab e h r p Si Gi k i j := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]
  have hF : (∑ b, ∑ d, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) b d
      * kTab e h r p Si Gi k b d) = 2*h^2*Si*Gi - 2*e^2*Si^2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, kTab_00, kTab_01, kTab_02, kTab_03, kTab_10, kTab_11, kTab_12, kTab_13, kTab_20, kTab_21, kTab_22, kTab_23, kTab_30, kTab_31, kTab_32, kTab_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    linear_combination (-2*Si^2*e^2*p*r - 2*Si^2*e^2 - Si^2*k^2*p*h^2*r + Si^2*k^2*h^2) * hr
  unfold emT
  simp only [hK, hF]
  have t00 : 2 * (kTab e h r p Si Gi k 0 0
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 0 0 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 0 0 := by
    rw [kTab_00, sblk_00, sblk_00]
    linear_combination (-2*Si*e^2*r^2) * hS + (-2*Si*k^2*h^2*r^2) * hG
  have t01 : 2 * (kTab e h r p Si Gi k 0 1
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 0 1 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 0 1 := by
    rw [kTab_01, sblk_01, sblk_01]
    linear_combination (0 : ℝ)
  have t02 : 2 * (kTab e h r p Si Gi k 0 2
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 0 2 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 0 2 := by
    rw [kTab_02, sblk_02, sblk_02]
    linear_combination (0 : ℝ)
  have t03 : 2 * (kTab e h r p Si Gi k 0 3
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 0 3 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 0 3 := by
    rw [kTab_03, sblk_03, sblk_03]
    linear_combination (-2*Si*k*h^2*r) * hG
  have t10 : 2 * (kTab e h r p Si Gi k 1 0
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 1 0 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 1 0 := by
    rw [kTab_10, sblk_10, sblk_10]
    linear_combination (0 : ℝ)
  have t11 : 2 * (kTab e h r p Si Gi k 1 1
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 1 1 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 1 1 := by
    rw [kTab_11, sblk_11, sblk_11]
    linear_combination (2*Si*e^2*p^2) * hS
  have t12 : 2 * (kTab e h r p Si Gi k 1 2
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 1 2 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 1 2 := by
    rw [kTab_12, sblk_12, sblk_12]
    linear_combination (0 : ℝ)
  have t13 : 2 * (kTab e h r p Si Gi k 1 3
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 1 3 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 1 3 := by
    rw [kTab_13, sblk_13, sblk_13]
    linear_combination (0 : ℝ)
  have t20 : 2 * (kTab e h r p Si Gi k 2 0
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 2 0 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 2 0 := by
    rw [kTab_20, sblk_20, sblk_20]
    linear_combination (0 : ℝ)
  have t21 : 2 * (kTab e h r p Si Gi k 2 1
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 2 1 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 2 1 := by
    rw [kTab_21, sblk_21, sblk_21]
    linear_combination (0 : ℝ)
  have t22 : 2 * (kTab e h r p Si Gi k 2 2
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 2 2 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 2 2 := by
    rw [kTab_22, sblk_22, sblk_22]
    linear_combination (-2*Gi*h^2) * hS
  have t23 : 2 * (kTab e h r p Si Gi k 2 3
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 2 3 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 2 3 := by
    rw [kTab_23, sblk_23, sblk_23]
    linear_combination (0 : ℝ)
  have t30 : 2 * (kTab e h r p Si Gi k 3 0
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 3 0 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 3 0 := by
    rw [kTab_30, sblk_30, sblk_30]
    linear_combination (-2*Si*k*h^2*r) * hG
  have t31 : 2 * (kTab e h r p Si Gi k 3 1
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 3 1 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 3 1 := by
    rw [kTab_31, sblk_31, sblk_31]
    linear_combination (0 : ℝ)
  have t32 : 2 * (kTab e h r p Si Gi k 3 2
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 3 2 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 3 2 := by
    rw [kTab_32, sblk_32, sblk_32]
    linear_combination (0 : ℝ)
  have t33 : 2 * (kTab e h r p Si Gi k 3 3
      - 1 / 4 * sblk ((k^2*G - S)*r^2) (k*G*r) (S*p^2) S G 3 3 * (2*h^2*Si*Gi - 2*e^2*Si^2))
      = (e^2*Si^2 + h^2*Si*Gi) * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G 3 3 := by
    rw [kTab_33, sblk_33, sblk_33]
    linear_combination (-2*Si*h^2) * hG
  fin_cases i <;> fin_cases j
  exacts [t00, t01, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33]

/-! ### Kerr–Newman の値 -/

/-- 計算（重）：極限 Kerr–Newman の値を入れると、Ricci テンソルの表は (Q²/Σ²)·ĝ_ij。
    be = 1/B、sg = 1/sin θ。一点での値の恒等式 -/
theorem kn_ricci_values (a Q r0 s c r p S Si B be sg : ℝ)
    (hSi : S * Si = 1) (hbe : B * be = 1) (hsg : s * sg = 1) (hS : S = r0^2 + a^2*c^2)
    (hB : B = r0^2 + a^2) (hcs : s^2 + c^2 = 1) (hr0 : r0^2 = a^2 + Q^2) (i j : Fin 4) :
    neckRic r p S Si (-2*a^2*c*s) (-2*a^2*(c^2 - s^2)) (B^2*Si*s^2)
        (S*be^2*sg^2) (2*B^3*Si^2*c*s) (2*B^3*(4*Si^3*a^2*c^2*s^2 + Si^2*(c^2 - s^2))) (2*a*be*r0) i j
      = Q^2*Si^2 * sblk ((S + (2*a*be*r0)^2*(B^2*Si*s^2))*r^2) ((2*a*be*r0)*(B^2*Si*s^2)*r) (-S*p^2) S (B^2*Si*s^2) i j := by
  have hm : ∀ (u a b c d e : ℝ), u * sblk a b c d e i j
      = sblk (u*a) (u*b) (u*c) (u*d) (u*e) i j := by
    intro u a b c d e
    fin_cases i <;> fin_cases j
    exacts [rfl, mul_zero u, mul_zero u, rfl, mul_zero u, rfl, mul_zero u, mul_zero u, mul_zero u,
      mul_zero u, rfl, mul_zero u, rfl, mul_zero u, mul_zero u, rfl]
  rw [hm]
  unfold neckRic
  refine sblk_congr ?_ ?_ ?_ ?_ ?_ i j
  · linear_combination (B*S^2*Si^4*a^2*c^2*r^2 + 4*B*S*Si^4*a^2*c^2*r^2*r0^2 - 4*B*S*Si^4*a^2*r^2*r0^2*s^2 + B*S*Si^3*a^2*c^2*r^2 + 12*B*Si^4*a^4*c^2*r^2*r0^2*s^2 + 4*B*Si^3*a^2*c^2*r^2*r0^2 - 4*B*Si^3*a^2*r^2*r0^2*s^2 + Q^2*S^3*Si^4*r^2 + Q^2*S^2*Si^3*r^2 + 4*Q^2*S*Si^4*a^2*r^2*r0^2*s^2 + Q^2*S*Si^2*r^2 + 4*Q^2*Si^3*a^2*r^2*r0^2*s^2 - S^4*Si^4*r^2 + S^3*Si^4*a^2*c^2*r^2 - S^3*Si^4*a^2*r^2*s^2 - S^3*Si^3*r^2 + S^2*Si^4*a^4*c^2*r^2*s^2 + 2*S^2*Si^4*a^2*r^2*r0^2*s^2 + S^2*Si^3*a^2*c^2*r^2 - S^2*Si^3*a^2*r^2*s^2 - S^2*Si^2*r^2 + S*Si^3*a^4*c^2*r^2*s^2 + 2*S*Si^3*a^2*r^2*r0^2*s^2 + S*Si^2*a^2*c^2*r^2 - S*Si^2*a^2*r^2*s^2 - S*Si*r^2 + 8*Si^4*a^4*r^2*r0^4*s^4 + Si^2*a^4*c^2*r^2*s^2 + 2*Si^2*a^2*r^2*r0^2*s^2 + Si*a^2*c^2*r^2 - Si*a^2*r^2*s^2 - r^2) * hSi + (4*B^5*S*Si^5*a^2*be^3*c^2*r^2*r0^2*s^2*sg^2 + 4*B^4*S*Si^5*a^2*be^2*c^2*r^2*r0^2*s^2*sg^2 + 4*B^3*S*Si^5*a^2*be*c^2*r^2*r0^2*s^2*sg^2 - 8*B^3*Si^4*a^4*be^3*r^2*r0^4*s^4 + 4*B^2*S*Si^5*a^2*c^2*r^2*r0^2*s^2*sg^2 - B^2*S*Si^3*a^2*be*c^2*r^2*s^2*sg^2 - 8*B^2*Si^4*a^4*be^2*r^2*r0^4*s^4 - 12*B^2*Si^4*a^4*be*c^2*r^2*r0^2*s^2 - 4*B^2*Si^3*a^2*be*c^2*r^2*r0^2 + 4*B^2*Si^3*a^2*be*r^2*r0^2*s^2 - 4*B*Q^2*Si^3*a^2*be*r^2*r0^2*s^2 - B*S*Si^3*a^2*c^2*r^2*s^2*sg^2 - 8*B*Si^4*a^4*be*r^2*r0^4*s^4 - 12*B*Si^4*a^4*c^2*r^2*r0^2*s^2 - 4*B*Si^3*a^2*c^2*r^2*r0^2 + 4*B*Si^3*a^2*r^2*r0^2*s^2 - 2*B*Si^2*a^2*be*r^2*r0^2*s^2 - 4*Q^2*Si^3*a^2*r^2*r0^2*s^2 - 8*Si^4*a^4*r^2*r0^4*s^4 - 2*Si^2*a^2*r^2*r0^2*s^2) * hbe + (4*B^2*S*Si^5*a^2*c^2*r^2*r0^2*s*sg + 4*B^2*S*Si^5*a^2*c^2*r^2*r0^2 - B*S*Si^3*a^2*c^2*r^2*s*sg - B*S*Si^3*a^2*c^2*r^2) * hsg + (Si^5*(4*B^2*a^2*c^2*r^2*r0^2 - B*S^2*a^2*c^2*r^2 - B*S*a^4*c^4*r^2 - 5*B*S*a^2*c^2*r^2*r0^2 + 4*B*S*a^2*r^2*r0^2*s^2 - B*a^6*c^6*r^2 - 6*B*a^4*c^4*r^2*r0^2 - 8*B*a^4*c^2*r^2*r0^2*s^2 - 5*B*a^2*c^2*r^2*r0^4 + 4*B*a^2*r^2*r0^4*s^2 - Q^2*S^3*r^2 - Q^2*S^2*a^2*c^2*r^2 - Q^2*S^2*r^2*r0^2 - Q^2*S*a^4*c^4*r^2 - 2*Q^2*S*a^2*c^2*r^2*r0^2 - 4*Q^2*S*a^2*r^2*r0^2*s^2 - Q^2*S*r^2*r0^4 - Q^2*a^6*c^6*r^2 - 3*Q^2*a^4*c^4*r^2*r0^2 - 4*Q^2*a^4*c^2*r^2*r0^2*s^2 - 3*Q^2*a^2*c^2*r^2*r0^4 - 4*Q^2*a^2*r^2*r0^4*s^2 - Q^2*r^2*r0^6 + S^4*r^2 + S^3*a^2*r^2*s^2 + S^3*r^2*r0^2 + S^2*a^2*c^2*r^2*r0^2 - S^2*a^2*r^2*r0^2*s^2 + S^2*r^2*r0^4 + S*a^4*c^4*r^2*r0^2 - S*a^4*c^2*r^2*r0^2*s^2 + 2*S*a^2*c^2*r^2*r0^4 - S*a^2*r^2*r0^4*s^2 + S*r^2*r0^6 + a^6*c^6*r^2*r0^2 - a^6*c^4*r^2*r0^2*s^2 + 3*a^4*c^4*r^2*r0^4 - 2*a^4*c^2*r^2*r0^4*s^2 - 8*a^4*r^2*r0^4*s^4 + 3*a^2*c^2*r^2*r0^6 - a^2*r^2*r0^6*s^2 + r^2*r0^8)) * hS + (Si^5*(4*B*a^4*c^4*r^2*r0^2 + 4*B*a^2*c^2*r^2*r0^4 - a^8*c^8*r^2 - 7*a^6*c^6*r^2*r0^2 - 8*a^6*c^4*r^2*r0^2*s^2 + 4*a^6*c^4*r^2*r0^2 - 7*a^4*c^4*r^2*r0^4 - 4*a^4*c^2*r^2*r0^4*s^2 + 4*a^4*c^2*r^2*r0^4 - a^2*c^2*r^2*r0^6 + 4*a^2*r^2*r0^6*s^2)) * hB + (Si^5*(-4*Q^2*a^6*c^4*r^2*r0^2 - 8*Q^2*a^4*c^2*r^2*r0^4 - 4*Q^2*a^2*r^2*r0^6 - a^8*c^6*r^2*r0^2 - 8*a^8*c^4*r^2*r0^2 - 3*a^6*c^4*r^2*r0^4 - 8*a^6*c^2*r^2*r0^4*s^2 - 12*a^6*c^2*r^2*r0^4 + a^4*c^2*r^2*r0^6 - 8*a^4*r^2*r0^6*s^2 - 4*a^4*r^2*r0^6 + 3*a^2*r^2*r0^8)) * hcs + (Si^5*(a^8*c^8*r^2 + 4*a^6*c^4*r^2*r0^2 - 2*a^4*c^4*r^2*r0^4 + 8*a^4*c^2*r^2*r0^4 + 4*a^2*r^2*r0^6 + r^2*r0^8)) * hr0
  · linear_combination (2*B^2*S*Si^4*a*c^2*r*r0 - 2*B^2*S*Si^4*a*r*r0*s^2 + 6*B^2*Si^4*a^3*c^2*r*r0*s^2 + 2*B^2*Si^3*a*c^2*r*r0 - 2*B^2*Si^3*a*r*r0*s^2 + 2*B*Q^2*S*Si^4*a*r*r0*s^2 + 2*B*Q^2*Si^3*a*r*r0*s^2 + 4*B*Si^4*a^3*r*r0^3*s^4) * hSi + (2*B^5*S*Si^5*a*be^2*c^2*r*r0*s^2*sg^2 + 2*B^4*S*Si^5*a*be*c^2*r*r0*s^2*sg^2 + 2*B^3*S*Si^5*a*c^2*r*r0*s^2*sg^2 - 4*B^3*Si^4*a^3*be^2*r*r0^3*s^4 - 4*B^2*Si^4*a^3*be*r*r0^3*s^4 - 6*B^2*Si^4*a^3*c^2*r*r0*s^2 - 2*B^2*Si^3*a*c^2*r*r0 + 2*B^2*Si^3*a*r*r0*s^2 - 2*B*Q^2*Si^3*a*r*r0*s^2 - 4*B*Si^4*a^3*r*r0^3*s^4) * hbe + (2*B^3*S*Si^5*a*c^2*r*r0*s*sg + 2*B^3*S*Si^5*a*c^2*r*r0) * hsg + (Si^5*(2*B^3*a*c^2*r*r0 - 2*B^2*S*a*c^2*r*r0 + 2*B^2*S*a*r*r0*s^2 - 2*B^2*a^3*c^4*r*r0 - 4*B^2*a^3*c^2*r*r0*s^2 - 2*B^2*a*c^2*r*r0^3 + 2*B^2*a*r*r0^3*s^2 - 2*B*Q^2*S*a*r*r0*s^2 - 2*B*Q^2*a^3*c^2*r*r0*s^2 - 2*B*Q^2*a*r*r0^3*s^2 - 4*B*a^3*r*r0^3*s^4)) * hS + (Si^5*(2*B^2*a^3*c^4*r*r0 + 2*B^2*a*c^2*r*r0^3 - 2*B*a^5*c^6*r*r0 - 4*B*a^5*c^4*r*r0*s^2 + 2*B*a^5*c^4*r*r0 - 2*B*a^3*c^4*r*r0^3 - 2*B*a^3*c^2*r*r0^3*s^2 + 2*B*a^3*c^2*r*r0^3 + 2*B*a*r*r0^5*s^2 - 2*Q^2*a^5*c^4*r*r0*s^2 - 4*Q^2*a^3*c^2*r*r0^3*s^2 - 2*Q^2*a*r*r0^5*s^2 - 2*a^7*c^6*r*r0 - 4*a^7*c^4*r*r0*s^2 + 2*a^7*c^4*r*r0 - 2*a^5*c^6*r*r0^3 - 4*a^5*c^4*r*r0^3*s^2 - 4*a^5*c^2*r*r0^3*s^4 - 2*a^5*c^2*r*r0^3*s^2 + 2*a^5*c^2*r*r0^3 - 2*a^3*c^4*r*r0^5 - 2*a^3*c^2*r*r0^5*s^2 + 2*a^3*c^2*r*r0^5 - 4*a^3*r*r0^5*s^4 + 2*a^3*r*r0^5*s^2 + 2*a*r*r0^7*s^2)) * hB + (Si^5*(-2*Q^2*a^7*c^4*r*r0 - 2*Q^2*a^5*c^4*r*r0^3 - 4*Q^2*a^5*c^2*r*r0^3 - 4*Q^2*a^3*c^2*r*r0^5 - 2*Q^2*a^3*r*r0^5 - 2*Q^2*a*r*r0^7 - 4*a^9*c^4*r*r0 - 4*a^7*c^4*r*r0^3 - 4*a^7*c^2*r*r0^3*s^2 - 6*a^7*c^2*r*r0^3 - 4*a^5*c^2*r*r0^5*s^2 - 4*a^5*c^2*r*r0^5 - 4*a^5*r*r0^5*s^2 - 2*a^5*r*r0^5 + 2*a^3*c^2*r*r0^7 - 4*a^3*r*r0^7*s^2 + 2*a*r*r0^9)) * hcs + (Si^5*(-2*a^7*c^6*r*r0 + 2*a^7*c^4*r*r0 - 2*a^5*c^6*r*r0^3 - 2*a^5*c^4*r*r0^3 + 4*a^5*c^2*r*r0^3 - 4*a^3*c^4*r*r0^5 + 2*a^3*c^2*r*r0^5 + 2*a^3*r*r0^5 - 2*a*c^2*r*r0^7 + 2*a*r*r0^7)) * hr0
  · linear_combination (-Q^2*S*Si^2*p^2 + S^2*Si^2*p^2 - S*Si^2*a^2*c^2*p^2 + S*Si^2*a^2*p^2*s^2 + S*Si*p^2 - Si^2*a^4*c^2*p^2*s^2 - 2*Si^2*a^2*p^2*r0^2*s^2 - Si*a^2*c^2*p^2 + Si*a^2*p^2*s^2 + p^2) * hSi + (B^2*S*Si^3*a^2*be*c^2*p^2*s^2*sg^2 + B*S*Si^3*a^2*c^2*p^2*s^2*sg^2 + 2*B*Si^2*a^2*be*p^2*r0^2*s^2 + 2*Si^2*a^2*p^2*r0^2*s^2) * hbe + (B*S*Si^3*a^2*c^2*p^2*s*sg + B*S*Si^3*a^2*c^2*p^2) * hsg + (Si^3*(B*a^2*c^2*p^2 + Q^2*S*p^2 + Q^2*a^2*c^2*p^2 + Q^2*p^2*r0^2 - S^2*p^2 - S*a^2*p^2*s^2 - S*p^2*r0^2 - a^2*c^2*p^2*r0^2 + a^2*p^2*r0^2*s^2 - p^2*r0^4)) * hS + (Si^3*(a^4*c^4*p^2 + a^2*c^2*p^2*r0^2)) * hB + (Si^3*(a^4*c^2*p^2*r0^2 + a^2*p^2*r0^4)) * hcs + (Si^3*(-a^4*c^4*p^2 - 2*a^2*c^2*p^2*r0^2 - p^2*r0^4)) * hr0
  · linear_combination (B*S^2*Si^3*c^2*sg^2 - B*S^2*Si^3 + 5*B*S*Si^3*a^2*c^2 + B*S*Si^2*c^2*sg^2 - B*S*Si^2 + Q^2*S^2*Si^3 + Q^2*S*Si^2 - 2*S^2*Si^3*a^2*c^2 + 2*S^2*Si^3*a^2*s^2 - 4*S*Si^3*a^4*c^2*s^2 - 2*S*Si^2*a^2*c^2 + 2*S*Si^2*a^2*s^2 - 4*Si^2*a^4*c^2*s^2 - 2*Si*a^2*c^2 + 2*Si*a^2*s^2) * hSi + (B^5*S^2*Si^4*be^3*c^2*s^2*sg^4 + B^4*S^2*Si^4*be^2*c^2*s^2*sg^4 + B^3*S^2*Si^4*be*c^2*s^2*sg^4 + B^2*S^2*Si^4*c^2*s^2*sg^4 - 5*B^2*S*Si^3*a^2*be*c^2*s^2*sg^2 - B^2*S*Si^2*be*c^2*sg^2 + B^2*S*Si^2*be*s^2*sg^2 - 5*B*S*Si^3*a^2*c^2*s^2*sg^2 - B*S*Si^2*c^2*sg^2 + B*S*Si^2*s^2*sg^2) * hbe + (B^2*S^2*Si^4*c^2*s*sg^3 + B^2*S^2*Si^4*c^2*sg^2 - 5*B*S*Si^3*a^2*c^2*s*sg - 5*B*S*Si^3*a^2*c^2 + B*S*Si^2*s*sg + B*S*Si^2 + Si^4*(-B*S^3*s*sg - B*S^3 + 5*B*S^2*a^2*c^2*s*sg + 5*B*S^2*a^2*c^2 + Q^2*S^3*s*sg + Q^2*S^3 - 2*S^3*a^2*c^2*s*sg - 2*S^3*a^2*c^2 + 2*S^3*a^2*s^3*sg + 2*S^3*a^2*s^2 - 4*S^2*a^4*c^2*s^3*sg - 4*S^2*a^4*c^2*s^2)) * hsg + (Si^4*sg^2*(B^2*S*c^2 + B^2*a^2*c^4 + B^2*c^2*r0^2 - B*S^2*c^2 + B*S^2*s^2 - B*S*a^2*c^4 - 4*B*S*a^2*c^2*s^2 - B*S*c^2*r0^2 + B*S*r0^2*s^2 - B*a^4*c^6 - 4*B*a^4*c^4*s^2 - 2*B*a^2*c^4*r0^2 - 3*B*a^2*c^2*r0^2*s^2 - B*c^2*r0^4 + B*r0^4*s^2 - Q^2*S^2*s^2 - Q^2*S*a^2*c^2*s^2 - Q^2*S*r0^2*s^2 - Q^2*a^4*c^4*s^2 - 2*Q^2*a^2*c^2*r0^2*s^2 - Q^2*r0^4*s^2 + 2*S^2*a^2*c^2*s^2 - 2*S^2*a^2*s^4 + 2*S*a^4*c^4*s^2 + 2*S*a^4*c^2*s^4 + 2*S*a^2*c^2*r0^2*s^2 - 2*S*a^2*r0^2*s^4 + 2*a^6*c^6*s^2 + 2*a^6*c^4*s^4 + 4*a^4*c^4*r0^2*s^2 + 2*a^2*c^2*r0^4*s^2 - 2*a^2*r0^4*s^4)) * hS + (Si^4*sg^2*(B*a^4*c^6 + 2*B*a^2*c^4*r0^2 + B*c^2*r0^4 - a^6*c^8 - 4*a^6*c^6*s^2 + a^6*c^6 - 2*a^4*c^6*r0^2 - 7*a^4*c^4*r0^2*s^2 + 2*a^4*c^4*r0^2 - a^2*c^4*r0^4 - 2*a^2*c^2*r0^4*s^2 + a^2*c^2*r0^4 + r0^6*s^2)) * hB + (Si^4*sg^2*(-Q^2*a^6*c^6 - 3*Q^2*a^4*c^4*r0^2 - 3*Q^2*a^2*c^2*r0^4 - Q^2*r0^6 + 2*a^8*c^6*s^2 - 2*a^8*c^6 + 2*a^6*c^4*r0^2*s^2 - 5*a^6*c^4*r0^2 + a^4*c^4*r0^4 - 2*a^4*c^2*r0^4*s^2 - 4*a^4*c^2*r0^4 + 2*a^2*c^2*r0^6 - 2*a^2*r0^6*s^2 - a^2*r0^6 + r0^8)) * hcs + (Si^4*sg^2*(-a^6*c^8 + a^6*c^6 - 3*a^4*c^6*r0^2 + 3*a^4*c^4*r0^2 - 3*a^2*c^4*r0^4 + 3*a^2*c^2*r0^4 - c^2*r0^6 + r0^6)) * hr0
  · linear_combination (B^3*S*Si^4*c^2 - B^3*S*Si^4*s^2 + 3*B^3*Si^4*a^2*c^2*s^2 + B^3*Si^3*c^2 - B^3*Si^3*s^2 + B^2*Q^2*S*Si^4*s^2 + B^2*Q^2*Si^3*s^2 + 2*B^2*Si^4*a^2*r0^2*s^4) * hSi + (B^5*S*Si^5*be*c^2*s^2*sg^2 + B^4*S*Si^5*c^2*s^2*sg^2 - 2*B^3*Si^4*a^2*be*r0^2*s^4 - 2*B^2*Si^4*a^2*r0^2*s^4) * hbe + (B^4*S*Si^5*c^2*s*sg + B^4*S*Si^5*c^2) * hsg + (Si^5*(B^4*c^2 - B^3*S*c^2 + B^3*S*s^2 - B^3*a^2*c^4 - 2*B^3*a^2*c^2*s^2 - B^3*c^2*r0^2 + B^3*r0^2*s^2 - B^2*Q^2*S*s^2 - B^2*Q^2*a^2*c^2*s^2 - B^2*Q^2*r0^2*s^2 - 2*B^2*a^2*r0^2*s^4)) * hS + (Si^5*(B^3*a^2*c^4 + B^3*c^2*r0^2 - B^2*a^4*c^6 - 2*B^2*a^4*c^4*s^2 + B^2*a^4*c^4 - B^2*a^2*c^4*r0^2 - B^2*a^2*c^2*r0^2*s^2 + B^2*a^2*c^2*r0^2 + B^2*r0^4*s^2 - B*Q^2*a^4*c^4*s^2 - 2*B*Q^2*a^2*c^2*r0^2*s^2 - B*Q^2*r0^4*s^2 - B*a^6*c^6 - 2*B*a^6*c^4*s^2 + B*a^6*c^4 - B*a^4*c^6*r0^2 - 2*B*a^4*c^4*r0^2*s^2 - 2*B*a^4*c^2*r0^2*s^4 - B*a^4*c^2*r0^2*s^2 + B*a^4*c^2*r0^2 - B*a^2*c^4*r0^4 - B*a^2*c^2*r0^4*s^2 + B*a^2*c^2*r0^4 - 2*B*a^2*r0^4*s^4 + B*a^2*r0^4*s^2 + B*r0^6*s^2 - Q^2*a^6*c^4*s^2 - Q^2*a^4*c^4*r0^2*s^2 - 2*Q^2*a^4*c^2*r0^2*s^2 - 2*Q^2*a^2*c^2*r0^4*s^2 - Q^2*a^2*r0^4*s^2 - Q^2*r0^6*s^2 - a^8*c^6 - 2*a^8*c^4*s^2 + a^8*c^4 - 2*a^6*c^6*r0^2 - 4*a^6*c^4*r0^2*s^2 + a^6*c^4*r0^2 - 2*a^6*c^2*r0^2*s^4 - a^6*c^2*r0^2*s^2 + a^6*c^2*r0^2 - a^4*c^6*r0^4 - 2*a^4*c^4*r0^4*s^2 - a^4*c^4*r0^4 - 2*a^4*c^2*r0^4*s^4 - 2*a^4*c^2*r0^4*s^2 + 2*a^4*c^2*r0^4 - 2*a^4*r0^4*s^4 + a^4*r0^4*s^2 - a^2*c^4*r0^6 - a^2*c^2*r0^6*s^2 + a^2*c^2*r0^6 - 2*a^2*r0^6*s^4 + 2*a^2*r0^6*s^2 + r0^8*s^2)) * hB + (Si^5*(-Q^2*a^8*c^4 - 2*Q^2*a^6*c^4*r0^2 - 2*Q^2*a^6*c^2*r0^2 - Q^2*a^4*c^4*r0^4 - 4*Q^2*a^4*c^2*r0^4 - Q^2*a^4*r0^4 - 2*Q^2*a^2*c^2*r0^6 - 2*Q^2*a^2*r0^6 - Q^2*r0^8 - 2*a^10*c^4 - 4*a^8*c^4*r0^2 - 2*a^8*c^2*r0^2*s^2 - 3*a^8*c^2*r0^2 - 2*a^6*c^4*r0^4 - 4*a^6*c^2*r0^4*s^2 - 5*a^6*c^2*r0^4 - 2*a^6*r0^4*s^2 - a^6*r0^4 - 2*a^4*c^2*r0^6*s^2 - a^4*c^2*r0^6 - 4*a^4*r0^6*s^2 - a^4*r0^6 + a^2*c^2*r0^8 - 2*a^2*r0^8*s^2 + a^2*r0^8 + r0^10)) * hcs + (Si^5*(-a^8*c^6 + a^8*c^4 - 2*a^6*c^6*r0^2 + 2*a^6*c^2*r0^2 - a^4*c^6*r0^4 - 3*a^4*c^4*r0^4 + 3*a^4*c^2*r0^4 + a^4*r0^4 - 2*a^2*c^4*r0^6 + 2*a^2*r0^6 - c^2*r0^8 + r0^8)) * hr0

/-- 計算（中）：電磁場の大きさ。e²/Σ² + h²/(ΣΓ) = Q²/Σ²、e = Q(r₀² − a²c²)/Σ、h = 2Qar₀scB/Σ² -/
theorem kn_field_values (a Q r0 s c r p S Si B be sg : ℝ)
    (hSi : S * Si = 1) (hbe : B * be = 1) (hsg : s * sg = 1) (hS : S = r0^2 + a^2*c^2)
    (hB : B = r0^2 + a^2) (hcs : s^2 + c^2 = 1) (hr0 : r0^2 = a^2 + Q^2) :
    (Q*(r0^2 - a^2*c^2)*Si)^2*Si^2 + (2*Q*a*r0*s*c*B*Si^2)^2*Si*(S*be^2*sg^2) = Q^2*Si^2 := by
  linear_combination (Q^2*S^2*Si^4 + Q^2*S*Si^3 - Q^2*Si^4*a^4*c^4 + 2*Q^2*Si^4*a^2*c^2*r0^2 - Q^2*Si^4*r0^4 + Q^2*Si^2) * hSi + (4*B*Q^2*S*Si^5*a^2*be*c^2*r0^2*s^2*sg^2 + 4*Q^2*S*Si^5*a^2*c^2*r0^2*s^2*sg^2) * hbe + (4*Q^2*S*Si^5*a^2*c^2*r0^2*s*sg + 4*Q^2*S*Si^5*a^2*c^2*r0^2) * hsg + (Si^5*(-Q^2*S^2 - Q^2*S*a^2*c^2 - Q^2*S*r0^2)) * hS

/-- 補題（軽）：`kn_ricci_values` を、値の等式を仮定にして述べた形 -/
theorem kn_ricci_abs (a Q r0 s c r p S Si B be sg S1 S2 G Gi G1 G2 k : ℝ)
    (hSi : S * Si = 1) (hbe : B * be = 1) (hsg : s * sg = 1) (hS : S = r0^2 + a^2*c^2)
    (hB : B = r0^2 + a^2) (hcs : s^2 + c^2 = 1) (hr0 : r0^2 = a^2 + Q^2)
    (e1 : S1 = (-2*a^2*c*s)) (e2 : S2 = (-2*a^2*(c^2 - s^2))) (e3 : G = (B^2*Si*s^2)) (e4 : Gi = (S*be^2*sg^2))
    (e5 : G1 = (2*B^3*Si^2*c*s)) (e6 : G2 = (2*B^3*(4*Si^3*a^2*c^2*s^2 + Si^2*(c^2 - s^2)))) (e7 : k = (2*a*be*r0)) (i j : Fin 4) :
    neckRic r p S Si S1 S2 G Gi G1 G2 k i j
      = Q^2*Si^2 * sblk ((S + k^2*G)*r^2) (k*G*r) (-S*p^2) S G i j := by
  rw [e1, e2, e3, e4, e5, e6, e7]
  exact kn_ricci_values a Q r0 s c r p S Si B be sg hSi hbe hsg hS hB hcs hr0 i j

/-- 補題（軽）：`kn_field_values` を、値の等式を仮定にして述べた形 -/
theorem kn_field_abs (a Q r0 s c S Si B be sg Gi e h : ℝ)
    (hSi : S * Si = 1) (hbe : B * be = 1) (hsg : s * sg = 1) (hS : S = r0^2 + a^2*c^2)
    (hB : B = r0^2 + a^2) (hcs : s^2 + c^2 = 1) (hr0 : r0^2 = a^2 + Q^2)
    (e4 : Gi = (S*be^2*sg^2)) (e8 : e = Q*(r0^2 - a^2*c^2)*Si) (e9 : h = 2*Q*a*r0*s*c*B*Si^2) :
    e^2*Si^2 + h^2*Si*Gi = Q^2*Si^2 := by
  rw [e4, e8, e9]
  exact kn_field_values a Q r0 s c 0 0 S Si B be sg hSi hbe hsg hS hB hcs hr0

/-- 添字を上げた場の強さ F^ij の表（定義） -/
noncomputable def upTab (e h k r Si Gi : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, Si^2*e, 0, 0], ![-Si^2*e, 0, 0, Si^2*e*k*r], ![0, 0, 0, Gi*Si*h], ![0, -Si^2*e*k*r, -Gi*Si*h, 0]]

theorem upTab_00 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 0 0 = 0 := rfl
theorem upTab_01 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 0 1 = Si^2*e := rfl
theorem upTab_02 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 0 2 = 0 := rfl
theorem upTab_03 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 0 3 = 0 := rfl
theorem upTab_10 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 1 0 = -Si^2*e := rfl
theorem upTab_11 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 1 1 = 0 := rfl
theorem upTab_12 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 1 2 = 0 := rfl
theorem upTab_13 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 1 3 = Si^2*e*k*r := rfl
theorem upTab_20 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 2 0 = 0 := rfl
theorem upTab_21 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 2 1 = 0 := rfl
theorem upTab_22 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 2 2 = 0 := rfl
theorem upTab_23 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 2 3 = Gi*Si*h := rfl
theorem upTab_30 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 3 0 = 0 := rfl
theorem upTab_31 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 3 1 = -Si^2*e*k*r := rfl
theorem upTab_32 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 3 2 = -Gi*Si*h := rfl
theorem upTab_33 (e h k r Si Gi : ℝ) : upTab e h k r Si Gi 3 3 = 0 := rfl

/-- 計算（重）：F^ij = g^im g^jn F_mn は表 `upTab`。仮定：r p = S Si = G Gi = 1 -/
theorem up_neck (e h k r p S Si G Gi : ℝ) (hr : r * p = 1) (hS : S * Si = 1) (hG : G * Gi = 1)
    (i j : Fin 4) :
    (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) i m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) j n * fTab e h k r m n)
      = upTab e h k r Si Gi i j := by
  have c00 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 n * fTab e h k r m n) = upTab e h k r Si Gi 0 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_00, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c01 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 n * fTab e h k r m n) = upTab e h k r Si Gi 0 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_01, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (Si^2*e*p*r + Si^2*e) * hr
  have c02 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 n * fTab e h k r m n) = upTab e h k r Si Gi 0 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_02, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (Si^2*k*p*h) * hr
  have c03 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 n * fTab e h k r m n) = upTab e h k r Si Gi 0 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_03, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c10 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 n * fTab e h k r m n) = upTab e h k r Si Gi 1 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_10, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si^2*e*p*r - Si^2*e) * hr
  have c11 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 n * fTab e h k r m n) = upTab e h k r Si Gi 1 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_11, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c12 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 n * fTab e h k r m n) = upTab e h k r Si Gi 1 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_12, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c13 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 n * fTab e h k r m n) = upTab e h k r Si Gi 1 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_13, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (Si^2*e*k*r) * hr
  have c20 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 n * fTab e h k r m n) = upTab e h k r Si Gi 2 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_20, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si^2*k*p*h) * hr
  have c21 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 n * fTab e h k r m n) = upTab e h k r Si Gi 2 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_21, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c22 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 n * fTab e h k r m n) = upTab e h k r Si Gi 2 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_22, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c23 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 n * fTab e h k r m n) = upTab e h k r Si Gi 2 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_23, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (Si^2*k^2*h) * hr
  have c30 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 0 n * fTab e h k r m n) = upTab e h k r Si Gi 3 0 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_30, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c31 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 1 n * fTab e h k r m n) = upTab e h k r Si Gi 3 1 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_31, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si^2*e*k*r) * hr
  have c32 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 2 n * fTab e h k r m n) = upTab e h k r Si Gi 3 2 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_32, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-Si^2*k^2*h) * hr
  have c33 : (∑ m, ∑ n, sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 m
      * sblk (-Si*p^2) (k*Si*p) (Si*r^2) Si (Gi - k^2*Si) 3 n * fTab e h k r m n) = upTab e h k r Si Gi 3 3 := by
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, fTab_00, fTab_01, fTab_02, fTab_03, fTab_10, fTab_11, fTab_12, fTab_13, fTab_20, fTab_21, fTab_22, fTab_23, fTab_30, fTab_31, fTab_32, fTab_33, upTab_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  fin_cases i <;> fin_cases j
  exacts [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]

/-! ### 極限 Kerr–Newman の首の関数 -/

/-- 地平線の半径 r₀ = √(a² + Q²)（定義）。極限条件 M² = a² + Q² での M でもある -/
noncomputable def knR (a Q : ℝ) : ℝ := √(a ^ 2 + Q ^ 2)
/-- B = r₀² + a²（定義） -/
noncomputable def knB (a Q : ℝ) : ℝ := knR a Q ^ 2 + a ^ 2
/-- k = 2ar₀/B（定義） -/
noncomputable def knK (a Q : ℝ) : ℝ := 2 * a * knR a Q * (knB a Q)⁻¹
/-- Σ(θ) = r₀² + a²cos²θ（定義） -/
noncomputable def knS (a Q θ : ℝ) : ℝ := knR a Q ^ 2 + a ^ 2 * cos θ ^ 2
/-- Γ(θ) = B² sin²θ/Σ（定義） -/
noncomputable def knG (a Q θ : ℝ) : ℝ := knB a Q ^ 2 * (sin θ ^ 2 * (knS a Q θ)⁻¹)
/-- Σ の導関数（定義） -/
noncomputable def knS1 (a θ : ℝ) : ℝ := -2 * a ^ 2 * (cos θ * sin θ)
/-- Σ の 2 階導関数（定義） -/
noncomputable def knS2 (a θ : ℝ) : ℝ := -2 * a ^ 2 * (cos θ ^ 2 - sin θ ^ 2)
/-- Γ の導関数（定義） -/
noncomputable def knG1 (a Q θ : ℝ) : ℝ :=
  2 * knB a Q ^ 3 * (sin θ * cos θ * (knS a Q θ)⁻¹ ^ 2)
/-- Γ の 2 階導関数（定義） -/
noncomputable def knG2 (a Q θ : ℝ) : ℝ :=
  2 * knB a Q ^ 3 * ((cos θ ^ 2 - sin θ ^ 2) * (knS a Q θ)⁻¹ ^ 2
    + 4 * a ^ 2 * sin θ ^ 2 * cos θ ^ 2 * (knS a Q θ)⁻¹ ^ 3)
/-- ゲージ場の φ 成分 Φ(θ) = Q a r₀ sin²θ/Σ（定義） -/
noncomputable def knPhi (a Q θ : ℝ) : ℝ := Q * a * knR a Q * (sin θ ^ 2 * (knS a Q θ)⁻¹)
/-- Φ の導関数（定義） -/
noncomputable def knPhi1 (a Q θ : ℝ) : ℝ :=
  2 * Q * a * knR a Q * knB a Q * (sin θ * cos θ * (knS a Q θ)⁻¹ ^ 2)
/-- ゲージ場 A = Q³/B ρ dt + Φ(θ)(dφ + kρ dt) の成分（定義） -/
noncomputable def knA (a Q : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q (y 2)) * y 1, 0, 0, knPhi a Q (y 2)]
/-- 場の強さ F_ij = ∂_iA_j − ∂_jA_i（定義）。実際の偏微分 -/
noncomputable def faraday (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  pd i (fun y => A y j) x - pd j (fun y => A y i) x

/-- 補題（軽）：r₀² = a² + Q² -/
theorem knR_sq (a Q : ℝ) : knR a Q ^ 2 = a ^ 2 + Q ^ 2 := sq_sqrt (by positivity)

/-- 補題（軽）：Σ > 0。仮定：r₀ > 0 -/
theorem knS_pos (a Q θ : ℝ) (h : 0 < knR a Q) : 0 < knS a Q θ := by
  unfold knS; positivity

/-- 補題（軽）：B > 0。仮定：r₀ > 0 -/
theorem knB_pos (a Q : ℝ) (h : 0 < knR a Q) : 0 < knB a Q := by
  unfold knB; positivity

/-- 補題（軽）：Σ + a² sin²θ = B -/
theorem knS_add (a Q θ : ℝ) : knS a Q θ + a ^ 2 * sin θ ^ 2 = knB a Q := by
  unfold knS knB
  linear_combination a ^ 2 * sin_sq_add_cos_sq θ

/-- 補題（軽）：Σ の微分 -/
theorem knS_deriv (a Q θ : ℝ) : HasDerivAt (knS a Q) (knS1 a θ) θ :=
  ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (knR a Q ^ 2)).congr_deriv (by
    unfold knS1; push_cast; ring1)

/-- 補題（軽）：Σ の 2 階微分 -/
theorem knS1_deriv (a θ : ℝ) : HasDerivAt (knS1 a) (knS2 a θ) θ :=
  (((hasDerivAt_cos θ).mul (hasDerivAt_sin θ)).const_mul (-2 * a ^ 2)).congr_deriv (by
    unfold knS2; ring1)

/-- 補題（軽）：1/Σ の微分。仮定：r₀ > 0 -/
theorem knSi_deriv (a Q θ : ℝ) (h : 0 < knR a Q) :
    HasDerivAt (fun t => (knS a Q t)⁻¹) (-knS1 a θ * (knS a Q θ)⁻¹ ^ 2) θ :=
  ((knS_deriv a Q θ).inv (knS_pos a Q θ h).ne').congr_deriv (by rw [div_eq_mul_inv, inv_pow])

/-- 補題（中）：sin²θ/Σ の微分は 2B sin θ cos θ/Σ²。仮定：r₀ > 0 -/
theorem knQuot_deriv (a Q θ : ℝ) (h : 0 < knR a Q) :
    HasDerivAt (fun t => sin t ^ 2 * (knS a Q t)⁻¹)
      (2 * knB a Q * (sin θ * cos θ * (knS a Q θ)⁻¹ ^ 2)) θ := by
  refine (((hasDerivAt_sin θ).pow 2).mul (knSi_deriv a Q θ h)).congr_deriv ?_
  have h1 : knS a Q θ * (knS a Q θ)⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q θ h).ne'
  have h2 := knS_add a Q θ
  unfold knS1
  generalize (knS a Q θ)⁻¹ = Si at h1 ⊢
  generalize knS a Q θ = S at h1 h2 ⊢
  push_cast
  linear_combination (-(2 * sin θ * cos θ * Si)) * h1 + 2 * sin θ * cos θ * Si ^ 2 * h2

/-- 補題（中）：sin θ cos θ/Σ² の微分。仮定：r₀ > 0 -/
theorem knQuot2_deriv (a Q θ : ℝ) (h : 0 < knR a Q) :
    HasDerivAt (fun t => sin t * cos t * (knS a Q t)⁻¹ ^ 2)
      ((cos θ ^ 2 - sin θ ^ 2) * (knS a Q θ)⁻¹ ^ 2
        + 4 * a ^ 2 * sin θ ^ 2 * cos θ ^ 2 * (knS a Q θ)⁻¹ ^ 3) θ := by
  refine (((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).mul
    ((knSi_deriv a Q θ h).pow 2)).congr_deriv ?_
  unfold knS1
  push_cast
  ring1

/-- 補題（軽）：Γ の微分。仮定：r₀ > 0 -/
theorem knG_deriv (a Q θ : ℝ) (h : 0 < knR a Q) : HasDerivAt (knG a Q) (knG1 a Q θ) θ :=
  ((knQuot_deriv a Q θ h).const_mul (knB a Q ^ 2)).congr_deriv (by unfold knG1; ring1)

/-- 補題（軽）：Γ の 2 階微分。仮定：r₀ > 0 -/
theorem knG1_deriv (a Q θ : ℝ) (h : 0 < knR a Q) : HasDerivAt (knG1 a Q) (knG2 a Q θ) θ :=
  (knQuot2_deriv a Q θ h).const_mul (2 * knB a Q ^ 3)

/-- 補題（軽）：Φ の微分。仮定：r₀ > 0 -/
theorem knPhi_deriv (a Q θ : ℝ) (h : 0 < knR a Q) : HasDerivAt (knPhi a Q) (knPhi1 a Q θ) θ :=
  ((knQuot_deriv a Q θ h).const_mul (Q * a * knR a Q)).congr_deriv (by unfold knPhi1; ring1)

/-- 補題（中）：E₀ + kΦ = Q(r₀² − a²cos²θ)/Σ。仮定：r₀ > 0 -/
theorem knE_val (a Q θ : ℝ) (h : 0 < knR a Q) :
    Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ
      = Q * (knR a Q ^ 2 - a ^ 2 * cos θ ^ 2) * (knS a Q θ)⁻¹ := by
  have hS := (knS_pos a Q θ h).ne'
  have hB := (knB_pos a Q h).ne'
  have hr := knR_sq a Q
  have hcs := sin_sq_add_cos_sq θ
  have eS : knS a Q θ = knR a Q ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
  have eB : knB a Q = knR a Q ^ 2 + a ^ 2 := rfl
  have h1 := mul_inv_cancel₀ hS
  have h2 := mul_inv_cancel₀ hB
  refine mul_right_cancel₀ (mul_ne_zero hS hB) ?_
  unfold knK knPhi
  generalize (knS a Q θ)⁻¹ = Si at h1 ⊢
  generalize (knB a Q)⁻¹ = be at h2 ⊢
  generalize knS a Q θ = S at h1 eS ⊢
  generalize knB a Q = B at h2 eB ⊢
  generalize knR a Q = r at hr eS eB ⊢
  generalize sin θ = s at hcs ⊢
  generalize cos θ = c at hcs eS ⊢
  have k1 : Q ^ 2 * S + 2 * a ^ 2 * r ^ 2 * s ^ 2 = (r ^ 2 - a ^ 2 * c ^ 2) * B := by
    rw [eS, eB]
    linear_combination 2 * a ^ 2 * r ^ 2 * hcs - (r ^ 2 + a ^ 2 * c ^ 2) * hr
  linear_combination (Q ^ 3 * S + 2 * a ^ 2 * r ^ 2 * Q * s ^ 2 * (S * Si)) * h2
    + (2 * a ^ 2 * r ^ 2 * Q * s ^ 2 - Q * (r ^ 2 - a ^ 2 * c ^ 2) * B) * h1 + Q * k1

/-- 計算（中）：F = dA は表 `fTab`。e = E₀ + kΦ、h = Φ′。仮定：r₀ > 0 -/
theorem knF_eq (a Q : ℝ) (h : 0 < knR a Q) (x : Fin 4 → ℝ) (i j : Fin 4) :
    faraday (knA a Q) x i j
      = fTab (Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q (x 2)) (knPhi1 a Q (x 2)) (knK a Q) (x 1) i j := by
  have a3 : (fun y => knA a Q y 3) = fun y => knPhi a Q (y 2) * (fun _ : ℝ => (1 : ℝ)) (y 1) :=
    funext fun y => (mul_one _).symm
  have dU : deriv (fun θ => Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ) (x 2)
      = knK a Q * knPhi1 a Q (x 2) :=
    (((knPhi_deriv a Q (x 2) h).const_mul (knK a Q)).const_add _).deriv
  have b00 : pd 0 (fun y => knA a Q y 0) x = 0 := pd_sep0
    (fun θ => Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ) (fun ρ : ℝ => ρ) x
  have b10 : pd 1 (fun y => knA a Q y 0) x = Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q (x 2) := by
    refine (pd_sep1 (fun θ => Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ) (fun ρ : ℝ => ρ) x).trans ?_
    show (Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q (x 2)) * deriv (fun ρ : ℝ => ρ) (x 1) = _
    rw [(hasDerivAt_id' (x 1)).deriv, mul_one]
  have b20 : pd 2 (fun y => knA a Q y 0) x = knK a Q * knPhi1 a Q (x 2) * x 1 := by
    refine (pd_sep2 (fun θ => Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ) (fun ρ : ℝ => ρ) x).trans ?_
    rw [dU]
  have b30 : pd 3 (fun y => knA a Q y 0) x = 0 := pd_sep3
    (fun θ => Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ) (fun ρ : ℝ => ρ) x
  have b1 : ∀ e, pd e (fun y => knA a Q y 1) x = 0 := fun e => pd_const e 0 x
  have b2 : ∀ e, pd e (fun y => knA a Q y 2) x = 0 := fun e => pd_const e 0 x
  have b03 : pd 0 (fun y => knA a Q y 3) x = 0 :=
    (congrArg (fun F => pd 0 F x) a3).trans (pd_sep0 (knPhi a Q) (fun _ => 1) x)
  have b13 : pd 1 (fun y => knA a Q y 3) x = 0 := by
    refine ((congrArg (fun F => pd 1 F x) a3).trans (pd_sep1 (knPhi a Q) (fun _ => 1) x)).trans ?_
    rw [deriv_const, mul_zero]
  have b23 : pd 2 (fun y => knA a Q y 3) x = knPhi1 a Q (x 2) := by
    refine ((congrArg (fun F => pd 2 F x) a3).trans (pd_sep2 (knPhi a Q) (fun _ => 1) x)).trans ?_
    rw [(knPhi_deriv a Q (x 2) h).deriv, mul_one]
  have b33 : pd 3 (fun y => knA a Q y 3) x = 0 :=
    (congrArg (fun F => pd 3 F x) a3).trans (pd_sep3 (knPhi a Q) (fun _ => 1) x)
  fin_cases i <;> fin_cases j
  · show pd 0 (fun y => knA a Q y 0) x - pd 0 (fun y => knA a Q y 0) x = fTab _ _ _ _ 0 0
    rw [sub_self, fTab_00]
  · show pd 0 (fun y => knA a Q y 1) x - pd 1 (fun y => knA a Q y 0) x = fTab _ _ _ _ 0 1
    rw [b1 0, b10, fTab_01]; ring1
  · show pd 0 (fun y => knA a Q y 2) x - pd 2 (fun y => knA a Q y 0) x = fTab _ _ _ _ 0 2
    rw [b2 0, b20, fTab_02]; ring1
  · show pd 0 (fun y => knA a Q y 3) x - pd 3 (fun y => knA a Q y 0) x = fTab _ _ _ _ 0 3
    rw [b03, b30, fTab_03]; ring1
  · show pd 1 (fun y => knA a Q y 0) x - pd 0 (fun y => knA a Q y 1) x = fTab _ _ _ _ 1 0
    rw [b10, b1 0, fTab_10]; ring1
  · show pd 1 (fun y => knA a Q y 1) x - pd 1 (fun y => knA a Q y 1) x = fTab _ _ _ _ 1 1
    rw [sub_self, fTab_11]
  · show pd 1 (fun y => knA a Q y 2) x - pd 2 (fun y => knA a Q y 1) x = fTab _ _ _ _ 1 2
    rw [b2 1, b1 2, fTab_12]; ring1
  · show pd 1 (fun y => knA a Q y 3) x - pd 3 (fun y => knA a Q y 1) x = fTab _ _ _ _ 1 3
    rw [b13, b1 3, fTab_13]; ring1
  · show pd 2 (fun y => knA a Q y 0) x - pd 0 (fun y => knA a Q y 2) x = fTab _ _ _ _ 2 0
    rw [b20, b2 0, fTab_20]; ring1
  · show pd 2 (fun y => knA a Q y 1) x - pd 1 (fun y => knA a Q y 2) x = fTab _ _ _ _ 2 1
    rw [b1 2, b2 1, fTab_21]; ring1
  · show pd 2 (fun y => knA a Q y 2) x - pd 2 (fun y => knA a Q y 2) x = fTab _ _ _ _ 2 2
    rw [sub_self, fTab_22]
  · show pd 2 (fun y => knA a Q y 3) x - pd 3 (fun y => knA a Q y 2) x = fTab _ _ _ _ 2 3
    rw [b23, b2 3, fTab_23]; ring1
  · show pd 3 (fun y => knA a Q y 0) x - pd 0 (fun y => knA a Q y 3) x = fTab _ _ _ _ 3 0
    rw [b30, b03, fTab_30]; ring1
  · show pd 3 (fun y => knA a Q y 1) x - pd 1 (fun y => knA a Q y 3) x = fTab _ _ _ _ 3 1
    rw [b1 3, b13, fTab_31]; ring1
  · show pd 3 (fun y => knA a Q y 2) x - pd 2 (fun y => knA a Q y 3) x = fTab _ _ _ _ 3 2
    rw [b2 3, b23, fTab_32]; ring1
  · show pd 3 (fun y => knA a Q y 3) x - pd 3 (fun y => knA a Q y 3) x = fTab _ _ _ _ 3 3
    rw [sub_self, fTab_33]

/-- 補題（中）：電磁場の値。e = Q(r₀² − a²c²)/Σ、h = 2Qar₀scB/Σ² で e²/Σ² + h²/(ΣΓ) = Q²/Σ²。
    仮定：r₀ > 0、sin θ ≠ 0 -/
theorem kn_u (a Q θ : ℝ) (h : 0 < knR a Q) (hs : sin θ ≠ 0) :
    (Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q θ) ^ 2 * (knS a Q θ)⁻¹ ^ 2
      + knPhi1 a Q θ ^ 2 * (knS a Q θ)⁻¹ * (knG a Q θ)⁻¹ = Q ^ 2 * (knS a Q θ)⁻¹ ^ 2 := by
  have hS := (knS_pos a Q θ h).ne'
  have hB := (knB_pos a Q h).ne'
  refine kn_field_abs a Q (knR a Q) (sin θ) (cos θ) (knS a Q θ) (knS a Q θ)⁻¹ (knB a Q) (knB a Q)⁻¹
    (sin θ)⁻¹ _ _ _ (mul_inv_cancel₀ hS) (mul_inv_cancel₀ hB) (mul_inv_cancel₀ hs) rfl rfl
    (sin_sq_add_cos_sq θ) (knR_sq a Q) ?_ (knE_val a Q θ h) ?_
  · unfold knG
    rw [mul_inv, mul_inv, inv_inv, inv_pow, inv_pow]; ring1
  · unfold knPhi1; ring1

/-- 回転する首の計量の場（定義） -/
noncomputable def knMetric (a Q : ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  neckG (knS a Q) (knG a Q) (knK a Q)
/-- その逆行列の場（定義） -/
noncomputable def knInv (a Q : ℝ) : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ :=
  neckGi (knS a Q) (knG a Q) (knK a Q)
/-- 補題（軽）：`knMetric` は対称 -/
theorem knMetric_symm (a Q : ℝ) (y : Fin 4 → ℝ) (i j : Fin 4) :
    knMetric a Q y i j = knMetric a Q y j i := neckG_symm _ _ _ y i j

/-- 補題（軽）：Γ ≠ 0。仮定：r₀ > 0、sin θ ≠ 0 -/
theorem knG_ne (a Q θ : ℝ) (h : 0 < knR a Q) (hs : sin θ ≠ 0) : knG a Q θ ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (knB_pos a Q h).ne')
    (mul_ne_zero (pow_ne_zero 2 hs) (inv_ne_zero (knS_pos a Q θ h).ne'))

/-- 計算（重）：回転する首の Ricci テンソルは R_ij = (Q²/Σ²)·ĝ_ij（ĝ は (t, ρ) の部分の符号を変えたもの）。
    仮定：r₀ > 0、ρ ≠ 0、sin θ ≠ 0 -/
theorem kn_ricF (a Q : ℝ) (h : 0 < knR a Q) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0) (hs : sin (x 2) ≠ 0)
    (i j : Fin 4) :
    ricF (knMetric a Q) (knInv a Q) (knMetric_symm a Q) x i j
      = Q^2*(knS a Q (x 2))⁻¹^2 * sblk ((knS a Q (x 2) + knK a Q^2*knG a Q (x 2))*x 1^2)
          (knK a Q*knG a Q (x 2)*x 1) (-knS a Q (x 2)*(x 1)⁻¹^2) (knS a Q (x 2)) (knG a Q (x 2)) i j := by
  have hS := (knS_pos a Q (x 2) h).ne'
  have hB := (knB_pos a Q h).ne'
  have R := neck_ricF (knS a Q) (knS1 a) (knS2 a) (knG a Q) (knG1 a Q) (knG2 a Q) (knK a Q) x
    (knS_deriv a Q) (knS1_deriv a) (fun y => knG_deriv a Q y h) (fun y => knG1_deriv a Q y h) hr hS
    (knG_ne a Q _ h hs)
  refine (congrFun (congrFun R i) j).trans ?_
  refine kn_ricci_abs a Q (knR a Q) (sin (x 2)) (cos (x 2)) (x 1) (x 1)⁻¹ (knS a Q (x 2))
    (knS a Q (x 2))⁻¹ (knB a Q) (knB a Q)⁻¹ (sin (x 2))⁻¹ _ _ _ _ _ _ _
    (mul_inv_cancel₀ hS) (mul_inv_cancel₀ hB) (mul_inv_cancel₀ hs) rfl rfl
    (sin_sq_add_cos_sq _) (knR_sq a Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j
  · unfold knS1; ring1
  · unfold knS2; ring1
  · unfold knG; ring1
  · unfold knG; rw [mul_inv, mul_inv, inv_inv, inv_pow, inv_pow]; ring1
  · unfold knG1; ring1
  · unfold knG2; ring1
  · unfold knK; ring1

/-- 鍵 C（定理・重）：回転する首は Einstein–Maxwell の方程式 R_ij = 2T_ij の 16 成分をみたす。
    F = dA も計量の微分も実際の偏微分。仮定：r₀ > 0、ρ ≠ 0、sin θ ≠ 0 -/
theorem kn_einstein (a Q : ℝ) (h : 0 < knR a Q) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hs : sin (x 2) ≠ 0) (i j : Fin 4) :
    ricF (knMetric a Q) (knInv a Q) (knMetric_symm a Q) x i j
      = 2 * emT (knMetric a Q x) (knInv a Q x) (faraday (knA a Q) x) i j := by
  have hF : faraday (knA a Q) x = fTab (Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q (x 2))
      (knPhi1 a Q (x 2)) (knK a Q) (x 1) := by
    funext i j; exact knF_eq a Q h x i j
  have T := emT_neck (Q ^ 3 * (knB a Q)⁻¹ + knK a Q * knPhi a Q (x 2)) (knPhi1 a Q (x 2)) (x 1) (x 1)⁻¹
    (knS a Q (x 2)) (knS a Q (x 2))⁻¹ (knG a Q (x 2)) (knG a Q (x 2))⁻¹ (knK a Q)
    (mul_inv_cancel₀ hr) (mul_inv_cancel₀ (knS_pos a Q _ h).ne')
    (mul_inv_cancel₀ (knG_ne a Q _ h hs)) i j
  rw [kn_u a Q (x 2) h hs] at T
  rw [hF, kn_ricF a Q h x hr hs]
  exact T.symm

/-- 定理（中）：スカラー曲率は 0 なので、Einstein テンソルも G_ij = 2T_ij。仮定は `kn_einstein` と同じ -/
theorem kn_einstein_tensor (a Q : ℝ) (h : 0 < knR a Q) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hs : sin (x 2) ≠ 0) (i j : Fin 4) :
    einF (knMetric a Q) (knInv a Q) (knMetric_symm a Q) x i j
      = 2 * emT (knMetric a Q x) (knInv a Q x) (faraday (knA a Q) x) i j := by
  have h1 : x 1 * (x 1)⁻¹ = 1 := mul_inv_cancel₀ hr
  have h2 : knS a Q (x 2) * (knS a Q (x 2))⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q _ h).ne'
  have h3 : knG a Q (x 2) * (knG a Q (x 2))⁻¹ = 1 := mul_inv_cancel₀ (knG_ne a Q _ h hs)
  have hsc : scalarOf (knInv a Q x) (ricF (knMetric a Q) (knInv a Q) (knMetric_symm a Q) x) = 0 := by
    unfold scalarOf
    simp only [kn_ricF a Q h x hr hs]
    show ∑ b, ∑ d, sblk (-(knS a Q (x 2))⁻¹ * (x 1)⁻¹ ^ 2) (knK a Q * (knS a Q (x 2))⁻¹ * (x 1)⁻¹)
      ((knS a Q (x 2))⁻¹ * x 1 ^ 2) ((knS a Q (x 2))⁻¹)
      ((knG a Q (x 2))⁻¹ - knK a Q ^ 2 * (knS a Q (x 2))⁻¹) b d * _ = 0
    generalize (knS a Q (x 2))⁻¹ = Si at h2 ⊢
    generalize knS a Q (x 2) = S at h2 ⊢
    generalize (knG a Q (x 2))⁻¹ = Gi at h3 ⊢
    generalize knG a Q (x 2) = G at h3 ⊢
    generalize (x 1)⁻¹ = p at h1 ⊢
    generalize x 1 = r at h1 ⊢
    generalize knK a Q = k
    simp only [Fin.sum_univ_four, sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    linear_combination (-G*Q^2*Si^3*k^2*p*r + G*Q^2*Si^3*k^2 - 2*Q^2*S*Si^3*p*r - 2*Q^2*S*Si^3) * h1 + (-Q^2*Si^2) * h2 + (Q^2*Si^2) * h3
  rw [einF_eq, hsc, mul_zero, sub_zero]
  exact kn_einstein a Q h x hr hs i j

/-! ### Maxwell の方程式 -/

/-- 体積要素 √(−g) = Σ·B sin θ（定義）。`kn_volume` で (√(−g))² = −det g を示す -/
noncomputable def knVol (a Q : ℝ) (y : Fin 4 → ℝ) : ℝ := knS a Q (y 2) * (knB a Q * sin (y 2))

/-- Maxwell の方程式の左辺 ∂_j(√(−g) F^ij)（定義）。実際の偏微分 -/
noncomputable def maxwellDiv (vol : (Fin 4 → ℝ) → ℝ) (gi : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (A : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ j, pd j (fun y => vol y * ∑ m, ∑ n, gi y i m * gi y j n * faraday A y m n) x

/-- 補題（中）：`sblk` の行列式 -/
theorem det_sblk (a b c d e : ℝ) :
    Matrix.det (Matrix.of (sblk a b c d e)) = c * d * (a * e - b * b) := by
  refine (Matrix.det_succ_row_zero _).trans ((Fin.sum_univ_four _).trans ?_)
  simp only [Matrix.det_fin_three]
  show (-1 : ℝ) ^ 0 * a * (c * d * e - c * 0 * 0 - 0 * 0 * e + 0 * 0 * 0 + 0 * 0 * 0 - 0 * d * 0)
      + (-1 : ℝ) ^ 1 * 0 * _ + (-1 : ℝ) ^ 2 * 0 * _
      + (-1 : ℝ) ^ 3 * b * (0 * 0 * 0 - 0 * d * 0 - c * 0 * 0 + c * d * b + 0 * 0 * 0 - 0 * 0 * b) = _
  ring1

/-- 補題（軽）：(√(−g))² = −det g。仮定：r₀ > 0、ρ ≠ 0 -/
theorem kn_volume (a Q : ℝ) (h : 0 < knR a Q) (y : Fin 4 → ℝ) (hr : y 1 ≠ 0) :
    knVol a Q y ^ 2 = -Matrix.det (Matrix.of (knMetric a Q y)) := by
  have h1 : y 1 * (y 1)⁻¹ = 1 := mul_inv_cancel₀ hr
  have h2 : knS a Q (y 2) * (knS a Q (y 2))⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q _ h).ne'
  have e : knMetric a Q y = sblk ((knK a Q ^ 2 * knG a Q (y 2) - knS a Q (y 2)) * y 1 ^ 2)
    (knK a Q * knG a Q (y 2) * y 1) (knS a Q (y 2) * (y 1)⁻¹ ^ 2) (knS a Q (y 2)) (knG a Q (y 2)) := rfl
  rw [e, det_sblk]
  unfold knVol knG
  generalize (knS a Q (y 2))⁻¹ = Si at h2 ⊢
  generalize knS a Q (y 2) = S at h2 ⊢
  generalize (y 1)⁻¹ = p at h1 ⊢
  generalize y 1 = r at h1 ⊢
  generalize knB a Q = B
  generalize sin (y 2) = s
  linear_combination (-(S ^ 3 * B ^ 2 * s ^ 2 * Si * (r * p + 1))) * h1 - S ^ 2 * B ^ 2 * s ^ 2 * h2

/-- 補題（軽）：点の近くで等しい関数の偏微分は等しい -/
theorem pd_congr (e : Fin 4) {F H : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ} (h : ∀ᶠ y in 𝓝 x, F y = H y) :
    pd e F x = pd e H x := by
  have hc : ContinuousAt (fun τ => Function.update x e τ) (x e) :=
    (continuous_const.update e continuous_id).continuousAt
  have h' : ∀ᶠ y in 𝓝 (Function.update x e (x e)), F y = H y := by rwa [line_self]
  exact Filter.EventuallyEq.deriv_eq (hc.eventually h')

/-- 計算（重）：√(−g)F^ij の値。仮定：r₀ > 0、ρ ≠ 0、sin θ ≠ 0 -/
theorem kn_density (a Q : ℝ) (h : 0 < knR a Q) (y : Fin 4 → ℝ) (hr : y 1 ≠ 0) (hs : sin (y 2) ≠ 0)
    (i j : Fin 4) :
    knVol a Q y * (∑ m, ∑ n, knInv a Q y i m * knInv a Q y j n * faraday (knA a Q) y m n)
      = knVol a Q y * upTab (Q * (knR a Q ^ 2 - a ^ 2 * cos (y 2) ^ 2) * (knS a Q (y 2))⁻¹)
          (knPhi1 a Q (y 2)) (knK a Q) (y 1) (knS a Q (y 2))⁻¹ (knG a Q (y 2))⁻¹ i j := by
  have hF : faraday (knA a Q) y = fTab (Q * (knR a Q ^ 2 - a ^ 2 * cos (y 2) ^ 2) * (knS a Q (y 2))⁻¹)
      (knPhi1 a Q (y 2)) (knK a Q) (y 1) := by
    funext i j; rw [knF_eq a Q h y i j, knE_val a Q _ h]
  rw [hF]
  exact congrArg (fun z => knVol a Q y * z) (up_neck _ _ (knK a Q) (y 1) (y 1)⁻¹ (knS a Q (y 2)) (knS a Q (y 2))⁻¹
    (knG a Q (y 2)) (knG a Q (y 2))⁻¹
    (mul_inv_cancel₀ hr) (mul_inv_cancel₀ (knS_pos a Q _ h).ne')
    (mul_inv_cancel₀ (knG_ne a Q _ h hs)) i j)

/-- √(−g)F^{tρ}（θ の関数、定義） -/
noncomputable def knV (a Q θ : ℝ) : ℝ :=
  knB a Q * (sin θ * (Q * (knR a Q ^ 2 - a ^ 2 * cos θ ^ 2) * (knS a Q θ)⁻¹ ^ 2))
/-- √(−g)F^{θφ}（θ の関数、定義） -/
noncomputable def knW (a Q θ : ℝ) : ℝ := 2 * Q * a * knR a Q * (cos θ * (knS a Q θ)⁻¹)

/-- 補題（中）：√(−g)F^{θφ} の微分は −k√(−g)F^{tρ}。仮定：r₀ > 0 -/
theorem knW_deriv (a Q θ : ℝ) (h : 0 < knR a Q) :
    HasDerivAt (knW a Q) (-(knK a Q * knV a Q θ)) θ := by
  refine (((hasDerivAt_cos θ).mul (knSi_deriv a Q θ h)).const_mul
    (2 * Q * a * knR a Q)).congr_deriv ?_
  have h1 : knS a Q θ * (knS a Q θ)⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q θ h).ne'
  have h2 : knB a Q * (knB a Q)⁻¹ = 1 := mul_inv_cancel₀ (knB_pos a Q h).ne'
  have eS : knS a Q θ = knR a Q ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
  unfold knS1 knK knV
  generalize (knS a Q θ)⁻¹ = Si at h1 ⊢
  generalize knS a Q θ = S at h1 eS ⊢
  generalize (knB a Q)⁻¹ = be at h2 ⊢
  generalize knB a Q = B at h2 ⊢
  linear_combination (2 * Q * a * knR a Q * sin θ * Si) * h1 - 2 * Q * a * knR a Q * sin θ * Si ^ 2 * eS
    + 2 * a * knR a Q * sin θ * Q * (knR a Q ^ 2 - a ^ 2 * cos θ ^ 2) * Si ^ 2 * h2

/-- Maxwell の方程式（定理・重）：∂_j(√(−g) F^ij) = 0 の 4 成分。仮定：r₀ > 0、ρ ≠ 0、sin θ ≠ 0 -/
theorem kn_maxwell (a Q : ℝ) (h : 0 < knR a Q) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0) (hs : sin (x 2) ≠ 0)
    (i : Fin 4) : maxwellDiv (knVol a Q) (knInv a Q) (knA a Q) x i = 0 := by
  have hev : ∀ᶠ y : Fin 4 → ℝ in 𝓝 x, y 1 ≠ 0 ∧ sin (y 2) ≠ 0 :=
    ((continuous_apply 1).continuousAt.eventually_ne hr).and
      ((continuous_sin.comp (continuous_apply 2)).continuousAt.eventually_ne hs)
  -- 表の各成分を θ の関数と ρ の関数の積で書く
  have v01 : ∀ y : Fin 4 → ℝ, y 1 ≠ 0 ∧ sin (y 2) ≠ 0 →
      knVol a Q y * (Q * (knR a Q ^ 2 - a ^ 2 * cos (y 2) ^ 2) * (knS a Q (y 2))⁻¹ * (knS a Q (y 2))⁻¹ ^ 2)
        = knV a Q (y 2) := by
    intro y _
    have h1 : knS a Q (y 2) * (knS a Q (y 2))⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q _ h).ne'
    unfold knVol knV
    generalize (knS a Q (y 2))⁻¹ = Si at h1 ⊢
    generalize knS a Q (y 2) = S at h1 ⊢
    linear_combination (knB a Q * sin (y 2) * (Q * (knR a Q ^ 2 - a ^ 2 * cos (y 2) ^ 2) * Si ^ 2)) * h1
  have v23 : ∀ y : Fin 4 → ℝ, y 1 ≠ 0 ∧ sin (y 2) ≠ 0 →
      knVol a Q y * ((knS a Q (y 2))⁻¹ * (knG a Q (y 2))⁻¹ * knPhi1 a Q (y 2)) = knW a Q (y 2) := by
    intro y hy
    have h1 : knS a Q (y 2) * (knS a Q (y 2))⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q _ h).ne'
    have h2 : knG a Q (y 2) * (knG a Q (y 2))⁻¹ = 1 := mul_inv_cancel₀ (knG_ne a Q _ h hy.2)
    refine mul_right_cancel₀ (knG_ne a Q (y 2) h hy.2) ?_
    have e : knG a Q (y 2) = knB a Q ^ 2 * (sin (y 2) ^ 2 * (knS a Q (y 2))⁻¹) := rfl
    unfold knVol knPhi1 knW
    generalize (knG a Q (y 2))⁻¹ = Gi at h2 ⊢
    generalize knG a Q (y 2) = G at h2 e ⊢
    generalize (knS a Q (y 2))⁻¹ = Si at h1 e ⊢
    generalize knS a Q (y 2) = S at h1 ⊢
    linear_combination (2 * Q * a * knR a Q * knB a Q ^ 2 * sin (y 2) ^ 2 * cos (y 2) * Si ^ 2)
        * (S * Si * h2 + h1) - 2 * Q * a * knR a Q * cos (y 2) * Si * e
  -- 各成分の偏微分
  have key : ∀ (i j e : Fin 4) (U R : ℝ → ℝ),
      (∀ y : Fin 4 → ℝ, y 1 ≠ 0 ∧ sin (y 2) ≠ 0 →
        knVol a Q y * upTab (Q * (knR a Q ^ 2 - a ^ 2 * cos (y 2) ^ 2) * (knS a Q (y 2))⁻¹)
          (knPhi1 a Q (y 2)) (knK a Q) (y 1) (knS a Q (y 2))⁻¹ (knG a Q (y 2))⁻¹ i j = U (y 2) * R (y 1)) →
      pd e (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y i m * knInv a Q y j n * faraday (knA a Q) y m n) x
        = pd e (fun y => U (y 2) * R (y 1)) x := by
    intro i j e U R H
    refine pd_congr e (hev.mono fun y hy => ?_)
    rw [kn_density a Q h y hy.1 hy.2 i j]
    exact H y hy
  have zz : ∀ e, pd e (fun y => (fun _ : ℝ => (0 : ℝ)) (y 2) * (fun _ : ℝ => (1 : ℝ)) (y 1)) x = 0 := by
    intro e
    have : (fun y : Fin 4 → ℝ => (fun _ : ℝ => (0 : ℝ)) (y 2) * (fun _ : ℝ => (1 : ℝ)) (y 1))
        = fun _ => 0 := funext fun y => zero_mul _
    exact (congrArg (fun F => pd e F x) this).trans (pd_const e 0 x)
  have p00 : pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 0 0 0 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 0)
  have p01 : pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      = 0 := by
    refine ((key 0 1 1 (knV a Q) (fun _ => 1) fun y hy => by
      show knVol a Q y * upTab _ _ _ _ _ _ 0 1 = knV a Q (y 2) * 1
      rw [upTab_01, ← v01 y hy]; ring1).trans (pd_sep1 (knV a Q) (fun _ => 1) x)).trans ?_
    rw [deriv_const, mul_zero]
  have p02 : pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 0 2 2 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 2)
  have p03 : pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 0 3 3 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 3)
  have p10 : pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      = 0 := by
    refine ((key 1 0 0 (fun θ => -knV a Q θ) (fun _ => 1) fun y hy => by
      show knVol a Q y * upTab _ _ _ _ _ _ 1 0 = -knV a Q (y 2) * 1
      rw [upTab_10, ← v01 y hy]; ring1).trans (pd_sep0 (fun θ => -knV a Q θ) (fun _ => 1) x)).trans ?_
    rfl
  have p11 : pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 1 1 1 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 1)
  have p12 : pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 1 2 2 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 2)
  have p13 : pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0 := by
    refine ((key 1 3 3 (fun θ => knK a Q * knV a Q θ) (fun ρ => ρ) fun y hy => by
      show knVol a Q y * upTab _ _ _ _ _ _ 1 3 = knK a Q * knV a Q (y 2) * y 1
      rw [upTab_13, ← v01 y hy]; ring1).trans (pd_sep3 (fun θ => knK a Q * knV a Q θ) (fun ρ => ρ) x)).trans ?_
    rfl
  have p20 : pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 2 0 0 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 0)
  have p21 : pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 2 1 1 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 1)
  have p22 : pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 2 2 2 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 2)
  have p23 : pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0 := by
    refine ((key 2 3 3 (knW a Q) (fun _ => 1) fun y hy => by
      show knVol a Q y * upTab _ _ _ _ _ _ 2 3 = knW a Q (y 2) * 1
      rw [upTab_23, ← v23 y hy]; ring1).trans (pd_sep3 (knW a Q) (fun _ => 1) x)).trans ?_
    rfl
  have p30 : pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 3 0 0 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 0)
  have p31 : pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      = -(knK a Q * knV a Q (x 2)) := by
    refine ((key 3 1 1 (fun θ => -(knK a Q * knV a Q θ)) (fun ρ => ρ) fun y hy => by
      show knVol a Q y * upTab _ _ _ _ _ _ 3 1 = -(knK a Q * knV a Q (y 2)) * y 1
      rw [upTab_31, ← v01 y hy]; ring1).trans (pd_sep1 (fun θ => -(knK a Q * knV a Q θ)) (fun ρ => ρ) x)).trans ?_
    rw [(hasDerivAt_id' (x 1)).deriv, mul_one]
  have p32 : pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      = knK a Q * knV a Q (x 2) := by
    refine ((key 3 2 2 (fun θ => -knW a Q θ) (fun _ => 1) fun y hy => by
      show knVol a Q y * upTab _ _ _ _ _ _ 3 2 = -knW a Q (y 2) * 1
      rw [upTab_32, ← v23 y hy]; ring1).trans (pd_sep2 (fun θ => -knW a Q θ) (fun _ => 1) x)).trans ?_
    rw [(knW_deriv a Q (x 2) h).neg.deriv]; ring1
  have p33 : pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0 :=
    (key 3 3 3 (fun _ => 0) (fun _ => 1) fun y _ => by
      show knVol a Q y * 0 = 0 * 1
      ring1).trans (zz 3)
  unfold maxwellDiv
  rw [Fin.sum_univ_four]
  fin_cases i
  · show pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      + pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      + pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      + pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 0 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0
    rw [p00, p01, p02, p03]; ring1
  · show pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      + pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      + pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      + pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 1 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0
    rw [p10, p11, p12, p13]; ring1
  · show pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      + pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      + pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      + pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 2 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0
    rw [p20, p21, p22, p23]; ring1
  · show pd 0 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 0 n * faraday (knA a Q) y m n) x
      + pd 1 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 1 n * faraday (knA a Q) y m n) x
      + pd 2 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 2 n * faraday (knA a Q) y m n) x
      + pd 3 (fun y => knVol a Q y * ∑ m, ∑ n, knInv a Q y 3 m * knInv a Q y 3 n * faraday (knA a Q) y m n) x
      = 0
    rw [p30, p31, p32, p33]; ring1

end CFT.RotatingNeck
