import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
  小分け帳 A2-3.3.1 / A2-3.3.2（C0 モードの無限和の厳密化）の有限核の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびでトールマン背景まわりの線形摂動（A1）を
  S³ 調和関数 f_k(χ) = U_k(cos χ) でモード分解する（A2）。
  C0 モード（ℓ 再スケーリング方向）δr = sin η · sin χ、
  δΩ = 2 sin η cos η、δW = 0 の δr のモード係数 c_k
  （c₀ = 8/(3π)、c_{2m} = −8/(π(2m−1)(2m+1)(2m+3))、c_odd = 0）が
  L² 射影系をみたすことのうち、W 行の無限和
  π·I2(U_j x) = Σ_k I1(U_jU_k x)c_k と Ω 行の E/F 項
  Σ_k [E_jk R_k′ + F_jk R_k] = −4 sin η cos η · I0(U_j) の証明は
  L²(sin²χ dχ) の完備性＋汎関数の連続性による解析的証明で、
  詳細は 検証記録（検証 `a2_3_3/検証スクリプト`、
  sympy 厳密、フロート不使用）。
  本モジュールはその証明で使う有限の代数核を形式化する:
  (1) 端点部分和 S_{2M}(0) のテレスコープ（→ 0 の閉形式）、
  (2) F 級数（j = 0）の部分分数分解と有限部分和の閉形式
      （極限 π²/128 のテレスコープ部 1/16 を含む）、
  (3) E/F 合算の sin²χ + cos²χ = 1 による分割の点ごとの核と
      j = 0 の値 −2 sin η cos η − 2 sin η cos η = −4 sin η cos η。
  完備性・汎関数の連続性そのものは本モジュールの範囲外
  （解析的証明は上記 md に記録）。
-/

namespace CFT.WedgeLinear

open Finset Real

set_option maxHeartbeats 0

/-- テレスコープ和の 1 項の部分分数分解：
    1/((2m−1)(2m+3)) = (1/4)(1/(2m−1) − 1/(2m+3))。 -/
theorem modeSum_telescope_step (m : ℝ) (h1 : 2 * m - 1 ≠ 0)
    (h2 : 2 * m + 3 ≠ 0) :
    1 / ((2 * m - 1) * (2 * m + 3))
      = (1 / 4) * (1 / (2 * m - 1) - 1 / (2 * m + 3)) := by
  field_simp
  ring

/-- 端点テレスコープの有限和（m = 1..M、range 形）：
    Σ_{m<M} 1/((2m+1)(2m+5)) = 1/3 − (1/4)(1/(2M+1) + 1/(2M+3))。 -/
theorem modeSum_telescope (M : ℕ) :
    ∑ m ∈ range M, (1 : ℝ) / ((2 * m + 1) * (2 * m + 5))
      = 1 / 3 - (1 / 4) * (1 / (2 * M + 1) + 1 / (2 * M + 3)) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ, ih]
    have h1 : (2 : ℝ) * M + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) * M + 3 ≠ 0 := by positivity
    have h3 : (2 : ℝ) * M + 5 ≠ 0 := by positivity
    have h4 : (2 : ℝ) * (M + 1) + 1 ≠ 0 := by positivity
    have h5 : (2 : ℝ) * (M + 1) + 3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- C0 モード係数の端点部分和 S_{2M}(0) = Σ_{k≤2M} c_k (k+1) の閉形式：
    8/(3π) − (8/π)·Σ_{m<M} 1/((2m+1)(2m+5))
      = (2/π)(1/(2M+1) + 1/(2M+3))。右辺は M → ∞ で 0 に行く
    （F 項の部分積分の境界項が消える根拠）。S_{2M}(π) も同じ値。 -/
theorem modeSum_endpoint_partial (M : ℕ) :
    8 / (3 * π) - (8 / π)
        * ∑ m ∈ range M, (1 : ℝ) / ((2 * m + 1) * (2 * m + 5))
      = (2 / π) * (1 / (2 * M + 1) + 1 / (2 * M + 3)) := by
  rw [modeSum_telescope]
  have hπ : π ≠ 0 := pi_ne_zero
  have h1 : (2 : ℝ) * M + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) * M + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- F 級数（j = 0）の被加数の部分分数分解：
    m(m+1)/((2m−1)(2m+1)²(2m+3))
      = (3/64)(1/(2m−1) − 1/(2m+3)) + 1/(16(2m+1)²)。 -/
theorem modeSum_f_partial_fraction (m : ℝ) (h1 : 2 * m - 1 ≠ 0)
    (h2 : 2 * m + 1 ≠ 0) (h3 : 2 * m + 3 ≠ 0) :
    m * (m + 1) / ((2 * m - 1) * (2 * m + 1) ^ 2 * (2 * m + 3))
      = (3 / 64) * (1 / (2 * m - 1) - 1 / (2 * m + 3))
        + 1 / (16 * (2 * m + 1) ^ 2) := by
  field_simp
  ring

/-- F 級数の有限部分和（m = 1..M、range 形）の閉形式：
    Σ_{m<M} (m+1)(m+2)/((2m+1)(2m+3)²(2m+5))
      = 1/16 − (3/64)(1/(2M+1) + 1/(2M+3))
        + (1/16)Σ_{m<M} 1/(2m+3)²。
    M → ∞ で右辺は 1/16 + (1/16)(π²/8 − 1) = π²/128 に行き、
    Σ_k c_k I1(xU_k′) = −(64/π)(π²/128) = −π/2 が出る
    （奇数逆二乗和 π²/8 は本モジュールの範囲外）。 -/
theorem modeSum_f_partial (M : ℕ) :
    ∑ m ∈ range M, ((m : ℝ) + 1) * (m + 2)
        / ((2 * m + 1) * (2 * m + 3) ^ 2 * (2 * m + 5))
      = 1 / 16 - (3 / 64) * (1 / (2 * (M : ℝ) + 1) + 1 / (2 * (M : ℝ) + 3))
        + (1 / 16) * ∑ m ∈ range M, (1 : ℝ) / ((2 * (m : ℝ) + 3) ^ 2) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have h1 : (2 : ℝ) * M + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) * M + 3 ≠ 0 := by positivity
    have h3 : (2 : ℝ) * M + 5 ≠ 0 := by positivity
    have h4 : (2 : ℝ) * (M + 1) + 1 ≠ 0 := by positivity
    have h5 : (2 : ℝ) * (M + 1) + 3 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- E/F 合算の分割の点ごとの核：U_j(cos χ)(sin²χ + cos²χ) = U_j(cos χ)。
    E 項が −4 sin η cos η · I2(U_j)（sin²χ 側）、F 項が
    −4 sin η cos η · I0(U_j x²)（cos²χ 側）で、和が
    −4 sin η cos η · I0(U_j) になる根拠。 -/
theorem modeSum_ef_split (f : ℝ → ℝ) (χ : ℝ) :
    f χ * sin χ ^ 2 + f χ * cos χ ^ 2 = f χ := by
  rw [← mul_add, sin_sq_add_cos_sq, mul_one]

/-- j = 0 の E 項と F 項の値の合算：
    −2 sin η cos η + (−2 sin η cos η) = −4 sin η cos η
    （直接積分の値。I2(U₀) = I0(x²) = 1/2、I0(U₀) = 1）。 -/
theorem modeSum_ef_j0 (η : ℝ) :
    -2 * sin η * cos η + (-2 * sin η * cos η)
      = -4 * sin η * cos η := by ring

/-- W 行の目標値の j = 1 の場合の係数：π·I2(U₁x) = π/4
    （I2(U₁x) = 1/4。cos χ = f₁/2 との直交性から）。
    奇数 j ≥ 3 では目標値は 0。 -/
theorem modeSum_w_target_j1 : π * (1 / 4 : ℝ) = π / 4 := by ring

/- A2-3 組立ての代数核。詳細は
   検証記録（検証 `a2_3_assembly/検証スクリプト`）。
   C0 モードが r/W/Ω 全行・全 j の射影方程式をみたすことのうち、
   無限和の入力（A2-3.3）を除いた係数合算の部分を形式化する。 -/

/-- 偶数モード j = 2m（m ≥ 1）の A_j, B_j 閉形式から恒等式
    A_j (j+3)(j−1) = −2 B_j が従うことの核：
    (−4/((2m−1)(2m+1)(2m+3)))·(2m+3)(2m−1) = −2·(2/(2m+1))。 -/
theorem modeSum_ab_identity_even (m : ℝ) (h1 : 2 * m - 1 ≠ 0)
    (h2 : 2 * m + 1 ≠ 0) (h3 : 2 * m + 3 ≠ 0) :
    (-4 / ((2 * m - 1) * (2 * m + 1) * (2 * m + 3))) * (2 * m + 3) * (2 * m - 1)
      = -2 * (2 / (2 * m + 1)) := by
  field_simp
  ring

/-- r 行の組立ての核：恒等式 A (j+3)(j−1) = −2B のもとで
    (2s/π)[A(−j²−2j+2) − 2B] = −s·(2A/π)（= R_j″、s = sin η）。
    −2j は d[j][j] = −j の寄与、下方結合と d の k>j 部分は相殺済み。 -/
theorem modeSum_r_assembly (A B j s : ℝ)
    (h : A * (j + 3) * (j - 1) = -2 * B) :
    (2 * s / π) * (A * (-j ^ 2 - 2 * j + 2) - 2 * B) = -s * (2 * A / π) := by
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  linear_combination (-2 * s) * h

/-- W 行の組立ての核：2·(I2x/cos²η)·(2 sin η cos η) + 2·(−2 tan η·I2x) = 0
    （I2x = I2(U_j x)。第1項は mWOm[j,0] 項、第2項は無限和
    Σ_k mWr[j,k] R_k の値）。 -/
theorem modeSum_w_assembly (η I2x : ℝ) (hc : cos η ≠ 0) :
    2 * (I2x / cos η ^ 2) * (2 * sin η * cos η)
      + 2 * (-2 * tan η * I2x) = 0 := by
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

/-- Ω 行 j ≥ 1 の組立ての核：
    −8 tan η·(I2j − cos²η·I0j) + 24 tan η·I2j − 8 sin η cos η·I0j
      = 16 tan η·I2j
    （I2j = I2(U_j)、I0j = I0(U_j)。j ≥ 1 では I2j = 0 で RHS は消える）。 -/
theorem modeSum_omega_assembly (η I2j I0j : ℝ) (hc : cos η ≠ 0) :
    -8 * tan η * (I2j - cos η ^ 2 * I0j) + 24 * tan η * I2j
      - 8 * sin η * cos η * I0j = 16 * tan η * I2j := by
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

/-- Ω 行 j = 0 の組立ての核（Y″ 形）：
    2·mOmOm[0,0]·O₀ + 12 tan η − 8 sin η cos η − 4 tan η·O₀′
      = −8 sin η cos η = O₀″
    （O₀ = 2 sin η cos η、O₀′ = 2(cos²η − sin²η)、
    mOmOm[0,0] = −2(sin²η+1)/cos²η − 2(1/2 − cos²η)/cos²η）。 -/
theorem modeSum_omega_j0_assembly (η : ℝ) (hc : cos η ≠ 0) :
    2 * (-2 * (sin η ^ 2 + 1) / cos η ^ 2
        - 2 * (1 / 2 - cos η ^ 2) / cos η ^ 2) * (2 * sin η * cos η)
      + 12 * tan η - 8 * sin η * cos η
      - 4 * tan η * (2 * (cos η ^ 2 - sin η ^ 2))
      = -8 * sin η * cos η := by
  rw [tan_eq_sin_div_cos]
  have h := sin_sq_add_cos_sq η
  field_simp
  ring

/-- 成長率の核：a = tan η について a″ = 2 tan η / cos²η = 2a(1+a²)
    の代数部分 2 tan η (1 + tan²η) = 2 tan η / cos²η。
    小 η で a″ ≈ 2a（成長率 √2）。 -/
theorem modeSum_growth_kernel (η : ℝ) (hc : cos η ≠ 0) :
    2 * tan η * (1 + tan η ^ 2) = 2 * tan η / cos η ^ 2 := by
  rw [tan_eq_sin_div_cos]
  have h := sin_sq_add_cos_sq η
  field_simp

end CFT.WedgeLinear
