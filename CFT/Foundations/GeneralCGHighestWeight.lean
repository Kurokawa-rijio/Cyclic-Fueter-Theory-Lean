/-
  外部依存 C-16（一般スピン合成・一般 CG 係数）の最高重み構成
  前回までで j ⊗ 1/2 の分解存在・重複度1は閉じた。残りは一般形
  j₁ ⊗ j₂ の CG 係数である。本モジュールは一般 CG 理論を引用せず、
  最高重みベクトルの明示構成の第一段を閉じる：

    昇降作用素のノルム因子
      ‖J₋|j,m⟩‖² = j(j+1) − m(m−1) = (j+m)(j−m+1)
      ‖J₊|j,m⟩‖² = j(j+1) − m(m+1) = (j−m)(j+m+1)
    最高重み J = j₁+j₂ の一段下の重み空間（2次元）で、
    J₊ に消されるベクトルは（スカラー倍を除いて一意に）
      √(j₂/(j₁+j₂)) |j₁−1, j₂⟩ − √(j₁/(j₁+j₂)) |j₁, j₂−1⟩
    であり、これは J = j₁+j₂−1 の最高重みベクトル（CG 係数）である。
    規格化・最高成分を下げたベクトルとの直交性・J₊ 消滅・一意性を証明する。
    さらに重み多重度の数え上げ：頂点から s 段下（s ≤ 2j₁, 2j₂ の範囲）では
    重み空間の次元は s+1 で、一段ごとの差が 1 であることが
    各 J の重複度1の数え上げ核になる（antidiagonal の濃度）。

  残り：任意の J = j₁+j₂−s（s ≥ 2）の最高重み係数の一般公式（下げ作用素の
  反復と直交化）、重み基底・昇降作用素そのものの型載せ。
  代数照合：検証記録（sympy 厳密）。
-/
import Mathlib

namespace CFT.GeneralCG

open Real

variable {j j₁ j₂ m : ℝ}

/-! ## 昇降因子 -/

/-- 下げ因子の因数分解：j(j+1) − m(m−1) = (j+m)(j−m+1)。 -/
theorem lowering_factor (j m : ℝ) :
    j * (j + 1) - m * (m - 1) = (j + m) * (j - m + 1) := by ring

/-- 上げ因子の因数分解：j(j+1) − m(m+1) = (j−m)(j+m+1)。 -/
theorem raising_factor (j m : ℝ) :
    j * (j + 1) - m * (m + 1) = (j - m) * (j + m + 1) := by ring

/-- 最高重み m = j では上げ因子は消える（J₊|j,j⟩ = 0）。 -/
theorem raising_top (j : ℝ) : j * (j + 1) - j * (j + 1) = 0 := by ring

/-- 最高重み m = j では下げ因子は 2j（J₋|j,j⟩ のノルム二乗）。 -/
theorem lowering_top (j : ℝ) : j * (j + 1) - j * (j - 1) = 2 * j := by ring

/-- 最低重み m = −j では下げ因子は消える（J₋|j,−j⟩ = 0）。 -/
theorem lowering_bottom (j : ℝ) :
    j * (j + 1) - (-j) * (-j - 1) = 0 := by ring

/-- 重み範囲 −j ≤ m ≤ j では下げ因子は非負。 -/
theorem lowering_factor_nonneg (_hj : 0 ≤ j) (h1 : -j ≤ m) (h2 : m ≤ j) :
    0 ≤ j * (j + 1) - m * (m - 1) := by
  rw [lowering_factor]
  apply mul_nonneg <;> linarith

/-- 重み範囲 −j ≤ m ≤ j では上げ因子は非負。 -/
theorem raising_factor_nonneg (_hj : 0 ≤ j) (h1 : -j ≤ m) (h2 : m ≤ j) :
    0 ≤ j * (j + 1) - m * (m + 1) := by
  rw [raising_factor]
  apply mul_nonneg <;> linarith

/-! ## J = j₁+j₂−1 の最高重み係数 -/

/-- 最高成分を下げたベクトルの規格化係数の二乗和は 1：
    (√(2j₁))² + (√(2j₂))² = 2(j₁+j₂) を割った形。 -/
theorem lowered_top_normalized (h₁ : 0 < j₁) (h₂ : 0 < j₂) :
    j₁ / (j₁ + j₂) + j₂ / (j₁ + j₂) = 1 := by
  field_simp

/-- J = j₁+j₂−1 最高重み係数の規格化：
    (√(j₂/(j₁+j₂)))² + (−√(j₁/(j₁+j₂)))² = 1。 -/
theorem cg_next_normalized (h₁ : 0 < j₁) (h₂ : 0 < j₂) :
    (sqrt (j₂ / (j₁ + j₂))) ^ 2 + (-sqrt (j₁ / (j₁ + j₂))) ^ 2 = 1 := by
  have hS : (0:ℝ) < j₁ + j₂ := add_pos h₁ h₂
  rw [sq_sqrt (by positivity : (0:ℝ) ≤ j₂ / (j₁ + j₂)),
    neg_sq, sq_sqrt (by positivity : (0:ℝ) ≤ j₁ / (j₁ + j₂))]
  field_simp
  ring

/-- 直交性：J = j₁+j₂−1 の最高重みベクトルは、最高成分を下げた
    J = j₁+j₂ のベクトル（係数 √(j₁/S), √(j₂/S)）と直交する。 -/
theorem cg_next_orthogonal :
    sqrt (j₁ / (j₁ + j₂)) * sqrt (j₂ / (j₁ + j₂))
      + sqrt (j₂ / (j₁ + j₂)) * (-sqrt (j₁ / (j₁ + j₂))) = 0 := by
  ring

/-- J₊ 消滅：係数に上げ因子 √(2j₁), √(2j₂) を掛けた和が消える。
    すなわちこのベクトルは最高重みベクトルである。 -/
theorem cg_next_annihilated (h₁ : 0 < j₁) (h₂ : 0 < j₂) :
    sqrt (j₂ / (j₁ + j₂)) * sqrt (2 * j₁)
      + (-sqrt (j₁ / (j₁ + j₂))) * sqrt (2 * j₂) = 0 := by
  have hS : (0:ℝ) < j₁ + j₂ := add_pos h₁ h₂
  have key : sqrt (j₂ / (j₁ + j₂)) * sqrt (2 * j₁)
      = sqrt (j₁ / (j₁ + j₂)) * sqrt (2 * j₂) := by
    rw [sqrt_div (le_of_lt h₂), sqrt_div (le_of_lt h₁),
      sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    ring
  rw [key]; ring

/-- 一意性：一段下の重み空間で J₊ に消されるベクトル (x, y)
    （消滅条件 x√(2j₁) + y√(2j₂) = 0）は、最高重み係数の
    スカラー倍に限る。すなわち重複度は高々 1。 -/
theorem cg_next_unique (h₂ : 0 < j₂) (x y : ℝ)
    (h : x * sqrt (2 * j₁) + y * sqrt (2 * j₂) = 0) :
    ∃ t : ℝ, x = t * sqrt j₂ ∧ y = -t * sqrt j₁ := by
  have hs2 : (0:ℝ) < sqrt (2 * j₂) := sqrt_pos.mpr (by positivity)
  refine ⟨x / sqrt j₂, by field_simp, ?_⟩
  have hsqrt : sqrt (2 * j₁) = sqrt 2 * sqrt j₁ :=
    sqrt_mul (by norm_num) j₁
  have hsqrt2 : sqrt (2 * j₂) = sqrt 2 * sqrt j₂ :=
    sqrt_mul (by norm_num) j₂
  rw [hsqrt, hsqrt2] at h
  have h2 : (0:ℝ) < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have h' : x * sqrt j₁ + y * sqrt j₂ = 0 := by
    have := congrArg (· / sqrt 2) h
    simp only [zero_div] at this
    rw [add_div] at this
    convert this using 1 <;> field_simp <;> ring
  have hj₂ : sqrt j₂ ≠ 0 := ne_of_gt (sqrt_pos.mpr h₂)
  field_simp
  linarith [h']

/-- Casimir 固有値の差：J = S と J = S−1 では 2S（S = j₁+j₂）。
    異なる成分が Casimir で分離される量。 -/
theorem casimir_gap_next (S : ℝ) :
    S * (S + 1) - (S - 1) * S = 2 * S := by ring

/-! ## 重み多重度の数え上げ核 -/

/-- 頂点から s 段下の重み空間の次元（s ≤ a, s ≤ b の範囲、a = 2j₁, b = 2j₂
    の整数化）：組 (i, k)、i + k = s、i ≤ a、k ≤ b の個数は s+1。
    一段ごとの差 1 が各 J の重複度1を与える。 -/
theorem weight_count_top (a b s : ℕ) (ha : s ≤ a) (hb : s ≤ b) :
    ((Finset.antidiagonal s).filter
      (fun p => p.1 ≤ a ∧ p.2 ≤ b)).card = s + 1 := by
  rw [Finset.filter_true_of_mem]
  · exact Finset.Nat.card_antidiagonal s
  · intro p hp
    simp only [Finset.mem_antidiagonal] at hp
    constructor <;> omega

/-- 重み次元の一段差：s ≥ 1 で (s+1) − s = 1（重複度1の算術）。 -/
theorem weight_count_step (s : ℕ) : (s + 1) - s = 1 := by omega

end CFT.GeneralCG
