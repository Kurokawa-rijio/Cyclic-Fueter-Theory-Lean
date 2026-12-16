import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
  小分け帳 A2-5.2.1 / A2-5.2.2（計量↔YM 駆動ブロックの一覧）の
  閉形式の代数核の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびでトールマン背景まわりの線形摂動（A1）を
  S³ 調和関数 f_k(χ) = U_k(cos χ) でモード分解した射影系（A2）で、
  YM モード W_j と計量モード (R_k, O_k) の結合ブロックは全 (j,k) で
    mWOm[j,k] = (δ_{j,k+1} + δ_{j,k-1}) / (4 cos²η)   （隣接帯状）
    mWr[j,k]  = -2 B_{jk} / (π cos η),
    mRW[j,k]  = -4 B_{jk} / (π cos η) = 2 mWr[j,k]    （逆パリティ密）
    mOmW[j,k] = 16 (min(j,k) + 1)  （j+k 奇）, 0（j+k 偶、η によらない）
  ただし B_{jk} = I1(U_j U_k x) は j+k 偶で 0、奇で奇数逆数和
    1/|j-k| + 1/(j+k+2) + 2 Σ_{t=1}^{min(j,k)} 1/(|j-k| + 2t) > 0。
  積分評価の証明（直交性・sin(mχ) テレスコープ・cos 展開の直交性）は
  検証記録（検証 `a2_5_2/検証スクリプト`、有理数厳密、
  j,k ≤ 12 全組照合、フロート不使用）。本モジュールは閉形式の
  代数核（対称性・パリティ消滅・正値性・隣接値・方程式係数 2m）を
  形式化する。積分そのものは範囲外。
-/

namespace CFT.WedgeLinear

open Finset Real

set_option maxHeartbeats 0

/-- B_{jk} = I1(U_j U_k x) の閉形式（奇数逆数和）。 -/
noncomputable def couplingB (j k : ℕ) : ℝ :=
  if Odd (j + k) then
    1 / |(j : ℝ) - k| + 1 / (j + k + 2)
      + 2 * ∑ t ∈ Icc 1 (min j k), 1 / (|(j : ℝ) - k| + 2 * t)
  else 0

/-- m^cWOm[j,k] の閉形式（隣接帯状）。 -/
noncomputable def couplingWOm (η : ℝ) (j k : ℕ) : ℝ :=
  (if j = k + 1 ∨ k = j + 1 then 1 else 0) / (4 * cos η ^ 2)

/-- m^cWr[j,k] の閉形式。 -/
noncomputable def couplingWr (η : ℝ) (j k : ℕ) : ℝ :=
  -2 * couplingB j k / (π * cos η)

/-- m^cRW[j,k] の閉形式。 -/
noncomputable def couplingRW (η : ℝ) (j k : ℕ) : ℝ :=
  -4 * couplingB j k / (π * cos η)

/-- m^cOmW[j,k] の閉形式（min 型、η によらない）。 -/
noncomputable def couplingOmW (j k : ℕ) : ℝ :=
  if Odd (j + k) then 16 * (min j k + 1) else 0

theorem couplingB_symm (j k : ℕ) : couplingB j k = couplingB k j := by
  unfold couplingB
  rw [add_comm j k, min_comm j k]
  have h : |(j : ℝ) - k| = |(k : ℝ) - j| := abs_sub_comm _ _
  rw [h, add_comm (j : ℝ) (k : ℝ)]

theorem couplingB_eq_zero_of_even {j k : ℕ} (h : Even (j + k)) :
    couplingB j k = 0 := by
  unfold couplingB
  rw [if_neg (Nat.not_odd_iff_even.mpr h)]

theorem couplingB_pos_of_odd {j k : ℕ} (h : Odd (j + k)) :
    0 < couplingB j k := by
  unfold couplingB
  rw [if_pos h]
  have hne : (j : ℝ) ≠ k := by
    intro hEq
    have : j = k := by exact_mod_cast hEq
    rw [this] at h
    exact Nat.not_odd_iff_even.mpr ⟨k, by ring⟩ h
  have h1 : 0 < 1 / |(j : ℝ) - k| := by
    apply one_div_pos.mpr
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have h2 : 0 < 1 / ((j : ℝ) + k + 2) := by positivity
  have h3 : 0 ≤ 2 * ∑ t ∈ Icc 1 (min j k),
      1 / (|(j : ℝ) - k| + 2 * t) := by
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro t ht
    apply le_of_lt
    apply one_div_pos.mpr
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht1
    have habs := abs_nonneg ((j : ℝ) - k)
    linarith
  linarith

theorem couplingB_zero_one : couplingB 0 1 = 4 / 3 := by
  unfold couplingB
  norm_num

theorem couplingRW_eq_two_mul_couplingWr (η : ℝ) (j k : ℕ) :
    couplingRW η j k = 2 * couplingWr η j k := by
  unfold couplingRW couplingWr
  ring

theorem couplingWr_neg_of_odd {η : ℝ} {j k : ℕ}
    (hη : 0 < cos η) (h : Odd (j + k)) : couplingWr η j k < 0 := by
  unfold couplingWr
  apply div_neg_of_neg_of_pos
  · have := couplingB_pos_of_odd h
    linarith
  · exact mul_pos pi_pos hη

theorem couplingWOm_symm (η : ℝ) (j k : ℕ) :
    couplingWOm η j k = couplingWOm η k j := by
  unfold couplingWOm
  simp [or_comm]

theorem couplingWOm_eq_zero_of_not_adjacent {η : ℝ} {j k : ℕ}
    (h : ¬ (j = k + 1 ∨ k = j + 1)) : couplingWOm η j k = 0 := by
  unfold couplingWOm
  rw [if_neg h]
  norm_num

theorem couplingWOm_adjacent (η : ℝ) (j : ℕ) :
    couplingWOm η j (j + 1) = 1 / (4 * cos η ^ 2) := by
  unfold couplingWOm
  rw [if_pos (Or.inr rfl)]

/-- W 行の方程式係数（RHS は 2Σ m の形）: O_{j+1} の係数。 -/
theorem two_mul_couplingWOm_adjacent (η : ℝ) (j : ℕ)
    (hη : cos η ≠ 0) :
    2 * couplingWOm η j (j + 1) = 1 / (2 * cos η ^ 2) := by
  rw [couplingWOm_adjacent]
  field_simp
  ring

theorem couplingOmW_symm (j k : ℕ) :
    couplingOmW j k = couplingOmW k j := by
  unfold couplingOmW
  rw [add_comm j k, min_comm j k]

theorem couplingOmW_eq_zero_of_even {j k : ℕ} (h : Even (j + k)) :
    couplingOmW j k = 0 := by
  unfold couplingOmW
  rw [if_neg (Nat.not_odd_iff_even.mpr h)]

/-- W→Ω 駆動は隣接で 16(j+1) と線形に増大する（Ω→W の O(1) と対照的）。 -/
theorem couplingOmW_adjacent (j : ℕ) :
    couplingOmW j (j + 1) = 16 * (j + 1) := by
  unfold couplingOmW
  have hodd : Odd (j + (j + 1)) := ⟨j, by ring⟩
  rw [if_pos hodd]
  have hmin : min j (j + 1) = j := min_eq_left (Nat.le_succ j)
  rw [hmin]

/-- Ω 行の方程式係数: W_{j+1} の係数は 32(j+1)。 -/
theorem two_mul_couplingOmW_adjacent (j : ℕ) :
    2 * couplingOmW j (j + 1) = 32 * (j + 1) := by
  rw [couplingOmW_adjacent]
  ring

end CFT.WedgeLinear
