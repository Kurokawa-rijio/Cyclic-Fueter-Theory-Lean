/-
  命題 4 の区切り：(c, d) の低いモードで確かめられたこと

  (c, d) の模型 A = Σθ_L^a C_a + Σθ_R^d D_d で、近似なしの c₀ は閉じない（未解決として記録）。
  ここでは、この幾何の上で確かめられた式だけを命題にする。

  1. 水平な計量（ゲージの軌道 D_AΛ に直交する成分のノルム）。d = 0、c = κI のとき、d の 9 方向に共通の係数は
       g(κ) = 1 − ⅓·NᵀK⁺N = 1 − (1/3)·8κ²/(8(κ² − κ + 1)) = 1 − κ²/(3(κ² − κ + 1))
     （源は J = 1 にあり、そこで K = 8(κ² − κ + 1)、|s|² = 8κ²|v|²）。原点 1、メロン 8/9、c = I で 2/3。
     ω² = h/g（h は運動を g·ẋ² と規格化したときの V の二次の係数）で、メロンの d 方向は (16/3)/(8/9) = 6
     （全場のスペクトルと一致）。c = I での 14 は物理的な振動数ではなく、模型の外に出る方向のレイリー商
     （c = I は大きなゲージ変換で原点に写り、そこでは 18 方向すべて ω² = 4）。
  2. 巻き数：N_CS(c, d) = |c|² − 2 det c − |d|² − 2 det d（S³ 上の積分と 10⁻¹⁰ で一致）。
     一様な線では N(κ, y) = 3κ² − 2κ³ − 3y² − 2y³。大きなゲージ変換 g = q（巻き数 1）は線 (0, λI) を ((1 + λ)I, 0) に写し、N を 1 だけずらす。
  3. 線 c = κI の上のハミルトニアン H = −(1/(16β))∂_κ² + 16β(κ² − κ)²（質量 m = 8β）。
     2m·V = (16β(κ² − κ))² なので、トンネルの作用の密度は 16β(κ − κ²) = (8β/3)·dN/dκ。
     したがって S = (8β/3)·(N(1) − N(0)) = 8β/3 = 8π²/g²（β = 3π²/g²）。原点の振動数は ω² = 4。
     経路は κ̇ = 2(κ − κ²)、κ = ½(1 + tanh τ)（作用の下限 S = 8π²ΔN/g² が等号で成り立つ形）。
  4. 閉じないことの数え上げ：d メロンの水平な 15 方向の像と、c メロンの模型の水平な 15 方向の合併は 29 次元、
     したがって「像 ∩ 模型」は 15 + 15 − 29 = 1 次元（一様な線）。重なりは 1（1 方向）、1/16（9 方向）、0（5 方向）。
  5. 弱結合の極限：18 個のモードがすべて ω = 2 なので、E₀ → 18·(½·2) = 18。
-/
import Mathlib

namespace CFT.CDClosure

/-- 水平な計量の d 方向の係数（d = 0、c = κI） -/
noncomputable def ghor (κ : ℝ) : ℝ := 1 - κ ^ 2 / (3 * (κ ^ 2 - κ + 1))

theorem ghor_denom_pos (κ : ℝ) : 0 < κ ^ 2 - κ + 1 := by
  nlinarith [sq_nonneg (κ - 1 / 2)]

/-- ブロックの式 1 − ⅓·(8κ²)/(8(κ² − κ + 1)) から g(κ) へ -/
theorem ghor_from_blocks (κ : ℝ) :
    1 - 1 / 3 * (8 * κ ^ 2 / (8 * (κ ^ 2 - κ + 1))) = ghor κ := by
  unfold ghor
  rw [mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0), div_mul_div_comm, one_mul]

/-- 原点・メロン・c = I での値 -/
theorem ghor_values : ghor 0 = 1 ∧ ghor (1 / 2) = 8 / 9 ∧ ghor 1 = 2 / 3 := by
  unfold ghor; norm_num

/-- 水平な計量はどこでも正（ゲージの方向をすべて引いても退化しない） -/
theorem ghor_pos (κ : ℝ) : 0 < ghor κ := by
  have h := ghor_denom_pos κ
  have h3 : 0 < 3 * (κ ^ 2 - κ + 1) := by linarith
  unfold ghor
  rw [sub_pos, div_lt_one h3]
  nlinarith [sq_nonneg (κ - 3 / 4)]

/-- 水平にした振動数：メロンで 6、c = I で 14、原点で 4 -/
theorem horizontal_frequencies :
    (16 : ℝ) / 3 / (8 / 9) = 6 ∧ (28 : ℝ) / 3 / (2 / 3) = 14 ∧ (4 : ℝ) / 1 = 4 := by
  norm_num

/-- 一様な線での巻き数 -/
noncomputable def ncs (κ y : ℝ) : ℝ := 3 * κ ^ 2 - 2 * κ ^ 3 - 3 * y ^ 2 - 2 * y ^ 3

/-- 三つの真空と二つのメロンでの巻き数 -/
theorem ncs_values :
    ncs 0 0 = 0 ∧ ncs 1 0 = 1 ∧ ncs 0 (-1) = -1 ∧ ncs (1 / 2) 0 = 1 / 2 ∧ ncs 0 (-1 / 2) = -1 / 2 := by
  unfold ncs; norm_num

/-- パリティ (κ, y) ↦ (−y, −κ) で巻き数は符号を変える -/
theorem ncs_parity (κ y : ℝ) : ncs (-y) (-κ) = -ncs κ y := by
  unfold ncs; ring

/-- 大きなゲージ変換 (0, λI) ↦ ((1 + λ)I, 0) は巻き数を 1 だけずらす -/
theorem ncs_large_gauge (t : ℝ) : ncs (1 + t) 0 - ncs 0 t = 1 := by
  unfold ncs; ring

/-- 2m·V が完全平方（m = 8β、V = 16β(κ² − κ)²） -/
theorem action_square (β κ : ℝ) :
    2 * (8 * β) * (16 * β * (κ ^ 2 - κ) ^ 2) = (16 * β * (κ ^ 2 - κ)) ^ 2 := by
  ring

/-- 作用の密度は巻き数の微分に比例する：16β(κ − κ²) = (8β/3)·d/dκ(3κ² − 2κ³) -/
theorem action_density_is_dN (β κ : ℝ) :
    16 * β * (κ - κ ^ 2) = 8 * β / 3 * (6 * κ - 6 * κ ^ 2) := by
  ring

/-- 原始関数で S = F(1) − F(0) = 8β/3 = (8β/3)·(N(1) − N(0)) -/
theorem action_value (β : ℝ) :
    (16 * β * ((1 : ℝ) ^ 2 / 2 - 1 ^ 3 / 3) - 16 * β * ((0 : ℝ) ^ 2 / 2 - 0 ^ 3 / 3)) = 8 * β / 3 ∧
      8 * β / 3 * (ncs 1 0 - ncs 0 0) = 8 * β / 3 := by
  unfold ncs; constructor <;> ring

/-- β = 3π²/g² を入れると S = 8π²/g² -/
theorem action_in_coupling (g : ℝ) : 8 * (3 * Real.pi ^ 2 / g ^ 2) / 3 = 8 * Real.pi ^ 2 / g ^ 2 := by
  ring

/-- 原点の振動数：V ≈ 16βκ²、m = 8β から ω² = 2·16β/(8β) = 4 -/
theorem origin_frequency (β : ℝ) (hβ : β ≠ 0) : 2 * (16 * β) / (8 * β) = 4 := by
  rw [div_eq_iff (mul_ne_zero (by norm_num) hβ)]
  ring

/-- 算術の照合だけ（数値・軽）：15 + 15 − 29 = 1、1 + 9 + 5 = 15。
    （解説：像 ∩ 模型の次元がこの数になることは、この定理では示していない） -/
theorem closure_count : 15 + 15 - 29 = 1 ∧ 1 + 9 + 5 = 15 := by norm_num

/-- 弱結合の極限：18 個の ω = 2 のモードで E₀ → 18 -/
theorem weak_coupling_limit : (18 : ℝ) * (1 / 2 * 2) = 18 := by norm_num

end CFT.CDClosure
