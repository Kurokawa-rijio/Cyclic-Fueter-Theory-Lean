/-
  QG15-8.1b 下界側の比較ポテンシャル不等式 :
  QG15-8.1b2c1 / b2c2 / b2c3 の Lean 化

  ε = P²/49 + (1−F²)² ([F,P] = i, β = 7/2) の基底固有値 ε₀ の認定
  (QG15-8.1b) のうち、下界の設計 (b2c: 範囲分割) の三つの範囲の
  点別不等式を形式化する。上界は b3c で ε₀ ≤ 0.277581 まで認定済み、
  既存の下界は FND-149〜151 の 28533/5600000 ≈ 0.0051 (接線比較)。
  ここで示すのは作用素の固有値そのものではなく、比較原理へ渡す
  ポテンシャルの点別不等式である。作用素側の組立て (比較作用素の
  基底エネルギーの認定) は新葉 QG15-8.1b2c4 に残る。

  主な内容:
  - 恒等式 (1−F²)² − 4(F−1)² = (F−1)³(F+3) と鏡像 (b2a の Lean 化)
  - 範囲 (i) F ≥ 1: (1−F²)² ≥ 4(F−1)² (b2c1)。鏡像 F ≤ −1 も。
  - 範囲 (ii) |F−1| ≤ δ: 補正項 |(F−1)³(F+3)| ≤ (4+δ)δ³ (b2c2)。
    δ = 1/2 では 9/16。あわせて局所形 (1−F²)² ≥ (9/4)(F−1)²
    (|F−1| ≤ 1/2、(F+1)² ≥ 9/4 から)。
  - 範囲 (iii) の組み直し (b2c3): 左の井戸を含めた大域比較
    F ≥ 0 で (1−F²)² ≥ (F−1)²、F ≤ 0 で (1−F²)² ≥ (F+1)²。
    すなわち (1−F²)² ≥ (|F|−1)² が全域で成り立つ (因数分解
    (1−F²)² − (F−1)² = F(F+2)(F−1)²)。比較作用素
    P²/49 + (|F|−1)² の基底エネルギーは数値診断で ≈ 0.14242
    (1/7 ≈ 0.142857 のすぐ下) で、認定されれば下界は
    0.0051 から 0.14 級へ跳ね上がる (診断であって証明ではない)。
  - 調和比較の基底エネルギー算術: √((1/49)·4) = 2/7、√((1/49)·1) = 1/7。
  - 単ガウス試行の Rayleigh 商 R(t) = 1/(196t) + 4t + 3t² (b1a の式) の
    t = 87/2500 での厳密値と、R(t) > 2/7 (AM–GM)。固有値への
    帰結 (変分原理) はここでは主張しない。

  sympy 照合: 恒等式 2 本・因数分解 2 本は差 0。有限差分診断
  (証明ではない): H の基底 ≈ 0.274279、比較作用素 ≈ 0.142422。
-/
import Mathlib

namespace CFT.QG15PotentialComparison

/-- 二重井戸ポテンシャル V(F) = (1−F²)² -/
noncomputable def pot (F : ℝ) : ℝ := (1 - F ^ 2) ^ 2

theorem pot_nonneg (F : ℝ) : 0 ≤ pot F := by
  unfold pot
  positivity

/-- b2a: 調和比較の厳密な恒等式 (右の井戸) -/
theorem pot_sub_harm_right (F : ℝ) :
    pot F - 4 * (F - 1) ^ 2 = (F - 1) ^ 3 * (F + 3) := by
  unfold pot
  ring

/-- b2a: 鏡像の恒等式 (左の井戸) -/
theorem pot_sub_harm_left (F : ℝ) :
    pot F - 4 * (F + 1) ^ 2 = (F - 3) * (F + 1) ^ 3 := by
  unfold pot
  ring

/-- b2c1 範囲 (i): F ≥ 1 では調和近似 4(F−1)² が下界 -/
theorem harm_right_le_pot_of_one_le (F : ℝ) (hF : 1 ≤ F) :
    4 * (F - 1) ^ 2 ≤ pot F := by
  have h := pot_sub_harm_right F
  have hnn : 0 ≤ (F - 1) ^ 3 * (F + 3) := by
    apply mul_nonneg
    · apply pow_nonneg
      linarith
    · linarith
  linarith

/-- b2c1 鏡像: F ≤ −1 では 4(F+1)² が下界 -/
theorem harm_left_le_pot_of_le_neg_one (F : ℝ) (hF : F ≤ -1) :
    4 * (F + 1) ^ 2 ≤ pot F := by
  have h := pot_sub_harm_left F
  have hnn : 0 ≤ (F - 3) * (F + 1) ^ 3 := by
    have h1 : (F + 1) ^ 3 ≤ 0 :=
      (by decide : Odd 3).pow_nonpos (by linarith)
    have h2 : F - 3 ≤ 0 := by linarith
    exact mul_nonneg_of_nonpos_of_nonpos h2 h1
  linarith

/-- b2b の符号: −3 < F < 1 では調和近似は下界ではない (逆向き) -/
theorem pot_lt_harm_right_of_mem (F : ℝ) (h1 : -3 < F) (h2 : F < 1) :
    pot F < 4 * (F - 1) ^ 2 := by
  have h := pot_sub_harm_right F
  have hneg : (F - 1) ^ 3 * (F + 3) < 0 := by
    apply mul_neg_of_neg_of_pos
    · exact (by decide : Odd 3).pow_neg (by linarith)
    · linarith
  linarith

/-- b2c2 範囲 (ii): |F−1| ≤ δ での補正項の上限 (4+δ)δ³ -/
theorem correction_abs_le (F δ : ℝ) (hδ : 0 ≤ δ) (hF : |F - 1| ≤ δ) :
    |(F - 1) ^ 3 * (F + 3)| ≤ (4 + δ) * δ ^ 3 := by
  have hF3 : |F + 3| ≤ 4 + δ := by
    have h : F + 3 = (F - 1) + 4 := by ring
    rw [h]
    calc |(F - 1) + 4| ≤ |F - 1| + |(4 : ℝ)| := abs_add _ _
      _ ≤ δ + 4 := by
          have h4 : |(4 : ℝ)| = 4 := by norm_num
          rw [h4]
          linarith
      _ = 4 + δ := by ring
  rw [abs_mul, abs_pow]
  calc |F - 1| ^ 3 * |F + 3| ≤ δ ^ 3 * (4 + δ) := by
        apply mul_le_mul
        · apply pow_le_pow_left₀ (abs_nonneg _) hF
        · exact hF3
        · exact abs_nonneg _
        · positivity
    _ = (4 + δ) * δ ^ 3 := by ring

/-- b2c2 の δ = 1/2 の場合: 補正項の上限は 9/16 -/
theorem correction_abs_le_half (F : ℝ) (hF : |F - 1| ≤ 1 / 2) :
    |(F - 1) ^ 3 * (F + 3)| ≤ 9 / 16 := by
  have h := correction_abs_le F (1 / 2) (by norm_num) hF
  norm_num at h ⊢
  linarith

/-- b2c2 局所形: |F−1| ≤ 1/2 では (1−F²)² ≥ (9/4)(F−1)² -/
theorem local_harm_le_pot (F : ℝ) (hF : |F - 1| ≤ 1 / 2) :
    (9 / 4) * (F - 1) ^ 2 ≤ pot F := by
  have hF1 : (3 / 2 : ℝ) ≤ F + 1 := by
    have := neg_le_of_abs_le hF
    linarith
  have hsq : (9 / 4 : ℝ) ≤ (F + 1) ^ 2 := by
    have h := sq_le_sq' (by linarith : -(F + 1) ≤ 3 / 2) hF1
    nlinarith [h]
  have hfact : pot F = (F - 1) ^ 2 * (F + 1) ^ 2 := by
    unfold pot
    ring
  rw [hfact]
  have hnn : (0 : ℝ) ≤ (F - 1) ^ 2 := by positivity
  calc (9 / 4) * (F - 1) ^ 2 = (F - 1) ^ 2 * (9 / 4) := by ring
    _ ≤ (F - 1) ^ 2 * (F + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hnn

/-- b2c3 因数分解: (1−F²)² − (F−1)² = F(F+2)(F−1)² -/
theorem pot_sub_sq_right (F : ℝ) :
    pot F - (F - 1) ^ 2 = F * (F + 2) * (F - 1) ^ 2 := by
  unfold pot
  ring

/-- b2c3 因数分解 (鏡像): (1−F²)² − (F+1)² = F(F−2)(F+1)² -/
theorem pot_sub_sq_left (F : ℝ) :
    pot F - (F + 1) ^ 2 = F * (F - 2) * (F + 1) ^ 2 := by
  unfold pot
  ring

/-- b2c3: F ≥ 0 では (1−F²)² ≥ (F−1)² (右半分での大域比較) -/
theorem sq_right_le_pot_of_nonneg (F : ℝ) (hF : 0 ≤ F) :
    (F - 1) ^ 2 ≤ pot F := by
  have h := pot_sub_sq_right F
  have hnn : 0 ≤ F * (F + 2) * (F - 1) ^ 2 := by
    apply mul_nonneg
    · apply mul_nonneg hF
      linarith
    · positivity
  linarith

/-- b2c3: F ≤ 0 では (1−F²)² ≥ (F+1)² (左半分での大域比較) -/
theorem sq_left_le_pot_of_nonpos (F : ℝ) (hF : F ≤ 0) :
    (F + 1) ^ 2 ≤ pot F := by
  have h := pot_sub_sq_left F
  have hnn : 0 ≤ F * (F - 2) * (F + 1) ^ 2 := by
    apply mul_nonneg
    · apply mul_nonneg_of_nonpos_of_nonpos hF
      linarith
    · positivity
  linarith

/-- b2c3 大域比較: (1−F²)² ≥ (|F|−1)² が全域で成り立つ -/
theorem dist_sq_le_pot (F : ℝ) : (|F| - 1) ^ 2 ≤ pot F := by
  rcases le_or_lt 0 F with hF | hF
  · rw [abs_of_nonneg hF]
    exact sq_right_le_pot_of_nonneg F hF
  · rw [abs_of_neg hF]
    have h : (-F - 1) ^ 2 = (F + 1) ^ 2 := by ring
    rw [h]
    exact sq_left_le_pot_of_nonpos F (le_of_lt hF)

/-- 調和比較の基底エネルギー算術: √((1/49)·4) = 2/7 -/
theorem harm_ground_right : Real.sqrt ((1 / 49 : ℝ) * 4) = 2 / 7 := by
  have h : (1 / 49 : ℝ) * 4 = (2 / 7) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- 大域比較 (係数 1) の調和基底エネルギー算術: √((1/49)·1) = 1/7 -/
theorem harm_ground_unit : Real.sqrt ((1 / 49 : ℝ) * 1) = 1 / 7 := by
  have h : (1 / 49 : ℝ) * 1 = (1 / 7) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- b1a: 単ガウス試行の Rayleigh 商 R(t) = 1/(196t) + 4t + 3t² -/
noncomputable def gaussQuotient (t : ℝ) : ℝ := 1 / (196 * t) + 4 * t + 3 * t ^ 2

/-- b1a: t = 87/2500 での厳密値 7711859941/26643750000 -/
theorem gaussQuotient_at : gaussQuotient (87 / 2500) = 7711859941 / 26643750000 := by
  unfold gaussQuotient
  norm_num

/-- b1a: R(t) > 2/7 (t > 0)。AM–GM: 1/(196t) + 4t ≥ 2/7 に 3t² > 0 -/
theorem gaussQuotient_gt (t : ℝ) (ht : 0 < t) : 2 / 7 < gaussQuotient t := by
  unfold gaussQuotient
  have hamgm : (2 : ℝ) / 7 ≤ 1 / (196 * t) + 4 * t := by
    have h : (0 : ℝ) ≤ (1 - 28 * t) ^ 2 / (196 * t) := by positivity
    have heq : (1 - 28 * t) ^ 2 / (196 * t) = 1 / (196 * t) + 4 * t - 2 / 7 := by
      field_simp
      ring
    linarith
  have h3 : (0 : ℝ) < 3 * t ^ 2 := by positivity
  linarith

/-- b2c4 因数分解: (1−F²)² = (|F|−1)²(|F|+1)²。
    (|F|+1)² ≥ 1 から大域比較 dist_sq_le_pot が従う形 -/
theorem pot_eq_dist_sq_mul (F : ℝ) :
    pot F = (|F| - 1) ^ 2 * (|F| + 1) ^ 2 := by
  rcases le_or_lt 0 F with hF | hF
  · rw [abs_of_nonneg hF]; unfold pot; ring
  · rw [abs_of_neg hF]; unfold pot; ring

/-- b2c4 上界側の点別不等式: (|F|−1)² ≤ (F−1)²。
    比較作用素の基底上界 1/7 (中心 F=1 の調和試行) の点別入力 -/
theorem dist_sq_le_sq_right (F : ℝ) : (|F| - 1) ^ 2 ≤ (F - 1) ^ 2 := by
  rcases le_or_lt 0 F with hF | hF
  · rw [abs_of_nonneg hF]
  · rw [abs_of_neg hF]
    have h : (F - 1) ^ 2 - (-F - 1) ^ 2 = -4 * F := by ring
    have : (0:ℝ) ≤ -4 * F := by linarith
    linarith

/-- b2c4 上界側の鏡像: (|F|−1)² ≤ (F+1)² -/
theorem dist_sq_le_sq_left (F : ℝ) : (|F| - 1) ^ 2 ≤ (F + 1) ^ 2 := by
  rcases le_or_lt 0 F with hF | hF
  · rw [abs_of_nonneg hF]
    have h : (F + 1) ^ 2 - (F - 1) ^ 2 = 4 * F := by ring
    have : (0:ℝ) ≤ 4 * F := by linarith
    linarith
  · rw [abs_of_neg hF]
    have h : (-F - 1) ^ 2 = (F + 1) ^ 2 := by ring
    rw [h]

/-- b2c4 区間算術: 認定下界 1424009/10⁷ は調和上界 1/7 の下にある
    (比較作用素の基底は [0.1424009, 1/7]。下界は L2-6 の
    ステップ・マイノラント区間認定、上界は中心 F=1 の調和試行) -/
theorem comp_enclosure_arith :
    (1424009 : ℝ) / 10000000 < 1 / 7 ∧
    (1 : ℝ) / 7 - 1424009 / 10000000 < 1 / 2000 := by
  constructor <;> norm_num

/-- 8.1b 区間算術: ε₀ の認定区間 [274300958/10⁹, 274300967/10⁹]
    (L2-8、Temple 偶セクター) の幅は 9/10⁹ で、c₀ = (7/2)ε₀ は
    1/2 と 1 の厳密に間にある -/
theorem eps0_enclosure_arith :
    (274300967 : ℝ) / 1000000000 - 274300958 / 1000000000 = 9 / 1000000000 ∧
    (1 : ℝ) / 2 < (7 / 2) * (274300958 / 1000000000) ∧
    (7 / 2) * (274300967 / 1000000000) < 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end CFT.QG15PotentialComparison
