import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
  小分け帳 A2-7.3.4f（ドリフト項別分解の K 依存性）と
  A2-8.1 / A2-8.2 / A2-8（安定／不安定の判定表）の厳密核。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびでトールマン背景まわりの線形摂動（A1）を
  S³ 調和関数 f_k(χ) = U_k(cos χ) でモード分解した Galerkin 射影系（A2）。
  拘束付きデータ B の IVP で、拘束残差 δC_u^(j) を 6 項
  （δr_uu・cOmu·δΩ_u・c_ru·δr_u・cWu·δW_u・cOm·δΩ・cr·δr）に分解し
  K = 2,4,5,6,8 で比較した（数値診断。詳細
  検証記録、検証 `a2_7_3_4f/検証スクリプト`）。
  結果: η = 0.5 では各項は K に対してほぼ安定だが、η = 1.2 では
  K = 5 の異常（相対ドリフト 11.02）は単一項ではなく全項の
  増幅であり、j = 1 の cr·δr 項も単独では異常を説明しない。
  cr 項の射影は正規直交性から厳密に -R_j / cos²η であり、
  データ B のパリティ部門では R_0 = R_2 = 0 のため偶数 j で消える。
  判定表（A2-8）: 凍結成長率も IVP 測定も K に収束しないため、
  成長モードの有無は判定保留。厳密に言えるのは C0 一様モードの
  成長率 √2（小 η 形 a'' = 2a）のみで、凍結値 K ≥ 2 は √2 を
  超えるが切断アーティファクトとして物理的主張には使わない。
  本モジュールは cr 項の形・近消滅の三角不等式・診断値の順序
  （有理数リテラルとしての記録）を形式化する。数値そのものの
  認定は範囲外（フロートは証明ではない）。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

/-- cr 項の射影: 正規直交性 (2/π)∫f_j f_k sin²χ dχ = δ_jk のもとで
    射影値は -R_j / cos²η。ここでは射影を係数行列 P で抽象化し、
    P j k = δ_jk なら Σ_k P j k * (-R k / c) = -R j / c を示す。 -/
theorem driftCrTerm_eq (R : ℕ → ℝ) (c : ℝ) (j K : ℕ)
    (P : ℕ → ℕ → ℝ) (hP : ∀ k, P j k = if k = j then 1 else 0)
    (hj : j ≤ K) :
    (∑ k ∈ Finset.range (K + 1), P j k * (-R k / c)) = -R j / c := by
  rw [Finset.sum_eq_single j]
  · rw [hP j]; simp
  · intro k _ hk
    rw [hP k]
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h

/-- パリティ部門で R_j = 0 なら cr 項は消える（データ B の偶数 j）。 -/
theorem driftCrTerm_zero_of_R_zero (R : ℕ → ℝ) (c : ℝ) (j : ℕ)
    (hR : R j = 0) : -R j / c = 0 := by
  rw [hR]; simp

/-- 6 項の近消滅: 残差の絶対値は各項の絶対値の和以下。
    逆に各項が大きくても残差が小さいことはありうる（近消滅）。 -/
theorem drift_total_abs_le (t : Fin 6 → ℝ) :
    |∑ i, t i| ≤ ∑ i, |t i| :=
  Finset.abs_sum_le_sum_abs _ _

/-- 診断値の記録（η = 1.2、データ B、相対ドリフト j ≤ 2）:
    K = 2,4,5,6,8 で 1.427・3.019・11.023・5.971・9.084。
    非単調で K = 5 が最大。数値そのものは診断であり、
    ここでは有理数リテラル間の順序のみを記録する。 -/
theorem drift_diag_nonmonotone :
    (1427 / 1000 : ℝ) < 3019 / 1000 ∧
    (3019 / 1000 : ℝ) < 5971 / 1000 ∧
    (5971 / 1000 : ℝ) < 9084 / 1000 ∧
    (9084 / 1000 : ℝ) < 11023 / 1000 := by
  norm_num

/-- 診断値の記録: K = 5 の j = 1 cr·δr 項（12.140）は K = 4（8.182）・
    K = 6（9.401）より大きいが、同じ K = 5 の他項
    （δr_uu -9.450・c_ru·δr_u -9.304）も同程度に増幅しており、
    単一項の異常ではない。 -/
theorem drift_diag_k5_all_terms_large :
    (8182 / 1000 : ℝ) < 12140 / 1000 ∧
    (9401 / 1000 : ℝ) < 12140 / 1000 ∧
    (9 : ℝ) < 9450 / 1000 ∧
    (9 : ℝ) < 9304 / 1000 := by
  norm_num

/-- 判定表の核: 凍結成長率の診断値 K = 2 で 2.500 は √2 を超えるが、
    K とともに増大し続ける（K = 5 で 4.953）ため、√2 が最大かどうかは
    凍結値では判定できない。ここでは 2 < (5/2)² 等の有理数比較で
    √2 < 5/2 < 4953/1000 を記録する。 -/
theorem frozen_diag_exceeds_sqrt_two :
    Real.sqrt 2 < 5 / 2 ∧ (5 / 2 : ℝ) < 4953 / 1000 := by
  constructor
  · rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)]
    norm_num
  · norm_num

/-- C0 一様モードの小 η 成長率: a'' = 2a の特性根は ±√2。
    (√2)² = 2 を記録する。 -/
theorem c0_growth_rate_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

/-- 判定保留の論理核: 連続する切断の診断値の差が下限 ε > 0 を
    保つ限り、その列はコーシー列ではなく極限（成長率）を持たない。
    ここでは差の下限が正なら収束しないことの対偶の形を記録する:
    収束する列の差は 0 に収束する。 -/
theorem not_convergent_of_gap (x : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ n, ε ≤ |x (n + 1) - x n|) :
    ¬ ∃ L, Filter.Tendsto x Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h1 : Filter.Tendsto (fun n => x (n + 1) - x n) Filter.atTop (nhds 0) := by
    have := (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
    simpa using this
  have h2 := h1.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  rw [Filter.eventually_atTop] at h2
  obtain ⟨N, hN⟩ := h2
  have := hN N le_rfl
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at this
  exact absurd (hgap N) (not_le.mpr this)

end CFT.WedgeLinear
