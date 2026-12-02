import CFT.Junction.E2DiffCoeffLipschitz
import CFT.Junction.E2DiffCoeffLipschitzRows12
import CFT.Junction.E2DiffPropagateR
import CFT.Junction.E2DiffPropagateW
import CFT.Junction.E2DiffPropagateOm
import CFT.Junction.E2DiffVolterraB1
import CFT.Junction.E2DiffSystemLipschitz

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第3部 (b) の第3段 (E2-2c-16b-3b-3) (2026-11-23 夜間):
  B4 の導出のうち、係数差の評価の部分。

  16b-3b-3 [このモジュールと次モジュール]: B4
  (|D_i(u,v)| ≤ ∫₀^u L·W(t,v) dt) の導出。
  このモジュールでは、残差の u 微分の絶対値の評価
  |Du D_i| ≤ L_i·W を示す (i = 0, 1, 2)。
  - rhsR の差のリプシッツ評価 (e2_rhsR_lip、定数 e2KRhsR)。
    rhsR = Om·cR_Om + ru·cR_ru の分解 (sympy で照合:
    /tmp/e2_2c16b3b3_check.py)。
  - ruv の差の評価 (e2_ruv_diff_le):
    Duv F.r − Uv 0 = (rhsR(F) − rhsR(候補)) − D_r により、
    |ruv₁ − ruv₂| ≤ (5·K_R + 1)·W。16b-3b-2b のログで残した
    ruv 差の明示的な項をここで処理する。
  - 3 行の |Du D_i| ≤ L_i·W (e2_res*_deriv_abs_le)。
    16b-2 の公式の係数差に 16b-3b-2 のリプシッツ評価を当て、
    各 |δ|・|duδ|・|dvδ| を W で抑える。定数 L0・L1・L2 は
    sympy で数値照合済み (300 試行 × 5 組 (M, m)、最悪比 < 1)。
  - 次モジュール (E2DiffVolterraB4) で、FTC により B4 の積分評価へ
    組み立てる。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 3 項の絶対値の三角不等式。 -/
theorem e2_abs_sum3 {a b c : ℝ} : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith

/-- 5 項の絶対値の三角不等式。 -/
theorem e2_abs_sum5 {a b c d e : ℝ} : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_add_le (a + b + c + d) e
  have h2 := abs_add_le (a + b + c) d
  have h3 := abs_add_le (a + b) c
  have h4 := abs_add_le a b
  linarith

/-- 6 項の絶対値の三角不等式。 -/
theorem e2_abs_sum6 {a b c d e f : ℝ} :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add_le (a + b + c + d + e) f
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c) d
  have h4 := abs_add_le (a + b) c
  have h5 := abs_add_le a b
  linarith

/-- 5 項の係数付き和の評価: 各係数が K 以下なら、和は K·(和) 以下。 -/
theorem e2_le_mul_sum5 {K c1 c2 c3 c4 c5 s1 s2 s3 s4 s5 : ℝ}
    (h1 : c1 ≤ K) (h2 : c2 ≤ K) (h3 : c3 ≤ K) (h4 : c4 ≤ K) (h5 : c5 ≤ K)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) (hs4 : 0 ≤ s4) (hs5 : 0 ≤ s5) :
    c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4 + c5 * s5
      ≤ K * (s1 + s2 + s3 + s4 + s5) := by
  have e1 := mul_le_mul_of_nonneg_right h1 hs1
  have e2 := mul_le_mul_of_nonneg_right h2 hs2
  have e3 := mul_le_mul_of_nonneg_right h3 hs3
  have e4 := mul_le_mul_of_nonneg_right h4 hs4
  have e5 := mul_le_mul_of_nonneg_right h5 hs5
  calc c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4 + c5 * s5
      ≤ K * s1 + K * s2 + K * s3 + K * s4 + K * s5 :=
        add_le_add (add_le_add (add_le_add (add_le_add e1 e2) e3) e4) e5
    _ = K * (s1 + s2 + s3 + s4 + s5) := by ring

/-- 合成量 W は非負。 -/
theorem e2VolterraW_nonneg {δ duδ dvδ D : Fin 3 → ℝ → ℝ → ℝ} (u v : ℝ) :
    0 ≤ e2VolterraW δ duδ dvδ D u v := by
  unfold e2VolterraW
  exact Finset.sum_nonneg fun i _ => by positivity

/-- rhsR の Lipschitz 定数 K_R (e2_rhsR_lip の定数)。
    5 変数の係数の和: |ΔOm|、|ΔW|、|Δru|、|Δrv|、|Δr| の係数。 -/
noncomputable def e2KRhsR (M m : ℝ) : ℝ :=
  (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m
    + M * (2 * M * (1 + M ^ 2) / m ^ 3)
    + (M * (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
        + 1 / (2 * m ^ 2)) + M ^ 2 / m ^ 2)
    + M / m + M / m

/-- ruv の差の定数 5·K_R + 1。 -/
noncomputable def e2KRuv (M m : ℝ) : ℝ := 5 * e2KRhsR M m + 1

/-- e2KRuv の非負性。positivity は不透明な e2KRuv を展開できないため補題化する。 -/
theorem e2KRuv_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2KRuv M m := by
  unfold e2KRuv e2KRhsR
  positivity

/-- B4 の行 0 の定数 L0 (r 行の |Du D_r| ≤ L0·W)。 -/
noncomputable def e2LB0 (M m : ℝ) : ℝ := M * (
    (2 * M * (1 + M ^ 2) / m ^ 3
      + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
        + 1 / (2 * m ^ 2)))
    + (2 * (M + M ^ 3) / m ^ 3 + 2 * M * (1 + 3 * M ^ 2) / m ^ 3
      + 6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6)
    + ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)
      + 6 * M ^ 2 * (1 + M ^ 2) / m ^ 4 + M / m ^ 2 + M / m ^ 2
      + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8 + 2 * M ^ 3 / m ^ 4))
    + (1 / m + M / m ^ 2)
    + (1 / m + M / m ^ 2))

/-- B4 の行 1 の定数 L1 (W 行の |Du D_W| ≤ L1·W)。 -/
noncomputable def e2LB1 (M m : ℝ) : ℝ := M * (
    ((1 + 3 * M ^ 2) / (2 * m ^ 2) + M * (M + M ^ 3) / m ^ 4)
    + ((1 + 3 * M ^ 2) / (2 * m ^ 2) + 3 * M ^ 2 / m ^ 2
      + M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4)
    + ((M + M ^ 3) / m ^ 3 + M * (1 + 3 * M ^ 2) / m ^ 3
      + 3 * M ^ 3 * (M + M ^ 3) / m ^ 6))

/-- B4 の行 2 の定数 L2 (Om 行の |Du D_Om| ≤ L2·W)。
    最後の項は ruv 係数の差と行 0 の式の積。 -/
noncomputable def e2LB2 (M m : ℝ) : ℝ := M * (
    ((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2 + M / m ^ 2
      + (2 / m) * e2KRuv M m
      + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
      + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4)
    + (8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
      + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8)
    + ((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
      + (2 * M / m ^ 2) * e2KRuv M m
      + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
      + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5)
    + (1 / m + M / m ^ 2)
    + (1 / m + M / m ^ 2))
    + M * (2 / m + 2 * M / m ^ 2)

/-- B4 の定数 L = L0 + L1 + L2。 -/
noncomputable def e2LB4 (M m : ℝ) : ℝ := e2LB0 M m + e2LB1 M m + e2LB2 M m

/-- B4 の評価に要る長方形上の bound のパッケージ。
    場の値・1 階微分・候補・U 族は M で抑えられ、r・Ω は m で下から
    抑えられる (絶対値で)。 -/
def E2VolterraB4Bounds (F : CFT.Wedge.WedgeFields)
    (U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ) (M m a b : ℝ) : Prop :=
  0 < m ∧ 0 ≤ M ∧
  ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
    |F.r u v| ≤ M ∧ |F.W u v| ≤ M ∧ |F.Om u v| ≤ M ∧
    m ≤ |F.r u v| ∧ m ≤ |F.Om u v| ∧
    |CFT.Wedge.Du F.r u v| ≤ M ∧ |CFT.Wedge.Dv F.r u v| ≤ M ∧
    |CFT.Wedge.Du F.W u v| ≤ M ∧ |CFT.Wedge.Dv F.W u v| ≤ M ∧
    |CFT.Wedge.Du F.Om u v| ≤ M ∧ |CFT.Wedge.Dv F.Om u v| ≤ M ∧
    |CFT.Wedge.Duv F.r u v| ≤ M ∧
    (∀ i, |e2IntCand U i u v| ≤ M) ∧
    m ≤ |e2IntCand U 0 u v| ∧ m ≤ |e2IntCand U 2 u v| ∧
    (∀ i, |U i u v| ≤ M) ∧ (∀ i, |Uu i u v| ≤ M) ∧
    (∀ i, |Uv i u v| ≤ M) ∧ (∀ i, |Uuv i u v| ≤ M) ∧
    (∀ i, |e2IntCandV Uv i u v| ≤ M)

/-- rhsR の分解: rhsR = Om·cR_Om + ru·cR_ru (sympy で照合)。 -/
theorem e2_rhsR_decomp (Om W ru rv r : ℝ) :
    CFT.Wedge.rhsR Om W ru rv r
      = Om * e2CoeffR_Om W r + ru * e2CoeffR_ru rv r := by
  show (1 / 2) * Om * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r - ru * rv / r
    = Om * ((1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r) + ru * (-rv / r)
  ring

/-- cR_Om の上界。 -/
theorem e2_coeffR_Om_abs_le {W r M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hW : |W| ≤ M) (hr : m ≤ |r|) :
    |e2CoeffR_Om W r| ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m := by
  have hq : |(1 - W ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW
  have hs2 : |1 / r ^ 2| ≤ 1 / m ^ 2 := e2_abs_inv_pow_le 2 hm hr
  have hs1 : |1 / r| ≤ 1 / m := by
    simpa only [pow_one] using e2_abs_inv_pow_le 1 hm hr
  have hdiv : ∀ x : ℝ, |x / r| = |x| * |1 / r| := fun x => by
    rw [div_eq_mul_one_div, abs_mul]
  have hX : |(1 - W ^ 2) ^ 2 / r ^ 2 - 1| ≤ (1 + M ^ 2) ^ 2 / m ^ 2 + 1 := by
    calc |(1 - W ^ 2) ^ 2 / r ^ 2 - 1|
        ≤ |(1 - W ^ 2) ^ 2 / r ^ 2| + |(1 : ℝ)| := e2_abs_sub_le
      _ = |(1 - W ^ 2) ^ 2 / r ^ 2| + 1 := by rw [abs_one]
      _ ≤ (1 + M ^ 2) ^ 2 / m ^ 2 + 1 := by
          apply add_le_add_right _ 1
          rw [abs_div]
          exact e2_abs_div_le_of_le (pow_pos hm 2) (by positivity) hq
            (e2_pow_abs_le 2 hm hr)
  show |(1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r|
    ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m
  calc |(1 / 2) * ((1 - W ^ 2) ^ 2 / r ^ 2 - 1) / r|
      = (1 / 2) * |(1 - W ^ 2) ^ 2 / r ^ 2 - 1| * |1 / r| := by
        rw [div_eq_mul_one_div, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2), one_div]
    _ ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) * (1 / m) := by
        apply mul_le_mul _ hs1 (abs_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        exact hX
    _ = (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m := by ring

/-- rhsR の差のリプシッツ評価。分解 rhsR = Om·cR_Om + ru·cR_ru を使う。 -/
theorem e2_rhsR_lip {M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    {Om₁ W₁ ru₁ rv₁ r₁ Om₂ W₂ ru₂ rv₂ r₂ : ℝ}
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M)
    (hru₁ : |ru₁| ≤ M) (hru₂ : |ru₂| ≤ M)
    (hrv₁ : |rv₁| ≤ M) (hrv₂ : |rv₂| ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M) :
    |CFT.Wedge.rhsR Om₁ W₁ ru₁ rv₁ r₁ - CFT.Wedge.rhsR Om₂ W₂ ru₂ rv₂ r₂|
      ≤ e2KRhsR M m * (|Om₁ - Om₂| + |W₁ - W₂| + |ru₁ - ru₂| + |rv₁ - rv₂|
          + |r₁ - r₂|) := by
  have hCOm : |e2CoeffR_Om W₁ r₁|
      ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m :=
    e2_coeffR_Om_abs_le hm hM hW₁ hr₁
  have hΔOm : |e2CoeffR_Om W₁ r₁ - e2CoeffR_Om W₂ r₂|
      ≤ (2 * M * (1 + M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
          + 1 / (2 * m ^ 2)) * |r₁ - r₂| :=
    e2_coeff_R_Om_lip hm hM hr₁ hr₂ hr₁M hr₂M hW₁ hW₂
  have hCru : |e2CoeffR_ru rv₁ r₁| ≤ M / m := by
    have h : e2CoeffR_ru rv₁ r₁ = -(rv₁ / r₁) := by
      show (-rv₁) / r₁ = -(rv₁ / r₁)
      rw [neg_div]
    rw [h, abs_neg, abs_div]
    exact e2_abs_div_le_of_le hm hM hrv₁ hr₁
  have hΔru : |e2CoeffR_ru rv₁ r₁ - e2CoeffR_ru rv₂ r₂|
      ≤ (1 / m) * |rv₁ - rv₂| + (M / m ^ 2) * |r₁ - r₂| :=
    e2_coeff_R_ru_lip hm hM hr₁ hr₂ hr₁M hr₂M hrv₁ hrv₂
  have hA : |Om₁ * e2CoeffR_Om W₁ r₁ - Om₂ * e2CoeffR_Om W₂ r₂|
      ≤ |Om₁ - Om₂| * |e2CoeffR_Om W₁ r₁|
        + |Om₂| * |e2CoeffR_Om W₁ r₁ - e2CoeffR_Om W₂ r₂| :=
    e2_abs_mul_sub_le
  have hB : |ru₁ * e2CoeffR_ru rv₁ r₁ - ru₂ * e2CoeffR_ru rv₂ r₂|
      ≤ |ru₁ - ru₂| * |e2CoeffR_ru rv₁ r₁|
        + |ru₂| * |e2CoeffR_ru rv₁ r₁ - e2CoeffR_ru rv₂ r₂| :=
    e2_abs_mul_sub_le
  have htot : |CFT.Wedge.rhsR Om₁ W₁ ru₁ rv₁ r₁ - CFT.Wedge.rhsR Om₂ W₂ ru₂ rv₂ r₂|
      ≤ ((1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m) * |Om₁ - Om₂|
        + (M * (2 * M * (1 + M ^ 2) / m ^ 3)) * |W₁ - W₂|
        + (M / m) * |ru₁ - ru₂| + (M / m) * |rv₁ - rv₂|
        + (M * (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
            + 1 / (2 * m ^ 2)) + M ^ 2 / m ^ 2) * |r₁ - r₂| := by
    rw [e2_rhsR_decomp, e2_rhsR_decomp]
    calc |Om₁ * e2CoeffR_Om W₁ r₁ + ru₁ * e2CoeffR_ru rv₁ r₁
            - (Om₂ * e2CoeffR_Om W₂ r₂ + ru₂ * e2CoeffR_ru rv₂ r₂)|
        ≤ |Om₁ * e2CoeffR_Om W₁ r₁ - Om₂ * e2CoeffR_Om W₂ r₂|
          + |ru₁ * e2CoeffR_ru rv₁ r₁ - ru₂ * e2CoeffR_ru rv₂ r₂| := by
          have h := abs_add_le (Om₁ * e2CoeffR_Om W₁ r₁ - Om₂ * e2CoeffR_Om W₂ r₂)
            (ru₁ * e2CoeffR_ru rv₁ r₁ - ru₂ * e2CoeffR_ru rv₂ r₂)
          have heq : Om₁ * e2CoeffR_Om W₁ r₁ + ru₁ * e2CoeffR_ru rv₁ r₁
              - (Om₂ * e2CoeffR_Om W₂ r₂ + ru₂ * e2CoeffR_ru rv₂ r₂)
              = (Om₁ * e2CoeffR_Om W₁ r₁ - Om₂ * e2CoeffR_Om W₂ r₂)
                + (ru₁ * e2CoeffR_ru rv₁ r₁ - ru₂ * e2CoeffR_ru rv₂ r₂) := by ring
          rw [heq]
          exact h
      _ ≤ (|Om₁ - Om₂| * |e2CoeffR_Om W₁ r₁|
            + |Om₂| * |e2CoeffR_Om W₁ r₁ - e2CoeffR_Om W₂ r₂|)
          + (|ru₁ - ru₂| * |e2CoeffR_ru rv₁ r₁|
            + |ru₂| * |e2CoeffR_ru rv₁ r₁ - e2CoeffR_ru rv₂ r₂|) :=
          add_le_add hA hB
      _ ≤ (|Om₁ - Om₂| * ((1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m)
            + M * ((2 * M * (1 + M ^ 2) / m ^ 3) * |W₁ - W₂|
              + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
                + 1 / (2 * m ^ 2)) * |r₁ - r₂|))
          + (|ru₁ - ru₂| * (M / m)
            + M * ((1 / m) * |rv₁ - rv₂| + (M / m ^ 2) * |r₁ - r₂|)) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_left hCOm (abs_nonneg _)
            · exact mul_le_mul hOm₂ hΔOm (abs_nonneg _) (by positivity)
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_left hCru (abs_nonneg _)
            · exact mul_le_mul hru₂ hΔru (abs_nonneg _) (by positivity)
      _ = ((1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m) * |Om₁ - Om₂|
          + (M * (2 * M * (1 + M ^ 2) / m ^ 3)) * |W₁ - W₂|
          + (M / m) * |ru₁ - ru₂| + (M / m) * |rv₁ - rv₂|
          + (M * (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
              + 1 / (2 * m ^ 2)) + M ^ 2 / m ^ 2) * |r₁ - r₂| := by ring
  calc |CFT.Wedge.rhsR Om₁ W₁ ru₁ rv₁ r₁ - CFT.Wedge.rhsR Om₂ W₂ ru₂ rv₂ r₂|
      ≤ ((1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m) * |Om₁ - Om₂|
        + (M * (2 * M * (1 + M ^ 2) / m ^ 3)) * |W₁ - W₂|
        + (M / m) * |ru₁ - ru₂| + (M / m) * |rv₁ - rv₂|
        + (M * (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
            + 1 / (2 * m ^ 2)) + M ^ 2 / m ^ 2) * |r₁ - r₂| := htot
    _ ≤ e2KRhsR M m * (|Om₁ - Om₂| + |W₁ - W₂| + |ru₁ - ru₂| + |rv₁ - rv₂|
          + |r₁ - r₂|) := by
        apply e2_le_mul_sum5
        · unfold e2KRhsR
          have h1 : 0 ≤ M * (2 * M * (1 + M ^ 2) / m ^ 3) := by positivity
          have h2 : 0 ≤ M * (M * (1 + M ^ 2) ^ 2 / m ^ 5
              + (1 + M ^ 2) ^ 2 / (2 * m ^ 4) + 1 / (2 * m ^ 2))
              + M ^ 2 / m ^ 2 := by positivity
          have h3 : (0:ℝ) ≤ M / m := by positivity
          linarith
        · unfold e2KRhsR
          have h1 : (0:ℝ) ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m := by positivity
          have h2 : 0 ≤ M * (M * (1 + M ^ 2) ^ 2 / m ^ 5
              + (1 + M ^ 2) ^ 2 / (2 * m ^ 4) + 1 / (2 * m ^ 2))
              + M ^ 2 / m ^ 2 := by positivity
          have h3 : (0:ℝ) ≤ M / m := by positivity
          linarith
        · unfold e2KRhsR
          have h1 : (0:ℝ) ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m := by positivity
          have h2 : 0 ≤ M * (2 * M * (1 + M ^ 2) / m ^ 3) := by positivity
          have h3 : 0 ≤ M * (M * (1 + M ^ 2) ^ 2 / m ^ 5
              + (1 + M ^ 2) ^ 2 / (2 * m ^ 4) + 1 / (2 * m ^ 2))
              + M ^ 2 / m ^ 2 := by positivity
          have h4 : (0:ℝ) ≤ M / m := by positivity
          linarith
        · unfold e2KRhsR
          have h1 : (0:ℝ) ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m := by positivity
          have h2 : 0 ≤ M * (2 * M * (1 + M ^ 2) / m ^ 3) := by positivity
          have h3 : 0 ≤ M * (M * (1 + M ^ 2) ^ 2 / m ^ 5
              + (1 + M ^ 2) ^ 2 / (2 * m ^ 4) + 1 / (2 * m ^ 2))
              + M ^ 2 / m ^ 2 := by positivity
          have h4 : (0:ℝ) ≤ M / m := by positivity
          linarith
        · unfold e2KRhsR
          have h1 : (0:ℝ) ≤ (1 / 2) * ((1 + M ^ 2) ^ 2 / m ^ 2 + 1) / m := by positivity
          have h2 : 0 ≤ M * (2 * M * (1 + M ^ 2) / m ^ 3) := by positivity
          have h3 : 0 ≤ M * (M * (1 + M ^ 2) ^ 2 / m ^ 5
              + (1 + M ^ 2) ^ 2 / (2 * m ^ 4) + 1 / (2 * m ^ 2))
              + M ^ 2 / m ^ 2 := by positivity
          have h4 : (0:ℝ) ≤ M / m := by positivity
          linarith
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact abs_nonneg _

/-- ruv の差の評価: Duv F.r − Uv 0 = (rhsR(F) − rhsR(候補)) − D_r。
    16b-3b-2b で明示的な項として残した ruv 差をここで処理する。 -/
theorem e2_ruv_diff_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |CFT.Wedge.Duv F.r u v - Uv 0 u v|
      ≤ e2KRuv M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hmFr, hmFOm, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm,
    hDuvr, hCand, hmCr, hmCOm, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  set W := e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
    (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) with hWdef
  have hWnn : 0 ≤ W u v := e2VolterraW_nonneg u v
  have hKRnn : 0 ≤ e2KRhsR M m := by
    unfold e2KRhsR
    positivity
  have hCr : |e2IntCand U 0 u v| ≤ M := hCand 0
  have hCW : |e2IntCand U 1 u v| ≤ M := hCand 1
  have hCOm : |e2IntCand U 2 u v| ≤ M := hCand 2
  have hδ0 : |e2VolterraDelta F U 0 u v| ≤ W u v := (e2_volterraW_ge_component 0 u v).1
  have hδ1 : |e2VolterraDelta F U 1 u v| ≤ W u v := (e2_volterraW_ge_component 1 u v).1
  have hδ2 : |e2VolterraDelta F U 2 u v| ≤ W u v := (e2_volterraW_ge_component 2 u v).1
  have hdu0 : |e2VolterraDeltaU F U 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.1
  have hdv0 : |e2VolterraDeltaV F U Uv 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.2.1
  have hD0 : |e2VolterraRes U Uv 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.2.2
  have hd0 : |F.r u v - e2IntCand U 0 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 0 u v = e2IntCand U 0 u v - F.r u v :=
      congrFun (congrFun (e2VolterraDelta_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ0
  have hd1 : |F.W u v - e2IntCand U 1 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 1 u v = e2IntCand U 1 u v - F.W u v :=
      congrFun (congrFun (e2VolterraDelta_one F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ1
  have hd2 : |F.Om u v - e2IntCand U 2 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 2 u v = e2IntCand U 2 u v - F.Om u v :=
      congrFun (congrFun (e2VolterraDelta_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ2
  have hdu0' : |CFT.Wedge.Du F.r u v - U 0 u v| ≤ W u v := by
    have h : e2VolterraDeltaU F U 0 u v = U 0 u v - CFT.Wedge.Du F.r u v :=
      congrFun (congrFun (e2VolterraDeltaU_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hdu0
  have hdv0' : |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v| ≤ W u v := by
    have h : e2VolterraDeltaV F U Uv 0 u v
        = e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v :=
      congrFun (congrFun (e2VolterraDeltaV_zero F U Uv) u) v
    rw [abs_sub_comm, ← h]
    exact hdv0
  have hDuv : CFT.Wedge.Duv F.r u v
      = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v) := (hEv u v).1
  have hRes : e2VolterraRes U Uv 0 u v
      = Uv 0 u v - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v) := by
    have h : e2VolterraRes U Uv 0 u v = e2ResR U Uv u v :=
      congrFun (congrFun (e2VolterraRes_zero U Uv) u) v
    rw [h]
    rfl
  have hident : CFT.Wedge.Duv F.r u v - Uv 0 u v
      = (CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v))
        - e2VolterraRes U Uv 0 u v := by
    rw [hDuv, hRes]
    ring
  have hRhs : |CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
        (CFT.Wedge.Dv F.r u v) (F.r u v)
      - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
      ≤ e2KRhsR M m * (|F.Om u v - e2IntCand U 2 u v|
        + |F.W u v - e2IntCand U 1 u v|
        + |CFT.Wedge.Du F.r u v - U 0 u v|
        + |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v|
        + |F.r u v - e2IntCand U 0 u v|) := by
    apply e2_rhsR_lip hm hM hFOm hCOm hFW hCW hDur (hU 0) hDvr (hCandV 0)
      hmFr hmCr hFr hCr
  calc |CFT.Wedge.Duv F.r u v - Uv 0 u v|
      = |(CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v))
        - e2VolterraRes U Uv 0 u v| := by rw [hident]
    _ ≤ |CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
        + |e2VolterraRes U Uv 0 u v| := e2_abs_sub_le
    _ ≤ e2KRhsR M m * (|F.Om u v - e2IntCand U 2 u v|
          + |F.W u v - e2IntCand U 1 u v|
          + |CFT.Wedge.Du F.r u v - U 0 u v|
          + |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v|
          + |F.r u v - e2IntCand U 0 u v|) + W u v := by
        exact add_le_add hRhs hD0
    _ ≤ e2KRhsR M m * (5 * W u v) + W u v := by
        apply add_le_add _ (le_refl _)
        apply mul_le_mul_of_nonneg_left _ hKRnn
        linarith [hd0, hd1, hd2, hdu0', hdv0']
    _ = e2KRuv M m * W u v := by
        unfold e2KRuv
        ring

/-- 残差 D_r の u 微分の明示式 (16b-2 の係数差の形)。 -/
noncomputable def e2ResRDerivExpr (F : CFT.Wedge.WedgeFields)
    (U Uu Uv : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (e2CoeffR_Om (F.W u v) (F.r u v)
      - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)) * U 2 u v
    + (e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
      - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (e2IntCand U 0 u v)) * U 1 u v
    + (e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
        (CFT.Wedge.Dv F.r u v) (F.r u v)
      - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
        (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)) * U 0 u v
    + (e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
      - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)) * Uu 0 u v
    + (e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
      - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)) * Uv 0 u v

/-- 残差 D_W の u 微分の明示式 (16b-2 の係数差の形)。 -/
noncomputable def e2ResWDerivExpr (F : CFT.Wedge.WedgeFields)
    (U Uu Uv : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (e2CoeffW_Om (F.W u v) (F.r u v)
      - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)) * U 2 u v
    + (e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
      - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (e2IntCand U 0 u v)) * U 1 u v
    + (e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
      - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (e2IntCand U 0 u v)) * U 0 u v

/-- 残差 D_Om の u 微分の明示式 (16b-2 の係数差の形 + 行 0 の式の項)。 -/
noncomputable def e2ResOmDerivExpr (F : CFT.Wedge.WedgeFields)
    (U Uu Uv : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  (e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v) (CFT.Wedge.Dv F.Om u v)
      (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
    - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
      (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)) * U 2 u v
    + (e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
      - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (e2IntCand U 0 u v)) * U 1 u v
    + (e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
      - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
        (e2IntCand U 1 u v)) * U 0 u v
    + (e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
      - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)) * Uu 2 u v
    + (e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
      - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)) * Uv 2 u v
    + (e2CoeffOm_ruv (F.Om u v) (F.r u v)
      - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v))
      * (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
        + e2DiffCoeffB F 0 j u v * Uu j u v
        + e2DiffCoeffC F 0 j u v * Uv j u v))

/-- deriv (D_r の u 切片) = 明示式。 -/
theorem e2_resR_deriv_eq_expr {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) :
    deriv (fun u' => e2ResR U Uv u' v) u = e2ResRDerivExpr F U Uu Uv u v := by
  rw [e2_resR_deriv_u hC2 hSys hu hv hR]
  rfl

/-- deriv (D_W の u 切片) = 明示式。 -/
theorem e2_resW_deriv_eq_expr {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) :
    deriv (fun u' => e2ResW U Uv u' v) u = e2ResWDerivExpr F U Uu Uv u v := by
  rw [e2_resW_deriv_u hC2 hSys hu hv hR]
  rfl

/-- deriv (D_Om の u 切片) = 明示式。 -/
theorem e2_resOm_deriv_eq_expr {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b)
    (hR : e2IntCand U 0 u v ≠ 0) (hOm : e2IntCand U 2 u v ≠ 0) :
    deriv (fun u' => e2ResOm U Uv u' v) u = e2ResOmDerivExpr F U Uu Uv u v := by
  rw [e2_resOm_deriv_u hC2 hSys hu hv hR hOm]
  rfl

/-- 行 0: |Du D_r| ≤ L0·W。 -/
theorem e2_resR_deriv_abs_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2ResRDerivExpr F U Uu Uv u v|
      ≤ e2LB0 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hmFr, hmFOm, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm,
    hDuvr, hCand, hmCr, hmCOm, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  set W := e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
    (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) with hWdef
  have hWnn : 0 ≤ W u v := e2VolterraW_nonneg u v
  have hCr : |e2IntCand U 0 u v| ≤ M := hCand 0
  have hCW : |e2IntCand U 1 u v| ≤ M := hCand 1
  have hCOm : |e2IntCand U 2 u v| ≤ M := hCand 2
  have hδ0 : |e2VolterraDelta F U 0 u v| ≤ W u v := (e2_volterraW_ge_component 0 u v).1
  have hδ1 : |e2VolterraDelta F U 1 u v| ≤ W u v := (e2_volterraW_ge_component 1 u v).1
  have hδ2 : |e2VolterraDelta F U 2 u v| ≤ W u v := (e2_volterraW_ge_component 2 u v).1
  have hdu0 : |e2VolterraDeltaU F U 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.1
  have hdv0 : |e2VolterraDeltaV F U Uv 0 u v| ≤ W u v :=
    (e2_volterraW_ge_component 0 u v).2.2.1
  have hd0 : |F.r u v - e2IntCand U 0 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 0 u v = e2IntCand U 0 u v - F.r u v :=
      congrFun (congrFun (e2VolterraDelta_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ0
  have hd1 : |F.W u v - e2IntCand U 1 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 1 u v = e2IntCand U 1 u v - F.W u v :=
      congrFun (congrFun (e2VolterraDelta_one F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ1
  have hd2 : |F.Om u v - e2IntCand U 2 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 2 u v = e2IntCand U 2 u v - F.Om u v :=
      congrFun (congrFun (e2VolterraDelta_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ2
  have hdu0' : |CFT.Wedge.Du F.r u v - U 0 u v| ≤ W u v := by
    have h : e2VolterraDeltaU F U 0 u v = U 0 u v - CFT.Wedge.Du F.r u v :=
      congrFun (congrFun (e2VolterraDeltaU_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hdu0
  have hdv0' : |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v| ≤ W u v := by
    have h : e2VolterraDeltaV F U Uv 0 u v
        = e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v :=
      congrFun (congrFun (e2VolterraDeltaV_zero F U Uv) u) v
    rw [abs_sub_comm, ← h]
    exact hdv0
  have hOm : |e2CoeffR_Om (F.W u v) (F.r u v)
        - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)|
      ≤ (2 * M * (1 + M ^ 2) / m ^ 3
          + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
            + 1 / (2 * m ^ 2))) * W u v := by
    have h := e2_coeff_R_Om_lip hm hM hmFr hmCr hFr hCr hFW hCW
    calc |e2CoeffR_Om (F.W u v) (F.r u v)
            - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)|
        ≤ (2 * M * (1 + M ^ 2) / m ^ 3) * |F.W u v - e2IntCand U 1 u v|
          + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
            + 1 / (2 * m ^ 2)) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (2 * M * (1 + M ^ 2) / m ^ 3) * W u v
          + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
            + 1 / (2 * m ^ 2)) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (2 * M * (1 + M ^ 2) / m ^ 3
          + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
            + 1 / (2 * m ^ 2))) * W u v := by ring
  have hWc : |e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
        - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (e2IntCand U 0 u v)|
      ≤ (2 * (M + M ^ 3) / m ^ 3 + 2 * M * (1 + 3 * M ^ 2) / m ^ 3
          + 6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * W u v := by
    have h := e2_coeff_R_W_lip hm hM hmFr hmCr hFr hCr hFOm hCOm hFW hCW
    calc |e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)|
        ≤ (2 * (M + M ^ 3) / m ^ 3) * |F.Om u v - e2IntCand U 2 u v|
          + (2 * M * (1 + 3 * M ^ 2) / m ^ 3) * |F.W u v - e2IntCand U 1 u v|
          + (6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6)
            * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (2 * (M + M ^ 3) / m ^ 3) * W u v
          + (2 * M * (1 + 3 * M ^ 2) / m ^ 3) * W u v
          + (6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * W u v := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (2 * (M + M ^ 3) / m ^ 3 + 2 * M * (1 + 3 * M ^ 2) / m ^ 3
          + 6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * W u v := by ring
  have hRr : |e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
        - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
          (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
      ≤ ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)
          + 6 * M ^ 2 * (1 + M ^ 2) / m ^ 4 + M / m ^ 2 + M / m ^ 2
          + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8
            + 2 * M ^ 3 / m ^ 4)) * W u v := by
    have h := e2_coeff_R_r_lip hm hM hmFr hmCr hFr hCr hFOm hCOm hFW hCW
      hDur (hU 0) hDvr (hCandV 0)
    calc |e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
            (CFT.Wedge.Dv F.r u v) (F.r u v)
          - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
            (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
        ≤ ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4))
            * |F.Om u v - e2IntCand U 2 u v|
          + (6 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |F.W u v - e2IntCand U 1 u v|
          + (M / m ^ 2) * |CFT.Wedge.Du F.r u v - U 0 u v|
          + (M / m ^ 2) * |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v|
          + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8
            + 2 * M ^ 3 / m ^ 4) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)) * W u v
          + (6 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v
          + (M / m ^ 2) * W u v + (M / m ^ 2) * W u v
          + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8
            + 2 * M ^ 3 / m ^ 4) * W u v := by
          apply add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hdu0' (by positivity)
          · exact mul_le_mul_of_nonneg_left hdv0' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = ((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)
          + 6 * M ^ 2 * (1 + M ^ 2) / m ^ 4 + M / m ^ 2 + M / m ^ 2
          + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8
            + 2 * M ^ 3 / m ^ 4)) * W u v := by ring
  have hRru : |e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
        - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
      ≤ (1 / m + M / m ^ 2) * W u v := by
    have h := e2_coeff_R_ru_lip hm hM hmFr hmCr hFr hCr hDvr (hCandV 0)
    calc |e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
            - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)|
        ≤ (1 / m) * |CFT.Wedge.Dv F.r u v - e2IntCandV Uv 0 u v|
          + (M / m ^ 2) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (1 / m) * W u v + (M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hdv0' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (1 / m + M / m ^ 2) * W u v := by ring
  have hRrv : |e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
        - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)|
      ≤ (1 / m + M / m ^ 2) * W u v := by
    have h := e2_coeff_R_rv_lip hm hM hmFr hmCr hFr hCr hDur (hU 0)
    calc |e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
            - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)|
        ≤ (1 / m) * |CFT.Wedge.Du F.r u v - U 0 u v|
          + (M / m ^ 2) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (1 / m) * W u v + (M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hdu0' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (1 / m + M / m ^ 2) * W u v := by ring
  unfold e2ResRDerivExpr
  calc |(e2CoeffR_Om (F.W u v) (F.r u v)
          - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)) * U 2 u v
        + (e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
          - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (e2IntCand U 0 u v)) * U 1 u v
        + (e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
            (CFT.Wedge.Dv F.r u v) (F.r u v)
          - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
            (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)) * U 0 u v
        + (e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
          - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)) * Uu 0 u v
        + (e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
          - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)) * Uv 0 u v|
      ≤ |(e2CoeffR_Om (F.W u v) (F.r u v)
            - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)) * U 2 u v|
        + |(e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)) * U 1 u v|
        + |(e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
              (CFT.Wedge.Dv F.r u v) (F.r u v)
            - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
              (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)) * U 0 u v|
        + |(e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
            - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)) * Uu 0 u v|
        + |(e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
            - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)) * Uv 0 u v| :=
        e2_abs_sum5
    _ = |e2CoeffR_Om (F.W u v) (F.r u v)
            - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)| * |U 2 u v|
        + |e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)| * |U 1 u v|
        + |e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
              (CFT.Wedge.Dv F.r u v) (F.r u v)
            - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
              (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)| * |U 0 u v|
        + |e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
            - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)| * |Uu 0 u v|
        + |e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
            - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)| * |Uv 0 u v| := by
        simp only [abs_mul]
    _ ≤ ((2 * M * (1 + M ^ 2) / m ^ 3
            + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
              + 1 / (2 * m ^ 2))) * W u v) * M
        + ((2 * (M + M ^ 3) / m ^ 3 + 2 * M * (1 + 3 * M ^ 2) / m ^ 3
            + 6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * W u v) * M
        + (((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)
            + 6 * M ^ 2 * (1 + M ^ 2) / m ^ 4 + M / m ^ 2 + M / m ^ 2
            + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8
              + 2 * M ^ 3 / m ^ 4)) * W u v) * M
        + ((1 / m + M / m ^ 2) * W u v) * M
        + ((1 / m + M / m ^ 2) * W u v) * M := by
        have b1 : |e2CoeffR_Om (F.W u v) (F.r u v)
              - e2CoeffR_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)| * |U 2 u v|
            ≤ ((2 * M * (1 + M ^ 2) / m ^ 3
              + (M * (1 + M ^ 2) ^ 2 / m ^ 5 + (1 + M ^ 2) ^ 2 / (2 * m ^ 4)
                + 1 / (2 * m ^ 2))) * W u v) * M :=
          mul_le_mul hOm (hU 2) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b2 : |e2CoeffR_W (F.Om u v) (F.W u v) (F.r u v)
              - e2CoeffR_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
                (e2IntCand U 0 u v)| * |U 1 u v|
            ≤ ((2 * (M + M ^ 3) / m ^ 3 + 2 * M * (1 + 3 * M ^ 2) / m ^ 3
              + 6 * M ^ 2 * (M ^ 2 + M ^ 4) / m ^ 6) * W u v) * M :=
          mul_le_mul hWc (hU 1) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b3 : |e2CoeffR_r (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
              (CFT.Wedge.Dv F.r u v) (F.r u v)
            - e2CoeffR_r (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
              (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)| * |U 0 u v|
            ≤ (((1 / 2) * (1 / m ^ 2 + 3 * (1 + M ^ 2) ^ 2 / m ^ 4)
              + 6 * M ^ 2 * (1 + M ^ 2) / m ^ 4 + M / m ^ 2 + M / m ^ 2
              + (M ^ 2 / m ^ 4 + 6 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8
                + 2 * M ^ 3 / m ^ 4)) * W u v) * M :=
          mul_le_mul hRr (hU 0) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b4 : |e2CoeffR_ru (CFT.Wedge.Dv F.r u v) (F.r u v)
              - e2CoeffR_ru (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)| * |Uu 0 u v|
            ≤ ((1 / m + M / m ^ 2) * W u v) * M :=
          mul_le_mul hRru (hUu 0) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b5 : |e2CoeffR_rv (CFT.Wedge.Du F.r u v) (F.r u v)
              - e2CoeffR_rv (U 0 u v) (e2IntCand U 0 u v)| * |Uv 0 u v|
            ≤ ((1 / m + M / m ^ 2) * W u v) * M :=
          mul_le_mul hRrv (hUv 0) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        exact add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5
    _ = e2LB0 M m * W u v := by
        unfold e2LB0
        ring

/-- 行 1: |Du D_W| ≤ L1·W。 -/
theorem e2_resW_deriv_abs_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2ResWDerivExpr F U Uu Uv u v|
      ≤ e2LB1 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hmFr, hmFOm, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm,
    hDuvr, hCand, hmCr, hmCOm, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  set W := e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
    (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) with hWdef
  have hWnn : 0 ≤ W u v := e2VolterraW_nonneg u v
  have hCr : |e2IntCand U 0 u v| ≤ M := hCand 0
  have hCW : |e2IntCand U 1 u v| ≤ M := hCand 1
  have hCOm : |e2IntCand U 2 u v| ≤ M := hCand 2
  have hδ0 : |e2VolterraDelta F U 0 u v| ≤ W u v := (e2_volterraW_ge_component 0 u v).1
  have hδ1 : |e2VolterraDelta F U 1 u v| ≤ W u v := (e2_volterraW_ge_component 1 u v).1
  have hδ2 : |e2VolterraDelta F U 2 u v| ≤ W u v := (e2_volterraW_ge_component 2 u v).1
  have hd0 : |F.r u v - e2IntCand U 0 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 0 u v = e2IntCand U 0 u v - F.r u v :=
      congrFun (congrFun (e2VolterraDelta_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ0
  have hd1 : |F.W u v - e2IntCand U 1 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 1 u v = e2IntCand U 1 u v - F.W u v :=
      congrFun (congrFun (e2VolterraDelta_one F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ1
  have hd2 : |F.Om u v - e2IntCand U 2 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 2 u v = e2IntCand U 2 u v - F.Om u v :=
      congrFun (congrFun (e2VolterraDelta_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ2
  have hWOm : |e2CoeffW_Om (F.W u v) (F.r u v)
        - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)|
      ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2) + M * (M + M ^ 3) / m ^ 4) * W u v := by
    have h := e2_coeff_W_Om_lip hm hM hmFr hmCr hFr hCr hFW hCW
    calc |e2CoeffW_Om (F.W u v) (F.r u v)
            - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)|
        ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |F.W u v - e2IntCand U 1 u v|
          + (M * (M + M ^ 3) / m ^ 4) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * W u v
          + (M * (M + M ^ 3) / m ^ 4) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = ((1 + 3 * M ^ 2) / (2 * m ^ 2) + M * (M + M ^ 3) / m ^ 4) * W u v := by
          ring
  have hWW : |e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
        - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (e2IntCand U 0 u v)|
      ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2) + 3 * M ^ 2 / m ^ 2
          + M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v := by
    have h := e2_coeff_W_W_lip hm hM hmFr hmCr hFr hCr hFOm hCOm hFW hCW
    calc |e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)|
        ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |F.Om u v - e2IntCand U 2 u v|
          + (3 * M ^ 2 / m ^ 2) * |F.W u v - e2IntCand U 1 u v|
          + (M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * W u v
          + (3 * M ^ 2 / m ^ 2) * W u v
          + (M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = ((1 + 3 * M ^ 2) / (2 * m ^ 2) + 3 * M ^ 2 / m ^ 2
          + M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v := by ring
  have hWr : |e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
        - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (e2IntCand U 0 u v)|
      ≤ ((M + M ^ 3) / m ^ 3 + M * (1 + 3 * M ^ 2) / m ^ 3
          + 3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * W u v := by
    have h := e2_coeff_W_r_lip hm hM hmFr hmCr hFr hCr hFOm hCOm hFW hCW
    calc |e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)|
        ≤ ((M + M ^ 3) / m ^ 3) * |F.Om u v - e2IntCand U 2 u v|
          + (M * (1 + 3 * M ^ 2) / m ^ 3) * |F.W u v - e2IntCand U 1 u v|
          + (3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ ((M + M ^ 3) / m ^ 3) * W u v
          + (M * (1 + 3 * M ^ 2) / m ^ 3) * W u v
          + (3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * W u v := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = ((M + M ^ 3) / m ^ 3 + M * (1 + 3 * M ^ 2) / m ^ 3
          + 3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * W u v := by ring
  unfold e2ResWDerivExpr
  calc |(e2CoeffW_Om (F.W u v) (F.r u v)
          - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)) * U 2 u v
        + (e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
          - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (e2IntCand U 0 u v)) * U 1 u v
        + (e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
          - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (e2IntCand U 0 u v)) * U 0 u v|
      ≤ |(e2CoeffW_Om (F.W u v) (F.r u v)
            - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)) * U 2 u v|
        + |(e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)) * U 1 u v|
        + |(e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)) * U 0 u v| := e2_abs_sum3
    _ = |e2CoeffW_Om (F.W u v) (F.r u v)
            - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)| * |U 2 u v|
        + |e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)| * |U 1 u v|
        + |e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)| * |U 0 u v| := by
        simp only [abs_mul]
    _ ≤ (((1 + 3 * M ^ 2) / (2 * m ^ 2) + M * (M + M ^ 3) / m ^ 4) * W u v) * M
        + (((1 + 3 * M ^ 2) / (2 * m ^ 2) + 3 * M ^ 2 / m ^ 2
            + M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v) * M
        + (((M + M ^ 3) / m ^ 3 + M * (1 + 3 * M ^ 2) / m ^ 3
            + 3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * W u v) * M := by
        have b1 : |e2CoeffW_Om (F.W u v) (F.r u v)
              - e2CoeffW_Om (e2IntCand U 1 u v) (e2IntCand U 0 u v)| * |U 2 u v|
            ≤ (((1 + 3 * M ^ 2) / (2 * m ^ 2) + M * (M + M ^ 3) / m ^ 4)
              * W u v) * M :=
          mul_le_mul hWOm (hU 2) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b2 : |e2CoeffW_W (F.Om u v) (F.W u v) (F.r u v)
              - e2CoeffW_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
                (e2IntCand U 0 u v)| * |U 1 u v|
            ≤ (((1 + 3 * M ^ 2) / (2 * m ^ 2) + 3 * M ^ 2 / m ^ 2
              + M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v) * M :=
          mul_le_mul hWW (hU 1) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b3 : |e2CoeffW_r (F.Om u v) (F.W u v) (F.r u v)
              - e2CoeffW_r (e2IntCand U 2 u v) (e2IntCand U 1 u v)
                (e2IntCand U 0 u v)| * |U 0 u v|
            ≤ (((M + M ^ 3) / m ^ 3 + M * (1 + 3 * M ^ 2) / m ^ 3
              + 3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * W u v) * M :=
          mul_le_mul hWr (hU 0) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        exact add_le_add (add_le_add b1 b2) b3
    _ = e2LB1 M m * W u v := by
        unfold e2LB1
        ring

/-- 行 2: |Du D_Om| ≤ L2·W。ruv の差は e2_ruv_diff_le で処理し、
    行 0 の式は hSys により Uuv 0 と同一視して M で抑える。 -/
theorem e2_resOm_deriv_abs_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2ResOmDerivExpr F U Uu Uv u v|
      ≤ e2LB2 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hmFr, hmFOm, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm,
    hDuvr, hCand, hmCr, hmCOm, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  set W := e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
    (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) with hWdef
  have hWnn : 0 ≤ W u v := e2VolterraW_nonneg u v
  have hCr : |e2IntCand U 0 u v| ≤ M := hCand 0
  have hCW : |e2IntCand U 1 u v| ≤ M := hCand 1
  have hCOm : |e2IntCand U 2 u v| ≤ M := hCand 2
  have hδ0 : |e2VolterraDelta F U 0 u v| ≤ W u v := (e2_volterraW_ge_component 0 u v).1
  have hδ1 : |e2VolterraDelta F U 1 u v| ≤ W u v := (e2_volterraW_ge_component 1 u v).1
  have hδ2 : |e2VolterraDelta F U 2 u v| ≤ W u v := (e2_volterraW_ge_component 2 u v).1
  have hdu2 : |e2VolterraDeltaU F U 2 u v| ≤ W u v :=
    (e2_volterraW_ge_component 2 u v).2.1
  have hdv2 : |e2VolterraDeltaV F U Uv 2 u v| ≤ W u v :=
    (e2_volterraW_ge_component 2 u v).2.2.1
  have hd0 : |F.r u v - e2IntCand U 0 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 0 u v = e2IntCand U 0 u v - F.r u v :=
      congrFun (congrFun (e2VolterraDelta_zero F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ0
  have hd1 : |F.W u v - e2IntCand U 1 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 1 u v = e2IntCand U 1 u v - F.W u v :=
      congrFun (congrFun (e2VolterraDelta_one F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ1
  have hd2 : |F.Om u v - e2IntCand U 2 u v| ≤ W u v := by
    have h : e2VolterraDelta F U 2 u v = e2IntCand U 2 u v - F.Om u v :=
      congrFun (congrFun (e2VolterraDelta_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hδ2
  have hdu2' : |CFT.Wedge.Du F.Om u v - U 2 u v| ≤ W u v := by
    have h : e2VolterraDeltaU F U 2 u v = U 2 u v - CFT.Wedge.Du F.Om u v :=
      congrFun (congrFun (e2VolterraDeltaU_two F U) u) v
    rw [abs_sub_comm, ← h]
    exact hdu2
  have hdv2' : |CFT.Wedge.Dv F.Om u v - e2IntCandV Uv 2 u v| ≤ W u v := by
    have h : e2VolterraDeltaV F U Uv 2 u v
        = e2IntCandV Uv 2 u v - CFT.Wedge.Dv F.Om u v :=
      congrFun (congrFun (e2VolterraDeltaV_two F U Uv) u) v
    rw [abs_sub_comm, ← h]
    exact hdv2
  have hRuv : |CFT.Wedge.Duv F.r u v - Uv 0 u v| ≤ e2KRuv M m * W u v :=
    e2_ruv_diff_le ⟨hm, hM, hb⟩ hEv hu hv
  have hrow0 : (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
        + e2DiffCoeffB F 0 j u v * Uu j u v
        + e2DiffCoeffC F 0 j u v * Uv j u v)) = Uuv 0 u v := by
    rw [hSys 0 u hu v hv]
    rfl
  have hrow0abs : |(∑ j, (e2DiffCoeffA F 0 j u v * U j u v
        + e2DiffCoeffB F 0 j u v * Uu j u v
        + e2DiffCoeffC F 0 j u v * Uv j u v))| ≤ M := by
    rw [hrow0]
    exact hUuv 0
  have hOmOm : |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
        - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
          (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)|
      ≤ ((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
          + M / m ^ 2 + (2 / m) * e2KRuv M m
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
          + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v := by
    have h := e2_coeff_Om_Om_lip hm hM hmFOm hmCOm hFOm hCOm hmFr hmCr hFr hCr
      hDuOm (hU 2) hDvOm (hCandV 2) hDuvr (hUv 0) hFW hCW
    calc |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
            (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
            (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)|
        ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4)
            * |F.Om u v - e2IntCand U 2 u v|
          + (M / m ^ 2) * |CFT.Wedge.Du F.Om u v - U 2 u v|
          + (M / m ^ 2) * |CFT.Wedge.Dv F.Om u v - e2IntCandV Uv 2 u v|
          + (2 / m) * |CFT.Wedge.Duv F.r u v - Uv 0 u v|
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
            * |F.r u v - e2IntCand U 0 u v|
          + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4)
            * |F.W u v - e2IntCand U 1 u v| := h
      _ ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) * W u v
          + (M / m ^ 2) * W u v + (M / m ^ 2) * W u v
          + (2 / m) * (e2KRuv M m * W u v)
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * W u v
          + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v := by
          apply add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hdu2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hdv2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hRuv (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = ((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
          + M / m ^ 2 + (2 / m) * e2KRuv M m
          + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
          + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v := by ring
  have hOmW : |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
        - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
          (e2IntCand U 0 u v)|
      ≤ (8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
          + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v := by
    have h := e2_coeff_Om_W_lip hm hM hmFr hmCr hFr hCr hFOm hCOm hFW hCW
    calc |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)|
        ≤ (8 * M * (M + M ^ 3) / m ^ 4) * |F.Om u v - e2IntCand U 2 u v|
          + (4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4)
            * |F.W u v - e2IntCand U 1 u v|
          + (16 * M ^ 5 * (M + M ^ 3) / m ^ 8)
            * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (8 * M * (M + M ^ 3) / m ^ 4) * W u v
          + (4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * W u v
          + (16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
          + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v := by ring
  have hOmr : |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
        - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
          (e2IntCand U 1 u v)|
      ≤ ((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
          + (2 * M / m ^ 2) * e2KRuv M m
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
          + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v := by
    have h := e2_coeff_Om_r_lip hm hM hmFOm hmCOm hFOm hCOm hmFr hmCr hFr hCr
      hDuvr (hUv 0) hFW hCW
    calc |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
              (e2IntCand U 1 u v)|
        ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
            * |F.Om u v - e2IntCand U 2 u v|
          + (2 * M / m ^ 2) * |CFT.Wedge.Duv F.r u v - Uv 0 u v|
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
            * |F.r u v - e2IntCand U 0 u v|
          + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5)
            * |F.W u v - e2IntCand U 1 u v| := h
      _ ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * W u v
          + (2 * M / m ^ 2) * (e2KRuv M m * W u v)
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * W u v
          + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v := by
          apply add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hRuv (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = ((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
          + (2 * M / m ^ 2) * e2KRuv M m
          + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
          + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v := by ring
  have hOmOu : |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
        - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)|
      ≤ (1 / m + M / m ^ 2) * W u v := by
    have h := e2_coeff_Om_Ou_lip hm hM hmFOm hmCOm hFOm hCOm hDvOm (hCandV 2)
    calc |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
            - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)|
        ≤ (1 / m) * |CFT.Wedge.Dv F.Om u v - e2IntCandV Uv 2 u v|
          + (M / m ^ 2) * |F.Om u v - e2IntCand U 2 u v| := h
      _ ≤ (1 / m) * W u v + (M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hdv2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = (1 / m + M / m ^ 2) * W u v := by ring
  have hOmOv : |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
        - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)|
      ≤ (1 / m + M / m ^ 2) * W u v := by
    have h := e2_coeff_Om_Ov_lip hm hM hmFOm hmCOm hFOm hCOm hDuOm (hU 2)
    calc |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
            - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)|
        ≤ (1 / m) * |CFT.Wedge.Du F.Om u v - U 2 u v|
          + (M / m ^ 2) * |F.Om u v - e2IntCand U 2 u v| := h
      _ ≤ (1 / m) * W u v + (M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hdu2' (by positivity)
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = (1 / m + M / m ^ 2) * W u v := by ring
  have hOmruv : |e2CoeffOm_ruv (F.Om u v) (F.r u v)
        - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
      ≤ (2 / m + 2 * M / m ^ 2) * W u v := by
    have h := e2_coeff_Om_ruv_lip hm hM hmFr hmCr hFr hCr hFOm hCOm
    calc |e2CoeffOm_ruv (F.Om u v) (F.r u v)
            - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
        ≤ (2 / m) * |F.Om u v - e2IntCand U 2 u v|
          + (2 * M / m ^ 2) * |F.r u v - e2IntCand U 0 u v| := h
      _ ≤ (2 / m) * W u v + (2 * M / m ^ 2) * W u v := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hd2 (by positivity)
          · exact mul_le_mul_of_nonneg_left hd0 (by positivity)
      _ = (2 / m + 2 * M / m ^ 2) * W u v := by ring
  unfold e2ResOmDerivExpr
  calc |(e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
        - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
          (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)) * U 2 u v
        + (e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
          - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (e2IntCand U 0 u v)) * U 1 u v
        + (e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
            (e2IntCand U 1 u v)) * U 0 u v
        + (e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
          - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)) * Uu 2 u v
        + (e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
          - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)) * Uv 2 u v
        + (e2CoeffOm_ruv (F.Om u v) (F.r u v)
          - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v))
          * (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
            + e2DiffCoeffB F 0 j u v * Uu j u v
            + e2DiffCoeffC F 0 j u v * Uv j u v))|
      ≤ |(e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
            (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
            (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)) * U 2 u v|
        + |(e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)) * U 1 u v|
        + |(e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
              (e2IntCand U 1 u v)) * U 0 u v|
        + |(e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
            - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)) * Uu 2 u v|
        + |(e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
            - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)) * Uv 2 u v|
        + |(e2CoeffOm_ruv (F.Om u v) (F.r u v)
            - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v))
            * (∑ j, (e2DiffCoeffA F 0 j u v * U j u v
              + e2DiffCoeffB F 0 j u v * Uu j u v
              + e2DiffCoeffC F 0 j u v * Uv j u v))| := e2_abs_sum6
    _ = |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
            (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
          - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
            (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)| * |U 2 u v|
        + |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
            - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
              (e2IntCand U 0 u v)| * |U 1 u v|
        + |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
              (e2IntCand U 1 u v)| * |U 0 u v|
        + |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
            - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)| * |Uu 2 u v|
        + |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
            - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)| * |Uv 2 u v|
        + |e2CoeffOm_ruv (F.Om u v) (F.r u v)
            - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
          * |(∑ j, (e2DiffCoeffA F 0 j u v * U j u v
            + e2DiffCoeffB F 0 j u v * Uu j u v
            + e2DiffCoeffC F 0 j u v * Uv j u v))| := by
        simp only [abs_mul]
    _ ≤ (((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
            + M / m ^ 2 + (2 / m) * e2KRuv M m
            + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
            + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v) * M
        + ((8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
            + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v) * M
        + (((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
            + (2 * M / m ^ 2) * e2KRuv M m
            + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
            + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v) * M
        + ((1 / m + M / m ^ 2) * W u v) * M
        + ((1 / m + M / m ^ 2) * W u v) * M
        + ((2 / m + 2 * M / m ^ 2) * W u v) * M := by
        have hK1nn : (0:ℝ) ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
            + M / m ^ 2 + (2 / m) * e2KRuv M m
            + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
            + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4 := by
          have hA : (0:ℝ) ≤ 2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4 := by
            positivity
          have hB : (0:ℝ) ≤ M / m ^ 2 := by positivity
          have hD : (0:ℝ) ≤ (2 / m) * e2KRuv M m :=
            mul_nonneg (by positivity) (e2KRuv_nonneg M m hm hM)
          have hE : (0:ℝ) ≤ 2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8 := by
            positivity
          have hF : (0:ℝ) ≤ 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4 := by positivity
          exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hA hB) hB) hD) hE) hF
        have hK3nn : (0:ℝ) ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
            + (2 * M / m ^ 2) * e2KRuv M m
            + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
            + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5 := by
          have hA : (0:ℝ) ≤ 2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5 := by
            positivity
          have hD : (0:ℝ) ≤ (2 * M / m ^ 2) * e2KRuv M m :=
            mul_nonneg (by positivity) (e2KRuv_nonneg M m hm hM)
          have hE : (0:ℝ) ≤ 4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10 := by
            positivity
          have hF : (0:ℝ) ≤ 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5 := by positivity
          exact add_nonneg (add_nonneg (add_nonneg hA hD) hE) hF
        have b1 : |e2CoeffOm_Om (F.Om u v) (CFT.Wedge.Du F.Om u v)
              (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
            - e2CoeffOm_Om (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
              (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)| * |U 2 u v|
            ≤ (((2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) + M / m ^ 2
              + M / m ^ 2 + (2 / m) * e2KRuv M m
              + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8)
              + 8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * W u v) * M :=
          mul_le_mul hOmOm (hU 2) (abs_nonneg _)
            (mul_nonneg hK1nn hWnn)
        have b2 : |e2CoeffOm_W (F.Om u v) (F.W u v) (F.r u v)
              - e2CoeffOm_W (e2IntCand U 2 u v) (e2IntCand U 1 u v)
                (e2IntCand U 0 u v)| * |U 1 u v|
            ≤ ((8 * M * (M + M ^ 3) / m ^ 4 + 4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4
              + 16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * W u v) * M :=
          mul_le_mul hOmW (hU 1) (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        have b3 : |e2CoeffOm_r (F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
              - e2CoeffOm_r (e2IntCand U 2 u v) (Uv 0 u v) (e2IntCand U 0 u v)
                (e2IntCand U 1 u v)| * |U 0 u v|
            ≤ (((2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5)
              + (2 * M / m ^ 2) * e2KRuv M m
              + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10)
              + 16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * W u v) * M :=
          mul_le_mul hOmr (hU 0) (abs_nonneg _)
            (mul_nonneg hK3nn hWnn)
        have b4 : |e2CoeffOm_Ou (CFT.Wedge.Dv F.Om u v) (F.Om u v)
              - e2CoeffOm_Ou (e2IntCandV Uv 2 u v) (e2IntCand U 2 u v)| * |Uu 2 u v|
            ≤ ((1 / m + M / m ^ 2) * W u v) * M :=
          mul_le_mul hOmOu (hUu 2) (abs_nonneg _)
            (mul_nonneg (add_nonneg (one_div_nonneg.mpr (le_of_lt hm))
              (div_nonneg hM (pow_nonneg (le_of_lt hm) 2))) hWnn)
        have b5 : |e2CoeffOm_Ov (CFT.Wedge.Du F.Om u v) (F.Om u v)
              - e2CoeffOm_Ov (U 2 u v) (e2IntCand U 2 u v)| * |Uv 2 u v|
            ≤ ((1 / m + M / m ^ 2) * W u v) * M :=
          mul_le_mul hOmOv (hUv 2) (abs_nonneg _)
            (mul_nonneg (add_nonneg (one_div_nonneg.mpr (le_of_lt hm))
              (div_nonneg hM (pow_nonneg (le_of_lt hm) 2))) hWnn)
        have b6 : |e2CoeffOm_ruv (F.Om u v) (F.r u v)
              - e2CoeffOm_ruv (e2IntCand U 2 u v) (e2IntCand U 0 u v)|
            * |(∑ j, (e2DiffCoeffA F 0 j u v * U j u v
              + e2DiffCoeffB F 0 j u v * Uu j u v
              + e2DiffCoeffC F 0 j u v * Uv j u v))|
            ≤ ((2 / m + 2 * M / m ^ 2) * W u v) * M :=
          mul_le_mul hOmruv hrow0abs (abs_nonneg _)
            (mul_nonneg (by positivity) hWnn)
        exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6
    _ = e2LB2 M m * W u v := by
        unfold e2LB2
        ring

end CFT.E2
