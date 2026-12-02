import CFT.Junction.E2DiffCoeffLipschitz
import CFT.Junction.E2DiffOmWEquation

/-
  E2-2c-16b-3b-2b: rhsW・rhsOm の係数関数の Lipschitz 評価 (row 1・row 2)。
  (2026-11-23 20:56 の回)

  16b-3b-2 は係数関数 14 個分の Lipschitz 評価で 1 モジュールに収まらないため
  2a (row 0: rhsR の 5 係数、E2DiffCoeffLipschitz) と 2b (row 1・row 2) に分割した。
  このモジュールは 2b: row 1 (rhsW の 3 係数) + row 2 (rhsOm の 6 係数)。

  係数関数は e2_rhsW_partial_* / e2_rhsOm_partial_* の値そのもの
  (同値補題 e2CoeffW_*_eq_partial / e2CoeffOm_*_eq_partial)。
  行 1 の B'・C' はすべて 0 なので、行 1 の係数は A' 1 j の 3 個だけ。
  行 2 の係数は A 2 j (3 個) + B 2 2 + C 2 2 + C 2 0 (ruv 項) の 6 個で、
  2c-8 の e2DiffCoeffA/B/C の行 2 と一致する。

  評価はすべて明示的な和の形 |c₁ - c₂| ≤ K₁|Δ₁| + K₂|Δ₂| + … で与える
  (存在量化の L ではない。16b-3b-3 での組立てで和を取るため)。

  row 2 の注意 (ログの指示どおり): cOm_Om・cOm_r は ruv に依存し、
  その F と候補の差 |ruv₁ - ruv₂| は明示的な項として残す
  (ruv の差は Dv(duδ 0) = Duv δ₀ = D_r + (rhsR(候補) - rhsR(F)) と読むため、
  ここでは W では抑えない。16b-3b-3 で D_r の評価と合わせて処理する)。

  検証: sympy (/tmp/e2_2c16b3b2b_check.py) で全 row-1/row-2 評価を数値照合済み
  (300 試行 × 5 組 (M, m)、最悪比 < 1; cOm_Ou/Ov/ruv は 0.99 とほぼタイト)。
  フロートの桁は証明に使わず、Lean の定理が本体。
  因数分解 (1-3W₁²)-(1-3W₂²) = -3(W₁-W₂)(W₁+W₂) も sympy で照合済み。

  設定: 2 点とも全座標 |·| ≤ M、分母 |r|, |Om| ≥ m (0 < m, 0 ≤ M)。
  各定理の仮定には下限 (m ≤ |rᵢ|, m ≤ |Omᵢ|) と上限 (|rᵢ| ≤ M 等) の両方を含める
  (逆冪の評価は上限も要る)。
-/

namespace CFT.E2

/- ## 追加ツールキット -/

/-- 定数倍 2 の絶対値。 -/
theorem e2_abs_two_mul {x : ℝ} : |(2 : ℝ) * x| = 2 * |x| := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- 定数倍 4 の絶対値。 -/
theorem e2_abs_four_mul {x : ℝ} : |(4 : ℝ) * x| = 4 * |x| := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]

/-- 1 - 3W² の Lipschitz 評価。 -/
theorem e2_lip_one_sub_three_sq {W₁ W₂ M : ℝ} (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |(1 - 3 * W₁ ^ 2) - (1 - 3 * W₂ ^ 2)| ≤ 6 * M * |W₁ - W₂| := by
  have h : (1 - 3 * W₁ ^ 2) - (1 - 3 * W₂ ^ 2)
      = (-3 : ℝ) * (W₁ - W₂) * (W₁ + W₂) := by ring
  rw [h, abs_mul, abs_mul, abs_of_neg (by norm_num : (-3:ℝ) < 0), neg_neg]
  calc 3 * |W₁ - W₂| * |W₁ + W₂| ≤ 3 * |W₁ - W₂| * (|W₁| + |W₂|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ 3 * |W₁ - W₂| * (M + M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hW₁ hW₂
    _ = 6 * M * |W₁ - W₂| := by ring

/-- 1 - 3W² の上界。 -/
theorem e2_abs_one_sub_three_sq_le {W M : ℝ} (hW : |W| ≤ M) :
    |1 - 3 * W ^ 2| ≤ 1 + 3 * M ^ 2 := by
  calc |1 - 3 * W ^ 2| ≤ |1| + |3 * W ^ 2| := e2_abs_sub_le
    _ = 1 + 3 * |W| ^ 2 := by
        rw [abs_one, abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    _ ≤ 1 + 3 * M ^ 2 := by
        apply add_le_add (le_refl _) _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hW 2)
          (by norm_num)

/- ## row 1 の係数関数 (e2_rhsW_partial_* の値) -/

/-- rhsW の Om 偏微分 (e2_rhsW_partial_Om の値)。 -/
noncomputable def e2CoeffW_Om (W r : ℝ) : ℝ := (1 / 2) * W * (1 - W ^ 2) / r ^ 2

/-- rhsW の W 偏微分 (e2_rhsW_partial_W の値)。 -/
noncomputable def e2CoeffW_W (Om W r : ℝ) : ℝ := (1 / 2) * Om * (1 - 3 * W ^ 2) / r ^ 2

/-- rhsW の r 偏微分 (e2_rhsW_partial_r の値)。 -/
noncomputable def e2CoeffW_r (Om W r : ℝ) : ℝ := -Om * W * (1 - W ^ 2) / r ^ 3

theorem e2CoeffW_Om_eq_partial {Om W r : ℝ} :
    e2CoeffW_Om W r = deriv (fun x => CFT.Wedge.rhsW x W r) Om :=
  e2_rhsW_partial_Om.symm

theorem e2CoeffW_W_eq_partial {Om W r : ℝ} :
    e2CoeffW_W Om W r = deriv (fun x => CFT.Wedge.rhsW Om x r) W :=
  e2_rhsW_partial_W.symm

theorem e2CoeffW_r_eq_partial {Om W r : ℝ} (hr : r ≠ 0) :
    e2CoeffW_r Om W r = deriv (fun x => CFT.Wedge.rhsW Om W x) r :=
  (e2_rhsW_partial_r hr).symm

/- ## row 2 の係数関数 (e2_rhsOm_partial_* の値) -/

/-- rhsOm の Om 偏微分 (e2_rhsOm_partial_Om の値)。 -/
noncomputable def e2CoeffOm_Om (Om Ou Ov ruv r W : ℝ) : ℝ :=
  -Ou * Ov / Om ^ 2 - 2 * ruv / r - 2 * Om * (1 - W ^ 2) ^ 2 / r ^ 4

/-- rhsOm の Ou 偏微分 (e2_rhsOm_partial_Ou の値)。 -/
noncomputable def e2CoeffOm_Ou (Ov Om : ℝ) : ℝ := Ov / Om

/-- rhsOm の Ov 偏微分 (e2_rhsOm_partial_Ov の値)。 -/
noncomputable def e2CoeffOm_Ov (Ou Om : ℝ) : ℝ := Ou / Om

/-- rhsOm の ruv 偏微分 (e2_rhsOm_partial_ruv の値)。 -/
noncomputable def e2CoeffOm_ruv (Om r : ℝ) : ℝ := -2 * Om / r

/-- rhsOm の r 偏微分 (e2_rhsOm_partial_r の値)。 -/
noncomputable def e2CoeffOm_r (Om ruv r W : ℝ) : ℝ :=
  2 * Om * ruv / r ^ 2 + 4 * Om ^ 2 * (1 - W ^ 2) ^ 2 / r ^ 5

/-- rhsOm の W 偏微分 (e2_rhsOm_partial_W の値)。 -/
noncomputable def e2CoeffOm_W (Om W r : ℝ) : ℝ := 4 * Om ^ 2 * W * (1 - W ^ 2) / r ^ 4

theorem e2CoeffOm_Om_eq_partial {Om Ou Ov ruv r W : ℝ} (hOm : Om ≠ 0) (hr : r ≠ 0) :
    e2CoeffOm_Om Om Ou Ov ruv r W
      = deriv (fun x => CFT.Wedge.rhsOm x Ou Ov ruv r W) Om :=
  (e2_rhsOm_partial_Om hOm hr).symm

theorem e2CoeffOm_Ou_eq_partial {Om Ou Ov ruv r W : ℝ} :
    e2CoeffOm_Ou Ov Om = deriv (fun x => CFT.Wedge.rhsOm Om x Ov ruv r W) Ou :=
  e2_rhsOm_partial_Ou.symm

theorem e2CoeffOm_Ov_eq_partial {Om Ou Ov ruv r W : ℝ} :
    e2CoeffOm_Ov Ou Om = deriv (fun x => CFT.Wedge.rhsOm Om Ou x ruv r W) Ov :=
  e2_rhsOm_partial_Ov.symm

theorem e2CoeffOm_ruv_eq_partial {Om Ou Ov ruv r W : ℝ} :
    e2CoeffOm_ruv Om r = deriv (fun x => CFT.Wedge.rhsOm Om Ou Ov x r W) ruv :=
  e2_rhsOm_partial_ruv.symm

theorem e2CoeffOm_r_eq_partial {Om Ou Ov ruv r W : ℝ} (hr : r ≠ 0) :
    e2CoeffOm_r Om ruv r W = deriv (fun x => CFT.Wedge.rhsOm Om Ou Ov ruv x W) r :=
  (e2_rhsOm_partial_r hr).symm

theorem e2CoeffOm_W_eq_partial {Om Ou Ov ruv r W : ℝ} :
    e2CoeffOm_W Om W r = deriv (fun x => CFT.Wedge.rhsOm Om Ou Ov ruv r x) W :=
  e2_rhsOm_partial_W.symm

/- ## row 1 の Lipschitz 評価 -/

/-- cW_Om の Lipschitz 評価。 -/
theorem e2_coeff_W_Om_lip {W₁ r₁ W₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffW_Om W₁ r₁ - e2CoeffW_Om W₂ r₂|
      ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
        + (M * (M + M ^ 3) / m ^ 4) * |r₁ - r₂| := by
  have hg : |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| ≤ (1 + 3 * M ^ 2) * |W₁ - W₂| :=
    e2_lip_W_mul_one_sub_sq hM hW₁ hW₂
  have hg₂ : |W₂ * (1 - W₂ ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW₂
  have hs2 : |1 / r₁ ^ 2 - 1 / r₂ ^ 2| ≤ 2 * M / m ^ 4 * |r₁ - r₂| :=
    e2_abs_inv_sq_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs2₁ : |1 / r₁ ^ 2| ≤ 1 / m ^ 2 := e2_abs_inv_pow_le 2 hm hr₁
  have hdef : e2CoeffW_Om W₁ r₁ - e2CoeffW_Om W₂ r₂
      = (1 / 2) * ((W₁ * (1 - W₁ ^ 2)) * (1 / r₁ ^ 2)
        - (W₂ * (1 - W₂ ^ 2)) * (1 / r₂ ^ 2)) := by
    show (1 / 2) * W₁ * (1 - W₁ ^ 2) / r₁ ^ 2 - (1 / 2) * W₂ * (1 - W₂ ^ 2) / r₂ ^ 2
        = (1 / 2) * ((W₁ * (1 - W₁ ^ 2)) * (1 / r₁ ^ 2)
          - (W₂ * (1 - W₂ ^ 2)) * (1 / r₂ ^ 2))
    ring
  rw [hdef]
  calc |(1 / 2) * ((W₁ * (1 - W₁ ^ 2)) * (1 / r₁ ^ 2)
        - (W₂ * (1 - W₂ ^ 2)) * (1 / r₂ ^ 2))|
      = (1 / 2) * |(W₁ * (1 - W₁ ^ 2)) * (1 / r₁ ^ 2)
        - (W₂ * (1 - W₂ ^ 2)) * (1 / r₂ ^ 2)| := e2_abs_half_mul
    _ ≤ (1 / 2) * (|W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| * |1 / r₁ ^ 2|
          + |W₂ * (1 - W₂ ^ 2)| * |1 / r₁ ^ 2 - 1 / r₂ ^ 2|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        exact e2_abs_mul_sub_le
    _ ≤ (1 / 2) * (((1 + 3 * M ^ 2) * |W₁ - W₂|) * (1 / m ^ 2)
          + (M + M ^ 3) * ((2 * M / m ^ 4) * |r₁ - r₂|)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        apply add_le_add
        · exact mul_le_mul hg hs2₁ (abs_nonneg _) (by positivity)
        · exact mul_le_mul hg₂ hs2 (abs_nonneg _) (by positivity)
    _ = ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
        + (M * (M + M ^ 3) / m ^ 4) * |r₁ - r₂| := by ring

/-- cW_W の Lipschitz 評価。 -/
theorem e2_coeff_W_W_lip {Om₁ W₁ r₁ Om₂ W₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffW_W Om₁ W₁ r₁ - e2CoeffW_W Om₂ W₂ r₂|
      ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |Om₁ - Om₂|
        + (3 * M ^ 2 / m ^ 2) * |W₁ - W₂|
        + (M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * |r₁ - r₂| := by
  have hh : |(1 - 3 * W₁ ^ 2) - (1 - 3 * W₂ ^ 2)| ≤ 6 * M * |W₁ - W₂| :=
    e2_lip_one_sub_three_sq hW₁ hW₂
  have hh₁ : |1 - 3 * W₁ ^ 2| ≤ 1 + 3 * M ^ 2 := e2_abs_one_sub_three_sq_le hW₁
  have hA : |Om₁ * (1 - 3 * W₁ ^ 2) - Om₂ * (1 - 3 * W₂ ^ 2)|
      ≤ (1 + 3 * M ^ 2) * |Om₁ - Om₂| + M * (6 * M * |W₁ - W₂|) := by
    calc |Om₁ * (1 - 3 * W₁ ^ 2) - Om₂ * (1 - 3 * W₂ ^ 2)|
        ≤ |Om₁ - Om₂| * |1 - 3 * W₁ ^ 2|
          + |Om₂| * |(1 - 3 * W₁ ^ 2) - (1 - 3 * W₂ ^ 2)| := e2_abs_mul_sub_le
      _ ≤ |Om₁ - Om₂| * (1 + 3 * M ^ 2) + M * (6 * M * |W₁ - W₂|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hh₁ (abs_nonneg _)
          · exact mul_le_mul hOm₂ hh (abs_nonneg _) hM
      _ = (1 + 3 * M ^ 2) * |Om₁ - Om₂| + M * (6 * M * |W₁ - W₂|) := by ring
  have hA₂ : |Om₂ * (1 - 3 * W₂ ^ 2)| ≤ M * (1 + 3 * M ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul hOm₂ (e2_abs_one_sub_three_sq_le hW₂) (abs_nonneg _) hM
  have hs2 : |1 / r₁ ^ 2 - 1 / r₂ ^ 2| ≤ 2 * M / m ^ 4 * |r₁ - r₂| :=
    e2_abs_inv_sq_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs2₁ : |1 / r₁ ^ 2| ≤ 1 / m ^ 2 := e2_abs_inv_pow_le 2 hm hr₁
  have hdef : e2CoeffW_W Om₁ W₁ r₁ - e2CoeffW_W Om₂ W₂ r₂
      = (1 / 2) * ((Om₁ * (1 - 3 * W₁ ^ 2)) * (1 / r₁ ^ 2)
        - (Om₂ * (1 - 3 * W₂ ^ 2)) * (1 / r₂ ^ 2)) := by
    show (1 / 2) * Om₁ * (1 - 3 * W₁ ^ 2) / r₁ ^ 2
        - (1 / 2) * Om₂ * (1 - 3 * W₂ ^ 2) / r₂ ^ 2
        = (1 / 2) * ((Om₁ * (1 - 3 * W₁ ^ 2)) * (1 / r₁ ^ 2)
          - (Om₂ * (1 - 3 * W₂ ^ 2)) * (1 / r₂ ^ 2))
    ring
  rw [hdef]
  calc |(1 / 2) * ((Om₁ * (1 - 3 * W₁ ^ 2)) * (1 / r₁ ^ 2)
        - (Om₂ * (1 - 3 * W₂ ^ 2)) * (1 / r₂ ^ 2))|
      = (1 / 2) * |(Om₁ * (1 - 3 * W₁ ^ 2)) * (1 / r₁ ^ 2)
        - (Om₂ * (1 - 3 * W₂ ^ 2)) * (1 / r₂ ^ 2)| := e2_abs_half_mul
    _ ≤ (1 / 2) * (|Om₁ * (1 - 3 * W₁ ^ 2) - Om₂ * (1 - 3 * W₂ ^ 2)| * |1 / r₁ ^ 2|
          + |Om₂ * (1 - 3 * W₂ ^ 2)| * |1 / r₁ ^ 2 - 1 / r₂ ^ 2|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        exact e2_abs_mul_sub_le
    _ ≤ (1 / 2) * (((1 + 3 * M ^ 2) * |Om₁ - Om₂| + M * (6 * M * |W₁ - W₂|)) * (1 / m ^ 2)
          + (M * (1 + 3 * M ^ 2)) * ((2 * M / m ^ 4) * |r₁ - r₂|)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        apply add_le_add
        · exact mul_le_mul hA hs2₁ (abs_nonneg _) (by positivity)
        · exact mul_le_mul hA₂ hs2 (abs_nonneg _) (by positivity)
    _ = ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |Om₁ - Om₂|
        + (3 * M ^ 2 / m ^ 2) * |W₁ - W₂|
        + (M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * |r₁ - r₂| := by ring

/-- cW_r の Lipschitz 評価。 -/
theorem e2_coeff_W_r_lip {Om₁ W₁ r₁ Om₂ W₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffW_r Om₁ W₁ r₁ - e2CoeffW_r Om₂ W₂ r₂|
      ≤ ((M + M ^ 3) / m ^ 3) * |Om₁ - Om₂|
        + (M * (1 + 3 * M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * |r₁ - r₂| := by
  have hg : |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| ≤ (1 + 3 * M ^ 2) * |W₁ - W₂| :=
    e2_lip_W_mul_one_sub_sq hM hW₁ hW₂
  have hg₁ : |W₁ * (1 - W₁ ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW₁
  have hA : |Om₁ * (W₁ * (1 - W₁ ^ 2)) - Om₂ * (W₂ * (1 - W₂ ^ 2))|
      ≤ (M + M ^ 3) * |Om₁ - Om₂| + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by
    calc |Om₁ * (W₁ * (1 - W₁ ^ 2)) - Om₂ * (W₂ * (1 - W₂ ^ 2))|
        ≤ |Om₁ - Om₂| * |W₁ * (1 - W₁ ^ 2)|
          + |Om₂| * |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| := e2_abs_mul_sub_le
      _ ≤ |Om₁ - Om₂| * (M + M ^ 3) + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hg₁ (abs_nonneg _)
          · exact mul_le_mul hOm₂ hg (abs_nonneg _) hM
      _ = (M + M ^ 3) * |Om₁ - Om₂| + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by ring
  have hA₂ : |Om₂ * (W₂ * (1 - W₂ ^ 2))| ≤ M * (M + M ^ 3) := by
    rw [abs_mul]
    exact mul_le_mul hOm₂ (e2_abs_W_mul_one_sub_sq_le hM hW₂) (abs_nonneg _) hM
  have hs3 : |1 / r₁ ^ 3 - 1 / r₂ ^ 3| ≤ 3 * M ^ 2 / m ^ 6 * |r₁ - r₂| :=
    e2_abs_inv_cube_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs3₁ : |1 / r₁ ^ 3| ≤ 1 / m ^ 3 := e2_abs_inv_pow_le 3 hm hr₁
  have hdef : e2CoeffW_r Om₁ W₁ r₁ - e2CoeffW_r Om₂ W₂ r₂
      = -((Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
        - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3)) := by
    show -Om₁ * W₁ * (1 - W₁ ^ 2) / r₁ ^ 3 - -Om₂ * W₂ * (1 - W₂ ^ 2) / r₂ ^ 3
        = -((Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
          - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3))
    ring
  rw [hdef, abs_neg]
  calc |(Om₁ * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 3)
        - (Om₂ * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 3)|
      ≤ |Om₁ * (W₁ * (1 - W₁ ^ 2)) - Om₂ * (W₂ * (1 - W₂ ^ 2))| * |1 / r₁ ^ 3|
        + |Om₂ * (W₂ * (1 - W₂ ^ 2))| * |1 / r₁ ^ 3 - 1 / r₂ ^ 3| :=
        e2_abs_mul_sub_le
    _ ≤ ((M + M ^ 3) * |Om₁ - Om₂| + M * ((1 + 3 * M ^ 2) * |W₁ - W₂|)) * (1 / m ^ 3)
        + (M * (M + M ^ 3)) * ((3 * M ^ 2 / m ^ 6) * |r₁ - r₂|) := by
        apply add_le_add
        · exact mul_le_mul hA hs3₁ (abs_nonneg _) (by positivity)
        · exact mul_le_mul hA₂ hs3 (abs_nonneg _) (by positivity)
    _ = ((M + M ^ 3) / m ^ 3) * |Om₁ - Om₂|
        + (M * (1 + 3 * M ^ 2) / m ^ 3) * |W₁ - W₂|
        + (3 * M ^ 3 * (M + M ^ 3) / m ^ 6) * |r₁ - r₂| := by ring

/- ## row 2 の Lipschitz 評価 -/

/-- cOm_Ou の Lipschitz 評価。 -/
theorem e2_coeff_Om_Ou_lip {Ov₁ Om₁ Ov₂ Om₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hOm₁ : m ≤ |Om₁|) (hOm₂ : m ≤ |Om₂|) (hOm₁M : |Om₁| ≤ M) (hOm₂M : |Om₂| ≤ M)
    (hOv₁ : |Ov₁| ≤ M) (hOv₂ : |Ov₂| ≤ M) :
    |e2CoeffOm_Ou Ov₁ Om₁ - e2CoeffOm_Ou Ov₂ Om₂|
      ≤ (1 / m) * |Ov₁ - Ov₂| + (M / m ^ 2) * |Om₁ - Om₂| := by
  have hOm₁' : Om₁ ≠ 0 := by
    intro h; rw [h] at hOm₁; simp at hOm₁; linarith
  have hOm₂' : Om₂ ≠ 0 := by
    intro h; rw [h] at hOm₂; simp at hOm₂; linarith
  have hdiv : |Ov₁ / Om₁ - Ov₂ / Om₂|
      ≤ |Ov₁ - Ov₂| / |Om₁| + |Ov₂| * |Om₁ - Om₂| / (|Om₁| * |Om₂|) :=
    e2_abs_div_sub_le hOm₁' hOm₂'
  have hdef : e2CoeffOm_Ou Ov₁ Om₁ - e2CoeffOm_Ou Ov₂ Om₂ = Ov₁ / Om₁ - Ov₂ / Om₂ := rfl
  rw [hdef]
  calc |Ov₁ / Om₁ - Ov₂ / Om₂|
      ≤ |Ov₁ - Ov₂| / |Om₁| + |Ov₂| * |Om₁ - Om₂| / (|Om₁| * |Om₂|) := hdiv
    _ ≤ |Ov₁ - Ov₂| / m + (M * |Om₁ - Om₂|) / (m * m) := by
        apply add_le_add
        · exact e2_abs_div_le_of_le hm (abs_nonneg _) (le_refl _) hOm₁
        · exact e2_abs_mul_div_div_le hm hM (abs_nonneg _) hOv₂ (le_refl _) hOm₁ hOm₂
    _ = (1 / m) * |Ov₁ - Ov₂| + (M / m ^ 2) * |Om₁ - Om₂| := by ring

/-- cOm_Ov の Lipschitz 評価。 -/
theorem e2_coeff_Om_Ov_lip {Ou₁ Om₁ Ou₂ Om₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hOm₁ : m ≤ |Om₁|) (hOm₂ : m ≤ |Om₂|) (hOm₁M : |Om₁| ≤ M) (hOm₂M : |Om₂| ≤ M)
    (hOu₁ : |Ou₁| ≤ M) (hOu₂ : |Ou₂| ≤ M) :
    |e2CoeffOm_Ov Ou₁ Om₁ - e2CoeffOm_Ov Ou₂ Om₂|
      ≤ (1 / m) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Om₁ - Om₂| := by
  have hOm₁' : Om₁ ≠ 0 := by
    intro h; rw [h] at hOm₁; simp at hOm₁; linarith
  have hOm₂' : Om₂ ≠ 0 := by
    intro h; rw [h] at hOm₂; simp at hOm₂; linarith
  have hdiv : |Ou₁ / Om₁ - Ou₂ / Om₂|
      ≤ |Ou₁ - Ou₂| / |Om₁| + |Ou₂| * |Om₁ - Om₂| / (|Om₁| * |Om₂|) :=
    e2_abs_div_sub_le hOm₁' hOm₂'
  have hdef : e2CoeffOm_Ov Ou₁ Om₁ - e2CoeffOm_Ov Ou₂ Om₂ = Ou₁ / Om₁ - Ou₂ / Om₂ := rfl
  rw [hdef]
  calc |Ou₁ / Om₁ - Ou₂ / Om₂|
      ≤ |Ou₁ - Ou₂| / |Om₁| + |Ou₂| * |Om₁ - Om₂| / (|Om₁| * |Om₂|) := hdiv
    _ ≤ |Ou₁ - Ou₂| / m + (M * |Om₁ - Om₂|) / (m * m) := by
        apply add_le_add
        · exact e2_abs_div_le_of_le hm (abs_nonneg _) (le_refl _) hOm₁
        · exact e2_abs_mul_div_div_le hm hM (abs_nonneg _) hOu₂ (le_refl _) hOm₁ hOm₂
    _ = (1 / m) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Om₁ - Om₂| := by ring

/-- cOm_ruv の Lipschitz 評価。 -/
theorem e2_coeff_Om_ruv_lip {Om₁ r₁ Om₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M) :
    |e2CoeffOm_ruv Om₁ r₁ - e2CoeffOm_ruv Om₂ r₂|
      ≤ (2 / m) * |Om₁ - Om₂| + (2 * M / m ^ 2) * |r₁ - r₂| := by
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  have hdef : e2CoeffOm_ruv Om₁ r₁ - e2CoeffOm_ruv Om₂ r₂
      = (-2 : ℝ) * (Om₁ / r₁ - Om₂ / r₂) := by
    show -2 * Om₁ / r₁ - -2 * Om₂ / r₂ = (-2) * (Om₁ / r₁ - Om₂ / r₂)
    ring
  rw [hdef, e2_abs_neg_two_mul]
  have hdiv : |Om₁ / r₁ - Om₂ / r₂|
      ≤ |Om₁ - Om₂| / |r₁| + |Om₂| * |r₁ - r₂| / (|r₁| * |r₂|) :=
    e2_abs_div_sub_le hr₁' hr₂'
  calc 2 * |Om₁ / r₁ - Om₂ / r₂|
      ≤ 2 * (|Om₁ - Om₂| / |r₁| + |Om₂| * |r₁ - r₂| / (|r₁| * |r₂|)) := by
        apply mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 2)
    _ ≤ 2 * (|Om₁ - Om₂| / m + (M * |r₁ - r₂|) / (m * m)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
        apply add_le_add
        · exact e2_abs_div_le_of_le hm (abs_nonneg _) (le_refl _) hr₁
        · exact e2_abs_mul_div_div_le hm hM (abs_nonneg _) hOm₂ (le_refl _) hr₁ hr₂
    _ = (2 / m) * |Om₁ - Om₂| + (2 * M / m ^ 2) * |r₁ - r₂| := by ring

/-- cOm_Om の Lipschitz 評価。ruv の差は明示的な項として残す。 -/
theorem e2_coeff_Om_Om_lip {Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁ Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂ M m : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hOm₁ : m ≤ |Om₁|) (hOm₂ : m ≤ |Om₂|) (hOm₁M : |Om₁| ≤ M) (hOm₂M : |Om₂| ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOu₁ : |Ou₁| ≤ M) (hOu₂ : |Ou₂| ≤ M)
    (hOv₁ : |Ov₁| ≤ M) (hOv₂ : |Ov₂| ≤ M)
    (hruv₁ : |ruv₁| ≤ M) (hruv₂ : |ruv₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffOm_Om Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁ - e2CoeffOm_Om Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂|
      ≤ (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (M / m ^ 2) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Ov₁ - Ov₂|
        + (2 / m) * |ruv₁ - ruv₂|
        + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|
        + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂| := by
  -- T1 := Ou·Ov/Om² の差
  have hP : |Ou₂ * Ov₂ - Ou₁ * Ov₁| ≤ M * |Ou₁ - Ou₂| + M * |Ov₁ - Ov₂| := by
    calc |Ou₂ * Ov₂ - Ou₁ * Ov₁|
        ≤ |Ou₂ - Ou₁| * |Ov₂| + |Ou₁| * |Ov₂ - Ov₁| := e2_abs_mul_sub_le
      _ ≤ |Ou₂ - Ou₁| * M + M * |Ov₂ - Ov₁| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hOv₂ (abs_nonneg _)
          · exact mul_le_mul hOu₁ (le_refl _) (abs_nonneg _) hM
      _ = M * |Ou₁ - Ou₂| + M * |Ov₁ - Ov₂| := by
          rw [abs_sub_comm Ou₂ Ou₁, abs_sub_comm Ov₂ Ov₁]; ring
  have hP₁ : |Ou₁ * Ov₁| ≤ M ^ 2 := by
    rw [abs_mul]
    have h : |Ou₁| * |Ov₁| ≤ M * M := mul_le_mul hOu₁ hOv₁ (abs_nonneg _) hM
    calc |Ou₁| * |Ov₁| ≤ M * M := h
      _ = M ^ 2 := by ring
  have hs2Om : |1 / Om₂ ^ 2 - 1 / Om₁ ^ 2| ≤ 2 * M / m ^ 4 * |Om₁ - Om₂| := by
    have h := e2_abs_inv_sq_sub_le hm hM hOm₂ hOm₁ hOm₂M hOm₁M
    rwa [abs_sub_comm Om₂ Om₁] at h
  have hs2Om₂ : |1 / Om₂ ^ 2| ≤ 1 / m ^ 2 := e2_abs_inv_pow_le 2 hm hOm₂
  have hT1 : |(Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2)|
      ≤ (M / m ^ 2) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Ov₁ - Ov₂|
        + (2 * M ^ 3 / m ^ 4) * |Om₁ - Om₂| := by
    calc |(Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2)|
        ≤ |Ou₂ * Ov₂ - Ou₁ * Ov₁| * |1 / Om₂ ^ 2|
          + |Ou₁ * Ov₁| * |1 / Om₂ ^ 2 - 1 / Om₁ ^ 2| := e2_abs_mul_sub_le
      _ ≤ (M * |Ou₁ - Ou₂| + M * |Ov₁ - Ov₂|) * (1 / m ^ 2)
          + (M ^ 2) * ((2 * M / m ^ 4) * |Om₁ - Om₂|) := by
          apply add_le_add
          · exact mul_le_mul hP hs2Om₂ (abs_nonneg _) (by positivity)
          · exact mul_le_mul hP₁ hs2Om (abs_nonneg _) (by positivity)
      _ = (M / m ^ 2) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Ov₁ - Ov₂|
          + (2 * M ^ 3 / m ^ 4) * |Om₁ - Om₂| := by ring
  -- T2 := 2·ruv/r の差
  have hs1 : |1 / r₂ - 1 / r₁| ≤ 1 / m ^ 2 * |r₁ - r₂| := by
    have h := e2_abs_inv_one_sub_le hm hM hr₂ hr₁ hr₂M hr₁M
    rwa [abs_sub_comm r₂ r₁] at h
  have hs1₂ : |1 / r₂| ≤ 1 / m := by
    simpa only [pow_one] using e2_abs_inv_pow_le 1 hm hr₂
  have hT2 : |(2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁)|
      ≤ (2 / m) * |ruv₁ - ruv₂| + (2 * M / m ^ 2) * |r₁ - r₂| := by
    have h2 : |2 * ruv₂ - 2 * ruv₁| = 2 * |ruv₂ - ruv₁| := by
      rw [← mul_sub, e2_abs_two_mul]
    have h2₁ : |2 * ruv₁| ≤ 2 * M := by
      rw [e2_abs_two_mul]
      exact mul_le_mul_of_nonneg_left hruv₁ (by norm_num)
    calc |(2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁)|
        ≤ |2 * ruv₂ - 2 * ruv₁| * |1 / r₂| + |2 * ruv₁| * |1 / r₂ - 1 / r₁| :=
          e2_abs_mul_sub_le
      _ ≤ (2 * |ruv₂ - ruv₁|) * (1 / m) + (2 * M) * ((1 / m ^ 2) * |r₁ - r₂|) := by
          apply add_le_add
          · rw [h2]
            exact mul_le_mul_of_nonneg_left hs1₂ (by positivity)
          · exact mul_le_mul h2₁ hs1 (abs_nonneg _) (by positivity)
      _ = (2 / m) * |ruv₁ - ruv₂| + (2 * M / m ^ 2) * |r₁ - r₂| := by
          rw [abs_sub_comm ruv₂ ruv₁]; ring
  -- T3 := 2·Om·(1-W²)²/r⁴ の差
  have hq2₁ : |(1 - W₁ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW₁
  have hq2₂ : |(1 - W₂ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW₂
  have hqdiff : |(1 - W₂ ^ 2) ^ 2 - (1 - W₁ ^ 2) ^ 2|
      ≤ 4 * M * (1 + M ^ 2) * |W₁ - W₂| := by
    have h := e2_lip_sq_one_sub_sq hW₂ hW₁
    rwa [abs_sub_comm W₂ W₁] at h
  have hQ : |Om₂ * (1 - W₂ ^ 2) ^ 2 - Om₁ * (1 - W₁ ^ 2) ^ 2|
      ≤ (1 + M ^ 2) ^ 2 * |Om₁ - Om₂| + M * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
    calc |Om₂ * (1 - W₂ ^ 2) ^ 2 - Om₁ * (1 - W₁ ^ 2) ^ 2|
        ≤ |Om₂ - Om₁| * |(1 - W₂ ^ 2) ^ 2|
          + |Om₁| * |(1 - W₂ ^ 2) ^ 2 - (1 - W₁ ^ 2) ^ 2| := e2_abs_mul_sub_le
      _ ≤ |Om₂ - Om₁| * (1 + M ^ 2) ^ 2 + M * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hq2₂ (abs_nonneg _)
          · exact mul_le_mul hOm₁M hqdiff (abs_nonneg _) hM
      _ = (1 + M ^ 2) ^ 2 * |Om₁ - Om₂| + M * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
          rw [abs_sub_comm Om₂ Om₁]; ring
  have hQ₁ : |Om₁ * (1 - W₁ ^ 2) ^ 2| ≤ M * (1 + M ^ 2) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul hOm₁M hq2₁ (abs_nonneg _) hM
  have hs4 : |1 / r₂ ^ 4 - 1 / r₁ ^ 4| ≤ 4 * M ^ 3 / m ^ 8 * |r₁ - r₂| := by
    have h := e2_abs_inv_pow4_sub_le hm hM hr₂ hr₁ hr₂M hr₁M
    rwa [abs_sub_comm r₂ r₁] at h
  have hs4₂ : |1 / r₂ ^ 4| ≤ 1 / m ^ 4 := e2_abs_inv_pow_le 4 hm hr₂
  have hT3 : |(2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
        - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)|
      ≤ (2 * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by
    have h2 : |(2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
          - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)|
        = 2 * |(Om₂ * (1 - W₂ ^ 2) ^ 2) * (1 / r₂ ^ 4)
          - (Om₁ * (1 - W₁ ^ 2) ^ 2) * (1 / r₁ ^ 4)| := by
      rw [show (2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
            - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)
          = (2 : ℝ) * ((Om₂ * (1 - W₂ ^ 2) ^ 2) * (1 / r₂ ^ 4)
            - (Om₁ * (1 - W₁ ^ 2) ^ 2) * (1 / r₁ ^ 4)) by ring, e2_abs_two_mul]
    rw [h2]
    calc 2 * |(Om₂ * (1 - W₂ ^ 2) ^ 2) * (1 / r₂ ^ 4)
          - (Om₁ * (1 - W₁ ^ 2) ^ 2) * (1 / r₁ ^ 4)|
        ≤ 2 * (|Om₂ * (1 - W₂ ^ 2) ^ 2 - Om₁ * (1 - W₁ ^ 2) ^ 2| * |1 / r₂ ^ 4|
          + |Om₁ * (1 - W₁ ^ 2) ^ 2| * |1 / r₂ ^ 4 - 1 / r₁ ^ 4|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          exact e2_abs_mul_sub_le
      _ ≤ 2 * (((1 + M ^ 2) ^ 2 * |Om₁ - Om₂| + M * (4 * M * (1 + M ^ 2) * |W₁ - W₂|))
            * (1 / m ^ 4)
          + (M * (1 + M ^ 2) ^ 2) * ((4 * M ^ 3 / m ^ 8) * |r₁ - r₂|)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          apply add_le_add
          · exact mul_le_mul hQ hs4₂ (abs_nonneg _) (by positivity)
          · exact mul_le_mul hQ₁ hs4 (abs_nonneg _) (by positivity)
      _ = (2 * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
          + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
          + (8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by ring
  -- 三項の組立て
  have hdef : e2CoeffOm_Om Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁ - e2CoeffOm_Om Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂
      = ((Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2))
        + ((2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁))
        + ((2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
          - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)) := by
    show -Ou₁ * Ov₁ / Om₁ ^ 2 - 2 * ruv₁ / r₁ - 2 * Om₁ * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4
        - (-Ou₂ * Ov₂ / Om₂ ^ 2 - 2 * ruv₂ / r₂ - 2 * Om₂ * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)
        = _
    ring
  rw [hdef]
  calc |((Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2))
        + ((2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁))
        + ((2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
          - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4))|
      ≤ |(Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2)|
        + |(2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁)|
        + |(2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
          - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)| := by
        calc |((Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2))
              + ((2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁))
              + ((2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
                - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4))|
            ≤ |((Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2))
              + ((2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁))|
              + |(2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
                - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)| := abs_add_le _ _
          _ ≤ (|(Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2)|
              + |(2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁)|)
              + |(2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
                - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)| :=
              add_le_add (abs_add_le _ _) (le_refl _)
          _ = |(Ou₂ * Ov₂) * (1 / Om₂ ^ 2) - (Ou₁ * Ov₁) * (1 / Om₁ ^ 2)|
              + |(2 * ruv₂) * (1 / r₂) - (2 * ruv₁) * (1 / r₁)|
              + |(2 * (Om₂ * (1 - W₂ ^ 2) ^ 2)) * (1 / r₂ ^ 4)
                - (2 * (Om₁ * (1 - W₁ ^ 2) ^ 2)) * (1 / r₁ ^ 4)| := by ring
    _ ≤ ((M / m ^ 2) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Ov₁ - Ov₂|
          + (2 * M ^ 3 / m ^ 4) * |Om₁ - Om₂|)
        + ((2 / m) * |ruv₁ - ruv₂| + (2 * M / m ^ 2) * |r₁ - r₂|)
        + ((2 * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
          + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
          + (8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = (2 * M ^ 3 / m ^ 4 + 2 * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (M / m ^ 2) * |Ou₁ - Ou₂| + (M / m ^ 2) * |Ov₁ - Ov₂|
        + (2 / m) * |ruv₁ - ruv₂|
        + (2 * M / m ^ 2 + 8 * M ^ 4 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|
        + (8 * M ^ 2 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂| := by ring

/-- cOm_r の Lipschitz 評価。ruv の差は明示的な項として残す。 -/
theorem e2_coeff_Om_r_lip {Om₁ ruv₁ r₁ W₁ Om₂ ruv₂ r₂ W₂ M m : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M)
    (hOm₁ : m ≤ |Om₁|) (hOm₂ : m ≤ |Om₂|) (hOm₁M : |Om₁| ≤ M) (hOm₂M : |Om₂| ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hruv₁ : |ruv₁| ≤ M) (hruv₂ : |ruv₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffOm_r Om₁ ruv₁ r₁ W₁ - e2CoeffOm_r Om₂ ruv₂ r₂ W₂|
      ≤ (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * |Om₁ - Om₂|
        + (2 * M / m ^ 2) * |ruv₁ - ruv₂|
        + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * |r₁ - r₂|
        + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * |W₁ - W₂| := by
  -- S1 := 2·Om·ruv/r² の差
  have hP : |Om₁ * ruv₁ - Om₂ * ruv₂| ≤ M * |Om₁ - Om₂| + M * |ruv₁ - ruv₂| := by
    calc |Om₁ * ruv₁ - Om₂ * ruv₂|
        ≤ |Om₁ - Om₂| * |ruv₁| + |Om₂| * |ruv₁ - ruv₂| := e2_abs_mul_sub_le
      _ ≤ |Om₁ - Om₂| * M + M * |ruv₁ - ruv₂| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hruv₁ (abs_nonneg _)
          · exact mul_le_mul hOm₂M (le_refl _) (abs_nonneg _) hM
      _ = M * |Om₁ - Om₂| + M * |ruv₁ - ruv₂| := by ring
  have hP₂ : |Om₂ * ruv₂| ≤ M ^ 2 := by
    rw [abs_mul]
    have h : |Om₂| * |ruv₂| ≤ M * M := mul_le_mul hOm₂M hruv₂ (abs_nonneg _) hM
    calc |Om₂| * |ruv₂| ≤ M * M := h
      _ = M ^ 2 := by ring
  have hs2 : |1 / r₁ ^ 2 - 1 / r₂ ^ 2| ≤ 2 * M / m ^ 4 * |r₁ - r₂| :=
    e2_abs_inv_sq_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs2₁ : |1 / r₁ ^ 2| ≤ 1 / m ^ 2 := e2_abs_inv_pow_le 2 hm hr₁
  have hS1 : |2 * Om₁ * ruv₁ / r₁ ^ 2 - 2 * Om₂ * ruv₂ / r₂ ^ 2|
      ≤ (2 * M / m ^ 2) * |Om₁ - Om₂| + (2 * M / m ^ 2) * |ruv₁ - ruv₂|
        + (4 * M ^ 3 / m ^ 4) * |r₁ - r₂| := by
    have h2 : 2 * Om₁ * ruv₁ / r₁ ^ 2 - 2 * Om₂ * ruv₂ / r₂ ^ 2
        = (2 : ℝ) * ((Om₁ * ruv₁) * (1 / r₁ ^ 2) - (Om₂ * ruv₂) * (1 / r₂ ^ 2)) := by
      ring
    rw [h2, e2_abs_two_mul]
    calc 2 * |(Om₁ * ruv₁) * (1 / r₁ ^ 2) - (Om₂ * ruv₂) * (1 / r₂ ^ 2)|
        ≤ 2 * (|Om₁ * ruv₁ - Om₂ * ruv₂| * |1 / r₁ ^ 2|
          + |Om₂ * ruv₂| * |1 / r₁ ^ 2 - 1 / r₂ ^ 2|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          exact e2_abs_mul_sub_le
      _ ≤ 2 * ((M * |Om₁ - Om₂| + M * |ruv₁ - ruv₂|) * (1 / m ^ 2)
          + (M ^ 2) * ((2 * M / m ^ 4) * |r₁ - r₂|)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          apply add_le_add
          · exact mul_le_mul hP hs2₁ (abs_nonneg _) (by positivity)
          · exact mul_le_mul hP₂ hs2 (abs_nonneg _) (by positivity)
      _ = (2 * M / m ^ 2) * |Om₁ - Om₂| + (2 * M / m ^ 2) * |ruv₁ - ruv₂|
          + (4 * M ^ 3 / m ^ 4) * |r₁ - r₂| := by ring
  -- S2 := 4·Om²·(1-W²)²/r⁵ の差
  have hsq : |Om₁ ^ 2 - Om₂ ^ 2| ≤ 2 * M * |Om₁ - Om₂| := by
    have hh := e2_abs_pow_sub_le hM hOm₁M hOm₂M 2
    norm_num at hh
    exact hh
  have hq2₁ : |(1 - W₁ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW₁
  have hq2₂ : |(1 - W₂ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 := e2_abs_sq_one_sub_sq_le hW₂
  have hqdiff : |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
      ≤ 4 * M * (1 + M ^ 2) * |W₁ - W₂| := e2_lip_sq_one_sub_sq hW₁ hW₂
  have hOm2sq : |Om₂ ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hOm₂M 2
  have hQ : |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2|
      ≤ 2 * M * (1 + M ^ 2) ^ 2 * |Om₁ - Om₂|
        + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
    calc |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2|
        ≤ |Om₁ ^ 2 - Om₂ ^ 2| * |(1 - W₁ ^ 2) ^ 2|
          + |Om₂ ^ 2| * |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| :=
          e2_abs_mul_sub_le
      _ ≤ (2 * M * |Om₁ - Om₂|) * (1 + M ^ 2) ^ 2
          + (M ^ 2) * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
          apply add_le_add
          · exact mul_le_mul hsq hq2₁ (abs_nonneg _) (by positivity)
          · exact mul_le_mul hOm2sq hqdiff (abs_nonneg _) (by positivity)
      _ = 2 * M * (1 + M ^ 2) ^ 2 * |Om₁ - Om₂|
          + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by ring
  have hQ₂ : |Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| ≤ M ^ 2 * (1 + M ^ 2) ^ 2 := by
    rw [abs_mul]
    exact mul_le_mul hOm2sq hq2₂ (abs_nonneg _) (by positivity)
  have hs5 : |1 / r₁ ^ 5 - 1 / r₂ ^ 5| ≤ 5 * M ^ 4 / m ^ 10 * |r₁ - r₂| :=
    e2_abs_inv_pow5_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs5₁ : |1 / r₁ ^ 5| ≤ 1 / m ^ 5 := e2_abs_inv_pow_le 5 hm hr₁
  have hS2 : |4 * Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 5
        - 4 * Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 5|
      ≤ (8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * |Om₁ - Om₂|
        + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * |W₁ - W₂|
        + (20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * |r₁ - r₂| := by
    have h4 : 4 * Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 5
          - 4 * Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 5
        = (4 : ℝ) * ((Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2) * (1 / r₁ ^ 5)
          - (Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2) * (1 / r₂ ^ 5)) := by ring
    rw [h4, e2_abs_four_mul]
    calc 4 * |(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2) * (1 / r₁ ^ 5)
          - (Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2) * (1 / r₂ ^ 5)|
        ≤ 4 * (|Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| * |1 / r₁ ^ 5|
          + |Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| * |1 / r₁ ^ 5 - 1 / r₂ ^ 5|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
          exact e2_abs_mul_sub_le
      _ ≤ 4 * ((2 * M * (1 + M ^ 2) ^ 2 * |Om₁ - Om₂|
            + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|)) * (1 / m ^ 5)
          + (M ^ 2 * (1 + M ^ 2) ^ 2) * ((5 * M ^ 4 / m ^ 10) * |r₁ - r₂|)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
          apply add_le_add
          · exact mul_le_mul hQ hs5₁ (abs_nonneg _) (by positivity)
          · exact mul_le_mul hQ₂ hs5 (abs_nonneg _) (by positivity)
      _ = (8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * |Om₁ - Om₂|
          + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * |W₁ - W₂|
          + (20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * |r₁ - r₂| := by ring
  -- 二項の組立て
  have hdef : e2CoeffOm_r Om₁ ruv₁ r₁ W₁ - e2CoeffOm_r Om₂ ruv₂ r₂ W₂
      = (2 * Om₁ * ruv₁ / r₁ ^ 2 - 2 * Om₂ * ruv₂ / r₂ ^ 2)
        + (4 * Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 5
          - 4 * Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 5) := by
    show 2 * Om₁ * ruv₁ / r₁ ^ 2 + 4 * Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 5
        - (2 * Om₂ * ruv₂ / r₂ ^ 2 + 4 * Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 5) = _
    ring
  rw [hdef]
  calc |(2 * Om₁ * ruv₁ / r₁ ^ 2 - 2 * Om₂ * ruv₂ / r₂ ^ 2)
        + (4 * Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 5
          - 4 * Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 5)|
      ≤ |2 * Om₁ * ruv₁ / r₁ ^ 2 - 2 * Om₂ * ruv₂ / r₂ ^ 2|
        + |4 * Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 5
          - 4 * Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 5| := abs_add_le _ _
    _ ≤ ((2 * M / m ^ 2) * |Om₁ - Om₂| + (2 * M / m ^ 2) * |ruv₁ - ruv₂|
          + (4 * M ^ 3 / m ^ 4) * |r₁ - r₂|)
        + ((8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * |Om₁ - Om₂|
          + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * |W₁ - W₂|
          + (20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * |r₁ - r₂|) :=
        add_le_add hS1 hS2
    _ = (2 * M / m ^ 2 + 8 * M * (1 + M ^ 2) ^ 2 / m ^ 5) * |Om₁ - Om₂|
        + (2 * M / m ^ 2) * |ruv₁ - ruv₂|
        + (4 * M ^ 3 / m ^ 4 + 20 * M ^ 6 * (1 + M ^ 2) ^ 2 / m ^ 10) * |r₁ - r₂|
        + (16 * M ^ 3 * (1 + M ^ 2) / m ^ 5) * |W₁ - W₂| := by ring

/-- cOm_W の Lipschitz 評価。 -/
theorem e2_coeff_Om_W_lip {Om₁ W₁ r₁ Om₂ W₂ r₂ M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |e2CoeffOm_W Om₁ W₁ r₁ - e2CoeffOm_W Om₂ W₂ r₂|
      ≤ (8 * M * (M + M ^ 3) / m ^ 4) * |Om₁ - Om₂|
        + (4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * |r₁ - r₂| := by
  have hsq : |Om₁ ^ 2 - Om₂ ^ 2| ≤ 2 * M * |Om₁ - Om₂| := by
    have hh := e2_abs_pow_sub_le hM hOm₁ hOm₂ 2
    norm_num at hh
    exact hh
  have hg : |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| ≤ (1 + 3 * M ^ 2) * |W₁ - W₂| :=
    e2_lip_W_mul_one_sub_sq hM hW₁ hW₂
  have hg₁ : |W₁ * (1 - W₁ ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW₁
  have hg₂ : |W₂ * (1 - W₂ ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW₂
  have hOm2sq : |Om₂ ^ 2| ≤ M ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hOm₂ 2
  have hA : |Om₁ ^ 2 * (W₁ * (1 - W₁ ^ 2)) - Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))|
      ≤ (2 * M * (M + M ^ 3)) * |Om₁ - Om₂|
        + (M ^ 2) * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by
    calc |Om₁ ^ 2 * (W₁ * (1 - W₁ ^ 2)) - Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))|
        ≤ |Om₁ ^ 2 - Om₂ ^ 2| * |W₁ * (1 - W₁ ^ 2)|
          + |Om₂ ^ 2| * |W₁ * (1 - W₁ ^ 2) - W₂ * (1 - W₂ ^ 2)| :=
          e2_abs_mul_sub_le
      _ ≤ (2 * M * |Om₁ - Om₂|) * (M + M ^ 3)
          + (M ^ 2) * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by
          apply add_le_add
          · exact mul_le_mul hsq hg₁ (abs_nonneg _) (by positivity)
          · exact mul_le_mul hOm2sq hg (abs_nonneg _) (by positivity)
      _ = (2 * M * (M + M ^ 3)) * |Om₁ - Om₂|
          + (M ^ 2) * ((1 + 3 * M ^ 2) * |W₁ - W₂|) := by ring
  have hA₂ : |Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))| ≤ M ^ 2 * (M + M ^ 3) := by
    rw [abs_mul]
    exact mul_le_mul hOm2sq hg₂ (abs_nonneg _) (by positivity)
  have hs4 : |1 / r₁ ^ 4 - 1 / r₂ ^ 4| ≤ 4 * M ^ 3 / m ^ 8 * |r₁ - r₂| :=
    e2_abs_inv_pow4_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
  have hs4₁ : |1 / r₁ ^ 4| ≤ 1 / m ^ 4 := e2_abs_inv_pow_le 4 hm hr₁
  have hdef : e2CoeffOm_W Om₁ W₁ r₁ - e2CoeffOm_W Om₂ W₂ r₂
      = (4 : ℝ) * ((Om₁ ^ 2 * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 4)
        - (Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 4)) := by
    show 4 * Om₁ ^ 2 * W₁ * (1 - W₁ ^ 2) / r₁ ^ 4
        - 4 * Om₂ ^ 2 * W₂ * (1 - W₂ ^ 2) / r₂ ^ 4
        = (4 : ℝ) * ((Om₁ ^ 2 * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 4)
          - (Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 4))
    ring
  rw [hdef, e2_abs_four_mul]
  calc 4 * |(Om₁ ^ 2 * (W₁ * (1 - W₁ ^ 2))) * (1 / r₁ ^ 4)
        - (Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))) * (1 / r₂ ^ 4)|
      ≤ 4 * (|Om₁ ^ 2 * (W₁ * (1 - W₁ ^ 2)) - Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))| * |1 / r₁ ^ 4|
        + |Om₂ ^ 2 * (W₂ * (1 - W₂ ^ 2))| * |1 / r₁ ^ 4 - 1 / r₂ ^ 4|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
        exact e2_abs_mul_sub_le
    _ ≤ 4 * (((2 * M * (M + M ^ 3)) * |Om₁ - Om₂|
          + (M ^ 2) * ((1 + 3 * M ^ 2) * |W₁ - W₂|)) * (1 / m ^ 4)
        + (M ^ 2 * (M + M ^ 3)) * ((4 * M ^ 3 / m ^ 8) * |r₁ - r₂|)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
        apply add_le_add
        · exact mul_le_mul hA hs4₁ (abs_nonneg _) (by positivity)
        · exact mul_le_mul hA₂ hs4 (abs_nonneg _) (by positivity)
    _ = (8 * M * (M + M ^ 3) / m ^ 4) * |Om₁ - Om₂|
        + (4 * M ^ 2 * (1 + 3 * M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (16 * M ^ 5 * (M + M ^ 3) / m ^ 8) * |r₁ - r₂| := by ring

end CFT.E2
