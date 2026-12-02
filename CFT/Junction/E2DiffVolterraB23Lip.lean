import CFT.Junction.E2DiffVolterraB4Lip
import CFT.Junction.E2DiffVolterraB1

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第3部 (b) の第4段 (E2-2c-16b-3b-4) (2026-11-24 夜間):
  B2・B3 の導出のうち、rhs の差のリプシッツ評価の部分。

  16b-3b-4 [このモジュールと次モジュール]: B2・B3
    (B2) |Duδ_i(u,v)| ≤ ∫₀^v (|D_i(u,s)| + L·W(u,s)) ds
    (B3) |Dvδ_i(u,v)| ≤ ∫₀^u (|D_i(t,v)| + L·W(t,v)) dt
  の導出。核心は Duv δ = D + (rhs(候補) − rhs(F)) と rhs の差の評価。
  このモジュールでは rhsW・rhsOm の差のリプシッツ評価
  (e2_rhsW_lip、e2_rhsOm_lip、定数 e2KRhsW・e2KRhsOm) を示す。
  rhsR は E2DiffVolterraB4Lip の e2_rhsR_lip (定数 e2KRhsR) がすでにある。
  - rhsW = Om·cW_Om (cW_Om = (1/2)W(1−W²)/r²) の分解を使う。
  - rhsOm = Ou·Ov/Om − 2·Om·ruv/r − Om²(1−W²)²/r⁴ の三項への分解を使う。
    ruv の差は e2_ruv_diff_le で W で抑える (16b-3b-3 の成果)。
  - B2・B3 の共通の定数 L23 := 5·K_R + 3·K_W + K_Om·(5 + K_ruv)。
    各行の |rhs(候補) − rhs(F)| ≤ L23·W を示す
    (e2_rhsR_cand_le / e2_rhsW_cand_le / e2_rhsOm_cand_le)。
  - 次モジュール (E2DiffVolterraB23) で、FTC により B2・B3 の積分評価へ
    組み立てる。

  検証: 定数は sympy で数値照合済み (/tmp/e2_2c16b3b4_check.py、
  300 試行 × 5 組 (M, m)、最悪比 rhsW 0.066・rhsOm 0.344・
  (1−W²)² の差 0.903 < 1)。フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 3 項の係数付き和の評価: 各係数が K 以下なら、和は K·(和) 以下。 -/
theorem e2_le_mul_sum3 {K c1 c2 c3 s1 s2 s3 : ℝ}
    (h1 : c1 ≤ K) (h2 : c2 ≤ K) (h3 : c3 ≤ K)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) :
    c1 * s1 + c2 * s2 + c3 * s3 ≤ K * (s1 + s2 + s3) := by
  have e1 := mul_le_mul_of_nonneg_right h1 hs1
  have e2 := mul_le_mul_of_nonneg_right h2 hs2
  have e3 := mul_le_mul_of_nonneg_right h3 hs3
  calc c1 * s1 + c2 * s2 + c3 * s3
      ≤ K * s1 + K * s2 + K * s3 := add_le_add (add_le_add e1 e2) e3
    _ = K * (s1 + s2 + s3) := by ring

/-- 6 項の係数付き和の評価。 -/
theorem e2_le_mul_sum6 {K c1 c2 c3 c4 c5 c6 s1 s2 s3 s4 s5 s6 : ℝ}
    (h1 : c1 ≤ K) (h2 : c2 ≤ K) (h3 : c3 ≤ K)
    (h4 : c4 ≤ K) (h5 : c5 ≤ K) (h6 : c6 ≤ K)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3)
    (hs4 : 0 ≤ s4) (hs5 : 0 ≤ s5) (hs6 : 0 ≤ s6) :
    c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4 + c5 * s5 + c6 * s6
      ≤ K * (s1 + s2 + s3 + s4 + s5 + s6) := by
  have e1 := mul_le_mul_of_nonneg_right h1 hs1
  have e2 := mul_le_mul_of_nonneg_right h2 hs2
  have e3 := mul_le_mul_of_nonneg_right h3 hs3
  have e4 := mul_le_mul_of_nonneg_right h4 hs4
  have e5 := mul_le_mul_of_nonneg_right h5 hs5
  have e6 := mul_le_mul_of_nonneg_right h6 hs6
  calc c1 * s1 + c2 * s2 + c3 * s3 + c4 * s4 + c5 * s5 + c6 * s6
      ≤ K * s1 + K * s2 + K * s3 + K * s4 + K * s5 + K * s6 :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e1 e2) e3) e4) e5) e6
    _ = K * (s1 + s2 + s3 + s4 + s5 + s6) := by ring

/- ## 候補・F の値での rhs の Fin 3 族 -/

/-- 候補の値での rhs の Fin 3 族 (0 = rhsR、1 = rhsW、2 = rhsOm)。 -/
noncomputable def e2RhsCand (U Uv : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
      (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v),
    fun u v => CFT.Wedge.rhsW (e2IntCand U 2 u v) (e2IntCand U 1 u v)
      (e2IntCand U 0 u v),
    fun u v => CFT.Wedge.rhsOm (e2IntCand U 2 u v) (U 2 u v)
      (e2IntCandV Uv 2 u v) (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)]

/-- e2RhsCand の成分 0 の評価。 -/
theorem e2RhsCand_zero (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2RhsCand U Uv 0 = fun u v => CFT.Wedge.rhsR (e2IntCand U 2 u v)
      (e2IntCand U 1 u v) (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v) :=
  Matrix.cons_val_zero _ _

/-- e2RhsCand の成分 1 の評価。 -/
theorem e2RhsCand_one (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2RhsCand U Uv 1 = fun u v => CFT.Wedge.rhsW (e2IntCand U 2 u v)
      (e2IntCand U 1 u v) (e2IntCand U 0 u v) :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- e2RhsCand の成分 2 の評価。 -/
theorem e2RhsCand_two (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2RhsCand U Uv 2 = fun u v => CFT.Wedge.rhsOm (e2IntCand U 2 u v) (U 2 u v)
      (e2IntCandV Uv 2 u v) (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v) :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- F の値での rhs の Fin 3 族 (0 = rhsR、1 = rhsW、2 = rhsOm)。 -/
noncomputable def e2RhsF (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
      (CFT.Wedge.Dv F.r u v) (F.r u v),
    fun u v => CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v),
    fun u v => CFT.Wedge.rhsOm (F.Om u v) (CFT.Wedge.Du F.Om u v)
      (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)]

/-- e2RhsF の成分 0 の評価。 -/
theorem e2RhsF_zero (F : CFT.Wedge.WedgeFields) :
    e2RhsF F 0 = fun u v => CFT.Wedge.rhsR (F.Om u v) (F.W u v)
      (CFT.Wedge.Du F.r u v) (CFT.Wedge.Dv F.r u v) (F.r u v) :=
  Matrix.cons_val_zero _ _

/-- e2RhsF の成分 1 の評価。 -/
theorem e2RhsF_one (F : CFT.Wedge.WedgeFields) :
    e2RhsF F 1 = fun u v => CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v) :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- e2RhsF の成分 2 の評価。 -/
theorem e2RhsF_two (F : CFT.Wedge.WedgeFields) :
    e2RhsF F 2 = fun u v => CFT.Wedge.rhsOm (F.Om u v)
      (CFT.Wedge.Du F.Om u v) (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v)
      (F.r u v) (F.W u v) :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/- ## rhsW の差の評価 -/

/-- cW_Om の上界。 -/
theorem e2CoeffW_Om_abs_le {W r M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hW : |W| ≤ M) (hr : m ≤ |r|) :
    |e2CoeffW_Om W r| ≤ (M + M ^ 3) / (2 * m ^ 2) := by
  have hg : |W * (1 - W ^ 2)| ≤ M + M ^ 3 := e2_abs_W_mul_one_sub_sq_le hM hW
  have hs2 : |1 / r ^ 2| ≤ 1 / m ^ 2 := e2_abs_inv_pow_le 2 hm hr
  have heq : (1 / 2) * W * (1 - W ^ 2) / r ^ 2
      = ((1 / 2) * (W * (1 - W ^ 2))) * (1 / r ^ 2) := by
    rw [div_eq_mul_one_div]; ring
  show |(1 / 2) * W * (1 - W ^ 2) / r ^ 2| ≤ (M + M ^ 3) / (2 * m ^ 2)
  rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  calc (1 / 2) * |W * (1 - W ^ 2)| * |1 / r ^ 2|
      ≤ (1 / 2) * (M + M ^ 3) * (1 / m ^ 2) := by
        apply mul_le_mul _ hs2 (abs_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
        exact hg
    _ = (M + M ^ 3) / (2 * m ^ 2) := by ring

/-- rhsW の分解: rhsW = Om·cW_Om (sympy で照合)。 -/
theorem e2_rhsW_decomp (Om W r : ℝ) :
    CFT.Wedge.rhsW Om W r = Om * e2CoeffW_Om W r := by
  show (1 / 2) * Om * W * (1 - W ^ 2) / r ^ 2
    = Om * ((1 / 2) * W * (1 - W ^ 2) / r ^ 2)
  ring

/-- rhsW の Lipschitz 定数 K_W。 -/
noncomputable def e2KRhsW (M m : ℝ) : ℝ :=
  (M + M ^ 3) / (2 * m ^ 2) + M * (1 + 3 * M ^ 2) / (2 * m ^ 2)
    + M ^ 2 * (M + M ^ 3) / m ^ 4

/-- rhsW の差のリプシッツ評価。分解 rhsW = Om·cW_Om を使う。 -/
theorem e2_rhsW_lip {M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    {Om₁ W₁ r₁ Om₂ W₂ r₂ : ℝ}
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M) :
    |CFT.Wedge.rhsW Om₁ W₁ r₁ - CFT.Wedge.rhsW Om₂ W₂ r₂|
      ≤ e2KRhsW M m * (|Om₁ - Om₂| + |W₁ - W₂| + |r₁ - r₂|) := by
  have hC : |e2CoeffW_Om W₁ r₁| ≤ (M + M ^ 3) / (2 * m ^ 2) :=
    e2CoeffW_Om_abs_le hm hM hW₁ hr₁
  have hΔ : |e2CoeffW_Om W₁ r₁ - e2CoeffW_Om W₂ r₂|
      ≤ ((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
        + (M * (M + M ^ 3) / m ^ 4) * |r₁ - r₂| :=
    e2_coeff_W_Om_lip hm hM hr₁ hr₂ hr₁M hr₂M hW₁ hW₂
  have htot : |CFT.Wedge.rhsW Om₁ W₁ r₁ - CFT.Wedge.rhsW Om₂ W₂ r₂|
      ≤ ((M + M ^ 3) / (2 * m ^ 2)) * |Om₁ - Om₂|
        + (M * (1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
        + (M ^ 2 * (M + M ^ 3) / m ^ 4) * |r₁ - r₂| := by
    rw [e2_rhsW_decomp, e2_rhsW_decomp]
    calc |Om₁ * e2CoeffW_Om W₁ r₁ - Om₂ * e2CoeffW_Om W₂ r₂|
        ≤ |Om₁ - Om₂| * |e2CoeffW_Om W₁ r₁|
          + |Om₂| * |e2CoeffW_Om W₁ r₁ - e2CoeffW_Om W₂ r₂| :=
          e2_abs_mul_sub_le
      _ ≤ |Om₁ - Om₂| * ((M + M ^ 3) / (2 * m ^ 2))
          + M * (((1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
            + (M * (M + M ^ 3) / m ^ 4) * |r₁ - r₂|) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
          · exact mul_le_mul hOm₂ hΔ (abs_nonneg _) hM
      _ = ((M + M ^ 3) / (2 * m ^ 2)) * |Om₁ - Om₂|
          + (M * (1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
          + (M ^ 2 * (M + M ^ 3) / m ^ 4) * |r₁ - r₂| := by ring
  calc |CFT.Wedge.rhsW Om₁ W₁ r₁ - CFT.Wedge.rhsW Om₂ W₂ r₂|
      ≤ ((M + M ^ 3) / (2 * m ^ 2)) * |Om₁ - Om₂|
        + (M * (1 + 3 * M ^ 2) / (2 * m ^ 2)) * |W₁ - W₂|
        + (M ^ 2 * (M + M ^ 3) / m ^ 4) * |r₁ - r₂| := htot
    _ ≤ e2KRhsW M m * (|Om₁ - Om₂| + |W₁ - W₂| + |r₁ - r₂|) := by
        apply e2_le_mul_sum3
        · unfold e2KRhsW
          have h1 : (0:ℝ) ≤ M * (1 + 3 * M ^ 2) / (2 * m ^ 2) := by positivity
          have h2 : (0:ℝ) ≤ M ^ 2 * (M + M ^ 3) / m ^ 4 := by positivity
          linarith
        · unfold e2KRhsW
          have h1 : (0:ℝ) ≤ (M + M ^ 3) / (2 * m ^ 2) := by positivity
          have h2 : (0:ℝ) ≤ M ^ 2 * (M + M ^ 3) / m ^ 4 := by positivity
          linarith
        · unfold e2KRhsW
          have h1 : (0:ℝ) ≤ (M + M ^ 3) / (2 * m ^ 2) := by positivity
          have h2 : (0:ℝ) ≤ M * (1 + 3 * M ^ 2) / (2 * m ^ 2) := by positivity
          linarith
        · exact abs_nonneg _
        · exact abs_nonneg _
        · exact abs_nonneg _

/- ## rhsOm の差の評価 -/

/-- rhsOm の Lipschitz 定数 K_Om (6 変数の係数の和)。 -/
noncomputable def e2KRhsOm (M m : ℝ) : ℝ :=
  (M ^ 2 / m ^ 2 + 2 * M / m + 2 * M * (1 + M ^ 2) ^ 2 / m ^ 4)
    + (M / m) + (M / m) + (2 * M / m)
    + (2 * M ^ 2 / m ^ 2 + 4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8)
    + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4)

set_option maxHeartbeats 800000 in
/-- rhsOm の差のリプシッツ評価。三項 A + B + C への分解を使う。 -/
theorem e2_rhsOm_lip {M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    {Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁ Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂ : ℝ}
    (hOm₁ : |Om₁| ≤ M) (hOm₂ : |Om₂| ≤ M)
    (hOu₁ : |Ou₁| ≤ M) (hOu₂ : |Ou₂| ≤ M)
    (hOv₁ : |Ov₁| ≤ M) (hOv₂ : |Ov₂| ≤ M)
    (hruv₁ : |ruv₁| ≤ M) (hruv₂ : |ruv₂| ≤ M)
    (hr₁ : m ≤ |r₁|) (hr₂ : m ≤ |r₂|) (hr₁M : |r₁| ≤ M) (hr₂M : |r₂| ≤ M)
    (hOm₁0 : m ≤ |Om₁|) (hOm₂0 : m ≤ |Om₂|)
    (hW₁ : |W₁| ≤ M) (hW₂ : |W₂| ≤ M) :
    |CFT.Wedge.rhsOm Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁
      - CFT.Wedge.rhsOm Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂|
      ≤ e2KRhsOm M m * (|Om₁ - Om₂| + |Ou₁ - Ou₂| + |Ov₁ - Ov₂|
          + |ruv₁ - ruv₂| + |r₁ - r₂| + |W₁ - W₂|) := by
  have hOm₁' : Om₁ ≠ 0 := by
    intro h; rw [h] at hOm₁0; simp at hOm₁0; linarith
  have hOm₂' : Om₂ ≠ 0 := by
    intro h; rw [h] at hOm₂0; simp at hOm₂0; linarith
  have hr₁' : r₁ ≠ 0 := by
    intro h; rw [h] at hr₁; simp at hr₁; linarith
  have hr₂' : r₂ ≠ 0 := by
    intro h; rw [h] at hr₂; simp at hr₂; linarith
  -- A 項: Ou·Ov/Om の差
  have hA : |Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂|
      ≤ (M / m) * |Ou₁ - Ou₂| + (M / m) * |Ov₁ - Ov₂|
        + (M ^ 2 / m ^ 2) * |Om₁ - Om₂| := by
    have hP : |Ou₁ * Ov₁ - Ou₂ * Ov₂| ≤ M * |Ou₁ - Ou₂| + M * |Ov₁ - Ov₂| := by
      calc |Ou₁ * Ov₁ - Ou₂ * Ov₂|
          ≤ |Ou₁ - Ou₂| * |Ov₁| + |Ou₂| * |Ov₁ - Ov₂| := e2_abs_mul_sub_le
        _ ≤ |Ou₁ - Ou₂| * M + M * |Ov₁ - Ov₂| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hOv₁ (abs_nonneg _)
            · exact mul_le_mul hOu₂ (le_refl _) (abs_nonneg _) hM
        _ = M * |Ou₁ - Ou₂| + M * |Ov₁ - Ov₂| := by ring
    have hQ : |Ou₂ * Ov₂| ≤ M ^ 2 := by
      rw [abs_mul]
      have h : |Ou₂| * |Ov₂| ≤ M * M := mul_le_mul hOu₂ hOv₂ (abs_nonneg _) hM
      calc |Ou₂| * |Ov₂| ≤ M * M := h
        _ = M ^ 2 := by ring
    have hdiv : |Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂|
        ≤ |Ou₁ * Ov₁ - Ou₂ * Ov₂| / |Om₁|
          + |Ou₂ * Ov₂| * |Om₁ - Om₂| / (|Om₁| * |Om₂|) :=
      e2_abs_div_sub_le hOm₁' hOm₂'
    calc |Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂|
        ≤ |Ou₁ * Ov₁ - Ou₂ * Ov₂| / |Om₁|
          + |Ou₂ * Ov₂| * |Om₁ - Om₂| / (|Om₁| * |Om₂|) := hdiv
      _ ≤ (M * |Ou₁ - Ou₂| + M * |Ov₁ - Ov₂|) / m
          + (M ^ 2 * |Om₁ - Om₂|) / (m * m) := by
          apply add_le_add
          · exact e2_abs_div_le_of_le hm
              (add_nonneg (mul_nonneg hM (abs_nonneg _)) (mul_nonneg hM (abs_nonneg _)))
              hP hOm₁0
          · exact e2_abs_mul_div_div_le hm (by positivity) (abs_nonneg _) hQ
              (le_refl _) hOm₁0 hOm₂0
      _ = (M / m) * |Ou₁ - Ou₂| + (M / m) * |Ov₁ - Ov₂|
          + (M ^ 2 / m ^ 2) * |Om₁ - Om₂| := by ring
  -- B 項: −2·Om·ruv/r の差
  have hB : |(-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂|
      ≤ (2 * M / m) * |Om₁ - Om₂| + (2 * M / m) * |ruv₁ - ruv₂|
        + (2 * M ^ 2 / m ^ 2) * |r₁ - r₂| := by
    have hP : |Om₁ * ruv₁ - Om₂ * ruv₂| ≤ M * |Om₁ - Om₂| + M * |ruv₁ - ruv₂| := by
      calc |Om₁ * ruv₁ - Om₂ * ruv₂|
          ≤ |Om₁ - Om₂| * |ruv₁| + |Om₂| * |ruv₁ - ruv₂| := e2_abs_mul_sub_le
        _ ≤ |Om₁ - Om₂| * M + M * |ruv₁ - ruv₂| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hruv₁ (abs_nonneg _)
            · exact mul_le_mul hOm₂ (le_refl _) (abs_nonneg _) hM
        _ = M * |Om₁ - Om₂| + M * |ruv₁ - ruv₂| := by ring
    have hQ : |Om₂ * ruv₂| ≤ M ^ 2 := by
      rw [abs_mul]
      have h : |Om₂| * |ruv₂| ≤ M * M := mul_le_mul hOm₂ hruv₂ (abs_nonneg _) hM
      calc |Om₂| * |ruv₂| ≤ M * M := h
        _ = M ^ 2 := by ring
    have hdiv : |Om₁ * ruv₁ / r₁ - Om₂ * ruv₂ / r₂|
        ≤ |Om₁ * ruv₁ - Om₂ * ruv₂| / |r₁|
          + |Om₂ * ruv₂| * |r₁ - r₂| / (|r₁| * |r₂|) :=
      e2_abs_div_sub_le hr₁' hr₂'
    have h2 : |(-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂|
        = 2 * |Om₁ * ruv₁ / r₁ - Om₂ * ruv₂ / r₂| := by
      have he : (-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂
          = (-2) * (Om₁ * ruv₁ / r₁ - Om₂ * ruv₂ / r₂) := by ring
      rw [he, e2_abs_neg_two_mul]
    rw [h2]
    calc 2 * |Om₁ * ruv₁ / r₁ - Om₂ * ruv₂ / r₂|
        ≤ 2 * (|Om₁ * ruv₁ - Om₂ * ruv₂| / |r₁|
            + |Om₂ * ruv₂| * |r₁ - r₂| / (|r₁| * |r₂|)) := by
          apply mul_le_mul_of_nonneg_left hdiv (by norm_num : (0:ℝ) ≤ 2)
      _ ≤ 2 * ((M * |Om₁ - Om₂| + M * |ruv₁ - ruv₂|) / m
            + (M ^ 2 * |r₁ - r₂|) / (m * m)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
          apply add_le_add
          · exact e2_abs_div_le_of_le hm
              (add_nonneg (mul_nonneg hM (abs_nonneg _)) (mul_nonneg hM (abs_nonneg _)))
              hP hr₁
          · exact e2_abs_mul_div_div_le hm (by positivity) (abs_nonneg _) hQ
              (le_refl _) hr₁ hr₂
      _ = (2 * M / m) * |Om₁ - Om₂| + (2 * M / m) * |ruv₁ - ruv₂|
          + (2 * M ^ 2 / m ^ 2) * |r₁ - r₂| := by ring
  -- C 項: −Om²(1−W²)²/r⁴ の差
  have hC : |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4
        - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4|
      ≤ (2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by
    have hX : |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2|
        ≤ 2 * M * (1 + M ^ 2) ^ 2 * |Om₁ - Om₂|
          + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
      have hOm2 : |Om₁ ^ 2 - Om₂ ^ 2| ≤ 2 * M * |Om₁ - Om₂| := by
        have h := e2_abs_pow_sub_le hM hOm₁ hOm₂ 2
        norm_num at h
        exact h
      have hsq1 : |(1 - W₁ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 :=
        e2_abs_sq_one_sub_sq_le hW₁
      have hOm2sq : |Om₂ ^ 2| ≤ M ^ 2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hOm₂ 2
      have hWdiff : |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2|
          ≤ 4 * M * (1 + M ^ 2) * |W₁ - W₂| := e2_lip_sq_one_sub_sq hW₁ hW₂
      calc |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2|
          ≤ |Om₁ ^ 2 - Om₂ ^ 2| * |(1 - W₁ ^ 2) ^ 2|
            + |Om₂ ^ 2| * |(1 - W₁ ^ 2) ^ 2 - (1 - W₂ ^ 2) ^ 2| :=
            e2_abs_mul_sub_le
        _ ≤ (2 * M * |Om₁ - Om₂|) * (1 + M ^ 2) ^ 2
            + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by
            apply add_le_add
            · exact mul_le_mul hOm2 hsq1 (abs_nonneg _) (by positivity)
            · exact mul_le_mul hOm2sq hWdiff (abs_nonneg _) (by positivity)
        _ = 2 * M * (1 + M ^ 2) ^ 2 * |Om₁ - Om₂|
            + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|) := by ring
    have hY1 : |1 / r₁ ^ 4| ≤ 1 / m ^ 4 := e2_abs_inv_pow_le 4 hm hr₁
    have hX2 : |Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| ≤ M ^ 2 * (1 + M ^ 2) ^ 2 := by
      rw [abs_mul]
      have h1 : |Om₂ ^ 2| ≤ M ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hOm₂ 2
      have h2 : |(1 - W₂ ^ 2) ^ 2| ≤ (1 + M ^ 2) ^ 2 :=
        e2_abs_sq_one_sub_sq_le hW₂
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hY : |1 / r₁ ^ 4 - 1 / r₂ ^ 4| ≤ 4 * M ^ 3 / m ^ 8 * |r₁ - r₂| :=
      e2_abs_inv_pow4_sub_le hm hM hr₁ hr₂ hr₁M hr₂M
    have hXY : |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4
          - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4|
        ≤ |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| * |1 / r₁ ^ 4|
          + |Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| * |1 / r₁ ^ 4 - 1 / r₂ ^ 4| := by
      have h := e2_abs_mul_sub_le (a := Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2) (b := 1 / r₁ ^ 4)
        (c := Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2) (d := 1 / r₂ ^ 4)
      have e1 : Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 * (1 / r₁ ^ 4)
          = Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 := by ring
      have e2 : Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 * (1 / r₂ ^ 4)
          = Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4 := by ring
      rwa [e1, e2] at h
    calc |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4
          - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4|
        ≤ |Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| * |1 / r₁ ^ 4|
          + |Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2| * |1 / r₁ ^ 4 - 1 / r₂ ^ 4| := hXY
      _ ≤ (2 * M * (1 + M ^ 2) ^ 2 * |Om₁ - Om₂|
            + M ^ 2 * (4 * M * (1 + M ^ 2) * |W₁ - W₂|)) * (1 / m ^ 4)
          + (M ^ 2 * (1 + M ^ 2) ^ 2) * (4 * M ^ 3 / m ^ 8 * |r₁ - r₂|) := by
          apply add_le_add
          · exact mul_le_mul hX hY1 (abs_nonneg _) (by positivity)
          · exact mul_le_mul hX2 hY (abs_nonneg _) (by positivity)
      _ = (2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
          + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
          + (4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by ring
  -- 三項の組立て
  have hC' : |-(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
        - -(Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)|
      ≤ (2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
        + (4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂| := by
    have e : -(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
          - -(Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)
        = Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4
          - Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4 := by ring
    rw [e, abs_sub_comm]
    exact hC
  have hdecomp : CFT.Wedge.rhsOm Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁
        - CFT.Wedge.rhsOm Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂
      = (Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂)
        + ((-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂)
        + (-(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
          - -(Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)) := by
    show Ou₁ * Ov₁ / Om₁ - 2 * Om₁ * ruv₁ / r₁ - Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4
        - (Ou₂ * Ov₂ / Om₂ - 2 * Om₂ * ruv₂ / r₂ - Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)
      = _
    ring
  have htot : |CFT.Wedge.rhsOm Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁
        - CFT.Wedge.rhsOm Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂|
      ≤ (M ^ 2 / m ^ 2 + 2 * M / m + 2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (M / m) * |Ou₁ - Ou₂| + (M / m) * |Ov₁ - Ov₂|
        + (2 * M / m) * |ruv₁ - ruv₂|
        + (2 * M ^ 2 / m ^ 2 + 4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|
        + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂| := by
    rw [hdecomp]
    calc |(Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂)
            + ((-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂)
            + (-(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
              - -(Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4))|
        ≤ |(Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂)
            + ((-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂)|
          + |-(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
            - -(Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)| :=
          abs_add_le _ _
      _ ≤ (|(Ou₁ * Ov₁ / Om₁ - Ou₂ * Ov₂ / Om₂)|
            + |(-2 : ℝ) * Om₁ * ruv₁ / r₁ - (-2 : ℝ) * Om₂ * ruv₂ / r₂|)
          + |-(Om₁ ^ 2 * (1 - W₁ ^ 2) ^ 2 / r₁ ^ 4)
            - -(Om₂ ^ 2 * (1 - W₂ ^ 2) ^ 2 / r₂ ^ 4)| :=
          add_le_add_right (abs_add_le _ _) _
      _ ≤ ((M / m) * |Ou₁ - Ou₂| + (M / m) * |Ov₁ - Ov₂|
            + (M ^ 2 / m ^ 2) * |Om₁ - Om₂|)
          + ((2 * M / m) * |Om₁ - Om₂| + (2 * M / m) * |ruv₁ - ruv₂|
            + (2 * M ^ 2 / m ^ 2) * |r₁ - r₂|)
          + ((2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
            + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂|
            + (4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|) := by
          apply add_le_add (add_le_add hA hB) hC'
      _ = (M ^ 2 / m ^ 2 + 2 * M / m + 2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
          + (M / m) * |Ou₁ - Ou₂| + (M / m) * |Ov₁ - Ov₂|
          + (2 * M / m) * |ruv₁ - ruv₂|
          + (2 * M ^ 2 / m ^ 2 + 4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|
          + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂| := by ring
  calc |CFT.Wedge.rhsOm Om₁ Ou₁ Ov₁ ruv₁ r₁ W₁
        - CFT.Wedge.rhsOm Om₂ Ou₂ Ov₂ ruv₂ r₂ W₂|
      ≤ (M ^ 2 / m ^ 2 + 2 * M / m + 2 * M * (1 + M ^ 2) ^ 2 / m ^ 4) * |Om₁ - Om₂|
        + (M / m) * |Ou₁ - Ou₂| + (M / m) * |Ov₁ - Ov₂|
        + (2 * M / m) * |ruv₁ - ruv₂|
        + (2 * M ^ 2 / m ^ 2 + 4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8) * |r₁ - r₂|
        + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) * |W₁ - W₂| := htot
    _ ≤ e2KRhsOm M m * (|Om₁ - Om₂| + |Ou₁ - Ou₂| + |Ov₁ - Ov₂|
          + |ruv₁ - ruv₂| + |r₁ - r₂| + |W₁ - W₂|) := by
        have hK : e2KRhsOm M m = (M ^ 2 / m ^ 2 + 2 * M / m
              + 2 * M * (1 + M ^ 2) ^ 2 / m ^ 4)
            + (M / m) + (M / m) + (2 * M / m)
            + (2 * M ^ 2 / m ^ 2 + 4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8)
            + (4 * M ^ 3 * (1 + M ^ 2) / m ^ 4) := rfl
        have hn1 : (0:ℝ) ≤ M ^ 2 / m ^ 2 + 2 * M / m + 2 * M * (1 + M ^ 2) ^ 2 / m ^ 4 := by
          positivity
        have hn2 : (0:ℝ) ≤ M / m := by positivity
        have hn3 : (0:ℝ) ≤ 2 * M / m := by positivity
        have hn4 : (0:ℝ) ≤ 2 * M ^ 2 / m ^ 2 + 4 * M ^ 5 * (1 + M ^ 2) ^ 2 / m ^ 8 := by
          positivity
        have hn5 : (0:ℝ) ≤ 4 * M ^ 3 * (1 + M ^ 2) / m ^ 4 := by positivity
        rw [hK]
        apply e2_le_mul_sum6 <;> linarith [abs_nonneg (Om₁ - Om₂),
          abs_nonneg (Ou₁ - Ou₂), abs_nonneg (Ov₁ - Ov₂),
          abs_nonneg (ruv₁ - ruv₂), abs_nonneg (r₁ - r₂), abs_nonneg (W₁ - W₂)]

/- ## B2・B3 の共通の定数と、候補・F の rhs の差の W による評価 -/

/-- rhsR の定数 K_R の非負性。 -/
theorem e2KRhsR_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2KRhsR M m := by
  unfold e2KRhsR
  positivity

/-- rhsW の定数 K_W の非負性。 -/
theorem e2KRhsW_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2KRhsW M m := by
  unfold e2KRhsW
  positivity

/-- rhsOm の定数 K_Om の非負性。 -/
theorem e2KRhsOm_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2KRhsOm M m := by
  unfold e2KRhsOm
  positivity

/-- B2・B3 の共通の定数 L23 := 5·K_R + 3·K_W + K_Om·(5 + K_ruv)。 -/
noncomputable def e2LB23 (M m : ℝ) : ℝ :=
  5 * e2KRhsR M m + 3 * e2KRhsW M m + e2KRhsOm M m * (5 + e2KRuv M m)

/-- L23 の非負性。 -/
theorem e2LB23_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2LB23 M m := by
  have hR := e2KRhsR_nonneg M m hm hM
  have hW := e2KRhsW_nonneg M m hm hM
  have hO := e2KRhsOm_nonneg M m hm hM
  have hU := e2KRuv_nonneg M m hm hM
  unfold e2LB23
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hR) (mul_nonneg (by norm_num) hW))
    (mul_nonneg hO (by linarith))

/-- 5·K_R ≤ L23。 -/
theorem e2KRhsR_mul5_le_LB23 (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    5 * e2KRhsR M m ≤ e2LB23 M m := by
  have hW := e2KRhsW_nonneg M m hm hM
  have hO := e2KRhsOm_nonneg M m hm hM
  have hU := e2KRuv_nonneg M m hm hM
  unfold e2LB23
  have h1 : 0 ≤ 3 * e2KRhsW M m := mul_nonneg (by norm_num) hW
  have h2 : 0 ≤ e2KRhsOm M m * (5 + e2KRuv M m) := mul_nonneg hO (by linarith)
  linarith

/-- 3·K_W ≤ L23。 -/
theorem e2KRhsW_mul3_le_LB23 (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    3 * e2KRhsW M m ≤ e2LB23 M m := by
  have hR := e2KRhsR_nonneg M m hm hM
  have hO := e2KRhsOm_nonneg M m hm hM
  have hU := e2KRuv_nonneg M m hm hM
  unfold e2LB23
  have h1 : 0 ≤ 5 * e2KRhsR M m := mul_nonneg (by norm_num) hR
  have h2 : 0 ≤ e2KRhsOm M m * (5 + e2KRuv M m) := mul_nonneg hO (by linarith)
  linarith

/-- K_Om·(5 + K_ruv) ≤ L23。 -/
theorem e2KRhsOm_mul_le_LB23 (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    e2KRhsOm M m * (5 + e2KRuv M m) ≤ e2LB23 M m := by
  have hR := e2KRhsR_nonneg M m hm hM
  have hW := e2KRhsW_nonneg M m hm hM
  unfold e2LB23
  have h1 : 0 ≤ 5 * e2KRhsR M m := mul_nonneg (by norm_num) hR
  have h2 : 0 ≤ 3 * e2KRhsW M m := mul_nonneg (by norm_num) hW
  linarith

/-- 行 0: |rhsR(候補) − rhsR(F)| ≤ L23·W。 -/
theorem e2_rhsR_cand_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2RhsCand U Uv 0 u v - e2RhsF F 0 u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hFr0, hFOm0, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm, hDuvr,
    hCand, hCandR0, hCandOm0, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  rw [e2RhsCand_zero, e2RhsF_zero]
  have hlip := e2_rhsR_lip hm hM (hCand 2) hFOm (hCand 1) hFW (hU 0) hDur
    (hCandV 0) hDvr hCandR0 hFr0 (hCand 0) hFr
  have eδ2 : e2IntCand U 2 u v - F.Om u v = e2VolterraDelta F U 2 u v := by
    rw [e2VolterraDelta_two]
  have eδ1 : e2IntCand U 1 u v - F.W u v = e2VolterraDelta F U 1 u v := by
    rw [e2VolterraDelta_one]
  have eδ0 : e2IntCand U 0 u v - F.r u v = e2VolterraDelta F U 0 u v := by
    rw [e2VolterraDelta_zero]
  have edu0 : U 0 u v - CFT.Wedge.Du F.r u v = e2VolterraDeltaU F U 0 u v := by
    rw [e2VolterraDeltaU_zero]
  have edv0 : e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v
      = e2VolterraDeltaV F U Uv 0 u v := by
    rw [e2VolterraDeltaV_zero]
  rw [eδ2, eδ1, edu0, edv0, eδ0] at hlip
  have h1 : |e2VolterraDelta F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).1
  have h2 : |e2VolterraDelta F U 1 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 1 u v).1
  have h3 : |e2VolterraDeltaU F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).2.1
  have h4 : |e2VolterraDeltaV F U Uv 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).2.2.1
  have h5 : |e2VolterraDelta F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).1
  have hsum : |e2VolterraDelta F U 2 u v| + |e2VolterraDelta F U 1 u v|
      + |e2VolterraDeltaU F U 0 u v| + |e2VolterraDeltaV F U Uv 0 u v|
      + |e2VolterraDelta F U 0 u v|
      ≤ 5 * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
    linarith
  calc |CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v) (U 0 u v)
        (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)
        - CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)|
      ≤ e2KRhsR M m * (|e2VolterraDelta F U 2 u v|
          + |e2VolterraDelta F U 1 u v| + |e2VolterraDeltaU F U 0 u v|
          + |e2VolterraDeltaV F U Uv 0 u v| + |e2VolterraDelta F U 0 u v|) := hlip
    _ ≤ e2KRhsR M m * (5 * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v) :=
        mul_le_mul_of_nonneg_left hsum (e2KRhsR_nonneg M m hm hM)
    _ = 5 * e2KRhsR M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by ring
    _ ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        mul_le_mul_of_nonneg_right (e2KRhsR_mul5_le_LB23 M m hm hM)
          (e2VolterraW_nonneg _ _)

/-- 行 1: |rhsW(候補) − rhsW(F)| ≤ L23·W。 -/
theorem e2_rhsW_cand_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2RhsCand U Uv 1 u v - e2RhsF F 1 u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hFr0, hFOm0, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm, hDuvr,
    hCand, hCandR0, hCandOm0, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  rw [e2RhsCand_one, e2RhsF_one]
  have hlip := e2_rhsW_lip hm hM (hCand 2) hFOm (hCand 1) hFW
    hCandR0 hFr0 (hCand 0) hFr
  have eδ2 : e2IntCand U 2 u v - F.Om u v = e2VolterraDelta F U 2 u v := by
    rw [e2VolterraDelta_two]
  have eδ1 : e2IntCand U 1 u v - F.W u v = e2VolterraDelta F U 1 u v := by
    rw [e2VolterraDelta_one]
  have eδ0 : e2IntCand U 0 u v - F.r u v = e2VolterraDelta F U 0 u v := by
    rw [e2VolterraDelta_zero]
  rw [eδ2, eδ1, eδ0] at hlip
  have h1 : |e2VolterraDelta F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).1
  have h2 : |e2VolterraDelta F U 1 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 1 u v).1
  have h3 : |e2VolterraDelta F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).1
  have hsum : |e2VolterraDelta F U 2 u v| + |e2VolterraDelta F U 1 u v|
      + |e2VolterraDelta F U 0 u v|
      ≤ 3 * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
    linarith
  calc |CFT.Wedge.rhsW (e2IntCand U 2 u v) (e2IntCand U 1 u v)
        (e2IntCand U 0 u v)
        - CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v)|
      ≤ e2KRhsW M m * (|e2VolterraDelta F U 2 u v|
          + |e2VolterraDelta F U 1 u v| + |e2VolterraDelta F U 0 u v|) := hlip
    _ ≤ e2KRhsW M m * (3 * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v) :=
        mul_le_mul_of_nonneg_left hsum (e2KRhsW_nonneg M m hm hM)
    _ = 3 * e2KRhsW M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by ring
    _ ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        mul_le_mul_of_nonneg_right (e2KRhsW_mul3_le_LB23 M m hm hM)
          (e2VolterraW_nonneg _ _)

/-- 行 2: |rhsOm(候補) − rhsOm(F)| ≤ L23·W。ruv の差は e2_ruv_diff_le で抑える。 -/
theorem e2_rhsOm_cand_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    |e2RhsCand U Uv 2 u v - e2RhsF F 2 u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  have hBcopy := hB
  obtain ⟨hm, hM, hb⟩ := hB
  obtain ⟨hFr, hFW, hFOm, hFr0, hFOm0, hDur, hDvr, hDuW, hDvW, hDuOm, hDvOm, hDuvr,
    hCand, hCandR0, hCandOm0, hU, hUu, hUv, hUuv, hCandV⟩ := hb u hu v hv
  rw [e2RhsCand_two, e2RhsF_two]
  have hlip := e2_rhsOm_lip hm hM (hCand 2) hFOm (hU 2) hDuOm (hCandV 2) hDvOm
    (hUv 0) hDuvr hCandR0 hFr0 (hCand 0) hFr hCandOm0 hFOm0 (hCand 1) hFW
  have eδ2 : e2IntCand U 2 u v - F.Om u v = e2VolterraDelta F U 2 u v := by
    rw [e2VolterraDelta_two]
  have eδ1 : e2IntCand U 1 u v - F.W u v = e2VolterraDelta F U 1 u v := by
    rw [e2VolterraDelta_one]
  have eδ0 : e2IntCand U 0 u v - F.r u v = e2VolterraDelta F U 0 u v := by
    rw [e2VolterraDelta_zero]
  have edu2 : U 2 u v - CFT.Wedge.Du F.Om u v = e2VolterraDeltaU F U 2 u v := by
    rw [e2VolterraDeltaU_two]
  have edv2 : e2IntCandV Uv 2 u v - CFT.Wedge.Dv F.Om u v
      = e2VolterraDeltaV F U Uv 2 u v := by
    rw [e2VolterraDeltaV_two]
  rw [eδ2, eδ1, eδ0, edu2, edv2] at hlip
  have hruv : |Uv 0 u v - CFT.Wedge.Duv F.r u v|
      ≤ e2KRuv M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
    rw [abs_sub_comm]
    exact e2_ruv_diff_le hBcopy hEv hu hv
  have h1 : |e2VolterraDelta F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).1
  have h2 : |e2VolterraDeltaU F U 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).2.1
  have h3 : |e2VolterraDeltaV F U Uv 2 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 2 u v).2.2.1
  have h4 : |e2VolterraDelta F U 0 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 0 u v).1
  have h5 : |e2VolterraDelta F U 1 u v|
      ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
    (e2_volterraW_ge_component 1 u v).1
  have hsum : |e2VolterraDelta F U 2 u v| + |e2VolterraDeltaU F U 2 u v|
      + |e2VolterraDeltaV F U Uv 2 u v| + |Uv 0 u v - CFT.Wedge.Duv F.r u v|
      + |e2VolterraDelta F U 0 u v| + |e2VolterraDelta F U 1 u v|
      ≤ (5 + e2KRuv M m) * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by
    linarith
  calc |CFT.Wedge.rhsOm (e2IntCand U 2 u v) (U 2 u v) (e2IntCandV Uv 2 u v)
        (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)
        - CFT.Wedge.rhsOm (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)|
      ≤ e2KRhsOm M m * (|e2VolterraDelta F U 2 u v|
          + |e2VolterraDeltaU F U 2 u v| + |e2VolterraDeltaV F U Uv 2 u v|
          + |Uv 0 u v - CFT.Wedge.Duv F.r u v|
          + |e2VolterraDelta F U 0 u v| + |e2VolterraDelta F U 1 u v|) := hlip
    _ ≤ e2KRhsOm M m * ((5 + e2KRuv M m) * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v) :=
        mul_le_mul_of_nonneg_left hsum (e2KRhsOm_nonneg M m hm hM)
    _ = e2KRhsOm M m * (5 + e2KRuv M m) * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) u v := by ring
    _ ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        mul_le_mul_of_nonneg_right (e2KRhsOm_mul_le_LB23 M m hm hM)
          (e2VolterraW_nonneg _ _)

end CFT.E2
