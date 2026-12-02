import CFT.Junction.E2DiffSystemUniqueness

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第9段 (E2-2c-9) (2026-11-23 夜間): 実際の 1 階微分と行列形の同一視。

  E2-2c-5/6 で 1 階微分 (p, q, s) := (Du r, Du W, Du Om) が三つの方程式を
  満たすこと、E2-2c-7 で両光線上の特性データが揃い、E2-2c-8 で微分した
  線形 Goursat 系の一意性が抽象形と具体形の両方で示された。この段では、
  実際の三つ組が「行列形の系」を満たすことを同一視する。

  訂正・注意 (E2-2c-8 の行列との対応の精査): E2-2c-8 の係数行列では
  C 2 0 = ∂rhsOm/∂ruv = −2·Om/r と置いたが、E2-2c-6 の e2_diff_Om_eq
  を見ると ruv スロットの u 微分は Duv (Du r) = duv 0 であって
  dv 0 = Dv (Du r) ではない。すなわち Om 方程式の該当項は
  (−2·Om/r)·duv 0 であり、抽象系の形
  duv i = Σ_j (A_ij·d_j + B_ij·du_j + C_ij·dv_j) にはそのままでは
  当てはまらない (2c-8 の一意性定理そのものは抽象形として正しい)。
  この段では行 0 の方程式を代入してこの項を消し、実効係数行列
  A'・B'・C' (行 2 のみ (行 2) + (−2·Om/r)·(行 0) に置換) による
  純粋な行列形の系を立てる。置換の代数は sympy で照合済み
  (/tmp/e2_2c9_check.py、raw2 − eff2 = 0、数値例でも一致)。
  2c-8 の行列そのものの訂正ではなく、対応の精査として記録する。

  (a) 三つ組とその微分の族: d = (p, q, s)、du = (Duu r, Duu W, Duu Om)、
      dv = (Dv (Du r), Dv (Du W), Dv (Du Om))、duv = (Duv (Du r), ...)。
  (b) 行ごとの同一視: 行 0 は e2_diff_r_eq、行 1 は e2_diff_W_eq、
      行 2 は e2_diff_Om_eq に行 0 を代入したもの。
  系への組立てと一意性は続くモジュール `CFT.Junction.E2DiffSystemIdentifyUniq`
  に置く (1 ファイルの elaboration のメモリを抑えるための分割)。

  残り: 解の存在 (Goursat の存在定理への帰着)、C² 性そのものの導出、
  内部での D̃ < 0 の符号の解析的な証明。
-/

open Real Set

namespace CFT.E2

/-- 1 階微分の三つ組 (p, q, s) := (Du r, Du W, Du Om)。 -/
noncomputable def e2DiffD (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Wedge.Du F.r u v,
    fun u v => CFT.Wedge.Du F.W u v,
    fun u v => CFT.Wedge.Du F.Om u v]

/-- u 微分の族 (Duu r, Duu W, Duu Om)。 -/
noncomputable def e2DiffDu (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Wedge.Duu F.r u v,
    fun u v => CFT.Wedge.Duu F.W u v,
    fun u v => CFT.Wedge.Duu F.Om u v]

/-- v 微分の族 (Dv (Du r), Dv (Du W), Dv (Du Om))。
    交換の仮定のもとで Dv (Du r) = Duv r などと同一視される。 -/
noncomputable def e2DiffDv (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.r u' v') u v,
    fun u v => CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.W u' v') u v,
    fun u v => CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v]

/-- 混合微分の族 (Duv (Du r), Duv (Du W), Duv (Du Om))。 -/
noncomputable def e2DiffDuv (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.r u' v') u v,
    fun u v => CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.W u' v') u v,
    fun u v => CFT.Wedge.Duv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v]

/-- 実効係数行列 A' : 行 0・1 は 2c-8 の A と同じ。行 2 は
    (行 2) + (−2·Om/r)·(行 0)。 -/
noncomputable def e2DiffEffA (F : CFT.Wedge.WedgeFields) :
    Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  ![e2DiffCoeffA F 0, e2DiffCoeffA F 1,
    ![fun u v => e2DiffCoeffA F 2 0 u v
        + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 0 u v,
      fun u v => e2DiffCoeffA F 2 1 u v
        + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 1 u v,
      fun u v => e2DiffCoeffA F 2 2 u v
        + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 2 u v]]

/-- 実効係数行列 B' : 行 0・1 は 2c-8 の B と同じ。行 2 は
    j = 0 で (−2·Om/r)·B 0 0、j = 2 で B 2 2、その他は 0。 -/
noncomputable def e2DiffEffB (F : CFT.Wedge.WedgeFields) :
    Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  ![e2DiffCoeffB F 0, e2DiffCoeffB F 1,
    ![fun u v => (-2 * F.Om u v / F.r u v) * e2DiffCoeffB F 0 0 u v,
      fun _ _ => 0,
      fun u v => e2DiffCoeffB F 2 2 u v]]

/-- 実効係数行列 C' : 行 0・1 は 2c-8 の C と同じ。行 2 は
    j = 0 で (−2·Om/r)·C 0 0、j = 2 で C 2 2、その他は 0。
    (注意: 2c-8 の C 2 0 = −2·Om/r は duv 0 の係数であって
    dv 0 の係数ではないので、実効行列では置き換わる。) -/
noncomputable def e2DiffEffC (F : CFT.Wedge.WedgeFields) :
    Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  ![e2DiffCoeffC F 0, e2DiffCoeffC F 1,
    ![fun u v => (-2 * F.Om u v / F.r u v) * e2DiffCoeffC F 0 0 u v,
      fun _ _ => 0,
      fun u v => e2DiffCoeffC F 2 2 u v]]

/-- 行 0 の同一視: p = Du r の混合微分は実効行列の行 0 の形を満たす。
    (行 0・1 は 2c-8 の行列と同じ。) -/
theorem e2_diff_triple_row0 {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hComm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    e2DiffDuv F 0 u v = ∑ j, (e2DiffEffA F 0 j u v * e2DiffD F j u v
      + e2DiffEffB F 0 j u v * e2DiffDu F j u v
      + e2DiffEffC F 0 j u v * e2DiffDv F j u v) := by
  have hdv0 : CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = CFT.Wedge.Duv F.r u v := hComm u
  rw [Fin.sum_univ_three]
  simp only [e2DiffD, e2DiffDu, e2DiffDv, e2DiffDuv, e2DiffEffA, e2DiffEffB,
    e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [hdv0, e2_diff_r_eq hev hComm hOm hW hr hDu hDv hr0]
  ring

/-- 行 1 の同一視: q = Du W の混合微分は実効行列の行 1 の形を満たす。 -/
theorem e2_diff_triple_row1 {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hr0 : F.r u v ≠ 0) :
    e2DiffDuv F 1 u v = ∑ j, (e2DiffEffA F 1 j u v * e2DiffD F j u v
      + e2DiffEffB F 1 j u v * e2DiffDu F j u v
      + e2DiffEffC F 1 j u v * e2DiffDv F j u v) := by
  rw [Fin.sum_univ_three]
  simp only [e2DiffD, e2DiffDu, e2DiffDv, e2DiffDuv, e2DiffEffA, e2DiffEffB,
    e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [e2_diff_W_eq hev hCommW hOm hW hr hr0]
  ring

/-- 行 2 の同一視: s = Du Om の混合微分は実効係数による行 2 の形を満たす。
    e2_diff_Om_eq の ruv 項 (−2·Om/r)·Duv (Du r) に行 0 を代入する。 -/
theorem e2_diff_triple_row2 {F : CFT.Wedge.WedgeFields} {u v : ℝ}
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v)
    (hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v)
    (hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u)
    (hDuuOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.Om u' v) u)
    (hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u)
    (hDuvr : DifferentiableAt ℝ (fun u' => CFT.Wedge.Duv F.r u' v) u)
    (hr : DifferentiableAt ℝ (fun u' => F.r u' v) u)
    (hW : DifferentiableAt ℝ (fun u' => F.W u' v) u)
    (hDu : DifferentiableAt ℝ (fun u' => CFT.Wedge.Du F.r u' v) u)
    (hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u)
    (hr0 : F.r u v ≠ 0) (hOm0 : F.Om u v ≠ 0) :
    e2DiffDuv F 2 u v = ∑ j, (e2DiffEffA F 2 j u v * e2DiffD F j u v
      + e2DiffEffB F 2 j u v * e2DiffDu F j u v
      + e2DiffEffC F 2 j u v * e2DiffDv F j u v) := by
  have hdv0 : CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.r u' v') u v
      = CFT.Wedge.Duv F.r u v := hComm_r u
  have hdv2 : CFT.Wedge.Dv (fun u' v' => CFT.Wedge.Du F.Om u' v') u v
      = CFT.Wedge.Duv F.Om u v := hCommOm u
  rw [Fin.sum_univ_three]
  simp only [e2DiffD, e2DiffDu, e2DiffDv, e2DiffDuv, e2DiffEffA, e2DiffEffB,
    e2DiffEffC, e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [hdv0, hdv2,
    e2_diff_Om_eq hev hCommOm hComm_r hOm hDuuOm hDvOm hDuvr hr hW hr0 hOm0,
    e2_diff_r_eq hev hComm_r hOm hW hr hDu hDv hr0]
  ring

end CFT.E2
