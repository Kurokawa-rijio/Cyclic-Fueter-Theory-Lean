import CFT.Junction.E2DiffSystemLipschitz

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第10段の後半 (E2-2c-10b) (2026-11-23 日中): 実効 bound の帰着。

  E2-2c-10a (E2DiffSystemLipschitz) では、微分した線形 Goursat 系の
  右辺のリプシッツ評価を (a) 抽象形 (L = M) と (b) 具体形 (実効係数の
  bound を仮定として) で示した。この段では (c) その実効 bound を元の
  係数の bound から導く:

    元の係数 |e2DiffCoeffA/B/C F i j u v| ≤ M かつ因子
    |(-2)·Om/r| ≤ K (長方形の上) ならば、実効係数
    |e2DiffEffA/B/C F i j u v| ≤ (1 + K) * M。

  数学的な内容は sympy で照合済み (/tmp/e2_2c10_check.py、乱数 200 例)。
  Lean での証明の方針 (前回の壁の回避):
  前回は `fin_cases` + `first` 連鎖で whnf タイムアウト (ハートビート
  100万でも)、`Fin.forall_fin_succ` による 9 成分一括の証明で OOM
  (exit 137) した。この回では各成分を別々の小さい定理に分け、
  実効行列の各成分の明示形への等式を `simp only` (行定理
  `e2_diff_triple_row0/1/2` と同じ集合) で証明してから、
  E2DiffSystemLipschitz の補助補題 `e2_abs_add_fac_mul_le` /
  `e2_abs_fac_mul_le` / `e2_abs_le_one_add_mul` を適用する。
  注意: `show` による定義的等価性での書き換えは index 2 の成分で
  kernel deterministic timeout になるため使わない
  (切り出しでは index 0・1 のみ通り、index 2 で失敗することを確認)。
  組立ては既に証明済みの `e2_forall_fin_three` を 2 回適用するだけにする。
  (d) の組立て (L = (1 + K) * M での具体形のリプシッツ評価) もこの
  モジュールで示す。

  残り: (u, v) 依存の `goursat_exists` の一般化 (E2-2c-11)、特性データの
  C¹ 性、適用と同一視による C² 性の導出、内部での D̃ < 0 の符号の解析的な証明。
-/

open Real Set

namespace CFT.E2


/-- A' 行 0 列 0: そのままの成分。 -/
theorem e2_effA_bound_00 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 0 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 0 0 u v = e2DiffCoeffA F 0 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 0 u hu v hv).1

/-- A' 行 0 列 1: そのままの成分。 -/
theorem e2_effA_bound_01 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 0 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 0 1 u v = e2DiffCoeffA F 0 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 1 u hu v hv).1

/-- A' 行 0 列 2: そのままの成分。 -/
theorem e2_effA_bound_02 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 0 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 0 2 u v = e2DiffCoeffA F 0 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 2 u hu v hv).1

/-- A' 行 1 列 0: そのままの成分。 -/
theorem e2_effA_bound_10 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 1 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 1 0 u v = e2DiffCoeffA F 1 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 0 u hu v hv).1

/-- A' 行 1 列 1: そのままの成分。 -/
theorem e2_effA_bound_11 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 1 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 1 1 u v = e2DiffCoeffA F 1 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 1 u hu v hv).1

/-- A' 行 1 列 2: そのままの成分。 -/
theorem e2_effA_bound_12 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 1 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 1 2 u v = e2DiffCoeffA F 1 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 2 u hu v hv).1

/-- A' 行 2 列 0: A 2 0 + 因子 * A 0 0。 -/
theorem e2_effA_bound_20 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 2 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 2 0 u v = e2DiffCoeffA F 2 0 u v
      + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_add_fac_mul_le hM hK
    (hbound 2 0 u hu v hv).1 (hbound 0 0 u hu v hv).1 (hfac u hu v hv)

/-- A' 行 2 列 1: A 2 1 + 因子 * A 0 1。 -/
theorem e2_effA_bound_21 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 2 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 2 1 u v = e2DiffCoeffA F 2 1 u v
      + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_add_fac_mul_le hM hK
    (hbound 2 1 u hu v hv).1 (hbound 0 1 u hu v hv).1 (hfac u hu v hv)

/-- A' 行 2 列 2: A 2 2 + 因子 * A 0 2。 -/
theorem e2_effA_bound_22 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffA F 2 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffA F 2 2 u v = e2DiffCoeffA F 2 2 u v
      + (-2 * F.Om u v / F.r u v) * e2DiffCoeffA F 0 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_add_fac_mul_le hM hK
    (hbound 2 2 u hu v hv).1 (hbound 0 2 u hu v hv).1 (hfac u hu v hv)

/-- B' 行 0 列 0: そのままの成分。 -/
theorem e2_effB_bound_00 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 0 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 0 0 u v = e2DiffCoeffB F 0 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 0 u hu v hv).2.1

/-- B' 行 0 列 1: そのままの成分。 -/
theorem e2_effB_bound_01 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 0 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 0 1 u v = e2DiffCoeffB F 0 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 1 u hu v hv).2.1

/-- B' 行 0 列 2: そのままの成分。 -/
theorem e2_effB_bound_02 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 0 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 0 2 u v = e2DiffCoeffB F 0 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 2 u hu v hv).2.1

/-- B' 行 1 列 0: そのままの成分。 -/
theorem e2_effB_bound_10 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 1 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 1 0 u v = e2DiffCoeffB F 1 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 0 u hu v hv).2.1

/-- B' 行 1 列 1: そのままの成分。 -/
theorem e2_effB_bound_11 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 1 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 1 1 u v = e2DiffCoeffB F 1 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 1 u hu v hv).2.1

/-- B' 行 1 列 2: そのままの成分。 -/
theorem e2_effB_bound_12 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 1 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 1 2 u v = e2DiffCoeffB F 1 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 2 u hu v hv).2.1

/-- B' 行 2 列 0: 因子 * B 0 0。 -/
theorem e2_effB_bound_20 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 2 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 2 0 u v = (-2 * F.Om u v / F.r u v) * e2DiffCoeffB F 0 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_fac_mul_le hM hK (hbound 0 0 u hu v hv).2.1 (hfac u hu v hv)

/-- B' 行 2 列 1: 0。 -/
theorem e2_effB_bound_21 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 2 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 2 1 u v = (0 : ℝ) := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h, abs_zero]
  exact mul_nonneg (by linarith) hM

/-- B' 行 2 列 2: そのままの成分。 -/
theorem e2_effB_bound_22 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffB F 2 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffB F 2 2 u v = e2DiffCoeffB F 2 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 2 2 u hu v hv).2.1

/-- C' 行 0 列 0: そのままの成分。 -/
theorem e2_effC_bound_00 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 0 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 0 0 u v = e2DiffCoeffC F 0 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 0 u hu v hv).2.2

/-- C' 行 0 列 1: そのままの成分。 -/
theorem e2_effC_bound_01 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 0 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 0 1 u v = e2DiffCoeffC F 0 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 1 u hu v hv).2.2

/-- C' 行 0 列 2: そのままの成分。 -/
theorem e2_effC_bound_02 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 0 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 0 2 u v = e2DiffCoeffC F 0 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 0 2 u hu v hv).2.2

/-- C' 行 1 列 0: そのままの成分。 -/
theorem e2_effC_bound_10 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 1 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 1 0 u v = e2DiffCoeffC F 1 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 0 u hu v hv).2.2

/-- C' 行 1 列 1: そのままの成分。 -/
theorem e2_effC_bound_11 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 1 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 1 1 u v = e2DiffCoeffC F 1 1 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 1 u hu v hv).2.2

/-- C' 行 1 列 2: そのままの成分。 -/
theorem e2_effC_bound_12 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 1 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 1 2 u v = e2DiffCoeffC F 1 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 1 2 u hu v hv).2.2

/-- C' 行 2 列 0: 因子 * C 0 0。 -/
theorem e2_effC_bound_20 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 2 0 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 2 0 u v = (-2 * F.Om u v / F.r u v) * e2DiffCoeffC F 0 0 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_fac_mul_le hM hK (hbound 0 0 u hu v hv).2.2 (hfac u hu v hv)

/-- C' 行 2 列 1: 0。 -/
theorem e2_effC_bound_21 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 2 1 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 2 1 u v = (0 : ℝ) := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h, abs_zero]
  exact mul_nonneg (by linarith) hM

/-- C' 行 2 列 2: そのままの成分。 -/
theorem e2_effC_bound_22 {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ}
    (hv : v ∈ Icc (0:ℝ) b) :
    |e2DiffEffC F 2 2 u v| ≤ (1 + K) * M := by
  have h : e2DiffEffC F 2 2 u v = e2DiffCoeffC F 2 2 u v := by
    simp only [e2DiffEffA, e2DiffEffB, e2DiffEffC,
      e2DiffCoeffA, e2DiffCoeffB, e2DiffCoeffC,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [h]
  exact e2_abs_le_one_add_mul hM hK (hbound 2 2 u hu v hv).2.2

/-- 実効係数行列 A' の bound (E2-2c-10b の主定理、A' 版):
    元の係数の bound M と因子の bound K から、A' の各成分は
    (1 + K) * M で抑えられる。 -/
theorem e2_diff_effA_bound {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ (1 + K) * M := by
  apply e2_forall_fin_three
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effA_bound_00 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effA_bound_01 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effA_bound_02 hM hK hbound hfac hu hv
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effA_bound_10 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effA_bound_11 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effA_bound_12 hM hK hbound hfac hu hv
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effA_bound_20 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effA_bound_21 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effA_bound_22 hM hK hbound hfac hu hv

/-- 実効係数行列 B' の bound (E2-2c-10b の主定理、B' 版):
    元の係数の bound M と因子の bound K から、B' の各成分は
    (1 + K) * M で抑えられる。 -/
theorem e2_diff_effB_bound {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffB F i j u v| ≤ (1 + K) * M := by
  apply e2_forall_fin_three
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effB_bound_00 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effB_bound_01 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effB_bound_02 hM hK hbound hfac hu hv
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effB_bound_10 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effB_bound_11 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effB_bound_12 hM hK hbound hfac hu hv
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effB_bound_20 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effB_bound_21 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effB_bound_22 hM hK hbound hfac hu hv

/-- 実効係数行列 C' の bound (E2-2c-10b の主定理、C' 版):
    元の係数の bound M と因子の bound K から、C' の各成分は
    (1 + K) * M で抑えられる。 -/
theorem e2_diff_effC_bound {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
  apply e2_forall_fin_three
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effC_bound_00 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effC_bound_01 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effC_bound_02 hM hK hbound hfac hu hv
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effC_bound_10 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effC_bound_11 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effC_bound_12 hM hK hbound hfac hu hv
  · apply e2_forall_fin_three
    · intro u hu v hv
      exact e2_effC_bound_20 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effC_bound_21 hM hK hbound hfac hu hv
    · intro u hu v hv
      exact e2_effC_bound_22 hM hK hbound hfac hu hv

/-- 実効 bound のまとめ (E2-2c-10b): 三つの実効行列の bound を一つの
    `hbound` 形にまとめる。`e2_diff_rhs_concrete_lipschitz` への橋。 -/
theorem e2_diff_eff_bound {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K) :
    ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ (1 + K) * M
        ∧ |e2DiffEffB F i j u v| ≤ (1 + K) * M
        ∧ |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
  intro i j u hu v hv
  exact ⟨e2_diff_effA_bound hM hK hbound hfac i j u hu v hv,
    e2_diff_effB_bound hM hK hbound hfac i j u hu v hv,
    e2_diff_effC_bound hM hK hbound hfac i j u hu v hv⟩

/-- 微分した系の右辺のリプシッツ評価 (具体形、定数決定版):
    実効 bound からリプシッツ定数 L = (1 + K) * M が取れる。
    (E2-2c-10 の (d) の組立て。) -/
theorem e2_diff_rhs_concrete_lipschitz_eff {F : CFT.Wedge.WedgeFields}
    {a b M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    {i : Fin 3} {d₁ du₁ dv₁ d₂ du₂ dv₂ : Fin 3 → ℝ} :
    |e2DiffRHSof F i u v d₁ du₁ dv₁ - e2DiffRHSof F i u v d₂ du₂ dv₂|
      ≤ ((1 + K) * M)
        * ∑ j, (|d₁ j - d₂ j| + |du₁ j - du₂ j| + |dv₁ j - dv₂ j|) := by
  have hM' : 0 ≤ (1 + K) * M := mul_nonneg (by linarith) hM
  have hbound' : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ (1 + K) * M
        ∧ |e2DiffEffB F i j u v| ≤ (1 + K) * M
        ∧ |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
    intro i j u hu v hv
    exact e2_diff_eff_bound hM hK hbound hfac i j u hu v hv
  exact e2_diff_rhs_concrete_lipschitz hM' hbound' hu hv

end CFT.E2
