import CFT.Junction.E2DiffSystemIdentifyUniq

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第10段 (E2-2c-10) (2026-11-23 日中): 微分した線形 Goursat 系の
  右辺のリプシッツ評価。

  E2-2c-8 で微分した系の一意性が揃い、E2-2c-9 で実際の 1 階微分と行列形
  の同一視が済んだ。残る「解の存在 (Goursat の存在定理への帰着)」の
  第1段として、この段では右辺のリプシッツ評価を証明する。

  注意 (正直に記録する): `CFT.Goursat.goursat_exists` (4-9) は右辺 F が
  (u, v) に依らない自律系を仮定する。微分した系の係数は背景場
  (r, W, Ω) を通して (u, v) に依存するため、そのままでは適用できない。
  この段では、存在定理の (u, v) 依存への一般化 (E2-2c-11) に要る
  仮定を、ちょうど `goursat_exists` の hF の形で証明する:
    |RHS i u v x1 y1 z1 - RHS i u v x2 y2 z2|
      ≤ L * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|)
  抽象形では L = M (係数が M で抑えられれば十分)。具体形では実効
  係数行列 A'・B'・C' について、実効係数の bound を仮定すれば L = M。

  この回で閉じたのは (a) まで:
  (a) 抽象形: 任意の n・任意の係数 A・B・C について、係数が長方形の
      上で M で抑えられれば右辺はリプシッツ定数 M をもつ。
      [PROVED]
  (b) 具体形: 実効係数行列による右辺 `e2DiffRHSof` と、そのリプシッツ
      評価 (実効係数の bound を仮定として)。[PROVED]
  (c) 実効 bound の帰着 (E2-2c-10b): 元の係数の bound M と因子
      -2·Om/r の bound K から、実効係数の各成分は (1 + K) * M で
      抑えられる。[OPEN — Lean の性能の壁のためこの回は未着手のまま]
      数学的な内容は sympy で照合済み (/tmp/e2_2c10_check.py、乱数
      200 例)。Lean での証明は 2 通りの方針ともこの VM で通らない:
      (i) `fin_cases` + `first` 連鎖では whnf タイムアウト
      (ハートビート 100万でも)、(ii) `Fin.forall_fin_succ` による
      明示的な 9 成分の証明では OOM (exit 137、約 4〜6 分、切り出し
      ファイルでも再現)。補助補題 `e2_abs_*` と場合分け補題
      `e2_forall_fin_three` はこのモジュールに残してあるので、次回は
      `show` による定義的等価性での書き換え (simp 回避) か、別モジュール
      への分割で再挑戦すること。なお行列成分の `rfl` による等価性と
      1 成分だけの simp + 補助補題の適用は個別には通る。
  (d) の組立て (L = (1 + K) * M での具体形のリプシッツ評価) は (c) の
      完了を待って次回に回す。まとめの定理も同様。

  数値・代数の照合: sympy (/tmp/e2_2c10_check.py) で、リプシッツ定数
  L = M の評価と実効 bound (1 + K) * M を乱数 200 例で確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
  残り: E2-2c-10b (実効 bound の帰着)、(u, v) 依存の `goursat_exists`
  の一般化 (E2-2c-11)、特性データの C¹ 性、適用と同一視による C² 性の
  導出、内部での D̃ < 0 の符号の解析的な証明。
-/

open Real Set

namespace CFT.E2

/-- 微分した線形 Goursat 系の右辺 (抽象形): 係数 A・B・C を与えたときの
    duv i = ∑ j, (A_ij·d_j + B_ij·du_j + C_ij·dv_j)。 -/
noncomputable def e2DiffRHS {n : ℕ} (A B C : Fin n → Fin n → ℝ → ℝ → ℝ)
    (i : Fin n) (u v : ℝ) (d du dv : Fin n → ℝ) : ℝ :=
  ∑ j, (A i j u v * d j + B i j u v * du j + C i j u v * dv j)

/-- 線形 Goursat 系の右辺のリプシッツ評価 (抽象形): 係数が長方形の上で
    M で抑えられれば、リプシッツ定数は L = M で取れる。
    `CFT.Goursat.goursat_exists` の仮定 hF と同じ形。 -/
theorem e2_diff_rhs_lipschitz {n : ℕ} {a b M : ℝ} (hM : 0 ≤ M)
    {A B C : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |A i j u v| ≤ M ∧ |B i j u v| ≤ M ∧ |C i j u v| ≤ M)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    {i : Fin n} {d₁ du₁ dv₁ d₂ du₂ dv₂ : Fin n → ℝ} :
    |e2DiffRHS A B C i u v d₁ du₁ dv₁ - e2DiffRHS A B C i u v d₂ du₂ dv₂|
      ≤ M * ∑ j, (|d₁ j - d₂ j| + |du₁ j - du₂ j| + |dv₁ j - dv₂ j|) := by
  have hdiff : e2DiffRHS A B C i u v d₁ du₁ dv₁ - e2DiffRHS A B C i u v d₂ du₂ dv₂
      = ∑ j, (A i j u v * d₁ j + B i j u v * du₁ j + C i j u v * dv₁ j
          - (A i j u v * d₂ j + B i j u v * du₂ j + C i j u v * dv₂ j)) := by
    unfold e2DiffRHS
    rw [← Finset.sum_sub_distrib]
  calc |e2DiffRHS A B C i u v d₁ du₁ dv₁ - e2DiffRHS A B C i u v d₂ du₂ dv₂|
      = |∑ j, (A i j u v * d₁ j + B i j u v * du₁ j + C i j u v * dv₁ j
          - (A i j u v * d₂ j + B i j u v * du₂ j + C i j u v * dv₂ j))| := by
        rw [hdiff]
    _ ≤ ∑ j, |A i j u v * d₁ j + B i j u v * du₁ j + C i j u v * dv₁ j
          - (A i j u v * d₂ j + B i j u v * du₂ j + C i j u v * dv₂ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (M * |d₁ j - d₂ j| + M * |du₁ j - du₂ j| + M * |dv₁ j - dv₂ j|) := by
        apply Finset.sum_le_sum
        intro j _
        have hA := (hbound i j u hu v hv).1
        have hB := (hbound i j u hu v hv).2.1
        have hC := (hbound i j u hu v hv).2.2
        have e : A i j u v * d₁ j + B i j u v * du₁ j + C i j u v * dv₁ j
            - (A i j u v * d₂ j + B i j u v * du₂ j + C i j u v * dv₂ j)
            = A i j u v * (d₁ j - d₂ j) + B i j u v * (du₁ j - du₂ j)
              + C i j u v * (dv₁ j - dv₂ j) := by ring
        rw [e]
        calc |A i j u v * (d₁ j - d₂ j) + B i j u v * (du₁ j - du₂ j)
                + C i j u v * (dv₁ j - dv₂ j)|
            ≤ |A i j u v * (d₁ j - d₂ j)| + |B i j u v * (du₁ j - du₂ j)|
                + |C i j u v * (dv₁ j - dv₂ j)| :=
              (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
          _ = |A i j u v| * |d₁ j - d₂ j| + |B i j u v| * |du₁ j - du₂ j|
                + |C i j u v| * |dv₁ j - dv₂ j| := by
              rw [abs_mul, abs_mul, abs_mul]
          _ ≤ M * |d₁ j - d₂ j| + M * |du₁ j - du₂ j| + M * |dv₁ j - dv₂ j| :=
              add_le_add (add_le_add
                (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hB (abs_nonneg _)))
                (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
    _ = M * ∑ j, (|d₁ j - d₂ j| + |du₁ j - du₂ j| + |dv₁ j - dv₂ j|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- 微分した系の右辺 (具体形): 実効係数行列 A'・B'・C' による。 -/
noncomputable def e2DiffRHSof (F : CFT.Wedge.WedgeFields) (i : Fin 3) (u v : ℝ)
    (d du dv : Fin 3 → ℝ) : ℝ :=
  e2DiffRHS (e2DiffEffA F) (e2DiffEffB F) (e2DiffEffC F) i u v d du dv

/-- 微分した系の右辺のリプシッツ評価 (具体形): 実効係数が長方形の上で
    M で抑えられれば、リプシッツ定数は L = M。 -/
theorem e2_diff_rhs_concrete_lipschitz {F : CFT.Wedge.WedgeFields} {a b M : ℝ}
    (hM : 0 ≤ M)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffEffA F i j u v| ≤ M ∧ |e2DiffEffB F i j u v| ≤ M
        ∧ |e2DiffEffC F i j u v| ≤ M)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    {i : Fin 3} {d₁ du₁ dv₁ d₂ du₂ dv₂ : Fin 3 → ℝ} :
    |e2DiffRHSof F i u v d₁ du₁ dv₁ - e2DiffRHSof F i u v d₂ du₂ dv₂|
      ≤ M * ∑ j, (|d₁ j - d₂ j| + |du₁ j - du₂ j| + |dv₁ j - dv₂ j|) := by
  show |e2DiffRHS (e2DiffEffA F) (e2DiffEffB F) (e2DiffEffC F) i u v d₁ du₁ dv₁
      - e2DiffRHS (e2DiffEffA F) (e2DiffEffB F) (e2DiffEffC F) i u v d₂ du₂ dv₂|
      ≤ M * ∑ j, (|d₁ j - d₂ j| + |du₁ j - du₂ j| + |dv₁ j - dv₂ j|)
  exact e2_diff_rhs_lipschitz hM hbound hu hv

/-- 補助: |x + z * y| ≤ (1 + K) * M。実効行列の行 2 の A 成分用
    (E2-2c-10b への橋)。 -/
theorem e2_abs_add_fac_mul_le {x y z M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ K) :
    |x + z * y| ≤ (1 + K) * M := by
  calc |x + z * y| ≤ |x| + |z * y| := abs_add_le _ _
    _ = |x| + |z| * |y| := by rw [abs_mul]
    _ ≤ M + K * M := add_le_add hx (mul_le_mul hz hy (abs_nonneg _) hK)
    _ = (1 + K) * M := by ring

/-- 補助: |z * y| ≤ (1 + K) * M。実効行列の行 2 の B・C 成分用
    (E2-2c-10b への橋)。 -/
theorem e2_abs_fac_mul_le {y z M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hy : |y| ≤ M) (hz : |z| ≤ K) :
    |z * y| ≤ (1 + K) * M := by
  calc |z * y| = |z| * |y| := abs_mul _ _
    _ ≤ K * M := mul_le_mul hz hy (abs_nonneg _) hK
    _ ≤ (1 + K) * M := by
        apply mul_le_mul_of_nonneg_right _ hM
        linarith

/-- 補助: |x| ≤ (1 + K) * M。行 0・1 と行 2 のそのままの成分用
    (E2-2c-10b への橋)。 -/
theorem e2_abs_le_one_add_mul {x M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hx : |x| ≤ M) :
    |x| ≤ (1 + K) * M := by
  calc |x| ≤ M := hx
    _ = 1 * M := (one_mul M).symm
    _ ≤ (1 + K) * M := mul_le_mul_of_nonneg_right (by linarith) hM

/-- Fin 3 の場合分け (`Fin.forall_fin_succ` を 2 回適用)。
    E2-2c-10b の行・列の分割用。 -/
theorem e2_forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  rw [Fin.forall_fin_succ]
  refine ⟨h0, ?_⟩
  rw [Fin.forall_fin_succ]
  refine ⟨h1, ?_⟩
  intro k
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  exact h2

end CFT.E2
