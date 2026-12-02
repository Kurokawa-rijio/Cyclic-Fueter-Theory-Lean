import CFT.Junction.E2DiffSystemCoeffCont
import CFT.Junction.E2DiffSystemEffContA
import CFT.Junction.E2DiffSystemEffContAAsm
import CFT.Junction.E2DiffSystemEffContB
import CFT.Junction.E2DiffSystemEffContC
import CFT.Junction.E2DiffSystemEffBound
import CFT.Junction.E2DiffSystemLipschitz
import CFT.Junction.E2GoursatUV

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第12段 (E2-2c-12) の後半 (2026-11-23 日中): 具体形への適用——実効係数
  行列による右辺 `e2DiffRHSof` を `goursat_exists_uv` の 5 つ組の右辺
  にパッケージし、連続性とリプシッツ評価を組み立てる。

  (c) 抽象形の右辺の連続性と 5 つ組へのパッケージ `e2DiffF`。
      [PROVED]
  (d) リプシッツ評価: 元の係数の bound M と因子の bound K から、
      L = (1 + K) * M。 [PROVED]
  (e) 適用: `goursat_exists_uv` により、微分した線形 Goursat 系の
      解が長方形の上で存在する (特性データは一般の仮定として)。
      [PROVED — 条件付き]
  係数の連続性 (a)(b) は前半モジュール `CFT.Junction.E2DiffSystemCoeffCont`。

  正直な記録: (a)・(d) の仮定は平面全体での bound・連続性の形で
  置いてある。長方形の上での bound は連続性とコンパクト性から出る
  (`e2_continuousOn_bounded_rect`) が、`goursat_exists_uv` の hF は
  平面全体でのリプシッツ評価を要求するため、長方形に局所化した版
  (clamp による拡張) は次の段 E2-2c-13 に回す。特性データの C¹ 性
  (2c-7 の光線データへの特殊化) も同様に残る。
  訂正 (2026-11-23 日中): 初版の `e2_diff_F_lipschitz_eff` は
  `a := max u 0`、`b := max v 0` と置いて長方形版
  `e2_diff_rhs_concrete_lipschitz_eff` を呼ぶ形だったが、
  `u ∈ Icc 0 (max u 0)` は u < 0 では成り立たないため誤りだった
  (ビルド時の型エラーで発覚)。点ごとの実効 bound と点ごとの抽象形
  `e2_diff_rhs_lipschitz_pointwise` による証明に書き直した。
  なお (e) の [PROVED — 条件付き] は初版の頭注にあったがファイルが
  未ビルドだったため未検証の主張だった; この版で初めてビルドが通る。
  残り: E2-2c-13 (長方形への局所化)、特性データの C¹ 性、適用と
  同一視による C² 性の導出、内部での D̃ < 0 の符号の解析的な証明。

  数値・代数の照合: この段はパッケージと組立てのみで、新しい代数は
  ない。リプシッツ定数 (1 + K) * M は 2c-10 で sympy 照合済み。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open CFT.Goursat

namespace CFT.E2

/-- 線形 Goursat 系の右辺の連続性 (抽象形): 係数が (u, v) について
    連続なら、5 つ組の右辺は連続。 -/
theorem e2_diff_RHS_cont {n : ℕ} {A B C : Fin n → Fin n → ℝ → ℝ → ℝ}
    (hA : ∀ i j, Continuous (Function.uncurry (A i j)))
    (hB : ∀ i j, Continuous (Function.uncurry (B i j)))
    (hC : ∀ i j, Continuous (Function.uncurry (C i j)))
    (i : Fin n) :
    Continuous fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      e2DiffRHS A B C i q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have huv : Continuous fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      (q.1, q.2.1) :=
    continuous_fst.prod_mk (continuous_fst.comp continuous_snd)
  have hd : ∀ j, Continuous fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      q.2.2.1 j :=
    fun j => (continuous_apply j).comp ((continuous_snd.snd).fst)
  have hdu : ∀ j, Continuous fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      q.2.2.2.1 j :=
    fun j => (continuous_apply j).comp (((continuous_snd.snd).snd).fst)
  have hdv : ∀ j, Continuous fun q : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) =>
      q.2.2.2.2 j :=
    fun j => (continuous_apply j).comp (((continuous_snd.snd).snd).snd)
  unfold e2DiffRHS
  apply continuous_finset_sum
  intro j _
  exact ((((hA i j).comp huv).mul (hd j)).add (((hB i j).comp huv).mul (hdu j))).add
    (((hC i j).comp huv).mul (hdv j))

/-- 微分した系の右辺 (具体形) を `goursat_exists_uv` の 5 つ組の形に
    パッケージしたもの: F i (u, v, d, du, dv) = e2DiffRHSof F i u v d du dv。 -/
noncomputable def e2DiffF (F : CFT.Wedge.WedgeFields) :
    Fin 3 → (ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ :=
  fun i q => e2DiffRHSof F i q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- パッケージした右辺の連続性 (背景場の正則性から)。 -/
theorem e2_diff_F_cont {F : CFT.Wedge.WedgeFields}
    (hreg : E2BackgroundReg F) (i : Fin 3) :
    Continuous (e2DiffF F i) :=
  e2_diff_RHS_cont (e2_diff_effA_cont hreg) (e2_diff_effB_cont hreg)
    (e2_diff_effC_cont hreg) i

/-- 右辺のリプシッツ評価 (抽象形・点ごとの版): 係数の bound が点 (u, v) で
    成り立てば、その点でのリプシッツ評価が成り立つ。長方形の仮定は要らない
    (抽象形 `e2_diff_rhs_lipschitz` の証明は点での bound しか使わない)。
    具体形への適用 (`e2_diff_F_lipschitz_eff`) では全平面の bound から
    点ごとの bound を取るため、この版が必要になる。 -/
theorem e2_diff_rhs_lipschitz_pointwise {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {A B C : Fin n → Fin n → ℝ → ℝ → ℝ}
    {u v : ℝ}
    (hbound : ∀ i j, |A i j u v| ≤ M ∧ |B i j u v| ≤ M ∧ |C i j u v| ≤ M)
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
        have hA := (hbound i j).1
        have hB := (hbound i j).2.1
        have hC := (hbound i j).2.2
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

/-- パッケージした右辺のリプシッツ評価 (具体形、定数決定版):
    元の係数の bound M と因子の bound K から L = (1 + K) * M。
    全平面の bound を仮定するため、長方形に局所化した版
    `e2_diff_rhs_concrete_lipschitz_eff` は直接使えない
    (`a := max u 0` と置いても `u ∈ Icc 0 (max u 0)` は u < 0 で
    成り立たない)。点ごとの実効 bound (行の等式による同定と
    `e2_abs_*` による評価) と点ごとの抽象形
    `e2_diff_rhs_lipschitz_pointwise` で証明する。 -/
theorem e2_diff_F_lipschitz_eff {F : CFT.Wedge.WedgeFields}
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j u v,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u v, |-2 * F.Om u v / F.r u v| ≤ K)
    (i : Fin 3) (u v : ℝ) (x1 y1 z1 x2 y2 z2 : Fin 3 → ℝ) :
    |e2DiffF F i (u, v, x1, y1, z1) - e2DiffF F i (u, v, x2, y2, z2)|
      ≤ ((1 + K) * M)
        * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|) := by
  have hM' : 0 ≤ (1 + K) * M := mul_nonneg (by linarith) hM
  have hA : ∀ i j, |e2DiffEffA F i j u v| ≤ (1 + K) * M := by
    apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
      first
        | (rw [e2DiffEffA_row0]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _ u v).1)
        | (rw [e2DiffEffA_row1]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _ u v).1)
        | (rw [e2DiffEffA_row2_col0]
           exact e2_abs_add_fac_mul_le hM hK (hbound 2 0 u v).1 (hbound 0 0 u v).1 (hfac u v))
        | (rw [e2DiffEffA_row2_col1]
           exact e2_abs_add_fac_mul_le hM hK (hbound 2 1 u v).1 (hbound 0 1 u v).1 (hfac u v))
        | (rw [e2DiffEffA_row2_col2]
           exact e2_abs_add_fac_mul_le hM hK (hbound 2 2 u v).1 (hbound 0 2 u v).1 (hfac u v))
  have hB : ∀ i j, |e2DiffEffB F i j u v| ≤ (1 + K) * M := by
    apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
      first
        | (rw [e2DiffEffB_row0]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _ u v).2.1)
        | (rw [e2DiffEffB_row1]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _ u v).2.1)
        | (rw [e2DiffEffB_row2_col0]
           exact e2_abs_fac_mul_le hM hK (hbound 0 0 u v).2.1 (hfac u v))
        | (rw [e2DiffEffB_row2_col1]
           show |(0:ℝ)| ≤ (1 + K) * M
           rw [abs_zero]
           exact mul_nonneg (by linarith) hM)
        | (rw [e2DiffEffB_row2_col2]
           exact e2_abs_le_one_add_mul hM hK (hbound 2 2 u v).2.1)
  have hC : ∀ i j, |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
    apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
      first
        | (rw [e2DiffEffC_row0]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _ u v).2.2)
        | (rw [e2DiffEffC_row1]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _ u v).2.2)
        | (rw [e2DiffEffC_row2_col0]
           exact e2_abs_fac_mul_le hM hK (hbound 0 0 u v).2.2 (hfac u v))
        | (rw [e2DiffEffC_row2_col1]
           show |(0:ℝ)| ≤ (1 + K) * M
           rw [abs_zero]
           exact mul_nonneg (by linarith) hM)
        | (rw [e2DiffEffC_row2_col2]
           exact e2_abs_le_one_add_mul hM hK (hbound 2 2 u v).2.2)
  have heff : ∀ i j, |e2DiffEffA F i j u v| ≤ (1 + K) * M
      ∧ |e2DiffEffB F i j u v| ≤ (1 + K) * M
      ∧ |e2DiffEffC F i j u v| ≤ (1 + K) * M :=
    fun i j => ⟨hA i j, hB i j, hC i j⟩
  show |e2DiffRHSof F i u v x1 y1 z1 - e2DiffRHSof F i u v x2 y2 z2|
      ≤ ((1 + K) * M) * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|)
  show |e2DiffRHS (e2DiffEffA F) (e2DiffEffB F) (e2DiffEffC F) i u v x1 y1 z1
      - e2DiffRHS (e2DiffEffA F) (e2DiffEffB F) (e2DiffEffC F) i u v x2 y2 z2|
      ≤ ((1 + K) * M) * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|)
  exact e2_diff_rhs_lipschitz_pointwise hM' heff

/-- 組立てのまとめ: パッケージした右辺は連続で、リプシッツ定数
    L = (1 + K) * M をもつ。`goursat_exists_uv` の二つの仮定。 -/
theorem e2_diff_F_assembly {F : CFT.Wedge.WedgeFields}
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j u v,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u v, |-2 * F.Om u v / F.r u v| ≤ K)
    (hreg : E2BackgroundReg F) :
    (∀ i, Continuous (e2DiffF F i))
      ∧ ∀ i u v x1 y1 z1 x2 y2 z2,
        |e2DiffF F i (u, v, x1, y1, z1) - e2DiffF F i (u, v, x2, y2, z2)|
          ≤ ((1 + K) * M)
            * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|) :=
  ⟨fun i => e2_diff_F_cont hreg i,
    fun i u v x1 y1 z1 x2 y2 z2 =>
      e2_diff_F_lipschitz_eff hM hK hbound hfac i u v x1 y1 z1 x2 y2 z2⟩

/-- 微分した線形 Goursat 系の解の存在 (具体形への適用):
    背景場の正則性と係数の bound・因子の bound のもとで、長方形
    [0, a]×[0, b] の上で三つ組 (p, q, s) の混合 C² 解が存在し、
    与えられた特性データをもつ。特性データは一般の仮定として置く
    (2c-7 の光線データへの特殊化とその C¹ 性は残る)。 -/
theorem e2_diff_system_exists {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j u v,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u v, |-2 * F.Om u v / F.r u v| ≤ K)
    (hreg : E2BackgroundReg F)
    (φ ψ φ' ψ' : Fin 3 → ℝ → ℝ)
    (hφ : ∀ i x, HasDerivAt (φ i) (φ' i x) x) (hψ : ∀ i x, HasDerivAt (ψ i) (ψ' i x) x)
    (hφc : ∀ i, Continuous (φ' i)) (hψc : ∀ i, Continuous (ψ' i))
    (h00 : ∀ i, φ i 0 = ψ i 0) :
    ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i u, U i u 0 = φ i u) ∧ (∀ i v, U i 0 v = ψ i v)
      ∧ ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
          (fun j => Uv j u v) := by
  have hL : 0 ≤ (1 + K) * M := mul_nonneg (by linarith) hM
  have hFcont : ∀ i, Continuous (e2DiffF F i) := fun i => e2_diff_F_cont hreg i
  have hF : ∀ i u v x1 y1 z1 x2 y2 z2,
      |e2DiffF F i (u, v, x1, y1, z1) - e2DiffF F i (u, v, x2, y2, z2)|
        ≤ ((1 + K) * M)
          * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|) :=
    fun i u v x1 y1 z1 x2 y2 z2 =>
      e2_diff_F_lipschitz_eff hM hK hbound hfac i u v x1 y1 z1 x2 y2 z2
  obtain ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, hEq⟩ :=
    goursat_exists_uv ha hb hL (e2DiffF F) hF hFcont φ ψ φ' ψ' hφ hψ hφc hψc h00
  exact ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, hEq⟩

end CFT.E2
