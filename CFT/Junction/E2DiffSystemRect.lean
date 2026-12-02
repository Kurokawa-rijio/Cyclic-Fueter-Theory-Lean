import CFT.Junction.E2DiffSystemApply
import CFT.Junction.E2DiffSystemUniqueness

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第13段 (E2-2c-13) (2026-11-23 日中): 長方形への局所化。

  E2-2c-12 の `e2_diff_system_exists` は係数・因子の bound を平面全体で
  仮定していたが、背景場の正則性からは長方形の上での bound しか出ない。
  この段では、その gap を clamp (projIcc による長方形への射影) で埋める:

  (a) 長方形上の bound: 係数・因子は連続なので、コンパクトな長方形の
      上では有界 (`e2_continuousOn_bounded_rect`)。[PROVED]
  (b) clamp による拡張: 係数を `projIcc` で長方形に clamp した実効係数は
      平面全体で連続かつ大域的に有界で、長方形の上では元の係数と一致する。
      [PROVED]
  (c) clamp した右辺 `e2DiffFRect` は `goursat_exists_uv` の仮定
      (連続性・大域的リプシッツ評価 L = (1 + K) * M) を満たす。[PROVED]
  (d) 主定理 `e2_diff_system_exists_rect`: 背景場の正則性だけを仮定して、
      長方形 [0, a]×[0, b] の上で微分した線形 Goursat 系の混合 C² 解が
      存在し、与えられた特性データをもつ。方程式は長方形の上でのみ
      元の右辺 `e2DiffRHSof` の形で成り立つ。[PROVED]

  正直な記録: 特性データはこの段でも一般の仮定のまま (2c-7 の光線データ
  への特殊化とその C¹ 性は残る)。`e2_diff_system_exists_rect` の解は
  構成された三つ組であって、実際の 1 階微分 (p, q, s) との同一視は
  E2-2c-9 の一意性を経て次の段に回す。C² 性そのものの導出、内部での
  D̃ < 0 の符号の解析的な証明も残る。

  数値・代数の照合: この段はパッケージと組立てのみで、新しい代数は
  ない。リプシッツ定数 (1 + K) * M は 2c-10 で sympy 照合済み。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set
open CFT.Goursat

namespace CFT.E2

/-- (a) 係数の長方形上の bound: 背景場の正則性から、係数行列 A・B・C の
    各成分はコンパクトな長方形の上で一つの M で抑えられる。 -/
theorem e2_diff_coeff_rect_bound {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hreg : E2BackgroundReg F) :
    ∃ M, 0 ≤ M ∧ ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M := by
  have hA : ∀ i j, ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M := fun i j =>
    e2_continuousOn_bounded_rect ha hb (e2_diff_coeffA_cont hreg i j).continuousOn
  have hB : ∀ i j, ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffB F i j u v| ≤ M := fun i j =>
    e2_continuousOn_bounded_rect ha hb (e2_diff_coeffB_cont hreg i j).continuousOn
  have hC : ∀ i j, ∃ M, 0 ≤ M ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffC F i j u v| ≤ M := fun i j =>
    e2_continuousOn_bounded_rect ha hb (e2_diff_coeffC_cont hreg i j).continuousOn
  choose MA hMA hMA' using hA
  choose MB hMB hMB' using hB
  choose MC hMC hMC' using hC
  refine ⟨∑ i, ∑ j, (MA i j + MB i j + MC i j), ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact add_nonneg (add_nonneg (hMA i j) (hMB i j)) (hMC i j)
  · intro i j u hu v hv
    have hnonneg : ∀ i j, 0 ≤ MA i j + MB i j + MC i j :=
      fun i j => add_nonneg (add_nonneg (hMA i j) (hMB i j)) (hMC i j)
    have hsum : MA i j + MB i j + MC i j
        ≤ ∑ i, ∑ j, (MA i j + MB i j + MC i j) :=
      le_trans
        (Finset.single_le_sum (fun j _ => hnonneg i j) (Finset.mem_univ j))
        (Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg (fun j _ => hnonneg i j)) (Finset.mem_univ i))
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans (hMA' i j u hu v hv)
        (le_trans (by linarith [hMB i j, hMC i j]) hsum)
    · exact le_trans (hMB' i j u hu v hv)
        (le_trans (by linarith [hMA i j, hMC i j]) hsum)
    · exact le_trans (hMC' i j u hu v hv)
        (le_trans (by linarith [hMA i j, hMB i j]) hsum)

/-- (a') 因子 −2·Om/r の長方形上の bound。 -/
theorem e2_diff_factor_rect_bound {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hreg : E2BackgroundReg F) :
    ∃ K, 0 ≤ K ∧ ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |-2 * F.Om u v / F.r u v| ≤ K :=
  e2_continuousOn_bounded_rect ha hb (e2_diff_factor_cont hreg).continuousOn

/-- (b) 係数の clamp: (u, v) を `projIcc` で長方形 [0, a]×[0, b] に
    射影してから係数を評価する。 -/
noncomputable def e2ClampCoeff (A : Fin 3 → Fin 3 → ℝ → ℝ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Fin 3 → Fin 3 → ℝ → ℝ → ℝ :=
  fun i j u v => A i j (projIcc 0 a ha u : ℝ) (projIcc 0 b hb v : ℝ)

/-- clamp した係数の連続性: 係数が連続なら clamp しても連続
    (`continuous_projIcc` との合成)。 -/
theorem e2_clampCoeff_cont {A : Fin 3 → Fin 3 → ℝ → ℝ → ℝ}
    (hA : ∀ i j, Continuous (Function.uncurry (A i j)))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : Fin 3) :
    Continuous (Function.uncurry (e2ClampCoeff A a b ha hb i j)) := by
  have hclamp : Continuous fun p : ℝ × ℝ =>
      ((projIcc 0 a ha p.1 : ℝ), (projIcc 0 b hb p.2 : ℝ)) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prod_mk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  exact (hA i j).comp hclamp

/-- 長方形の上では clamp は何もしない。 -/
theorem e2_clampCoeff_eq_of_mem {A : Fin 3 → Fin 3 → ℝ → ℝ → ℝ} (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : Fin 3)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    e2ClampCoeff A a b ha hb i j u v = A i j u v := by
  show A i j (projIcc 0 a ha u : ℝ) (projIcc 0 b hb v : ℝ) = A i j u v
  rw [projIcc_of_mem ha hu, projIcc_of_mem hb hv]

/-- (c) clamp した右辺: `goursat_exists_uv` の 5 つ組の形にパッケージしたもの。 -/
noncomputable def e2DiffFRect (F : CFT.Wedge.WedgeFields) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Fin 3 → (ℝ × ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ :=
  fun i q => e2DiffRHS (e2ClampCoeff (e2DiffEffA F) a b ha hb)
    (e2ClampCoeff (e2DiffEffB F) a b ha hb)
    (e2ClampCoeff (e2DiffEffC F) a b ha hb)
    i q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- clamp した右辺の連続性 (背景場の正則性から)。 -/
theorem e2_diff_FRect_cont {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hreg : E2BackgroundReg F) (i : Fin 3) :
    Continuous (e2DiffFRect F a b ha hb i) :=
  e2_diff_RHS_cont
    (fun i j => e2_clampCoeff_cont (e2_diff_effA_cont hreg) a b ha hb i j)
    (fun i j => e2_clampCoeff_cont (e2_diff_effB_cont hreg) a b ha hb i j)
    (fun i j => e2_clampCoeff_cont (e2_diff_effC_cont hreg) a b ha hb i j) i

/-- 点ごとの実効 bound: ある点での元の係数の bound M と因子の bound K から、
    その点での実効係数の各成分は (1 + K) * M で抑えられる。
    (`e2_diff_F_lipschitz_eff` の hA/hB/hC の部分を点ごとの補題として
    切り出したもの。) -/
theorem e2_diff_eff_bound_at {F : CFT.Wedge.WedgeFields} {M K : ℝ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) {u v : ℝ}
    (hbound : ∀ i j,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : |-2 * F.Om u v / F.r u v| ≤ K) :
    ∀ i j, |e2DiffEffA F i j u v| ≤ (1 + K) * M
      ∧ |e2DiffEffB F i j u v| ≤ (1 + K) * M
      ∧ |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
  have hA : ∀ i j, |e2DiffEffA F i j u v| ≤ (1 + K) * M := by
    apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
      first
        | (rw [e2DiffEffA_row0]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _).1)
        | (rw [e2DiffEffA_row1]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _).1)
        | (rw [e2DiffEffA_row2_col0]
           exact e2_abs_add_fac_mul_le hM hK (hbound 2 0).1 (hbound 0 0).1 hfac)
        | (rw [e2DiffEffA_row2_col1]
           exact e2_abs_add_fac_mul_le hM hK (hbound 2 1).1 (hbound 0 1).1 hfac)
        | (rw [e2DiffEffA_row2_col2]
           exact e2_abs_add_fac_mul_le hM hK (hbound 2 2).1 (hbound 0 2).1 hfac)
  have hB : ∀ i j, |e2DiffEffB F i j u v| ≤ (1 + K) * M := by
    apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
      first
        | (rw [e2DiffEffB_row0]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _).2.1)
        | (rw [e2DiffEffB_row1]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _).2.1)
        | (rw [e2DiffEffB_row2_col0]
           exact e2_abs_fac_mul_le hM hK (hbound 0 0).2.1 hfac)
        | (rw [e2DiffEffB_row2_col1]
           show |(0:ℝ)| ≤ (1 + K) * M
           rw [abs_zero]
           exact mul_nonneg (by linarith) hM)
        | (rw [e2DiffEffB_row2_col2]
           exact e2_abs_le_one_add_mul hM hK (hbound 2 2).2.1)
  have hC : ∀ i j, |e2DiffEffC F i j u v| ≤ (1 + K) * M := by
    apply e2_forall_fin_three <;> apply e2_forall_fin_three <;>
      first
        | (rw [e2DiffEffC_row0]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _).2.2)
        | (rw [e2DiffEffC_row1]
           exact e2_abs_le_one_add_mul hM hK (hbound _ _).2.2)
        | (rw [e2DiffEffC_row2_col0]
           exact e2_abs_fac_mul_le hM hK (hbound 0 0).2.2 hfac)
        | (rw [e2DiffEffC_row2_col1]
           show |(0:ℝ)| ≤ (1 + K) * M
           rw [abs_zero]
           exact mul_nonneg (by linarith) hM)
        | (rw [e2DiffEffC_row2_col2]
           exact e2_abs_le_one_add_mul hM hK (hbound 2 2).2.2)
  exact fun i j => ⟨hA i j, hB i j, hC i j⟩

/-- clamp した右辺のリプシッツ評価 (長方形上の bound だけから):
    各点 (u, v) での clamp 先は長方形の中にあるので、長方形上の bound が
    そのまま点ごとの実効 bound になる。 -/
theorem e2_diff_FRect_lipschitz {F : CFT.Wedge.WedgeFields} {a b M K : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hbound : ∀ i j, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2DiffCoeffA F i j u v| ≤ M ∧ |e2DiffCoeffB F i j u v| ≤ M
        ∧ |e2DiffCoeffC F i j u v| ≤ M)
    (hfac : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, |-2 * F.Om u v / F.r u v| ≤ K)
    (i : Fin 3) (u v : ℝ) (x1 y1 z1 x2 y2 z2 : Fin 3 → ℝ) :
    |e2DiffFRect F a b ha hb i (u, v, x1, y1, z1)
        - e2DiffFRect F a b ha hb i (u, v, x2, y2, z2)|
      ≤ ((1 + K) * M)
        * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|) := by
  have hM' : 0 ≤ (1 + K) * M := mul_nonneg (by linarith) hM
  have heff : ∀ i j, |e2ClampCoeff (e2DiffEffA F) a b ha hb i j u v| ≤ (1 + K) * M
      ∧ |e2ClampCoeff (e2DiffEffB F) a b ha hb i j u v| ≤ (1 + K) * M
      ∧ |e2ClampCoeff (e2DiffEffC F) a b ha hb i j u v| ≤ (1 + K) * M := by
    intro i j
    have h := e2_diff_eff_bound_at hM hK
      (u := (projIcc 0 a ha u : ℝ)) (v := (projIcc 0 b hb v : ℝ))
      (fun i j => hbound i j _ (projIcc 0 a ha u).2 _ (projIcc 0 b hb v).2)
      (hfac _ (projIcc 0 a ha u).2 _ (projIcc 0 b hb v).2) i j
    exact h
  show |e2DiffRHS (e2ClampCoeff (e2DiffEffA F) a b ha hb)
        (e2ClampCoeff (e2DiffEffB F) a b ha hb)
        (e2ClampCoeff (e2DiffEffC F) a b ha hb) i u v x1 y1 z1
      - e2DiffRHS (e2ClampCoeff (e2DiffEffA F) a b ha hb)
        (e2ClampCoeff (e2DiffEffB F) a b ha hb)
        (e2ClampCoeff (e2DiffEffC F) a b ha hb) i u v x2 y2 z2|
      ≤ ((1 + K) * M) * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|)
  exact e2_diff_rhs_lipschitz_pointwise hM' heff

/-- 長方形の上では clamp した右辺は元の右辺と一致する。 -/
theorem e2_diff_FRect_eq_of_mem {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : Fin 3) {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b)
    (x1 y1 z1 : Fin 3 → ℝ) :
    e2DiffFRect F a b ha hb i (u, v, x1, y1, z1) = e2DiffRHSof F i u v x1 y1 z1 := by
  have hA : ∀ j, e2ClampCoeff (e2DiffEffA F) a b ha hb i j u v
      = e2DiffEffA F i j u v :=
    fun j => e2_clampCoeff_eq_of_mem a b ha hb i j hu hv
  have hB : ∀ j, e2ClampCoeff (e2DiffEffB F) a b ha hb i j u v
      = e2DiffEffB F i j u v :=
    fun j => e2_clampCoeff_eq_of_mem a b ha hb i j hu hv
  have hC : ∀ j, e2ClampCoeff (e2DiffEffC F) a b ha hb i j u v
      = e2DiffEffC F i j u v :=
    fun j => e2_clampCoeff_eq_of_mem a b ha hb i j hu hv
  show e2DiffRHS (e2ClampCoeff (e2DiffEffA F) a b ha hb)
        (e2ClampCoeff (e2DiffEffB F) a b ha hb)
        (e2ClampCoeff (e2DiffEffC F) a b ha hb) i u v x1 y1 z1
      = e2DiffRHS (e2DiffEffA F) (e2DiffEffB F) (e2DiffEffC F) i u v x1 y1 z1
  unfold e2DiffRHS
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j, hB j, hC j]

/-- (d) 微分した線形 Goursat 系の解の存在 (長方形への局所化版):
    背景場の正則性だけを仮定して、長方形 [0, a]×[0, b] の上で三つ組
    (p, q, s) の混合 C² 解が存在し、与えられた特性データをもつ。
    方程式は長方形の上でのみ元の右辺の形で成り立つ。
    特性データは一般の仮定として置く (2c-7 の光線データへの特殊化と
    その C¹ 性は残る)。 -/
theorem e2_diff_system_exists_rect {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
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
  obtain ⟨M, hM, hbound⟩ := e2_diff_coeff_rect_bound ha hb hreg
  obtain ⟨K, hK, hfac⟩ := e2_diff_factor_rect_bound ha hb hreg
  have hL : 0 ≤ (1 + K) * M := mul_nonneg (by linarith) hM
  have hFcont : ∀ i, Continuous (e2DiffFRect F a b ha hb i) :=
    fun i => e2_diff_FRect_cont ha hb hreg i
  have hF : ∀ i u v x1 y1 z1 x2 y2 z2,
      |e2DiffFRect F a b ha hb i (u, v, x1, y1, z1)
          - e2DiffFRect F a b ha hb i (u, v, x2, y2, z2)|
        ≤ ((1 + K) * M)
          * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|) :=
    fun i u v x1 y1 z1 x2 y2 z2 =>
      e2_diff_FRect_lipschitz ha hb hM hK hbound hfac i u v x1 y1 z1 x2 y2 z2
  obtain ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, hEq⟩ :=
    goursat_exists_uv ha hb hL (e2DiffFRect F a b ha hb) hF hFcont
      φ ψ φ' ψ' hφ hψ hφc hψc h00
  exact ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, fun i u hu v hv =>
    (hEq i u hu v hv).trans (e2_diff_FRect_eq_of_mem ha hb i hu hv _ _ _)⟩

end CFT.E2
