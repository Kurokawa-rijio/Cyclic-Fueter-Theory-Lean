import CFT.Junction.E2GoursatUV
import CFT.Junction.E2DiffSystemRect

/-
  R1-5 の局所化・第6段 (2026-12-03 08:26 深掘り):
  Goursat 存在定理の長方形版 (特性データの C¹ 性を区間の上だけに弱めた版)。

  ## 監査の結論 (Uof_C2 は φ'・ψ' を [0,a]・[0,b] の外で使うか)
  答えは「使う」。`Uof_C2` (GoursatExistence.lean) の証明は
    (i) `GlobalC2` の結論が平面全体の主張であること (φ・φ' の連続性と
        微分をすべての点で使う)、
    (ii) `Uuof`/`Uvof` の定義そのものが φ'(u)・ψ'(v) を任意の u・v で評価すること、
    (iii) `goursat_exists_uv` の結論の境界データがすべての u・v についての
        等式であること、
  の三つの意味で区間の外のデータに依存する。
  しかし依存は「取り除ける」ものである。固定点の構成で実際に使われるのは
  長方形の上の点だけで、次が成り立つ:
    - 写像 T は `C(Rect a b, ℝ)` の上で定義され、`GofUV` は長方形の点でのみ
      評価される (縮小性の評価も長方形の点のみ)。
    - `primUV`/`primV`/`primU` は (u,v) ∈ [0,a]×[0,b] では [0,u]×[0,v] の
      上の積分で、wz は長方形の上の z で決まる。
    - 最終的な方程式と境界データは長方形の上でのみ主張される。
  したがって、区間の上のデータから平面全体への C¹ 拡張を作り、既存の大域版
  `goursat_exists_uv` を適用して長方形に制限すれば、長方形版が得られる。
  拡張は接線による線形外挿ではなく、導関数を clamp した不定積分
    φ̃(x) = φ(0) + ∫₀ˣ φ'(projIcc 0 a · t) dt
  で与える。こうすると接点での微分可能性の議論が要らず、微分積分学の
  基本定理 (FTC) がすべての点での HasDerivAt を直接与える。
  構成の具体例 (φ = x² on [0,1]、φ = sin x on [0,π/2]) は sympy で
  厳密に照合済み (/tmp/r1_rect_ext_check.py、全 13 件 OK)。

  ## この段で閉じたもの
  (a) `c1Ext` とその三つの補題: 拡張の導関数の連続性、すべての点での
      HasDerivAt、区間の上での元データとの一致。[PROVED]
  (b) `goursat_exists_uv_rect`: 特性データの C¹ 性を区間の上だけに弱めた
      Goursat 存在定理 (u,v) 依存版。[PROVED]
  (c) `e2_diff_system_exists_rect_data`: 微分した系の存在定理の、区間の
      データ版。2c-13 の証明をそのまま写し、Goursat の呼び出しだけ
      (b) に置き換えたもの。[PROVED]

  残り: 首の光線データの C¹ 性の区間版 (`e2_diff_ray_data_c1` の
  `WedgeEqsOn` 版)。それが済めば (c) に渡して `e2_du_eq_of_globalC2`
  の `WedgeEqsOn` 版が作れ、R1-5 の局所化が完了する。
  Volterra B2・B3・B4 の局所化と、実際の解の GlobalC2 の露出も残る。
-/

open Real Set
open CFT.Goursat

namespace CFT.Goursat

/-- 区間 [0, a] 上の C¹ データ (φ, φ') の、導関数を clamp した不定積分による
    平面全体への C¹ 拡張。区間の上では φ に一致し、導関数は φ' を clamp した
    ものになる。 -/
noncomputable def c1Ext {a : ℝ} (ha : 0 ≤ a) (φ φ' : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ 0 + ∫ t in (0:ℝ)..x, φ' (projIcc 0 a ha t : ℝ)

/-- clamp した導関数は平面全体で連続 (φ' が区間の上で連続なら)。 -/
theorem c1Ext_derivFn_cont {a : ℝ} (ha : 0 ≤ a) {φ' : ℝ → ℝ}
    (hφc : ContinuousOn φ' (Icc (0:ℝ) a)) :
    Continuous fun t : ℝ => φ' (projIcc 0 a ha t : ℝ) := by
  have hclamp : Continuous fun t : ℝ => (projIcc 0 a ha t : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  exact hφc.comp_continuous hclamp (fun t => (projIcc 0 a ha t).2)

/-- 拡張はすべての点で微分可能で、導関数は clamp した φ' (FTC)。 -/
theorem c1Ext_hasDerivAt {a : ℝ} (ha : 0 ≤ a) {φ φ' : ℝ → ℝ}
    (hφc : ContinuousOn φ' (Icc (0:ℝ) a)) (x : ℝ) :
    HasDerivAt (c1Ext ha φ φ') (φ' (projIcc 0 a ha x : ℝ)) x := by
  have hg : Continuous fun t : ℝ => φ' (projIcc 0 a ha t : ℝ) :=
    c1Ext_derivFn_cont ha hφc
  show HasDerivAt (fun u => φ 0 + ∫ t in (0:ℝ)..u, φ' (projIcc 0 a ha t : ℝ))
    (φ' (projIcc 0 a ha x : ℝ)) x
  exact (hg.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (φ 0)

/-- 拡張は区間 [0, a] の上では元の φ に一致する (FTC-2)。 -/
theorem c1Ext_eq_of_mem {a : ℝ} (ha : 0 ≤ a) {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (0:ℝ) a, HasDerivWithinAt φ (φ' x) (Icc (0:ℝ) a) x)
    (hφc : ContinuousOn φ' (Icc (0:ℝ) a))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) a) :
    c1Ext ha φ φ' x = φ x := by
  have hIoo : ∀ t ∈ Ioo (0:ℝ) x, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht' : t ∈ Ioo (0:ℝ) a := ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
    exact (hφ t ⟨ht'.1.le, ht'.2.le⟩).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  have hφcont : ContinuousOn φ (Icc (0:ℝ) x) := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hx.2⟩
    exact (hφ t ht').continuousWithinAt.mono (Set.Icc_subset_Icc le_rfl hx.2)
  have hcont' : ContinuousOn φ' (uIcc (0:ℝ) x) := by
    rw [uIcc_of_le hx.1]
    exact hφc.mono (Set.Icc_subset_Icc le_rfl hx.2)
  have hint : IntervalIntegrable φ' MeasureTheory.volume (0:ℝ) x :=
    hcont'.intervalIntegrable
  have hcongr : ∫ t in (0:ℝ)..x, φ' (projIcc 0 a ha t : ℝ)
      = ∫ t in (0:ℝ)..x, φ' t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc (0:ℝ) x := by rwa [uIcc_of_le hx.1] at ht
    have htA : t ∈ Icc (0:ℝ) a := ⟨htI.1, le_trans htI.2 hx.2⟩
    show φ' (projIcc 0 a ha t : ℝ) = φ' t
    rw [projIcc_of_mem ha htA]
  have hFTC : ∫ t in (0:ℝ)..x, φ' t = φ x - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hφcont hIoo hint
  show φ 0 + ∫ t in (0:ℝ)..x, φ' (projIcc 0 a ha t : ℝ) = φ x
  rw [hcongr, hFTC]
  ring

end CFT.Goursat

namespace CFT.E2

/-- 特性初期値問題 (Goursat 問題) の存在・(u, v) 依存版の長方形版:
    特性データの C¹ 性を区間 [0, a]・[0, b] の上だけに弱めたもの。
    証明は `c1Ext` による C¹ 拡張に大域版 `goursat_exists_uv` を適用し、
    結論を長方形に制限するだけである。 -/
theorem goursat_exists_uv_rect {n : ℕ} {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (F : Fin n → (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) → ℝ)
    (hF : ∀ i u v x1 y1 z1 x2 y2 z2,
      |F i (u, v, x1, y1, z1) - F i (u, v, x2, y2, z2)|
        ≤ L * ∑ j, (|x1 j - x2 j| + |y1 j - y2 j| + |z1 j - z2 j|))
    (hFcont : ∀ i, Continuous (F i))
    (φ ψ φ' ψ' : Fin n → ℝ → ℝ)
    (hφ : ∀ i, ∀ x ∈ Icc (0:ℝ) a, HasDerivWithinAt (φ i) (φ' i x) (Icc (0:ℝ) a) x)
    (hψ : ∀ i, ∀ x ∈ Icc (0:ℝ) b, HasDerivWithinAt (ψ i) (ψ' i x) (Icc (0:ℝ) b) x)
    (hφc : ∀ i, ContinuousOn (φ' i) (Icc (0:ℝ) a))
    (hψc : ∀ i, ContinuousOn (ψ' i) (Icc (0:ℝ) b))
    (h00 : ∀ i, φ i 0 = ψ i 0) :
    ∃ U Uu Uv Uuv : Fin n → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i, ∀ u ∈ Icc (0:ℝ) a, U i u 0 = φ i u)
      ∧ (∀ i, ∀ v ∈ Icc (0:ℝ) b, U i 0 v = ψ i v)
      ∧ ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        Uuv i u v = F i (u, v, fun j => U j u v, fun j => Uu j u v, fun j => Uv j u v) := by
  obtain ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, hEq⟩ :=
    goursat_exists_uv ha hb hL F hF hFcont
      (fun i => CFT.Goursat.c1Ext ha (φ i) (φ' i))
      (fun i => CFT.Goursat.c1Ext hb (ψ i) (ψ' i))
      (fun i => fun t => φ' i (projIcc 0 a ha t : ℝ))
      (fun i => fun t => ψ' i (projIcc 0 b hb t : ℝ))
      (fun i x => CFT.Goursat.c1Ext_hasDerivAt ha (hφc i) x)
      (fun i x => CFT.Goursat.c1Ext_hasDerivAt hb (hψc i) x)
      (fun i => CFT.Goursat.c1Ext_derivFn_cont ha (hφc i))
      (fun i => CFT.Goursat.c1Ext_derivFn_cont hb (hψc i))
      (fun i => by
        have e1 : CFT.Goursat.c1Ext ha (φ i) (φ' i) 0 = φ i 0 := by
          show φ i 0 + ∫ t in (0:ℝ)..(0:ℝ), φ' i (projIcc 0 a ha t : ℝ) = φ i 0
          simp
        have e2 : CFT.Goursat.c1Ext hb (ψ i) (ψ' i) 0 = ψ i 0 := by
          show ψ i 0 + ∫ t in (0:ℝ)..(0:ℝ), ψ' i (projIcc 0 b hb t : ℝ) = ψ i 0
          simp
        show CFT.Goursat.c1Ext ha (φ i) (φ' i) 0 = CFT.Goursat.c1Ext hb (ψ i) (ψ' i) 0
        rw [e1, e2]; exact h00 i)
  exact ⟨U, Uu, Uv, Uuv, hC2,
    fun i u hu => (hU0 i u).trans (CFT.Goursat.c1Ext_eq_of_mem ha (hφ i) (hφc i) hu),
    fun i v hv => (hV0 i v).trans (CFT.Goursat.c1Ext_eq_of_mem hb (hψ i) (hψc i) hv),
    fun i u hu v hv => hEq i u hu v hv⟩

/-- 微分した線形 Goursat 系の解の存在 (長方形への局所化版・区間のデータ版):
    2c-13 `e2_diff_system_exists_rect` の、特性データの C¹ 性を区間の上
    だけに弱めたもの。証明は 2c-13 と同じで、Goursat の呼び出しだけ
    `goursat_exists_uv_rect` に置き換える。 -/
theorem e2_diff_system_exists_rect_data {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hreg : E2BackgroundReg F)
    (φ ψ φ' ψ' : Fin 3 → ℝ → ℝ)
    (hφ : ∀ i, ∀ x ∈ Icc (0:ℝ) a, HasDerivWithinAt (φ i) (φ' i x) (Icc (0:ℝ) a) x)
    (hψ : ∀ i, ∀ x ∈ Icc (0:ℝ) b, HasDerivWithinAt (ψ i) (ψ' i x) (Icc (0:ℝ) b) x)
    (hφc : ∀ i, ContinuousOn (φ' i) (Icc (0:ℝ) a))
    (hψc : ∀ i, ContinuousOn (ψ' i) (Icc (0:ℝ) b))
    (h00 : ∀ i, φ i 0 = ψ i 0) :
    ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i, ∀ u ∈ Icc (0:ℝ) a, U i u 0 = φ i u)
      ∧ (∀ i, ∀ v ∈ Icc (0:ℝ) b, U i 0 v = ψ i v)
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
    goursat_exists_uv_rect ha hb hL (e2DiffFRect F a b ha hb) hF hFcont
      φ ψ φ' ψ' hφ hψ hφc hψc h00
  exact ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, fun i u hu v hv =>
    (hEq i u hu v hv).trans (e2_diff_FRect_eq_of_mem ha hb i hu hv _ _ _)⟩

end CFT.E2
