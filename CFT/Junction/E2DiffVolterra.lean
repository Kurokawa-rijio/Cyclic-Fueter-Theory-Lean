import CFT.Foundations.CharacteristicGronwall

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第3部 (E2-2c-16b-3) (2026-11-23 日中):
  残差と差分 δ := 候補 − F の連立 Volterra 系による一意性 (D ≡ 0 かつ δ ≡ 0)
  のうち、Gronwall 核心部。

  16b の細分 (更新):
  - 16b-1 [済]: 残差の定義と首の光線上の消滅 D(0, v) = 0。
  - 16b-2 [済]: 残差の u 微分の公式 (r・W・Om 三行とも係数差の形)。
  - 16b-3 [この段]: 連立 Volterra 系の一意性。合成量
        W(u,v) := Σ_i (|δ_i| + |Duδ_i| + |Dvδ_i| + |D_i|)
      が、長方形 [0,a]×[0,b] の上で四つの積分評価
        (B1) |δ_i(u,v)| ≤ ∫_0^u |Duδ_i(t,v)| dt
        (B2) |Duδ_i(u,v)| ≤ ∫_0^v (|D_i(u,s)| + L·W(u,s)) ds
        (B3) |Dvδ_i(u,v)| ≤ ∫_0^u (|D_i(t,v)| + L·W(t,v)) dt
        (B4) |D_i(u,v)| ≤ ∫_0^u L·W(t,v) dt
      をみたせば W ≡ 0、したがって δ ≡ 0 かつ D ≡ 0 (Duδ・Dvδ も 0)。
      証明は `CFT.CharGronwall.char_gronwall_on` への帰着で、定数は
      K = 6(1+L) (sympy で照合: /tmp/e2_2c16b3_check.py)。
  - 16b-3b [次回以降]: B1〜B4 の導出。B1 は FTC (`e2_volterra_ftc_u`)
      と δ(0,v) = 0 (候補 = 首データ) から、B4 は 16b-2 の公式と
      係数差のリプシッツ評価から、B2・B3 は Duv δ = D + (rhs(候補) − rhs(F))
      と rhs の差のリプシッツ評価から。係数差・rhs 差のリプシッツ評価
      (多変数の平均値定理、有理関数) が残る核心。
  - 16b-4 [次回以降]: 組立て (候補が WedgeEvolutionEqs を満たすこと)。
  - 16c [次回以降]: 元の系の一意性 (4-7) への帰着により候補 = F、
    すなわち実際の 1 階微分 = U、C² 性の導出。

  注意: Du D は残差だけの斉次方程式にはならない (16b-1 の発見)。
  係数差は (δ, Duδ, Dvδ) の線形結合 (+ 二次項) であるため、
  伝播は (δ, D) の連立系として扱い、上の四つの評価がその形である。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 切片の連続性 (u 固定・v 方向)。`char_gronwall_on` の hc1 と同じ形。 -/
theorem e2_continuousOn_slice_v {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) a) :
    ContinuousOn (fun s => g x s) (Icc (0:ℝ) b) :=
  hg.comp (continuousOn_const.prod continuousOn_id) (fun s hs => Set.mk_mem_prod hx hs)

/-- 切片の連続性 (v 固定・u 方向)。`char_gronwall_on` の hc2 と同じ形。 -/
theorem e2_continuousOn_slice_u {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (y : ℝ) (hy : y ∈ Icc (0:ℝ) b) :
    ContinuousOn (fun t => g t y) (Icc (0:ℝ) a) :=
  hg.comp (continuousOn_id.prod continuousOn_const) (fun t ht => Set.mk_mem_prod ht hy)

/-- FTC による絶対値の評価: g(0) = 0 なら |g u| ≤ ∫_0^u |g'|。
    B1 (δ の評価) と B4 の FTC 部分で使う。 -/
theorem e2_volterra_ftc_u {g g' : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hg : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume 0 u)
    (hg0 : g 0 = 0) :
    |g u| ≤ ∫ t in (0:ℝ)..u, |g' t| := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hg'
  rw [hg0, sub_zero] at h
  have hnn : 0 ≤ ∫ t in (0:ℝ)..u, |g' t| :=
    intervalIntegral.integral_nonneg hu (fun t ht => abs_nonneg _)
  calc |g u| = |∫ t in (0:ℝ)..u, g' t| := by rw [h]
    _ ≤ ∫ t in (0:ℝ)..u, |g' t| := by
        have hh := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
          (f := g') (g := fun t => |g' t|)
          (Filter.Eventually.of_forall (fun t => le_of_eq (Real.norm_eq_abs _))) (hg'.abs)
        simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hh

/-- 合成量 W(u,v) := Σ_i (|δ_i| + |Duδ_i| + |Dvδ_i| + |D_i|)。 -/
noncomputable def e2VolterraW (δ duδ dvδ D : Fin 3 → ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i, (|δ i u v| + |duδ i u v| + |dvδ i u v| + |D i u v|)

/-- W は各成分の絶対値を上から抑える。 -/
theorem e2_volterraW_ge_component {δ duδ dvδ D : Fin 3 → ℝ → ℝ → ℝ}
    (i : Fin 3) (u v : ℝ) :
    |δ i u v| ≤ e2VolterraW δ duδ dvδ D u v ∧
    |duδ i u v| ≤ e2VolterraW δ duδ dvδ D u v ∧
    |dvδ i u v| ≤ e2VolterraW δ duδ dvδ D u v ∧
    |D i u v| ≤ e2VolterraW δ duδ dvδ D u v := by
  have hnn : ∀ j, 0 ≤ |δ j u v| + |duδ j u v| + |dvδ j u v| + |D j u v| :=
    fun j => by positivity
  have hle : |δ i u v| + |duδ i u v| + |dvδ i u v| + |D i u v|
      ≤ e2VolterraW δ duδ dvδ D u v := by
    unfold e2VolterraW
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have h1 := abs_nonneg (δ i u v)
  have h2 := abs_nonneg (duδ i u v)
  have h3 := abs_nonneg (dvδ i u v)
  have h4 := abs_nonneg (D i u v)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- (δ, D) の連立 Volterra 系の一意性 (Gronwall 核心部):
    四つの積分評価 (B1)〜(B4) をみたせば、長方形の上で
    δ ≡ 0、D ≡ 0 (Duδ・Dvδ も 0)。 -/
theorem e2_volterra_unique {a b L : ℝ}
    {δ duδ dvδ D : Fin 3 → ℝ → ℝ → ℝ}
    (hL : 0 ≤ L)
    (hδ : ∀ i, ContinuousOn (Function.uncurry (δ i)) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hdu : ∀ i, ContinuousOn (Function.uncurry (duδ i)) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hdv : ∀ i, ContinuousOn (Function.uncurry (dvδ i)) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hD : ∀ i, ContinuousOn (Function.uncurry (D i)) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b))
    (hB1 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |δ i u v| ≤ ∫ t in (0:ℝ)..u, |duδ i t v|)
    (hB2 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |duδ i u v| ≤ ∫ s in (0:ℝ)..v, (|D i u s| + L * e2VolterraW δ duδ dvδ D u s))
    (hB3 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |dvδ i u v| ≤ ∫ t in (0:ℝ)..u, (|D i t v| + L * e2VolterraW δ duδ dvδ D t v))
    (hB4 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |D i u v| ≤ ∫ t in (0:ℝ)..u, L * e2VolterraW δ duδ dvδ D t v) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      δ i u v = 0 ∧ D i u v = 0 ∧ duδ i u v = 0 ∧ dvδ i u v = 0 := by
  -- W の連続性
  have hW : ContinuousOn (Function.uncurry (e2VolterraW δ duδ dvδ D))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := by
    have hterm : ∀ i, ContinuousOn
        (fun p : ℝ × ℝ => |δ i p.1 p.2| + |duδ i p.1 p.2| + |dvδ i p.1 p.2| + |D i p.1 p.2|)
        (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) := fun i =>
      (((hδ i).abs.add (hdu i).abs).add (hdv i).abs).add (hD i).abs
    show ContinuousOn
      (fun p : ℝ × ℝ => ∑ i, (|δ i p.1 p.2| + |duδ i p.1 p.2| + |dvδ i p.1 p.2| + |D i p.1 p.2|))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
    exact continuousOn_finset_sum Finset.univ (fun i _ => hterm i)
  -- W の非負性
  have hWnn : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      0 ≤ e2VolterraW δ duδ dvδ D u v := by
    intro u _ v _
    show 0 ≤ ∑ i, (|δ i u v| + |duδ i u v| + |dvδ i u v| + |D i u v|)
    exact Finset.sum_nonneg (fun i _ => by positivity)
  -- 各成分 ≤ W
  have hge : ∀ i u v, |δ i u v| ≤ e2VolterraW δ duδ dvδ D u v ∧
      |duδ i u v| ≤ e2VolterraW δ duδ dvδ D u v ∧
      |dvδ i u v| ≤ e2VolterraW δ duδ dvδ D u v ∧
      |D i u v| ≤ e2VolterraW δ duδ dvδ D u v :=
    fun i u v => e2_volterraW_ge_component i u v
  -- 切片の区間可積分性
  have hint : ∀ (g : Fin 3 → ℝ → ℝ → ℝ),
      (∀ i, ContinuousOn (Function.uncurry (g i)) (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)) →
      ∀ i, ∀ x ∈ Icc (0:ℝ) a, ∀ y ∈ Icc (0:ℝ) b,
        IntervalIntegrable (fun t => |g i t y|) volume 0 x ∧
        IntervalIntegrable (fun s => |g i x s|) volume 0 y := by
    intro g hg i x hx y hy
    constructor
    · exact ((e2_continuousOn_slice_u (hg i) y hy).abs.mono
        (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    · exact ((e2_continuousOn_slice_v (hg i) x hx).abs.mono
        (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
  have hintW : ∀ x ∈ Icc (0:ℝ) a, ∀ y ∈ Icc (0:ℝ) b,
      IntervalIntegrable (fun t => e2VolterraW δ duδ dvδ D t y) volume 0 x ∧
      IntervalIntegrable (fun s => e2VolterraW δ duδ dvδ D x s) volume 0 y := by
    intro x hx y hy
    constructor
    · exact ((e2_continuousOn_slice_u hW y hy).mono
        (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    · exact ((e2_continuousOn_slice_v hW x hx).mono
        (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
  -- Gronwall への帰着: W ≤ K * (∫_v W + ∫_u W)、K = 6(1+L)
  have hKineq : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2VolterraW δ duδ dvδ D u v ≤ 6 * (1 + L) *
        ((∫ s in (0:ℝ)..v, e2VolterraW δ duδ dvδ D u s) +
         ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v) := by
    intro u hu v hv
    have hIu : 0 ≤ ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v :=
      intervalIntegral.integral_nonneg hu.1
        (fun t ht => hWnn t ⟨ht.1, ht.2.trans hu.2⟩ v hv)
    have hIv : 0 ≤ ∫ s in (0:ℝ)..v, e2VolterraW δ duδ dvδ D u s :=
      intervalIntegral.integral_nonneg hv.1
        (fun s hs => hWnn u hu s ⟨hs.1, hs.2.trans hv.2⟩)
    -- 各成分の評価
    have hci : ∀ i, |δ i u v| + |duδ i u v| + |dvδ i u v| + |D i u v|
        ≤ (2 + 2 * L) * (∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v)
          + (1 + L) * (∫ s in (0:ℝ)..v, e2VolterraW δ duδ dvδ D u s) := by
      intro i
      have e1 : |δ i u v| ≤ ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v :=
        (hB1 i u hu v hv).trans (intervalIntegral.integral_mono_on hu.1
          (hint duδ hdu i u hu v hv).1 (hintW u hu v hv).1
          (fun t ht => (hge i t v).2.1))
      have e2 : |duδ i u v| ≤ (1 + L) * ∫ s in (0:ℝ)..v, e2VolterraW δ duδ dvδ D u s := by
        have hmono : ∫ s in (0:ℝ)..v, (|D i u s| + L * e2VolterraW δ duδ dvδ D u s)
            ≤ ∫ s in (0:ℝ)..v, (1 + L) * e2VolterraW δ duδ dvδ D u s :=
          intervalIntegral.integral_mono_on hv.1
            ((hint D hD i u hu v hv).2.add ((hintW u hu v hv).2.const_mul L))
            ((hintW u hu v hv).2.const_mul (1 + L))
            (fun s hs => by
              have hDs := (hge i u s).2.2.2
              linarith [hDs])
        have hcm : ∫ s in (0:ℝ)..v, (1 + L) * e2VolterraW δ duδ dvδ D u s
            = (1 + L) * ∫ s in (0:ℝ)..v, e2VolterraW δ duδ dvδ D u s :=
          intervalIntegral.integral_const_mul _ _
        exact (hB2 i u hu v hv).trans (hmono.trans_eq hcm)
      have e3 : |dvδ i u v| ≤ (1 + L) * ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v := by
        have hmono : ∫ t in (0:ℝ)..u, (|D i t v| + L * e2VolterraW δ duδ dvδ D t v)
            ≤ ∫ t in (0:ℝ)..u, (1 + L) * e2VolterraW δ duδ dvδ D t v :=
          intervalIntegral.integral_mono_on hu.1
            ((hint D hD i u hu v hv).1.add ((hintW u hu v hv).1.const_mul L))
            ((hintW u hu v hv).1.const_mul (1 + L))
            (fun t ht => by
              have hDt := (hge i t v).2.2.2
              linarith [hDt])
        have hcm : ∫ t in (0:ℝ)..u, (1 + L) * e2VolterraW δ duδ dvδ D t v
            = (1 + L) * ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v :=
          intervalIntegral.integral_const_mul _ _
        exact (hB3 i u hu v hv).trans (hmono.trans_eq hcm)
      have e4 : |D i u v| ≤ L * ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v := by
        have hcm : ∫ t in (0:ℝ)..u, L * e2VolterraW δ duδ dvδ D t v
            = L * ∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v :=
          intervalIntegral.integral_const_mul _ _
        exact (hB4 i u hu v hv).trans_eq hcm
      linarith [e1, e2, e3, e4]
    -- 三成分の和 (LHS だけを展開し、積分の中の W は折りたたんだままにする)
    have hWexpand : e2VolterraW δ duδ dvδ D u v
        = (|δ 0 u v| + |duδ 0 u v| + |dvδ 0 u v| + |D 0 u v|)
        + (|δ 1 u v| + |duδ 1 u v| + |dvδ 1 u v| + |D 1 u v|)
        + (|δ 2 u v| + |duδ 2 u v| + |dvδ 2 u v| + |D 2 u v|) := by
      unfold e2VolterraW
      rw [Fin.sum_univ_three]
    have hsum : e2VolterraW δ duδ dvδ D u v
        ≤ 3 * ((2 + 2 * L) * (∫ t in (0:ℝ)..u, e2VolterraW δ duδ dvδ D t v)
          + (1 + L) * (∫ s in (0:ℝ)..v, e2VolterraW δ duδ dvδ D u s)) := by
      rw [hWexpand]
      linarith [hci 0, hci 1, hci 2]
    have hL1 : (0:ℝ) ≤ 1 + L := by linarith
    nlinarith [hsum, hIu, hIv, hL, hL1, mul_nonneg hL1 hIv, mul_nonneg hL1 hIu]
  have hmain := CFT.CharGronwall.char_gronwall_on (f := e2VolterraW δ duδ dvδ D)
    (K := 6 * (1 + L)) hW hWnn hKineq
  intro i u hu v hv
  have hW0 : e2VolterraW δ duδ dvδ D u v = 0 := hmain u hu v hv
  have h1 := (hge i u v).1
  have h2 := (hge i u v).2.1
  have h3 := (hge i u v).2.2.1
  have h4 := (hge i u v).2.2.2
  rw [hW0] at h1 h2 h3 h4
  exact ⟨abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h4 (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)),
    abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))⟩

end CFT.E2
