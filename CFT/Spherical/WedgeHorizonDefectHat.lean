/-
  EX-H の段 (a)：**正則な欠陥 D̂ と、punctured 区間 ODE 一意性＋連続性補題**。

  欠陥 D = Ω_u/Ω − g(r)·r_u は Ω = 0 で定義できないが、Ω 倍した
    D̂ := Ω·D = Ω_u − Ω·g(r)·r_u
  は Ω による割り算を含まず、Ω = 0 でも正則なジェット式である
  （`hatDefect`、極の相殺は `mul_logDerivDefect`）。
  輸送方程式は Ω ≠ 0 の点で ∂_v D̂ = (Ω_v/Ω)·D̂ + Ω·S の形を持ち
  （以前の計算の検証2、sympy 厳密）、S = 0 なら D̂ は「Ω の定数倍」である。
  Ω(u, ·) が孤立した単純零点 v* を持つ区間では、この結論は零点を
  横切って届く：左側・右側で別々に比の定数性（既存の
  `ratio_const_of_logDeriv_match`）から D̂ = C₋·Ω・D̂ = C₊·Ω を得て、
  v* での微分可能性と Ω_v(v*) ≠ 0（横断性）から C₋ = C₊ が従う
  （`const_mul_agree_at_isolated_zero`）。これが点検で「新規補題1件」と
  された punctured 区間 ODE 一意性＋連続性補題であり、ここで Lean 化する。
  組立てた楔版が `hatDefect_eq_zero_across_zero`（PROP-D̂）：
  S = 0 の区間で、片側の錨 D̂ = 0（Ω ≠ 0 の点）は零点を横切って伝播し、
  区間全体で D̂ = 0、したがって Ω ≠ 0 の全点で D = 0 が従う。

  証明の要点：D̂ の v 微分は、Ω ≠ 0 の近傍では D̂ = Ω·D と一致することと
  既存の輸送方程式 `defect_hasDerivAt_v_of_C2` から得る（積の微分）。
  v* 自身での D̂ の微分可能性は、D̂ の定義（割り算なし）から直接得る。
-/
import CFT.Spherical.WedgeHorizonDefectTransport
import CFT.Spherical.WedgeHorizonRatioODE

open Real Set Filter Topology
open CFT.Wedge CFT.WedgeUniq CFT.WedgeDefectTransport
open CFT.WedgeHorizonRatioODE CFT.RNLogDeriv CFT.CharUniqueness

namespace CFT.WedgeDefectHat

/-- 正則な欠陥 D̂ = Ω_u − Ω·g(r)·r_u。Ω による割り算を含まない。 -/
noncomputable def hatDefect (F : WedgeFields) (g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  Du F.Om u v - F.Om u v * g (F.r u v) * Du F.r u v

/-- Ω ≠ 0 の点では Ω·D = D̂（D の 1/Ω の極の相殺）。 -/
theorem mul_logDerivDefect {F : WedgeFields} {g : ℝ → ℝ} {u v : ℝ}
    (hOm : F.Om u v ≠ 0) :
    F.Om u v * logDerivDefect F g u v = hatDefect F g u v := by
  unfold logDerivDefect hatDefect
  field_simp
  ring

section PuncturedODE

variable {y w : ℝ → ℝ} {c d vstar : ℝ}

/-- 左側の定数性：零点の左側では y = (y c / w c)·w。
    区間の内点への制限と左極限で vstar 自身にも届く。 -/
theorem eq_const_mul_on_Icc_left
    (hvstar : vstar ∈ Ioo c d)
    (hycont : ContinuousOn y (Icc c d)) (hwcont : ContinuousOn w (Icc c d))
    (hw0 : w vstar = 0)
    (hwne : ∀ v ∈ Icc c d, v ≠ vstar → w v ≠ 0)
    (hy : ∀ v ∈ Icc c d, v ≠ vstar → ∃ y', HasDerivAt y y' v)
    (hw : ∀ v ∈ Icc c d, v ≠ vstar → ∃ w', HasDerivAt w w' v)
    (hode : ∀ v ∈ Icc c d, v ≠ vstar → ∀ y' w', HasDerivAt y y' v →
      HasDerivAt w w' v → y' * w v = y v * w') :
    ∀ v ∈ Icc c vstar, y v = (y c / w c) * w v := by
  have hlt : ∀ v ∈ Icc c vstar, v < vstar → y v = (y c / w c) * w v := by
    intro v hv hvl
    have hvd : v ∈ Icc c d := ⟨hv.1, le_trans hv.2 (le_of_lt hvstar.2)⟩
    have hsub : Icc c v ⊆ Icc c d := Icc_subset_Icc le_rfl hvd.2
    have hne : ∀ x ∈ Icc c v, x ≠ vstar := fun x hx =>
      ne_of_lt (lt_of_le_of_lt hx.2 hvl)
    have hconst := ratio_const_of_logDeriv_match (g := y) (h := w) (a := c) (b := v)
      ((hycont.mono hsub).div (hwcont.mono hsub)
        (fun x hx => hwne x (hsub hx) (hne x hx)))
      (fun x hx => hy x (hsub hx) (hne x hx))
      (fun x hx => hw x (hsub hx) (hne x hx))
      (fun x hx => hwne x (hsub hx) (hne x hx))
      (fun x hx => hode x (hsub hx) (hne x hx))
    have hvv := hconst v (right_mem_Icc.mpr hv.1)
    exact (div_eq_iff (hwne v hvd (ne_of_lt hvl))).mp hvv
  intro v hv
  rcases eq_or_lt_of_le hv.2 with h | h
  · have hyc : ContinuousAt y vstar :=
      hycont.continuousAt (Icc_mem_nhds hvstar.1 hvstar.2)
    have hwc' : ContinuousAt w vstar :=
      hwcont.continuousAt (Icc_mem_nhds hvstar.1 hvstar.2)
    have hlim1 : Tendsto y (𝓝[<] vstar) (𝓝 (y vstar)) :=
      hyc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun v => (y c / w c) * w v) (𝓝[<] vstar)
        (𝓝 ((y c / w c) * w vstar)) :=
      ((continuousAt_const.mul hwc').tendsto).mono_left nhdsWithin_le_nhds
    have hEq : y =ᶠ[𝓝[<] vstar] (fun v => (y c / w c) * w v) := by
      filter_upwards [Ico_mem_nhdsLT_of_mem
        (show vstar ∈ Ioc c vstar from ⟨hvstar.1, le_refl _⟩)] with x hx
      exact hlt x ⟨hx.1, le_of_lt hx.2⟩ hx.2
    have key : y vstar = (y c / w c) * w vstar :=
      tendsto_nhds_unique hlim1 (hlim2.congr' hEq.symm)
    rw [h]
    exact key
  · exact hlt v hv h

/-- 右側の定数性：零点の右側では y = (y d / w d)·w。 -/
theorem eq_const_mul_on_Icc_right
    (hvstar : vstar ∈ Ioo c d)
    (hycont : ContinuousOn y (Icc c d)) (hwcont : ContinuousOn w (Icc c d))
    (hw0 : w vstar = 0)
    (hwne : ∀ v ∈ Icc c d, v ≠ vstar → w v ≠ 0)
    (hy : ∀ v ∈ Icc c d, v ≠ vstar → ∃ y', HasDerivAt y y' v)
    (hw : ∀ v ∈ Icc c d, v ≠ vstar → ∃ w', HasDerivAt w w' v)
    (hode : ∀ v ∈ Icc c d, v ≠ vstar → ∀ y' w', HasDerivAt y y' v →
      HasDerivAt w w' v → y' * w v = y v * w') :
    ∀ v ∈ Icc vstar d, y v = (y d / w d) * w v := by
  have hgt : ∀ v ∈ Icc vstar d, vstar < v → y v = (y d / w d) * w v := by
    intro v hv hvg
    have hvd : v ∈ Icc c d := ⟨le_trans (le_of_lt hvstar.1) hv.1, hv.2⟩
    have hsub : Icc v d ⊆ Icc c d := Icc_subset_Icc hvd.1 le_rfl
    have hne : ∀ x ∈ Icc v d, x ≠ vstar := fun x hx =>
      ne_of_gt (lt_of_lt_of_le hvg hx.1)
    have hconst := ratio_const_of_logDeriv_match (g := y) (h := w) (a := v) (b := d)
      ((hycont.mono hsub).div (hwcont.mono hsub)
        (fun x hx => hwne x (hsub hx) (hne x hx)))
      (fun x hx => hy x (hsub hx) (hne x hx))
      (fun x hx => hw x (hsub hx) (hne x hx))
      (fun x hx => hwne x (hsub hx) (hne x hx))
      (fun x hx => hode x (hsub hx) (hne x hx))
    have hdd := hconst d (right_mem_Icc.mpr hv.2)
    exact (div_eq_iff (hwne v hvd (ne_of_gt hvg))).mp hdd.symm
  intro v hv
  rcases eq_or_lt_of_le hv.1 with h | h
  · have hyc : ContinuousAt y vstar :=
      hycont.continuousAt (Icc_mem_nhds hvstar.1 hvstar.2)
    have hwc' : ContinuousAt w vstar :=
      hwcont.continuousAt (Icc_mem_nhds hvstar.1 hvstar.2)
    have hlim1 : Tendsto y (𝓝[>] vstar) (𝓝 (y vstar)) :=
      hyc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun v => (y d / w d) * w v) (𝓝[>] vstar)
        (𝓝 ((y d / w d) * w vstar)) :=
      ((continuousAt_const.mul hwc').tendsto).mono_left nhdsWithin_le_nhds
    have hEq : y =ᶠ[𝓝[>] vstar] (fun v => (y d / w d) * w v) := by
      filter_upwards [Ioc_mem_nhdsGT_of_mem
        (show vstar ∈ Ico vstar d from ⟨le_refl _, hvstar.2⟩)] with x hx
      exact hgt x ⟨le_of_lt hx.1, hx.2⟩ hx.1
    have key : y vstar = (y d / w d) * w vstar :=
      tendsto_nhds_unique hlim1 (hlim2.congr' hEq.symm)
    rw [← h]
    exact key
  · exact hgt v hv h

/-- 両側の定数の一致：y と w が vstar で微分可能で w'(vstar) ≠ 0 なら、
    左側の定数 Cₗ と右側の定数 Cᵣ は一致する（微分の一意性による）。 -/
theorem const_mul_agree_at_isolated_zero {Cₗ Cᵣ : ℝ}
    (hvstar : vstar ∈ Ioo c d)
    (hy : ∃ y', HasDerivAt y y' vstar)
    (hw : ∃ w', HasDerivAt w w' vstar ∧ w' ≠ 0)
    (hleft : ∀ v ∈ Icc c vstar, y v = Cₗ * w v)
    (hright : ∀ v ∈ Icc vstar d, y v = Cᵣ * w v) :
    Cₗ = Cᵣ := by
  obtain ⟨y', hy'⟩ := hy
  obtain ⟨w', hw', hw'0⟩ := hw
  have hL : HasDerivWithinAt y (Cₗ * w') (Icc c vstar) vstar :=
    ((hw'.const_mul Cₗ).hasDerivWithinAt).congr
      (fun x hx => hleft x hx)
      (hleft vstar (right_mem_Icc.mpr (le_of_lt hvstar.1)))
  have hR : HasDerivWithinAt y (Cᵣ * w') (Icc vstar d) vstar :=
    ((hw'.const_mul Cᵣ).hasDerivWithinAt).congr
      (fun x hx => hright x hx)
      (hright vstar (left_mem_Icc.mpr (le_of_lt hvstar.2)))
  have eL : y' = Cₗ * w' := UniqueDiffWithinAt.eq_deriv _
    ((uniqueDiffOn_Icc hvstar.1) vstar (right_mem_Icc.mpr (le_of_lt hvstar.1)))
    hy'.hasDerivWithinAt hL
  have eR : y' = Cᵣ * w' := UniqueDiffWithinAt.eq_deriv _
    ((uniqueDiffOn_Icc hvstar.2) vstar (left_mem_Icc.mpr (le_of_lt hvstar.2)))
    hy'.hasDerivWithinAt hR
  have : Cₗ * w' = Cᵣ * w' := eL.symm.trans eR
  exact (mul_right_cancel₀ hw'0 this)

/-- punctured 区間 ODE 一意性：零点を横切って y = C·w が成り立つ。 -/
theorem exists_const_mul_across_isolated_zero
    (hvstar : vstar ∈ Ioo c d)
    (hycont : ContinuousOn y (Icc c d)) (hwcont : ContinuousOn w (Icc c d))
    (hw0 : w vstar = 0)
    (hwne : ∀ v ∈ Icc c d, v ≠ vstar → w v ≠ 0)
    (hy : ∀ v ∈ Icc c d, v ≠ vstar → ∃ y', HasDerivAt y y' v)
    (hw : ∀ v ∈ Icc c d, v ≠ vstar → ∃ w', HasDerivAt w w' v)
    (hode : ∀ v ∈ Icc c d, v ≠ vstar → ∀ y' w', HasDerivAt y y' v →
      HasDerivAt w w' v → y' * w v = y v * w')
    (hyv : ∃ y', HasDerivAt y y' vstar)
    (hwv : ∃ w', HasDerivAt w w' vstar ∧ w' ≠ 0) :
    ∃ C : ℝ, ∀ v ∈ Icc c d, y v = C * w v := by
  have hL := eq_const_mul_on_Icc_left hvstar hycont hwcont hw0 hwne hy hw hode
  have hR := eq_const_mul_on_Icc_right hvstar hycont hwcont hw0 hwne hy hw hode
  have hagree := const_mul_agree_at_isolated_zero hvstar hyv hwv hL hR
  refine ⟨y c / w c, fun v hvI => ?_⟩
  rcases le_total v vstar with h | h
  · exact hL v ⟨hvI.1, h⟩
  · have hRv := hR v ⟨h, hvI.2⟩
    rwa [← hagree] at hRv

/-- 錨つき版：Ω ≠ 0 の点での錨 y = 0 は零点を横切って伝播する。 -/
theorem eq_zero_across_isolated_zero
    (hvstar : vstar ∈ Ioo c d)
    (hycont : ContinuousOn y (Icc c d)) (hwcont : ContinuousOn w (Icc c d))
    (hw0 : w vstar = 0)
    (hwne : ∀ v ∈ Icc c d, v ≠ vstar → w v ≠ 0)
    (hy : ∀ v ∈ Icc c d, v ≠ vstar → ∃ y', HasDerivAt y y' v)
    (hw : ∀ v ∈ Icc c d, v ≠ vstar → ∃ w', HasDerivAt w w' v)
    (hode : ∀ v ∈ Icc c d, v ≠ vstar → ∀ y' w', HasDerivAt y y' v →
      HasDerivAt w w' v → y' * w v = y v * w')
    (hyv : ∃ y', HasDerivAt y y' vstar)
    (hwv : ∃ w', HasDerivAt w w' vstar ∧ w' ≠ 0)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Icc c d) (hw₀ : w v₀ ≠ 0) (hy₀ : y v₀ = 0) :
    ∀ v ∈ Icc c d, y v = 0 := by
  obtain ⟨C, hC⟩ := exists_const_mul_across_isolated_zero hvstar hycont hwcont
    hw0 hwne hy hw hode hyv hwv
  have hC0 : C = 0 := by
    have h := hC v₀ hv₀
    rw [hy₀] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hw₀
  intro v hvI
  rw [hC v hvI, hC0, zero_mul]

end PuncturedODE

section Wedge

variable {F : WedgeFields} {g g' : ℝ → ℝ} {A B u c d vstar : ℝ}

/-- D̂ の v 微分（Ω ≠ 0 の点）：積 Ω·D の微分として、既存の輸送方程式から。 -/
theorem hatDefect_hasDerivAt
    (heq : WedgeEvolutionEqs F)
    (hC2Om : C2On A B F.Om) (hC2r : C2On A B F.r)
    (hu : u ∈ Icc (0:ℝ) A) (hsub : Icc c d ⊆ Icc (0:ℝ) B)
    (hg : ∀ v ∈ Icc c d, HasDerivAt g (g' (F.r u v)) (F.r u v))
    (hr : ∀ v ∈ Icc c d, F.r u v ≠ 0)
    {v : ℝ} (hv : v ∈ Icc c d) (hOmv : F.Om u v ≠ 0) :
    HasDerivAt (fun v' => hatDefect F g u v')
      (Dv F.Om u v * logDerivDefect F g u v
        + F.Om u v * defectSource F g g' u v) v := by
  have hBv : v ∈ Icc (0:ℝ) B := hsub hv
  have hOmAt : ContinuousAt (fun v' => F.Om u v') v :=
    (hC2Om.deriv_v u hu v hBv).continuousAt
  have hev : ∀ᶠ v' in 𝓝 v, F.Om u v' ≠ 0 := hOmAt.eventually_ne hOmv
  have hEq : (fun v' => hatDefect F g u v')
      =ᶠ[𝓝 v] (fun v' => F.Om u v' * logDerivDefect F g u v') := by
    filter_upwards [hev] with v' hv'
    exact (mul_logDerivDefect hv').symm
  have hprod := (hC2Om.deriv_v u hu v hBv).mul
    (defect_hasDerivAt_v_of_C2 heq hOmv (hr v hv) (hg v hv) hC2Om hC2r hu hBv)
  exact hprod.congr_of_eventuallyEq hEq

/-- PROP-D̂（楔版）：S = 0 の v 区間で Ω(u, ·) が孤立した単純零点 vstar を
    持つとき、Ω ≠ 0 の点での錨 D̂ = 0 は零点を横切って伝播し、
    区間全体で D̂ = 0 になる。 -/
theorem hatDefect_eq_zero_across_zero
    (heq : WedgeEvolutionEqs F)
    (hC2Om : C2On A B F.Om) (hC2r : C2On A B F.r)
    (hu : u ∈ Icc (0:ℝ) A) (hc : 0 ≤ c) (hd : d ≤ B)
    (hg : ∀ v ∈ Icc c d, HasDerivAt g (g' (F.r u v)) (F.r u v))
    (hr : ∀ v ∈ Icc c d, F.r u v ≠ 0)
    (hS : ∀ v ∈ Icc c d, defectSource F g g' u v = 0)
    (hvstar : vstar ∈ Ioo c d) (hOm0 : F.Om u vstar = 0)
    (hOmne : ∀ v ∈ Icc c d, v ≠ vstar → F.Om u v ≠ 0)
    (htransv : Dv F.Om u vstar ≠ 0)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Icc c d) (hv₀ne : v₀ ≠ vstar)
    (hanchor : hatDefect F g u v₀ = 0) :
    ∀ v ∈ Icc c d, hatDefect F g u v = 0 := by
  have hsub : Icc c d ⊆ Icc (0:ℝ) B := Icc_subset_Icc hc hd
  have hOmC : ContinuousOn (fun v => F.Om u v) (Icc c d) :=
    (sliceOn1 hC2Om.cont hu).mono hsub
  have hDuOmC : ContinuousOn (fun v => Du F.Om u v) (Icc c d) :=
    (sliceOn1 hC2Om.cont_u hu).mono hsub
  have hrC : ContinuousOn (fun v => F.r u v) (Icc c d) :=
    (sliceOn1 hC2r.cont hu).mono hsub
  have hDurC : ContinuousOn (fun v => Du F.r u v) (Icc c d) :=
    (sliceOn1 hC2r.cont_u hu).mono hsub
  have hgC : ContinuousOn (fun v => g (F.r u v)) (Icc c d) := by
    intro v hvI
    exact (hg v hvI).continuousAt.comp_continuousWithinAt
      (hrC.continuousWithinAt hvI)
  have hycont : ContinuousOn (fun v => hatDefect F g u v) (Icc c d) := by
    show ContinuousOn
      (fun v => Du F.Om u v - F.Om u v * g (F.r u v) * Du F.r u v) (Icc c d)
    exact hDuOmC.sub ((hOmC.mul hgC).mul hDurC)
  have hderiv : ∀ v ∈ Icc c d, v ≠ vstar →
      HasDerivAt (fun v' => hatDefect F g u v')
        (Dv F.Om u v * logDerivDefect F g u v
          + F.Om u v * defectSource F g g' u v) v :=
    fun v hv hvne => hatDefect_hasDerivAt heq hC2Om hC2r hu hsub hg hr hv
      (hOmne v hv hvne)
  have hode : ∀ v ∈ Icc c d, v ≠ vstar → ∀ y' w',
      HasDerivAt (fun v' => hatDefect F g u v') y' v →
      HasDerivAt (fun v' => F.Om u v') w' v →
      y' * F.Om u v = hatDefect F g u v * w' := by
    intro v hv hvne y' w' hyy hww
    have hOmv : F.Om u v ≠ 0 := hOmne v hv hvne
    have hy'eq : y' = Dv F.Om u v * logDerivDefect F g u v
        + F.Om u v * defectSource F g g' u v :=
      hyy.unique (hderiv v hv hvne)
    have hw'eq : w' = Dv F.Om u v :=
      hww.unique (hC2Om.deriv_v u hu v (hsub hv))
    rw [hy'eq, hw'eq, hS v hv, mul_zero, add_zero, ← mul_logDerivDefect hOmv]
    ring
  have hyv : ∃ y', HasDerivAt (fun v' => hatDefect F g u v') y' vstar := by
    have hBv : vstar ∈ Icc (0:ℝ) B :=
      hsub ⟨le_of_lt hvstar.1, le_of_lt hvstar.2⟩
    have h1 := hC2Om.deriv_uv_v u hu vstar hBv
    have h2 := hC2Om.deriv_v u hu vstar hBv
    have h3 : HasDerivAt (fun v' => g (F.r u v'))
        (g' (F.r u vstar) * Dv F.r u vstar) vstar :=
      (hg vstar ⟨le_of_lt hvstar.1, le_of_lt hvstar.2⟩).comp vstar
        (hC2r.deriv_v u hu vstar hBv)
    have h4 := hC2r.deriv_uv_v u hu vstar hBv
    exact ⟨_, h1.sub ((h2.mul h3).mul h4)⟩
  exact eq_zero_across_isolated_zero (y := fun v => hatDefect F g u v)
    (w := fun v => F.Om u v) hvstar hycont hOmC hOm0 hOmne
    (fun v hv hvne => ⟨_, hderiv v hv hvne⟩)
    (fun v hv _ => ⟨Dv F.Om u v, hC2Om.deriv_v u hu v (hsub hv)⟩)
    hode hyv
    ⟨Dv F.Om u vstar, hC2Om.deriv_v u hu vstar
      (hsub ⟨le_of_lt hvstar.1, le_of_lt hvstar.2⟩), htransv⟩
    hv₀ (hOmne v₀ hv₀ hv₀ne) hanchor

/-- D̂ ≡ 0 から、Ω ≠ 0 の全点で D = 0（対応の一致）が従う。 -/
theorem logDerivDefect_eq_zero_of_hatDefect_eq_zero
    {u c d vstar : ℝ}
    (hOmne : ∀ v ∈ Icc c d, v ≠ vstar → F.Om u v ≠ 0)
    (hhat : ∀ v ∈ Icc c d, hatDefect F g u v = 0) :
    ∀ v ∈ Icc c d, v ≠ vstar → logDerivDefect F g u v = 0 := by
  intro v hv hvne
  have h := mul_logDerivDefect (g := g) (hOmne v hv hvne)
  rw [hhat v hv] at h
  exact (mul_eq_zero.mp h).resolve_left (hOmne v hv hvne)

end Wedge

end CFT.WedgeDefectHat
