import CFT.Junction.E2Uniqueness16c4
import CFT.Junction.E2Uniqueness16c2
import CFT.Junction.E2DiffRaySolution
import CFT.Junction.E2DiffVolterraAsm
import CFT.Junction.E2DiffVolterraB4Lip
import CFT.Junction.E2DiffVolterraB23Lip
import CFT.Foundations.CharacteristicUniqueness

/-
  E2-2c-16c 第5段 (2026-11-24 日中): 組立てによる元の系の一意性。

  16c の細分 (更新):
  - 16c-1 [済]: F 側の正則性仮定の discharge (GlobalC2 から)。
  - 16c-2 [済]: U 側。実際の三つ組の系と光線データ。ただし三つの
      微分可能性 (Duu r・Duu Om・∂_u Duv r) は仮定として残した。
  - 16c-3 [済]: hB の discharge (連続性＋コンパクト性)。
  - 16c-4 [済]: 候補の非零の局所化。
  - 16c-5 [この段]: (a) Volterra の組立て (16b-4) による同一視
      Du F = U* (U* は 2c-15 の存在解) と候補 = F を、小さい長方形の
      上で a posteriori に示す。16c-2 の三つの仮定は長方形の内部の点で
      落ちる (境界では同一視が長方形の上にしかないため、内部の形)。
      (b) 実際の三つ組が微分した系を内部の点で満たすこと (16c-2 の
      条件付き定理の無条件版)。(c) 元の系の一意性: 同じ特性データをもつ
      二つの GlobalC2 解は任意の長方形の上で一致する。4-7 の
      `char_uniqueness` に、差の三つ組と rhs のリプシッツ評価
      (e2_rhsR/W/Om_lip) を入れる。Om 行の ruv 項は r 行の評価で
      置き換える (16b-3b-2b/3b-3 と同じ処理)。
  - 残り: 内部での D̃ < 0 の符号の解析的な証明。首光線のデータ s(v) が
      neckOm だけで決まること (ODE の一意性) は未着手の小さい段として残る。

  正直な記録: (a) の同一視は 16c-4 の小さい長方形の上に限るため、
  (b) の正則性の discharge は内部の点での形である。角・光線上の値は
  特性データそのものから明示式で決まるため、内部の形で十分である。
  (c) の一意性は任意の長方形で成り立つ (F 側の非零は大域の仮定で、
  小さい長方形への局所化は要らない)。
-/

open Real Set

namespace CFT.E2

/-! ### 首光線上の切片の微分可能性 (16c-2 の内部 have の公開版) -/

/-- GlobalC2 から首光線上の Du F.r の切片の微分可能性が従う。 -/
theorem e2_neck_slice_diff_r_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v := by
  intro v
  have h := ((hF 0).deriv_uv_v 0 v).differentiableAt
  have hfun : (fun v' => CFT.Wedge.Du F.r 0 v') = fun v' => du 0 0 v' := by
    funext v'
    rw [← e2Fields_zero]
    exact e2_du_eq hF 0 0 v'
  rwa [hfun]

/-- GlobalC2 から首光線上の Du F.W の切片の微分可能性が従う。 -/
theorem e2_neck_slice_diff_W_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v := by
  intro v
  have h := ((hF 1).deriv_uv_v 0 v).differentiableAt
  have hfun : (fun v' => CFT.Wedge.Du F.W 0 v') = fun v' => du 1 0 v' := by
    funext v'
    rw [← e2Fields_one]
    exact e2_du_eq hF 1 0 v'
  rwa [hfun]

/-- GlobalC2 から首光線上の Du F.r の切片の交換関係が従う。 -/
theorem e2_neck_comm_r_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v := by
  intro v
  have h := e2_comm_deriv_of_globalC2 hF 0 0 v
  rwa [e2Fields_zero] at h

/-- GlobalC2 から首光線上の Du F.W の切片の交換関係が従う。 -/
theorem e2_neck_comm_W_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v := by
  intro v
  have h := e2_comm_deriv_of_globalC2 hF 1 0 v
  rwa [e2Fields_one] at h

/-! ### Volterra の組立てによる同一視 (a) -/

/-- Volterra の組立てによる a posteriori の同一視。2c-15 の存在解 U* は
    小さい長方形の上で Du F と一致し、候補は F と一致する。 -/
theorem e2_du_eq_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    ∃ δ > 0, ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) ∧
      (∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ → U i u v = CFT.Wedge.Du (e2Fields F i) u v) ∧
      (∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ → e2IntCand U i u v = e2Fields F i u v) ∧
      (∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ → e2IntCandV Uv i u v = CFT.Wedge.Dv (e2Fields F i) u v) := by
  obtain ⟨hreg, hC1, hComm, hDv, hSo, hCommOm⟩ :=
    e2_background_regularity_of_globalC2 hF hr hOm
  obtain ⟨U, Uu, Uv, Uuv, hC2, hU0, hV0, hSys⟩ :=
    e2_diff_system_exists_ray_data (a := 1) (b := 1) zero_le_one zero_le_one hreg
      hEv hData
      (e2_neck_slice_diff_r_of_globalC2 hF) (e2_neck_comm_r_of_globalC2 hF)
      (e2_neck_slice_diff_W_of_globalC2 hF) (e2_neck_comm_W_of_globalC2 hF)
      hSo hCommOm
  obtain ⟨δ, hδ, hδnz⟩ := e2_int_cand_nonzero_small_rect hC2
  set δ' := min δ 1 with hδ'def
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'leδ : δ' ≤ δ := min_le_left δ 1
  have hδnz' : ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ',
      e2IntCand U 0 u v ≠ 0 ∧ e2IntCand U 2 u v ≠ 0 := by
    intro u hu v hv
    exact hδnz u ⟨hu.1, hu.2.trans hδ'leδ⟩ v ⟨hv.1, hv.2.trans hδ'leδ⟩
  obtain ⟨M, m, hB⟩ :=
    e2_volterra_bounds_of_reg (a := δ') (b := δ') hδ'.le hδ'.le hreg hC1 hC2 hδnz'
  have hSys' : ∀ i, ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ',
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v) := by
    intro i u hu v hv
    exact hSys i u ⟨hu.1, hu.2.trans hδ'le1⟩ v ⟨hv.1, hv.2.trans hδ'le1⟩
  have hR' : ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ', e2IntCand U 0 u v ≠ 0 :=
    fun u hu v hv => (hδnz' u hu v hv).1
  have hOm' : ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ', e2IntCand U 2 u v ≠ 0 :=
    fun u hu v hv => (hδnz' u hu v hv).2
  have hAsm : ∀ i, ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ',
      e2VolterraDelta F U i u v = 0 ∧ e2VolterraRes U Uv i u v = 0 ∧
        e2VolterraDeltaU F U i u v = 0 ∧ e2VolterraDeltaV F U Uv i u v = 0 :=
    e2_volterra_assemble (F := F) (U := U) (Uv := Uv) (Uu := Uu) (Uuv := Uuv)
      (a := δ') (b := δ') hreg hC1 hC2 hB hEv hData hComm hDv hSo hCommOm
      hSys' hU0 hV0 hR' hOm'
  refine ⟨δ', hδ', U, Uu, Uv, Uuv, hC2, ?_, ?_, ?_⟩
  · intro i u v hu hv
    have h1 := (hAsm i u hu v hv).2.2.1
    have h2 : U i u v - CFT.Wedge.Du (e2Fields F i) u v = 0 := h1
    exact sub_eq_zero.mp h2
  · intro i u v hu hv
    have h1 := (hAsm i u hu v hv).1
    have h2 : e2IntCand U i u v - e2Fields F i u v = 0 := h1
    exact sub_eq_zero.mp h2
  · intro i u v hu hv
    have h1 := (hAsm i u hu v hv).2.2.2
    have h2 : e2IntCandV Uv i u v - CFT.Wedge.Dv (e2Fields F i) u v = 0 := h1
    exact sub_eq_zero.mp h2

/-! ### 16c-2 の三つの仮定の discharge (内部の点で) -/

/-- 実際の三つ組の三つの微分可能性が、小さい長方形の内部の点では
    GlobalC2 だけから従う (16c-2 の仮定の a posteriori の discharge)。 -/
theorem e2_actual_triple_reg_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    ∃ δ > 0, ∀ u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      (DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.r t v) u ∧
       DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.Om t v) u ∧
       DifferentiableAt ℝ (fun t => CFT.Wedge.Duv F.r t v) u) := by
  obtain ⟨δ, hδ, U, Uu, Uv, Uuv, hC2, hU, hCand, hCandV⟩ :=
    e2_du_eq_of_globalC2 hF hEv hData hr hOm
  refine ⟨δ, hδ, ?_⟩
  intro u v hu hv
  -- Du F.r は U* 0 と長方形の内部で一致する
  have heq_r : (fun t => CFT.Wedge.Du F.r t v) =ᶠ[nhds u] (fun t => U 0 t v) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hvI : v ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
    have h := hU 0 t v htI hvI
    rw [e2Fields_zero] at h
    exact h.symm
  have hdiff_r : DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.r t v) u :=
    ((hC2 0).deriv_u u v).differentiableAt.congr_of_eventuallyEq heq_r
  -- Du F.Om は U* 2 と長方形の内部で一致する
  have heq_Om : (fun t => CFT.Wedge.Du F.Om t v) =ᶠ[nhds u] (fun t => U 2 t v) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hvI : v ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
    have h := hU 2 t v htI hvI
    rw [e2Fields_two] at h
    exact h.symm
  have hdiff_Om : DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.Om t v) u :=
    ((hC2 2).deriv_u u v).differentiableAt.congr_of_eventuallyEq heq_Om
  -- Duv F.r は Uv* 0 の微分と長方形の内部で一致する
  have heq_Duv : (fun t => CFT.Wedge.Duv F.r t v) =ᶠ[nhds u]
      (fun t => deriv (fun s => e2IntCandV Uv 0 s v) t) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    have htI : t ∈ Icc (0:ℝ) δ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hvI : v ∈ Icc (0:ℝ) δ := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
    have hstep1 : CFT.Wedge.Duv F.r t v = deriv (fun s => CFT.Wedge.Dv F.r s v) t := rfl
    have hstep2 : (fun s => CFT.Wedge.Dv F.r s v) =ᶠ[nhds t]
        (fun s => e2IntCandV Uv 0 s v) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hsI : s ∈ Icc (0:ℝ) δ := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have h := hCandV 0 s v hsI hvI
      rw [e2Fields_zero] at h
      exact h.symm
    rw [hstep1]
    exact Filter.EventuallyEq.deriv_eq hstep2
  have hdiff_Duv : DifferentiableAt ℝ (fun t => CFT.Wedge.Duv F.r t v) u := by
    have hUv : DifferentiableAt ℝ (fun t => Uv 0 t v) u :=
      ((hC2 0).deriv_uv_u u v).differentiableAt
    have hfun : (fun t => deriv (fun s => e2IntCandV Uv 0 s v) t) = fun t => Uv 0 t v := by
      funext t
      exact (e2_int_candV_hasDerivAt_u hC2 0 t v).deriv
    have hderiv : DifferentiableAt ℝ (fun t => deriv (fun s => e2IntCandV Uv 0 s v) t) u := by
      rw [hfun]
      exact hUv
    exact hderiv.congr_of_eventuallyEq heq_Duv
  exact ⟨hdiff_r, hdiff_Om, hdiff_Duv⟩

/-! ### 実際の三つ組の系 (内部の点で、無条件版) -/

/-- 実際の三つ組が微分した系を、長方形の内部の点で満たす。16c-2 の
    条件付き定理の無条件版 (内部限定)。 -/
theorem e2_actual_triple_system_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    ∃ δ > 0, ∀ i u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
      e2DiffDuv F i u v =
        e2DiffRHSof F i u v (fun j => e2DiffD F j u v) (fun j => e2DiffDu F j u v)
          (fun j => e2DiffDv F j u v) := by
  obtain ⟨δ, hδ, hreg⟩ := e2_actual_triple_reg_interior hF hEv hData hr hOm
  refine ⟨δ, hδ, ?_⟩
  intro i u v hu hv
  obtain ⟨hDu_r, hDu_Om, hDuv_r⟩ := hreg u v hu hv
  have hComm_r : ∀ u', deriv (fun v' => CFT.Wedge.Du F.r u' v') v
      = CFT.Wedge.Duv F.r u' v := by
    intro u'
    have h := e2_comm_deriv_of_globalC2 hF 0 u' v
    rwa [e2Fields_zero] at h
  have hCommW : ∀ u', deriv (fun v' => CFT.Wedge.Du F.W u' v') v
      = CFT.Wedge.Duv F.W u' v := by
    intro u'
    have h := e2_comm_deriv_of_globalC2 hF 1 u' v
    rwa [e2Fields_one] at h
  have hCommOm : ∀ u', deriv (fun v' => CFT.Wedge.Du F.Om u' v') v
      = CFT.Wedge.Duv F.Om u' v := by
    intro u'
    have h := e2_comm_deriv_of_globalC2 hF 2 u' v
    rwa [e2Fields_two] at h
  have hOmdiff : DifferentiableAt ℝ (fun u' => F.Om u' v) u := by
    have h := e2_slice_diff_u_of_globalC2 hF 2 u v
    rwa [e2Fields_two] at h
  have hWdiff : DifferentiableAt ℝ (fun u' => F.W u' v) u := by
    have h := e2_slice_diff_u_of_globalC2 hF 1 u v
    rwa [e2Fields_one] at h
  have hrdiff : DifferentiableAt ℝ (fun u' => F.r u' v) u := by
    have h := e2_slice_diff_u_of_globalC2 hF 0 u v
    rwa [e2Fields_zero] at h
  have hDvdiff : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u := by
    have h := e2_dv_diff_of_globalC2 hF 0 u v
    rwa [e2Fields_zero] at h
  have hDvOmdiff : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u := by
    have h := e2_dv_diff_of_globalC2 hF 2 u v
    rwa [e2Fields_two] at h
  exact e2_diff_triple_system hEv hComm_r hCommW hCommOm hOmdiff hWdiff hrdiff
    hDu_r hDvdiff hDu_Om hDvOmdiff hDuv_r (hr u v) (hOm u v) i

/-- 実際の三つ組 (光線データを含む) の無条件版のまとめ: 系の式は内部の点で、
    光線データは 16c-2 の明示式のまま。 -/
theorem e2_actual_triple_of_globalC2_interior {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    ∃ δ > 0,
      (∀ i u v, u ∈ Ioo (0:ℝ) δ → v ∈ Ioo (0:ℝ) δ →
        e2DiffDuv F i u v =
          e2DiffRHSof F i u v (fun j => e2DiffD F j u v) (fun j => e2DiffDu F j u v)
            (fun j => e2DiffDv F j u v)) ∧
      (∀ i u, e2DiffD F i u 0 = e2CapData i u) ∧
      (∀ i v, e2DiffD F i 0 v = e2NeckData F i v) := by
  obtain ⟨δ, hδ, hsys⟩ := e2_actual_triple_system_interior hF hEv hData hr hOm
  exact ⟨δ, hδ, hsys, e2_actual_triple_cap hData,
    e2_actual_triple_neck hF hEv hData⟩

/-! ### 元の系の一意性 -/

/-- 二つの GlobalC2 解の共通の界。任意の長方形 [0,a]×[0,b] の上で、
    両方の解の値・一階微分・混合微分と、r・Om の下限を一つの (M, m) で抑える。 -/
theorem e2_two_solution_bounds {F₁ F₂ : CFT.Wedge.WedgeFields}
    {du₁ dv₁ duv₁ du₂ dv₂ duv₂ : Fin 3 → ℝ → ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF₁ : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F₁ i) (du₁ i) (dv₁ i) (duv₁ i))
    (hF₂ : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F₂ i) (du₂ i) (dv₂ i) (duv₂ i))
    (hr₁ : ∀ u v, F₁.r u v ≠ 0) (hOm₁ : ∀ u v, F₁.Om u v ≠ 0)
    (hr₂ : ∀ u v, F₂.r u v ≠ 0) (hOm₂ : ∀ u v, F₂.Om u v ≠ 0) :
    ∃ M m, 0 < m ∧ 0 ≤ M ∧
      ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        |F₁.r u v| ≤ M ∧ |F₁.W u v| ≤ M ∧ |F₁.Om u v| ≤ M ∧
        m ≤ |F₁.r u v| ∧ m ≤ |F₁.Om u v| ∧
        |CFT.Wedge.Du F₁.r u v| ≤ M ∧ |CFT.Wedge.Dv F₁.r u v| ≤ M ∧
        |CFT.Wedge.Du F₁.W u v| ≤ M ∧ |CFT.Wedge.Dv F₁.W u v| ≤ M ∧
        |CFT.Wedge.Du F₁.Om u v| ≤ M ∧ |CFT.Wedge.Dv F₁.Om u v| ≤ M ∧
        |CFT.Wedge.Duv F₁.r u v| ≤ M ∧
        |F₂.r u v| ≤ M ∧ |F₂.W u v| ≤ M ∧ |F₂.Om u v| ≤ M ∧
        m ≤ |F₂.r u v| ∧ m ≤ |F₂.Om u v| ∧
        |CFT.Wedge.Du F₂.r u v| ≤ M ∧ |CFT.Wedge.Dv F₂.r u v| ≤ M ∧
        |CFT.Wedge.Du F₂.W u v| ≤ M ∧ |CFT.Wedge.Dv F₂.W u v| ≤ M ∧
        |CFT.Wedge.Du F₂.Om u v| ≤ M ∧ |CFT.Wedge.Dv F₂.Om u v| ≤ M ∧
        |CFT.Wedge.Duv F₂.r u v| ≤ M := by
  obtain ⟨Mv₁, hMv₁0, hMv₁⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₁ i).cont.continuousOn)
  obtain ⟨Mdu₁, hMdu₁0, hMdu₁⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₁ i).cont_u.continuousOn)
  obtain ⟨Mdv₁, hMdv₁0, hMdv₁⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₁ i).cont_v.continuousOn)
  obtain ⟨Mduv₁, hMduv₁0, hMduv₁⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₁ i).cont_uv.continuousOn)
  obtain ⟨Mv₂, hMv₂0, hMv₂⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₂ i).cont.continuousOn)
  obtain ⟨Mdu₂, hMdu₂0, hMdu₂⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₂ i).cont_u.continuousOn)
  obtain ⟨Mdv₂, hMdv₂0, hMdv₂⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₂ i).cont_v.continuousOn)
  obtain ⟨Mduv₂, hMduv₂0, hMduv₂⟩ := e2_bound_fin_three ha hb
    (fun i => (hF₂ i).cont_uv.continuousOn)
  have hcont_r₁ : Continuous (Function.uncurry F₁.r) := by
    have h := (hF₁ 0).cont
    rwa [e2Fields_zero] at h
  have hcont_Om₁ : Continuous (Function.uncurry F₁.Om) := by
    have h := (hF₁ 2).cont
    rwa [e2Fields_two] at h
  have hcont_r₂ : Continuous (Function.uncurry F₂.r) := by
    have h := (hF₂ 0).cont
    rwa [e2Fields_zero] at h
  have hcont_Om₂ : Continuous (Function.uncurry F₂.Om) := by
    have h := (hF₂ 2).cont
    rwa [e2Fields_two] at h
  obtain ⟨mr₁, hmr₁pos, hmr₁⟩ := e2_pos_min_on_rect ha hb hcont_r₁.continuousOn
    (fun u hu v hv => hr₁ u v)
  obtain ⟨mOm₁, hmOm₁pos, hmOm₁⟩ := e2_pos_min_on_rect ha hb hcont_Om₁.continuousOn
    (fun u hu v hv => hOm₁ u v)
  obtain ⟨mr₂, hmr₂pos, hmr₂⟩ := e2_pos_min_on_rect ha hb hcont_r₂.continuousOn
    (fun u hu v hv => hr₂ u v)
  obtain ⟨mOm₂, hmOm₂pos, hmOm₂⟩ := e2_pos_min_on_rect ha hb hcont_Om₂.continuousOn
    (fun u hu v hv => hOm₂ u v)
  refine ⟨Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂,
    min (min mr₁ mOm₁) (min mr₂ mOm₂),
    lt_min (lt_min hmr₁pos hmOm₁pos) (lt_min hmr₂pos hmOm₂pos),
    by linarith, ?_⟩
  intro u hu v hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hMv₁ 0 u hu v hv
    rw [e2Fields_zero] at h
    exact h.trans (by linarith)
  · have h := hMv₁ 1 u hu v hv
    rw [e2Fields_one] at h
    exact h.trans (by linarith)
  · have h := hMv₁ 2 u hu v hv
    rw [e2Fields_two] at h
    exact h.trans (by linarith)
  · exact ((min_le_left (min mr₁ mOm₁) (min mr₂ mOm₂)).trans
      (min_le_left mr₁ mOm₁)).trans (hmr₁ u hu v hv)
  · exact ((min_le_left (min mr₁ mOm₁) (min mr₂ mOm₂)).trans
      (min_le_right mr₁ mOm₁)).trans (hmOm₁ u hu v hv)
  · have h := hMdu₁ 0 u hu v hv
    have h2 : |du₁ 0 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_du_eq hF₁ 0 u v, e2Fields_zero] at h2
    exact h2
  · have h := hMdv₁ 0 u hu v hv
    have h2 : |dv₁ 0 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_dv_eq hF₁ 0 u v, e2Fields_zero] at h2
    exact h2
  · have h := hMdu₁ 1 u hu v hv
    have h2 : |du₁ 1 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_du_eq hF₁ 1 u v, e2Fields_one] at h2
    exact h2
  · have h := hMdv₁ 1 u hu v hv
    have h2 : |dv₁ 1 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_dv_eq hF₁ 1 u v, e2Fields_one] at h2
    exact h2
  · have h := hMdu₁ 2 u hu v hv
    have h2 : |du₁ 2 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_du_eq hF₁ 2 u v, e2Fields_two] at h2
    exact h2
  · have h := hMdv₁ 2 u hu v hv
    have h2 : |dv₁ 2 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_dv_eq hF₁ 2 u v, e2Fields_two] at h2
    exact h2
  · have h := hMduv₁ 0 u hu v hv
    have h2 : |duv₁ 0 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_duv_eq hF₁ 0 u v, e2Fields_zero] at h2
    exact h2
  · have h := hMv₂ 0 u hu v hv
    rw [e2Fields_zero] at h
    exact h.trans (by linarith)
  · have h := hMv₂ 1 u hu v hv
    rw [e2Fields_one] at h
    exact h.trans (by linarith)
  · have h := hMv₂ 2 u hu v hv
    rw [e2Fields_two] at h
    exact h.trans (by linarith)
  · exact ((min_le_right (min mr₁ mOm₁) (min mr₂ mOm₂)).trans
      (min_le_left mr₂ mOm₂)).trans (hmr₂ u hu v hv)
  · exact ((min_le_right (min mr₁ mOm₁) (min mr₂ mOm₂)).trans
      (min_le_right mr₂ mOm₂)).trans (hmOm₂ u hu v hv)
  · have h := hMdu₂ 0 u hu v hv
    have h2 : |du₂ 0 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_du_eq hF₂ 0 u v, e2Fields_zero] at h2
    exact h2
  · have h := hMdv₂ 0 u hu v hv
    have h2 : |dv₂ 0 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_dv_eq hF₂ 0 u v, e2Fields_zero] at h2
    exact h2
  · have h := hMdu₂ 1 u hu v hv
    have h2 : |du₂ 1 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_du_eq hF₂ 1 u v, e2Fields_one] at h2
    exact h2
  · have h := hMdv₂ 1 u hu v hv
    have h2 : |dv₂ 1 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_dv_eq hF₂ 1 u v, e2Fields_one] at h2
    exact h2
  · have h := hMdu₂ 2 u hu v hv
    have h2 : |du₂ 2 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_du_eq hF₂ 2 u v, e2Fields_two] at h2
    exact h2
  · have h := hMdv₂ 2 u hu v hv
    have h2 : |dv₂ 2 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_dv_eq hF₂ 2 u v, e2Fields_two] at h2
    exact h2
  · have h := hMduv₂ 0 u hu v hv
    have h2 : |duv₂ 0 u v| ≤ Mv₁ + Mdu₁ + Mdv₁ + Mduv₁ + Mv₂ + Mdu₂ + Mdv₂ + Mduv₂ :=
      h.trans (by linarith)
    rw [← e2_duv_eq hF₂ 0 u v, e2Fields_zero] at h2
    exact h2

/-- 元の系の一意性: 同じ特性データをもつ二つの GlobalC2 解は、
    任意の長方形 [0,a]×[0,b] の上で一致する。 -/
theorem e2_uniqueness_original {F₁ F₂ : CFT.Wedge.WedgeFields}
    {du₁ dv₁ duv₁ du₂ dv₂ duv₂ : Fin 3 → ℝ → ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF₁ : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F₁ i) (du₁ i) (dv₁ i) (duv₁ i))
    (hF₂ : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F₂ i) (du₂ i) (dv₂ i) (duv₂ i))
    (hEv₁ : CFT.Wedge.WedgeEvolutionEqs F₁)
    (hEv₂ : CFT.Wedge.WedgeEvolutionEqs F₂)
    (hData₁ : CFT.Wedge.HasWedgeData F₁)
    (hData₂ : CFT.Wedge.HasWedgeData F₂)
    (hr₁ : ∀ u v, F₁.r u v ≠ 0) (hOm₁ : ∀ u v, F₁.Om u v ≠ 0)
    (hr₂ : ∀ u v, F₂.r u v ≠ 0) (hOm₂ : ∀ u v, F₂.Om u v ≠ 0) :
    ∀ i u v, u ∈ Icc (0:ℝ) a → v ∈ Icc (0:ℝ) b →
      e2Fields F₁ i u v = e2Fields F₂ i u v := by
  obtain ⟨M, m, hm, hM, hB⟩ :=
    e2_two_solution_bounds ha hb hF₁ hF₂ hr₁ hOm₁ hr₂ hOm₂
  have hKRnn : 0 ≤ e2KRhsR M m := e2KRhsR_nonneg M m hm hM
  have hKWnn : 0 ≤ e2KRhsW M m := e2KRhsW_nonneg M m hm hM
  have hKOnn : 0 ≤ e2KRhsOm M m := e2KRhsOm_nonneg M m hm hM
  have hLnn : 0 ≤ max (5 * e2KRhsR M m)
      (max (3 * e2KRhsW M m) (5 * e2KRhsOm M m * (1 + e2KRhsR M m))) := by
    apply le_max_of_le_left
    exact mul_nonneg (by norm_num) hKRnn
  -- 差の三つ組の C2Data
  have hC : ∀ i, CFT.CharUniqueness.C2Data a b
      (fun u v => e2Fields F₁ i u v - e2Fields F₂ i u v)
      (fun u v => du₁ i u v - du₂ i u v)
      (fun u v => dv₁ i u v - dv₂ i u v)
      (fun u v => duv₁ i u v - duv₂ i u v) :=
    fun i => CFT.CharUniqueness.C2Data.sub ((hF₁ i).toC2Data a b) ((hF₂ i).toC2Data a b)
  -- 帽子光線上の消滅
  have hu0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a,
      e2Fields F₁ i u 0 - e2Fields F₂ i u 0 = 0 := by
    apply e2_forall_fin_three
    · intro u _
      have h1 : e2Fields F₁ 0 u 0 = e2Fields F₂ 0 u 0 := by
        rw [e2Fields_zero, e2Fields_zero]
        exact ((hData₁.1 u).1).trans (hData₂.1 u).1.symm
      rw [h1, sub_self]
    · intro u _
      have h1 : e2Fields F₁ 1 u 0 = e2Fields F₂ 1 u 0 := by
        rw [e2Fields_one, e2Fields_one]
        exact ((hData₁.1 u).2.2).trans (hData₂.1 u).2.2.symm
      rw [h1, sub_self]
    · intro u _
      have h1 : e2Fields F₁ 2 u 0 = e2Fields F₂ 2 u 0 := by
        rw [e2Fields_two, e2Fields_two]
        exact ((hData₁.1 u).2.1).trans (hData₂.1 u).2.1.symm
      rw [h1, sub_self]
  -- 首光線上の消滅
  have hv0 : ∀ i, ∀ v ∈ Icc (0:ℝ) b,
      e2Fields F₁ i 0 v - e2Fields F₂ i 0 v = 0 := by
    apply e2_forall_fin_three
    · intro v _
      have h1 : e2Fields F₁ 0 0 v = e2Fields F₂ 0 0 v := by
        rw [e2Fields_zero, e2Fields_zero]
        exact ((hData₁.2 v).1).trans (hData₂.2 v).1.symm
      rw [h1, sub_self]
    · intro v _
      have h1 : e2Fields F₁ 1 0 v = e2Fields F₂ 1 0 v := by
        rw [e2Fields_one, e2Fields_one]
        exact ((hData₁.2 v).2.2).trans (hData₂.2 v).2.2.symm
      rw [h1, sub_self]
    · intro v _
      have h1 : e2Fields F₁ 2 0 v = e2Fields F₂ 2 0 v := by
        rw [e2Fields_two, e2Fields_two]
        exact ((hData₁.2 v).2.1).trans (hData₂.2 v).2.1.symm
      rw [h1, sub_self]
  -- リプシッツ評価
  have hlip : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |duv₁ i u v - duv₂ i u v|
        ≤ max (5 * e2KRhsR M m)
            (max (3 * e2KRhsW M m) (5 * e2KRhsOm M m * (1 + e2KRhsR M m)))
          * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
    have hSnn : ∀ u v, 0 ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
        + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
      intro u v
      exact Finset.sum_nonneg (fun j _ => by positivity)
    have hterm : ∀ (j : Fin 3) (u v : ℝ),
        |e2Fields F₁ j u v - e2Fields F₂ j u v| + |du₁ j u v - du₂ j u v|
          + |dv₁ j u v - dv₂ j u v|
          ≤ ∑ k, (|e2Fields F₁ k u v - e2Fields F₂ k u v|
            + |du₁ k u v - du₂ k u v| + |dv₁ k u v - dv₂ k u v|) := by
      intro j u v
      refine Finset.single_le_sum (f := fun k => |e2Fields F₁ k u v - e2Fields F₂ k u v|
          + |du₁ k u v - du₂ k u v| + |dv₁ k u v - dv₂ k u v|) ?_ (Finset.mem_univ j)
      intro k _
      positivity
    have hle_d : ∀ (j : Fin 3) (u v : ℝ),
        |e2Fields F₁ j u v - e2Fields F₂ j u v|
          ≤ ∑ k, (|e2Fields F₁ k u v - e2Fields F₂ k u v|
            + |du₁ k u v - du₂ k u v| + |dv₁ k u v - dv₂ k u v|) := by
      intro j u v
      have h1 := hterm j u v
      have h2 := abs_nonneg (du₁ j u v - du₂ j u v)
      have h3 := abs_nonneg (dv₁ j u v - dv₂ j u v)
      linarith
    have hle_du : ∀ (j : Fin 3) (u v : ℝ),
        |du₁ j u v - du₂ j u v|
          ≤ ∑ k, (|e2Fields F₁ k u v - e2Fields F₂ k u v|
            + |du₁ k u v - du₂ k u v| + |dv₁ k u v - dv₂ k u v|) := by
      intro j u v
      have h1 := hterm j u v
      have h2 := abs_nonneg (e2Fields F₁ j u v - e2Fields F₂ j u v)
      have h3 := abs_nonneg (dv₁ j u v - dv₂ j u v)
      linarith
    have hle_dv : ∀ (j : Fin 3) (u v : ℝ),
        |dv₁ j u v - dv₂ j u v|
          ≤ ∑ k, (|e2Fields F₁ k u v - e2Fields F₂ k u v|
            + |du₁ k u v - du₂ k u v| + |dv₁ k u v - dv₂ k u v|) := by
      intro j u v
      have h1 := hterm j u v
      have h2 := abs_nonneg (e2Fields F₁ j u v - e2Fields F₂ j u v)
      have h3 := abs_nonneg (du₁ j u v - du₂ j u v)
      linarith
    -- r 行
    have h0 : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        |duv₁ 0 u v - duv₂ 0 u v|
          ≤ 5 * e2KRhsR M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
      intro u hu v hv
      obtain ⟨hFr₁, hFW₁, hFOm₁, hmr₁, hmOm₁, hDur₁, hDvr₁, hDuW₁, hDvW₁, hDuOm₁,
        hDvOm₁, hDuvr₁, hFr₂, hFW₂, hFOm₂, hmr₂, hmOm₂, hDur₂, hDvr₂, hDuW₂, hDvW₂,
        hDuOm₂, hDvOm₂, hDuvr₂⟩ := hB u hu v hv
      have e1 : duv₁ 0 u v = CFT.Wedge.Duv F₁.r u v := by
        have h := e2_duv_eq hF₁ 0 u v
        rw [e2Fields_zero] at h
        exact h.symm
      have e2 : duv₂ 0 u v = CFT.Wedge.Duv F₂.r u v := by
        have h := e2_duv_eq hF₂ 0 u v
        rw [e2Fields_zero] at h
        exact h.symm
      have hev1 : CFT.Wedge.Duv F₁.r u v
          = CFT.Wedge.rhsR (F₁.Om u v) (F₁.W u v) (CFT.Wedge.Du F₁.r u v)
              (CFT.Wedge.Dv F₁.r u v) (F₁.r u v) := (hEv₁ u v).1
      have hev2 : CFT.Wedge.Duv F₂.r u v
          = CFT.Wedge.rhsR (F₂.Om u v) (F₂.W u v) (CFT.Wedge.Du F₂.r u v)
              (CFT.Wedge.Dv F₂.r u v) (F₂.r u v) := (hEv₂ u v).1
      rw [e1, e2, hev1, hev2]
      have hlipR := e2_rhsR_lip hm hM hFOm₁ hFOm₂ hFW₁ hFW₂ hDur₁ hDur₂ hDvr₁ hDvr₂
        hmr₁ hmr₂ hFr₁ hFr₂
      refine hlipR.trans ?_
      have hOm : |F₁.Om u v - F₂.Om u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.Om u v - F₂.Om u v = e2Fields F₁ 2 u v - e2Fields F₂ 2 u v := by
          rw [e2Fields_two, e2Fields_two]
        rw [e]
        exact hle_d 2 u v
      have hW : |F₁.W u v - F₂.W u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.W u v - F₂.W u v = e2Fields F₁ 1 u v - e2Fields F₂ 1 u v := by
          rw [e2Fields_one, e2Fields_one]
        rw [e]
        exact hle_d 1 u v
      have hru : |CFT.Wedge.Du F₁.r u v - CFT.Wedge.Du F₂.r u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : CFT.Wedge.Du F₁.r u v - CFT.Wedge.Du F₂.r u v
            = du₁ 0 u v - du₂ 0 u v := by
          rw [← e2_du_eq hF₁ 0 u v, ← e2_du_eq hF₂ 0 u v, e2Fields_zero, e2Fields_zero]
        rw [e]
        exact hle_du 0 u v
      have hrv : |CFT.Wedge.Dv F₁.r u v - CFT.Wedge.Dv F₂.r u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : CFT.Wedge.Dv F₁.r u v - CFT.Wedge.Dv F₂.r u v
            = dv₁ 0 u v - dv₂ 0 u v := by
          rw [← e2_dv_eq hF₁ 0 u v, ← e2_dv_eq hF₂ 0 u v, e2Fields_zero, e2Fields_zero]
        rw [e]
        exact hle_dv 0 u v
      have hr : |F₁.r u v - F₂.r u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.r u v - F₂.r u v = e2Fields F₁ 0 u v - e2Fields F₂ 0 u v := by
          rw [e2Fields_zero, e2Fields_zero]
        rw [e]
        exact hle_d 0 u v
      have hsum : |F₁.Om u v - F₂.Om u v| + |F₁.W u v - F₂.W u v|
          + |CFT.Wedge.Du F₁.r u v - CFT.Wedge.Du F₂.r u v|
          + |CFT.Wedge.Dv F₁.r u v - CFT.Wedge.Dv F₂.r u v|
          + |F₁.r u v - F₂.r u v|
          ≤ 5 * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        linarith [hOm, hW, hru, hrv, hr]
      calc e2KRhsR M m * (|F₁.Om u v - F₂.Om u v| + |F₁.W u v - F₂.W u v|
            + |CFT.Wedge.Du F₁.r u v - CFT.Wedge.Du F₂.r u v|
            + |CFT.Wedge.Dv F₁.r u v - CFT.Wedge.Dv F₂.r u v|
            + |F₁.r u v - F₂.r u v|)
          ≤ e2KRhsR M m * (5 * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|)) :=
            mul_le_mul_of_nonneg_left hsum hKRnn
        _ = 5 * e2KRhsR M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by ring
    -- W 行
    have h1 : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        |duv₁ 1 u v - duv₂ 1 u v|
          ≤ 3 * e2KRhsW M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
      intro u hu v hv
      obtain ⟨hFr₁, hFW₁, hFOm₁, hmr₁, hmOm₁, hDur₁, hDvr₁, hDuW₁, hDvW₁, hDuOm₁,
        hDvOm₁, hDuvr₁, hFr₂, hFW₂, hFOm₂, hmr₂, hmOm₂, hDur₂, hDvr₂, hDuW₂, hDvW₂,
        hDuOm₂, hDvOm₂, hDuvr₂⟩ := hB u hu v hv
      have e1 : duv₁ 1 u v = CFT.Wedge.Duv F₁.W u v := by
        have h := e2_duv_eq hF₁ 1 u v
        rw [e2Fields_one] at h
        exact h.symm
      have e2 : duv₂ 1 u v = CFT.Wedge.Duv F₂.W u v := by
        have h := e2_duv_eq hF₂ 1 u v
        rw [e2Fields_one] at h
        exact h.symm
      have hev1 : CFT.Wedge.Duv F₁.W u v
          = CFT.Wedge.rhsW (F₁.Om u v) (F₁.W u v) (F₁.r u v) := (hEv₁ u v).2.2
      have hev2 : CFT.Wedge.Duv F₂.W u v
          = CFT.Wedge.rhsW (F₂.Om u v) (F₂.W u v) (F₂.r u v) := (hEv₂ u v).2.2
      rw [e1, e2, hev1, hev2]
      have hlipW := e2_rhsW_lip hm hM hFOm₁ hFOm₂ hFW₁ hFW₂ hmr₁ hmr₂ hFr₁ hFr₂
      refine hlipW.trans ?_
      have hOm : |F₁.Om u v - F₂.Om u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.Om u v - F₂.Om u v = e2Fields F₁ 2 u v - e2Fields F₂ 2 u v := by
          rw [e2Fields_two, e2Fields_two]
        rw [e]
        exact hle_d 2 u v
      have hW : |F₁.W u v - F₂.W u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.W u v - F₂.W u v = e2Fields F₁ 1 u v - e2Fields F₂ 1 u v := by
          rw [e2Fields_one, e2Fields_one]
        rw [e]
        exact hle_d 1 u v
      have hr : |F₁.r u v - F₂.r u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.r u v - F₂.r u v = e2Fields F₁ 0 u v - e2Fields F₂ 0 u v := by
          rw [e2Fields_zero, e2Fields_zero]
        rw [e]
        exact hle_d 0 u v
      have hsum : |F₁.Om u v - F₂.Om u v| + |F₁.W u v - F₂.W u v|
          + |F₁.r u v - F₂.r u v|
          ≤ 3 * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        linarith [hOm, hW, hr]
      calc e2KRhsW M m * (|F₁.Om u v - F₂.Om u v| + |F₁.W u v - F₂.W u v|
            + |F₁.r u v - F₂.r u v|)
          ≤ e2KRhsW M m * (3 * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|)) :=
            mul_le_mul_of_nonneg_left hsum hKWnn
        _ = 3 * e2KRhsW M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by ring
    -- Om 行 (ruv 項は r 行の評価で置き換える)
    have h2 : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        |duv₁ 2 u v - duv₂ 2 u v|
          ≤ 5 * e2KRhsOm M m * (1 + e2KRhsR M m)
            * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
      intro u hu v hv
      obtain ⟨hFr₁, hFW₁, hFOm₁, hmr₁, hmOm₁, hDur₁, hDvr₁, hDuW₁, hDvW₁, hDuOm₁,
        hDvOm₁, hDuvr₁, hFr₂, hFW₂, hFOm₂, hmr₂, hmOm₂, hDur₂, hDvr₂, hDuW₂, hDvW₂,
        hDuOm₂, hDvOm₂, hDuvr₂⟩ := hB u hu v hv
      have e1 : duv₁ 2 u v = CFT.Wedge.Duv F₁.Om u v := by
        have h := e2_duv_eq hF₁ 2 u v
        rw [e2Fields_two] at h
        exact h.symm
      have e2 : duv₂ 2 u v = CFT.Wedge.Duv F₂.Om u v := by
        have h := e2_duv_eq hF₂ 2 u v
        rw [e2Fields_two] at h
        exact h.symm
      have hev1 : CFT.Wedge.Duv F₁.Om u v
          = CFT.Wedge.rhsOm (F₁.Om u v) (CFT.Wedge.Du F₁.Om u v)
              (CFT.Wedge.Dv F₁.Om u v) (CFT.Wedge.Duv F₁.r u v)
              (F₁.r u v) (F₁.W u v) := (hEv₁ u v).2.1
      have hev2 : CFT.Wedge.Duv F₂.Om u v
          = CFT.Wedge.rhsOm (F₂.Om u v) (CFT.Wedge.Du F₂.Om u v)
              (CFT.Wedge.Dv F₂.Om u v) (CFT.Wedge.Duv F₂.r u v)
              (F₂.r u v) (F₂.W u v) := (hEv₂ u v).2.1
      rw [e1, e2, hev1, hev2]
      have hlipOm := e2_rhsOm_lip hm hM hFOm₁ hFOm₂ hDuOm₁ hDuOm₂ hDvOm₁ hDvOm₂
        hDuvr₁ hDuvr₂ hmr₁ hmr₂ hFr₁ hFr₂ hmOm₁ hmOm₂ hFW₁ hFW₂
      refine hlipOm.trans ?_
      have hOm : |F₁.Om u v - F₂.Om u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.Om u v - F₂.Om u v = e2Fields F₁ 2 u v - e2Fields F₂ 2 u v := by
          rw [e2Fields_two, e2Fields_two]
        rw [e]
        exact hle_d 2 u v
      have hOu : |CFT.Wedge.Du F₁.Om u v - CFT.Wedge.Du F₂.Om u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : CFT.Wedge.Du F₁.Om u v - CFT.Wedge.Du F₂.Om u v
            = du₁ 2 u v - du₂ 2 u v := by
          rw [← e2_du_eq hF₁ 2 u v, ← e2_du_eq hF₂ 2 u v, e2Fields_two, e2Fields_two]
        rw [e]
        exact hle_du 2 u v
      have hOv : |CFT.Wedge.Dv F₁.Om u v - CFT.Wedge.Dv F₂.Om u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : CFT.Wedge.Dv F₁.Om u v - CFT.Wedge.Dv F₂.Om u v
            = dv₁ 2 u v - dv₂ 2 u v := by
          rw [← e2_dv_eq hF₁ 2 u v, ← e2_dv_eq hF₂ 2 u v, e2Fields_two, e2Fields_two]
        rw [e]
        exact hle_dv 2 u v
      have hruv : |CFT.Wedge.Duv F₁.r u v - CFT.Wedge.Duv F₂.r u v|
          ≤ 5 * e2KRhsR M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e1' : duv₁ 0 u v = CFT.Wedge.Duv F₁.r u v := by
          have h := e2_duv_eq hF₁ 0 u v
          rw [e2Fields_zero] at h
          exact h.symm
        have e2' : duv₂ 0 u v = CFT.Wedge.Duv F₂.r u v := by
          have h := e2_duv_eq hF₂ 0 u v
          rw [e2Fields_zero] at h
          exact h.symm
        rw [← e1', ← e2']
        exact h0 u hu v hv
      have hr : |F₁.r u v - F₂.r u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.r u v - F₂.r u v = e2Fields F₁ 0 u v - e2Fields F₂ 0 u v := by
          rw [e2Fields_zero, e2Fields_zero]
        rw [e]
        exact hle_d 0 u v
      have hW : |F₁.W u v - F₂.W u v|
          ≤ ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        have e : F₁.W u v - F₂.W u v = e2Fields F₁ 1 u v - e2Fields F₂ 1 u v := by
          rw [e2Fields_one, e2Fields_one]
        rw [e]
        exact hle_d 1 u v
      have hsum : (|F₁.Om u v - F₂.Om u v|
          + |CFT.Wedge.Du F₁.Om u v - CFT.Wedge.Du F₂.Om u v|
          + |CFT.Wedge.Dv F₁.Om u v - CFT.Wedge.Dv F₂.Om u v|
          + |CFT.Wedge.Duv F₁.r u v - CFT.Wedge.Duv F₂.r u v|
          + |F₁.r u v - F₂.r u v| + |F₁.W u v - F₂.W u v|)
          ≤ 5 * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|)
            + 5 * e2KRhsR M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by
        linarith [hOm, hOu, hOv, hruv, hr, hW]
      calc e2KRhsOm M m * (|F₁.Om u v - F₂.Om u v|
            + |CFT.Wedge.Du F₁.Om u v - CFT.Wedge.Du F₂.Om u v|
            + |CFT.Wedge.Dv F₁.Om u v - CFT.Wedge.Dv F₂.Om u v|
            + |CFT.Wedge.Duv F₁.r u v - CFT.Wedge.Duv F₂.r u v|
            + |F₁.r u v - F₂.r u v| + |F₁.W u v - F₂.W u v|)
          ≤ e2KRhsOm M m * (5 * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|)
            + 5 * e2KRhsR M m * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|)) :=
            mul_le_mul_of_nonneg_left hsum hKOnn
        _ = 5 * e2KRhsOm M m * (1 + e2KRhsR M m)
            * ∑ j, (|e2Fields F₁ j u v - e2Fields F₂ j u v|
              + |du₁ j u v - du₂ j u v| + |dv₁ j u v - dv₂ j u v|) := by ring
    apply e2_forall_fin_three
    · intro u hu v hv
      exact (h0 u hu v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hSnn u v))
    · intro u hu v hv
      exact (h1 u hu v hv).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (hSnn u v))
    · intro u hu v hv
      exact (h2 u hu v hv).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (hSnn u v))
  have huniq := CFT.CharUniqueness.char_uniqueness hLnn
    (fun i u v => e2Fields F₁ i u v - e2Fields F₂ i u v)
    (fun i u v => du₁ i u v - du₂ i u v)
    (fun i u v => dv₁ i u v - dv₂ i u v)
    (fun i u v => duv₁ i u v - duv₂ i u v)
    hC hu0 hv0 hlip
  intro i u v hu hv
  exact sub_eq_zero.mp (huniq i u hu v hv)

end CFT.E2
