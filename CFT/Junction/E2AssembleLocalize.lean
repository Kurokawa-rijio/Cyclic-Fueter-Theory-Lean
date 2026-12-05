import CFT.Junction.E2DiffVolterraAsm
import CFT.Junction.E2VolterraLocalize
import CFT.Junction.E2NeckResidualLocalize
import CFT.Junction.E2RayDataRect
import CFT.Spherical.R1HatConstraint

/-!
  E2 微分系の Volterra の組立て (16b-4) の局所化・第10段 (2026-12-03 深掘り):

  - 帽子側の同一視 `e2_cap_data_du` の区間版 (内部の点) と角版。
  - B1・B2・B3 の FTC の出発点 (δ・duδ・dvδ の帽子・首での消滅) の
    `WedgeDataOn ε ε` 版。B2 の出発点は角の仮説 (hRu0・hQu0・hSo0) を、
    B3 の出発点は角の Dv の値 (hDvr0・hDvW0・hDvOm0) を要する。
    v = 0 では両側微分が区間のデータからは決まらないためである。
  - `e2_volterra_assemble` の `WedgeEqsOn ε ε` 版。B1〜B4 の各行は
    この段の `_on` / `_data_on` 版に置き換える。hComm・hDv は大域の形の
    まま (実際の解では GlobalC2 から落とす。companion の担当)。
    hSo は `Icc 0 ε` 上の `HasDerivWithinAt` の形に置き換える
    (b4_on と同じ形)。hCommOm は要らない (b4_on が取らない)。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-! ### 帽子側の同一視の区間版と角版 -/

/-- 帽子データは実際の Du 切片と一致する (区間版)。内部の点では
    `Du_r_hat`・`Du_W_hat`・`Du_Om_hat` (近傍の一致) と帽子データの
    微分 `capR_deriv`・`capW_deriv`・`capOm_deriv` から。
    代数は sympy で厳密照合済み (`/tmp/r1_assemble_check.py`、7 件全 OK)。 -/
theorem e2_cap_data_du_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) ε) :
    e2CapData 0 u = CFT.Wedge.Du F.r u 0 ∧
    e2CapData 1 u = CFT.Wedge.Du F.W u 0 ∧
    e2CapData 2 u = CFT.Wedge.Du F.Om u 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [e2CapData_zero, CFT.R1.Du_r_hat hData hu, CFT.R1.capR_deriv]
    ring
  · simp only [e2CapData_one, CFT.R1.Du_W_hat hData hu, CFT.R1.capW_deriv]
  · simp only [e2CapData_two, CFT.R1.Du_Om_hat hData hu, CFT.R1.capOm_deriv,
      CFT.R1.capR_deriv]
    ring

/-- 帽子データは角でも実際の Du 切片と一致する (角の仮説による)。
    e2CapData 0 0 = 0、e2CapData 1 0 = 1/√2、e2CapData 2 0 = 0
    (sympy で厳密照合済み)。 -/
theorem e2_cap_data_du_corner {F : CFT.Wedge.WedgeFields}
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0) :
    e2CapData 0 0 = CFT.Wedge.Du F.r 0 0 ∧
    e2CapData 1 0 = CFT.Wedge.Du F.W 0 0 ∧
    e2CapData 2 0 = CFT.Wedge.Du F.Om 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e2CapData_zero, hRu0]
    simp
  · rw [e2CapData_one, hQu0]
    simp
  · rw [e2CapData_two, hSo0]
    simp

/-! ### B2 の FTC の出発点: duδ は帽子上で 0 (区間版) -/

/-- duδ は帽子 (v = 0) 上で 0 (区間版)。u ∈ Icc 0 a (a < ε) では
    u = 0 は角の仮説、u > 0 は内部の点での区間版の同一視で処理する。 -/
theorem e2_volterra_deltaU_cap_on {F : CFT.Wedge.WedgeFields} {ε a : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (haε : a < ε)
    {U : Fin 3 → ℝ → ℝ → ℝ}
    (hU0 : ∀ i u, U i u 0 = e2CapData i u) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, e2VolterraDeltaU F U i u 0 = 0 := by
  have hcap : ∀ u ∈ Icc (0:ℝ) a,
      e2CapData 0 u = CFT.Wedge.Du F.r u 0 ∧
      e2CapData 1 u = CFT.Wedge.Du F.W u 0 ∧
      e2CapData 2 u = CFT.Wedge.Du F.Om u 0 := by
    intro u hu
    rcases hu.1.eq_or_lt with h0 | h0
    · subst h0
      exact e2_cap_data_du_corner hRu0 hQu0 hSo0
    · exact e2_cap_data_du_on hData ⟨h0, lt_of_le_of_lt hu.2 haε⟩
  apply e2_forall_fin_three
  · intro u hu
    rw [e2VolterraDeltaU_zero]
    show U 0 u 0 - CFT.Wedge.Du F.r u 0 = 0
    rw [hU0 0 u, (hcap u hu).1, sub_self]
  · intro u hu
    rw [e2VolterraDeltaU_one]
    show U 1 u 0 - CFT.Wedge.Du F.W u 0 = 0
    rw [hU0 1 u, (hcap u hu).2.1, sub_self]
  · intro u hu
    rw [e2VolterraDeltaU_two]
    show U 2 u 0 - CFT.Wedge.Du F.Om u 0 = 0
    rw [hU0 2 u, (hcap u hu).2.2, sub_self]

/-! ### B3 の FTC の出発点: dvδ は首の光線上で 0 (区間版) -/

/-- dvδ は首の光線 (u = 0) 上で 0 (区間版)。v ∈ Icc 0 b (b < ε) では
    v = 0 は角の Dv の値の仮説、v > 0 は内部の点での近傍の一致で処理する。
    Dv F.W 0 v = 0 (内部の点) は `dv_r_neck_eq_zero_of_mem_Ioo` と同じ
    EventuallyEq の議論で示す。 -/
theorem e2_volterra_deltaV_neck_on {F : CFT.Wedge.WedgeFields} {ε b : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hDvr0 : CFT.Wedge.Dv F.r 0 0 = 0)
    (hDvW0 : CFT.Wedge.Dv F.W 0 0 = 0)
    (hDvOm0 : CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0)
    (hbε : b < ε)
    {U Uv : Fin 3 → ℝ → ℝ → ℝ} :
    ∀ i, ∀ v ∈ Icc (0:ℝ) b, e2VolterraDeltaV F U Uv i 0 v = 0 := by
  have hDvr : ∀ v ∈ Icc (0:ℝ) b, CFT.Wedge.Dv F.r 0 v = 0 := by
    intro v hv
    rcases hv.1.eq_or_lt with h0 | h0
    · subst h0
      exact hDvr0
    · exact dv_r_neck_eq_zero_of_mem_Ioo hData ⟨h0, lt_of_le_of_lt hv.2 hbε⟩
  have hDvW : ∀ v ∈ Icc (0:ℝ) b, CFT.Wedge.Dv F.W 0 v = 0 := by
    intro v hv
    rcases hv.1.eq_or_lt with h0 | h0
    · subst h0
      exact hDvW0
    · have hev : (fun v' => F.W 0 v') =ᶠ[nhds v] fun _ => (0:ℝ) := by
        filter_upwards [Ioo_mem_nhds h0 (lt_of_le_of_lt hv.2 hbε)] with v' hv'
        exact (hData.2 v' ⟨hv'.1.le, hv'.2.le⟩).2.2
      show deriv (fun v' => F.W 0 v') v = 0
      rw [hev.deriv_eq]
      exact deriv_const v 0
  have hDvOm : ∀ v ∈ Icc (0:ℝ) b,
      CFT.Wedge.Dv F.Om 0 v = deriv CFT.Wedge.neckOm v := by
    intro v hv
    rcases hv.1.eq_or_lt with h0 | h0
    · subst h0
      exact hDvOm0
    · exact dv_Om_neck_eq_deriv_of_mem_Ioo hData ⟨h0, lt_of_le_of_lt hv.2 hbε⟩
  apply e2_forall_fin_three
  · intro v hv
    rw [e2VolterraDeltaV_zero]
    show e2IntCandV Uv 0 0 v - CFT.Wedge.Dv F.r 0 v = 0
    rw [e2_intCandV_zero_neck, hDvr v hv, sub_self]
  · intro v hv
    rw [e2VolterraDeltaV_one]
    show CFT.Goursat.primU (Uv 1) 0 v - CFT.Wedge.Dv F.W 0 v = 0
    rw [e2_primU_zero, hDvW v hv, sub_self]
  · intro v hv
    rw [e2VolterraDeltaV_two]
    show e2IntCandV Uv 2 0 v - CFT.Wedge.Dv F.Om 0 v = 0
    rw [e2_intCandV_two_neck, hDvOm v hv, sub_self]

/-! ### B1: δ は首の光線上で 0 (区間版) と FTC による評価 -/

/-- δ は首の光線 (u = 0) 上で 0 (区間版)。
    原本 `e2_volterra_delta_neck` は `e2_int_cand_ray_neck` (単一の v での
    首データ) のみを使うので、`e2_int_cand_ray_neck_on` への写しは機械的。 -/
theorem e2_volterra_delta_neck_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {U : Fin 3 → ℝ → ℝ → ℝ} {v : ℝ} (hv : v ∈ Icc (0:ℝ) ε) :
    ∀ i, e2VolterraDelta F U i 0 v = 0 := by
  have h : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hv
  apply e2_forall_fin_three
  · show e2IntCand U 0 0 v - F.r 0 v = 0
    rw [h.1, sub_self]
  · show e2IntCand U 1 0 v - F.W 0 v = 0
    rw [h.2.1, sub_self]
  · show e2IntCand U 2 0 v - F.Om 0 v = 0
    rw [h.2.2, sub_self]

/-- B1: |δ_i(u,v)| ≤ ∫₀^u |duδ_i(t,v)| dt の `WedgeDataOn` 版
    (FTC と δ(0,v) = 0 から)。 -/
theorem e2_volterra_delta_b1_on {F : CFT.Wedge.WedgeFields} {ε a b : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hbε : b ≤ ε)
    (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDelta F U i u v| ≤ ∫ t in (0:ℝ)..u, |e2VolterraDeltaU F U i t v| := by
  intro i u hu v hv
  refine e2_volterra_ftc_u (g := fun t => e2VolterraDelta F U i t v)
    (g' := fun t => e2VolterraDeltaU F U i t v) hu.1 ?_ ?_ ?_
  · intro t _
    exact e2_volterra_delta_hasDerivAt_u hC1 hC2 i t v
  · exact (e2_volterra_deltaU_cont_slice hC1 hC2 i v).intervalIntegrable 0 u
  · exact e2_volterra_delta_neck_on hData ⟨hv.1, le_trans hv.2 hbε⟩ i

/-- B2: |Duδ_i(u,v)| ≤ ∫₀^v (|D_i(u,s)| + L23·W(u,s)) ds の
    `WedgeDataOn ε ε` 版。原本 `e2_volterra_b2_on` との違いは
    FTC の出発点 `e2_volterra_deltaU_cap` を区間版
    `e2_volterra_deltaU_cap_on` に置き換えたことだけで、
    そのために角の仮説 (hRu0・hQu0・hSo0) と a < ε を取る。 -/
theorem e2_volterra_b2_data_on {F : CFT.Wedge.WedgeFields} {ε a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hU0 : ∀ i u, U i u 0 = e2CapData i u)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (haε : a < ε) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaU F U i u v|
        ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
  intro i u hu v hv
  have hv0 : (0:ℝ) ≤ v := hv.1
  have hg0 : (fun s => e2VolterraDeltaU F U i u s) 0 = 0 :=
    e2_volterra_deltaU_cap_on hData hRu0 hQu0 hSo0 haε hU0 i u hu
  have hder : ∀ s ∈ uIcc (0:ℝ) v, HasDerivAt (fun s' => e2VolterraDeltaU F U i u s')
      (Uv i u s - CFT.Wedge.Duv (e2Fields F i) u s) s := by
    intro s hs
    rw [Set.uIcc_of_le hv0] at hs
    exact e2_volterra_deltaU_hasDerivAt_v hC2 hComm i u s
  have hint : IntervalIntegrable
      (fun s => Uv i u s - CFT.Wedge.Duv (e2Fields F i) u s) volume 0 v := by
    have hUv : IntervalIntegrable (fun s => Uv i u s) volume 0 v :=
      ((((hC2 i).cont_v.comp (continuous_const.prod_mk continuous_id)).continuousOn).mono
        (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0
    have hDuv : IntervalIntegrable (fun s => CFT.Wedge.Duv (e2Fields F i) u s)
        volume 0 v := by
      have hcont : ContinuousOn (fun s => CFT.Wedge.Duv (e2Fields F i) u s)
          (Icc (0:ℝ) v) := by
        have hbase := (e2_rhsF_v_continuousOn hreg hu i).mono
          (Set.Icc_subset_Icc le_rfl hv.2)
        apply hbase.congr
        intro s hs
        exact e2_volterra_duv_eq_rhsF_on hEqs hu
          ⟨hs.1, le_trans hs.2 hv.2⟩ i
      exact hcont.intervalIntegrable_of_Icc hv0
    exact hUv.sub hDuv
  have hftc := e2_volterra_ftc_u hv0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun s => |e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
        (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) volume 0 v := by
    apply IntervalIntegrable.add
    · have hDc : ContinuousOn (fun s => e2VolterraRes U Uv i u s) (Icc (0:ℝ) b) :=
        (e2_volterra_res_contOn hreg hC2 hR hOm i).comp
          ((continuous_const.prod_mk continuous_id).continuousOn)
          (fun s hs => ⟨hu, hs⟩)
      exact ((hDc.abs.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0)
    · apply IntervalIntegrable.const_mul
      exact ((e2_volterra_W_continuousOn_v hreg hC1 hC2 hR hOm hu).mono
        (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0
  have hle : ∫ s in (0:ℝ)..v, |Uv i u s - CFT.Wedge.Duv (e2Fields F i) u s|
      ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
    apply intervalIntegral.integral_mono_on hv0 hint.abs hWint
    intro s hs
    have hsIcc : s ∈ Icc (0:ℝ) b := ⟨hs.1, le_trans hs.2 hv.2⟩
    exact e2_volterra_duv_sub_le_on hB hEqs i u hu s hsIcc
  exact le_trans hftc hle

/-- B3: |Dvδ_i(u,v)| ≤ ∫₀^u (|D_i(t,v)| + L23·W(t,v)) dt の
    `WedgeDataOn ε ε` 版。原本 `e2_volterra_b3_on` との違いは
    FTC の出発点 `e2_volterra_deltaV_neck` を区間版
    `e2_volterra_deltaV_neck_on` に置き換えたことだけで、
    そのために角の Dv の値の仮説 (hDvr0・hDvW0・hDvOm0) と b < ε を取る。 -/
theorem e2_volterra_b3_data_on {F : CFT.Wedge.WedgeFields} {ε a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hDvr0 : CFT.Wedge.Dv F.r 0 0 = 0)
    (hDvW0 : CFT.Wedge.Dv F.W 0 0 = 0)
    (hDvOm0 : CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0)
    (hbε : b < ε) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaV F U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, (|e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) := by
  intro i u hu v hv
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraDeltaV F U Uv i t v) 0 = 0 :=
    e2_volterra_deltaV_neck_on hData hDvr0 hDvW0 hDvOm0 hbε i v hv
  have hder : ∀ t ∈ uIcc (0:ℝ) u, HasDerivAt (fun t' => e2VolterraDeltaV F U Uv i t' v)
      (Uv i t v - CFT.Wedge.Duv (e2Fields F i) t v) t := by
    intro t ht
    rw [Set.uIcc_of_le hu0] at ht
    exact e2_volterra_deltaV_hasDerivAt_u hC2 hDv i t v
  have hint : IntervalIntegrable
      (fun t => Uv i t v - CFT.Wedge.Duv (e2Fields F i) t v) volume 0 u := by
    have hUv : IntervalIntegrable (fun t => Uv i t v) volume 0 u :=
      ((((hC2 i).cont_v.comp (continuous_id.prod_mk continuous_const)).continuousOn).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
    have hDuv : IntervalIntegrable (fun t => CFT.Wedge.Duv (e2Fields F i) t v)
        volume 0 u := by
      have hcont : ContinuousOn (fun t => CFT.Wedge.Duv (e2Fields F i) t v)
          (Icc (0:ℝ) u) := by
        have hbase := (e2_rhsF_u_continuousOn hreg hv i).mono
          (Set.Icc_subset_Icc le_rfl hu.2)
        apply hbase.congr
        intro t ht
        exact e2_volterra_duv_eq_rhsF_on hEqs
          ⟨ht.1, le_trans ht.2 hu.2⟩ hv i
      exact hcont.intervalIntegrable_of_Icc hu0
    exact hUv.sub hDuv
  have hftc := e2_volterra_ftc_u hu0 hder hint hg0
  have hWint : IntervalIntegrable
      (fun t => |e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
        (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u := by
    apply IntervalIntegrable.add
    · have hDc : ContinuousOn (fun t => e2VolterraRes U Uv i t v) (Icc (0:ℝ) a) :=
        (e2_volterra_res_contOn hreg hC2 hR hOm i).comp
          ((continuous_id.prod_mk continuous_const).continuousOn)
          (fun t ht => ⟨ht, hv⟩)
      exact ((hDc.abs.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0)
    · apply IntervalIntegrable.const_mul
      exact ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
  have hle : ∫ t in (0:ℝ)..u, |Uv i t v - CFT.Wedge.Duv (e2Fields F i) t v|
      ≤ ∫ t in (0:ℝ)..u, (|e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) := by
    apply intervalIntegral.integral_mono_on hu0 hint.abs hWint
    intro t ht
    have htIcc : t ∈ Icc (0:ℝ) a := ⟨ht.1, le_trans ht.2 hu.2⟩
    exact e2_volterra_duv_sub_le_on hB hEqs i t htIcc v hv
  exact le_trans hftc hle

/-- 16b-4 主定理の `WedgeEqsOn ε ε` 版: B1〜B4 を共通の定数
    L := e2LB23 + e2LB4 に弱めて `e2_volterra_unique` に入れる。
    長方形の上で δ ≡ 0 ∧ D ≡ 0 ∧ Duδ ≡ 0 ∧ Dvδ ≡ 0。
    原本 `e2_volterra_assemble` との違いは仮説の置き換えだけで、
    証明の本体 (連続性・弱める段・unique への適用) は同一である。
    hComm・hDv は大域の形のまま残す (実際の解では GlobalC2 から落とす)。
    角の仮説は B1・B2・B3・B4 の出発点が要るもの (hRu0・hQu0・hSo0・
    hDvr0・hDvW0・hDvOm0・hDeriv0) をまとめて取る。 -/
theorem e2_volterra_assemble_on {F : CFT.Wedge.WedgeFields} {ε a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (hDvr0 : CFT.Wedge.Dv F.r 0 0 = 0)
    (hDvW0 : CFT.Wedge.Dv F.W 0 0 = 0)
    (hDvOm0 : CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0)
    (haε : a < ε) (hb : 0 < b) (hbε : b < ε)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u)
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hU0 : ∀ i u, U i u 0 = e2CapData i u)
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2VolterraDelta F U i u v = 0 ∧ e2VolterraRes U Uv i u v = 0 ∧
        e2VolterraDeltaU F U i u v = 0 ∧ e2VolterraDeltaV F U Uv i u v = 0 := by
  have hm : 0 < m := hB.1
  have hM : 0 ≤ M := hB.2.1
  have hLnn : 0 ≤ e2LVolterra M m := e2LVolterra_nonneg M m hm hM
  -- WedgeEqsOn ε ε を [0,a]×[0,b] に制限する (B2・B3 の hEqs)。
  have hEqs : CFT.WedgeUniq.WedgeEqsOn a b F := by
    intro u hu v hv
    exact hEq u ⟨hu.1, hu.2.trans haε.le⟩ v ⟨hv.1, hv.2.trans hbε.le⟩
  -- 連続性 hδ・hdu・hdv・hD (B4・B23 の補題で揃っている)
  have hδ : ∀ i, ContinuousOn (Function.uncurry (e2VolterraDelta F U i))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    fun i => (e2_volterra_delta_cont hreg hC2 i).continuousOn
  have hdu : ∀ i, ContinuousOn (Function.uncurry (e2VolterraDeltaU F U i))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    fun i => (e2_volterra_deltaU_cont hreg hC1 hC2 i).continuousOn
  have hdv : ∀ i, ContinuousOn (Function.uncurry (e2VolterraDeltaV F U Uv i))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    fun i => (e2_volterra_deltaV_cont hreg hC1 hC2 i).continuousOn
  have hD : ∀ i, ContinuousOn (Function.uncurry (e2VolterraRes U Uv i))
      (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b) :=
    fun i => e2_volterra_res_contOn hreg hC2 hR hOm i
  -- B1 (定数は要らない)
  have hB1 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDelta F U i u v| ≤ ∫ t in (0:ℝ)..u, |e2VolterraDeltaU F U i t v| :=
    e2_volterra_delta_b1_on hData hbε.le hC1 hC2
  -- B2 を L := e2LB23 + e2LB4 に弱める (W ≥ 0 による積分の単調性)
  have hB2 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaU F U i u v|
        ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LVolterra M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
    intro i u hu v hv
    have hv0 : (0:ℝ) ≤ v := hv.1
    have h2 := e2_volterra_b2_data_on hreg hC1 hC2 hB hEqs hComm hU0 hR hOm hData hRu0 hQu0 hSo0 haε i u hu v hv
    refine h2.trans ?_
    have hDint : IntervalIntegrable (fun s => |e2VolterraRes U Uv i u s|) volume 0 v := by
      have hDc : ContinuousOn (fun s => e2VolterraRes U Uv i u s) (Icc (0:ℝ) b) :=
        (e2_volterra_res_contOn hreg hC2 hR hOm i).comp
          ((continuous_const.prod_mk continuous_id).continuousOn)
          (fun s hs => ⟨hu, hs⟩)
      exact ((hDc.abs.mono (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0)
    have hWint : IntervalIntegrable
        (fun s => e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) volume 0 v :=
      ((e2_volterra_W_continuousOn_v hreg hC1 hC2 hR hOm hu).mono
        (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0
    have hint1 : IntervalIntegrable
        (fun s => |e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) volume 0 v :=
      hDint.add (hWint.const_mul _)
    have hint2 : IntervalIntegrable
        (fun s => |e2VolterraRes U Uv i u s| + e2LVolterra M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) volume 0 v :=
      hDint.add (hWint.const_mul _)
    apply intervalIntegral.integral_mono_on hv0 hint1 hint2
    intro s _
    have hWnn : 0 ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s := e2VolterraW_nonneg u s
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right (e2LB23_le_LVolterra M m hm hM) hWnn) _
  -- B3 を L に弱める (u 切片)
  have hB3 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaV F U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, (|e2VolterraRes U Uv i t v| + e2LVolterra M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) := by
    intro i u hu v hv
    have hu0 : (0:ℝ) ≤ u := hu.1
    have h3 := e2_volterra_b3_data_on hreg hC1 hC2 hB hEqs hDv hR hOm hData hDvr0 hDvW0 hDvOm0 hbε i u hu v hv
    refine h3.trans ?_
    have hDint : IntervalIntegrable (fun t => |e2VolterraRes U Uv i t v|) volume 0 u := by
      have hDc : ContinuousOn (fun t => e2VolterraRes U Uv i t v) (Icc (0:ℝ) a) :=
        (e2_volterra_res_contOn hreg hC2 hR hOm i).comp
          ((continuous_id.prod_mk continuous_const).continuousOn)
          (fun t ht => ⟨ht, hv⟩)
      exact ((hDc.abs.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0)
    have hWint : IntervalIntegrable
        (fun t => e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
    have hint1 : IntervalIntegrable
        (fun t => |e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      hDint.add (hWint.const_mul _)
    have hint2 : IntervalIntegrable
        (fun t => |e2VolterraRes U Uv i t v| + e2LVolterra M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      hDint.add (hWint.const_mul _)
    apply intervalIntegral.integral_mono_on hu0 hint1 hint2
    intro t _
    have hWnn : 0 ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v := e2VolterraW_nonneg t v
    exact add_le_add_left
      (mul_le_mul_of_nonneg_right (e2LB23_le_LVolterra M m hm hM) hWnn) _
  -- B4 を L に弱める (u 切片)
  have hB4 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraRes U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, e2LVolterra M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v := by
    intro i u hu v hv
    have hu0 : (0:ℝ) ≤ u := hu.1
    have h4 := e2_volterra_b4_on hreg hC1 hC2 hB hEq hData hRu0 hSo0 hSo hDeriv0 haε.le hb hbε hSys hR hOm hV0 i u hu v hv
    refine h4.trans ?_
    have hWint : IntervalIntegrable
        (fun t => e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
    have hint1 : IntervalIntegrable
        (fun t => e2LB4 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      hWint.const_mul _
    have hint2 : IntervalIntegrable
        (fun t => e2LVolterra M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      hWint.const_mul _
    apply intervalIntegral.integral_mono_on hu0 hint1 hint2
    intro t _
    have hWnn : 0 ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v := e2VolterraW_nonneg t v
    exact mul_le_mul_of_nonneg_right (e2LB4_le_LVolterra M m hm hM) hWnn
  exact e2_volterra_unique (δ := e2VolterraDelta F U) (duδ := e2VolterraDeltaU F U)
    (dvδ := e2VolterraDeltaV F U Uv) (D := e2VolterraRes U Uv)
    (L := e2LVolterra M m) hLnn hδ hdu hdv hD hB1 hB2 hB3 hB4

end CFT.E2
