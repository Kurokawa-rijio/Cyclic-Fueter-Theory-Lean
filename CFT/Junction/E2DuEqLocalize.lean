import CFT.Junction.E2AssembleLocalize
import CFT.Junction.E2Uniqueness16c5

/-!
  E2-2c-16c-5 (a) の局所化・最終組立て (2026-12-03 深掘り、R1-5 第11段):

  `e2_du_eq_of_globalC2` の `WedgeEqsOn ε ε` 版 `e2_du_eq_of_globalC2_on`。
  存在の半分は第7段の `e2_diff_system_exists_ray_data_on` (光線データの
  C¹ 性を区間 [0, c] (c = ε/2) の上に弱めたもの)、組立ての半分は
  第10段の `e2_volterra_assemble_on` を使う。

  正直な記録 (組立ての半分の仮説の形について): `e2_volterra_assemble_on`
  は U の光線データの一致を大域の形 (∀ i u, U i u 0 = e2CapData i u /
  ∀ i v, U i 0 v = e2NeckData F i v) で取るが、存在の半分が与えるのは
  区間 [0, c] の上での一致だけである (Goursat 解は c1Ext 拡張経由で
  作られるため)。そこで本モジュールでは、組立てに必要な補題のうち
  光線データの大域形を使うもの (deltaU_cap・b2_data・res_neck 族・b4) の
  区間版 (`_loc`) を用意し、組立て全体の区間版
  `e2_volterra_assemble_loc` を経て主定理に届く。区間版の証明は原本の
  写しで、光線データの使用箇所だけが区間形に置き換わる。唯一実質的に
  違うのは首の光線上の Uv の値 (`e2_uv_*_neck_loc`): 原本は funext で
  関数全体を書き換えるが、区間版は `Icc 0 c` の上での HasDerivWithinAt の
  一意性 (uniqueDiffOn_Icc + derivWithin の一致) で点ごとに落とす。
  この置き換えにより、B4 の出発点で要った角の仮説 hDeriv0 は
  最終組立てでは不要になる (主定理の仮説には、companion が落とす
  角の値の一覧との整合のため残してある)。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-! ### 首の光線上の Uv の値 (区間版) -/

/-- Uv 0 は首の光線上で 0 (区間版)。U 0 の首の値は区間 [0, c] の上で
    恒等的に 0 であることと、`Icc 0 c` の上での微分の一意性から。 -/
theorem e2_uv_zero_neck_loc {c : ℝ} (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ s ∈ Icc (0:ℝ) c, U 0 0 s = 0)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) c) :
    Uv 0 0 v = 0 := by
  have huniq : UniqueDiffWithinAt ℝ (Icc (0:ℝ) c) v := uniqueDiffOn_Icc hc v hv
  have hA : HasDerivWithinAt (fun s => U 0 0 s) (Uv 0 0 v) (Icc (0:ℝ) c) v :=
    ((hC2 0).deriv_v 0 v).hasDerivWithinAt
  have hB : HasDerivWithinAt (fun _ => (0:ℝ)) (0:ℝ) (Icc (0:ℝ) c) v :=
    hasDerivWithinAt_const v (Icc (0:ℝ) c) (0:ℝ)
  have e1 : Uv 0 0 v = derivWithin (fun s => U 0 0 s) (Icc (0:ℝ) c) v :=
    (hA.derivWithin huniq).symm
  have e2 : derivWithin (fun s => U 0 0 s) (Icc (0:ℝ) c) v
      = derivWithin (fun _ => (0:ℝ)) (Icc (0:ℝ) c) v :=
    derivWithin_congr (fun s hs => hV0 s hs) (hV0 v hv)
  have e3 : (0:ℝ) = derivWithin (fun _ => (0:ℝ)) (Icc (0:ℝ) c) v :=
    (hB.derivWithin huniq).symm
  rw [e1, e2, ← e3]

/-- Uv 1 は首の光線上で 0 (区間版)。U 1 の首の値は区間 [0, c] の上で
    恒等的に 1/√2 であることと、微分の一意性から。 -/
theorem e2_uv_one_neck_loc {c : ℝ} (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ s ∈ Icc (0:ℝ) c, U 1 0 s = 1 / Real.sqrt 2)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) c) :
    Uv 1 0 v = 0 := by
  have huniq : UniqueDiffWithinAt ℝ (Icc (0:ℝ) c) v := uniqueDiffOn_Icc hc v hv
  have hA : HasDerivWithinAt (fun s => U 1 0 s) (Uv 1 0 v) (Icc (0:ℝ) c) v :=
    ((hC2 1).deriv_v 0 v).hasDerivWithinAt
  have hB : HasDerivWithinAt (fun _ => (1 / Real.sqrt 2 : ℝ)) (0:ℝ) (Icc (0:ℝ) c) v :=
    hasDerivWithinAt_const v (Icc (0:ℝ) c) (1 / Real.sqrt 2 : ℝ)
  have e1 : Uv 1 0 v = derivWithin (fun s => U 1 0 s) (Icc (0:ℝ) c) v :=
    (hA.derivWithin huniq).symm
  have e2 : derivWithin (fun s => U 1 0 s) (Icc (0:ℝ) c) v
      = derivWithin (fun _ => (1 / Real.sqrt 2 : ℝ)) (Icc (0:ℝ) c) v :=
    derivWithin_congr (fun s hs => hV0 s hs) (hV0 v hv)
  have e3 : (0:ℝ) = derivWithin (fun _ => (1 / Real.sqrt 2 : ℝ)) (Icc (0:ℝ) c) v :=
    (hB.derivWithin huniq).symm
  rw [e1, e2, ← e3]

/-- Uv 2 は首の光線上で首データの微分 e2NeckData' F 2 v (区間版)。
    首データの C¹ 性 (区間 [0, c] の上での HasDerivWithinAt) と
    微分の一意性から。原本 `e2_uv_two_neck_on` の funext による
    書き換えと角での hDeriv0 の使用は、この形では要らない。 -/
theorem e2_uv_two_neck_loc {F : CFT.Wedge.WedgeFields} {c : ℝ} (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ s ∈ Icc (0:ℝ) c, U 2 0 s = e2NeckData F 2 s)
    (hψ : ∀ x ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (e2NeckData F 2) (e2NeckData' F 2 x) (Icc (0:ℝ) c) x)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) c) :
    Uv 2 0 v = e2NeckData' F 2 v := by
  have huniq : UniqueDiffWithinAt ℝ (Icc (0:ℝ) c) v := uniqueDiffOn_Icc hc v hv
  have hA : HasDerivWithinAt (fun s => U 2 0 s) (Uv 2 0 v) (Icc (0:ℝ) c) v :=
    ((hC2 2).deriv_v 0 v).hasDerivWithinAt
  have e1 : Uv 2 0 v = derivWithin (fun s => U 2 0 s) (Icc (0:ℝ) c) v :=
    (hA.derivWithin huniq).symm
  have e2 : derivWithin (fun s => U 2 0 s) (Icc (0:ℝ) c) v
      = derivWithin (e2NeckData F 2) (Icc (0:ℝ) c) v :=
    derivWithin_congr (fun s hs => hV0 s hs) (hV0 v hv)
  have e3 : e2NeckData' F 2 v = derivWithin (e2NeckData F 2) (Icc (0:ℝ) c) v :=
    ((hψ v hv).derivWithin huniq).symm
  rw [e1, e2, ← e3]

/-! ### 残差の首の光線上の消滅 (区間版) -/

/-- 残差 D_r は首の光線上で 0 (区間版・データ区間 [0, c])。 -/
theorem e2_res_neck_r_loc {F : CFT.Wedge.WedgeFields} {ε c : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s)
    {v : ℝ} (hvε : v ∈ Icc (0:ℝ) ε) (hvc : v ∈ Icc (0:ℝ) c) :
    e2ResR U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hvε
  have hU0 : U 0 0 v = 0 := by rw [hV0 0 v hvc, e2NeckData_zero]
  have huv : Uv 0 0 v = 0 := e2_uv_zero_neck_loc hc hC2
    (fun s hs => by rw [hV0 0 s hs, e2NeckData_zero]) hvc
  have hrv : e2IntCandV Uv 0 0 v = 0 := e2_intCandV_zero_neck Uv v
  have hd := hData.2 v hvε
  unfold e2ResR
  rw [huv, hneck.2.2, hneck.2.1, hU0, hrv, hneck.1, hd.2.1, hd.2.2, hd.1]
  simp [CFT.Wedge.rhsR]

/-- 残差 D_W は首の光線上で 0 (区間版・データ区間 [0, c])。 -/
theorem e2_res_neck_W_loc {F : CFT.Wedge.WedgeFields} {ε c : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s)
    {v : ℝ} (hvε : v ∈ Icc (0:ℝ) ε) (hvc : v ∈ Icc (0:ℝ) c) :
    e2ResW U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hvε
  have huv : Uv 1 0 v = 0 := e2_uv_one_neck_loc hc hC2
    (fun s hs => by rw [hV0 1 s hs, e2NeckData_one]) hvc
  have hd := hData.2 v hvε
  unfold e2ResW
  rw [huv, hneck.2.2, hneck.2.1, hneck.1, hd.2.1, hd.2.2, hd.1]
  simp [CFT.Wedge.rhsW]

/-- 残差 D_Om は首の光線上で 0 (区間版・データ区間 [0, c])。 -/
theorem e2_res_neck_Om_loc {F : CFT.Wedge.WedgeFields} {ε c : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s)
    (hψ : ∀ x ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (e2NeckData F 2) (e2NeckData' F 2 x) (Icc (0:ℝ) c) x)
    {v : ℝ} (hvε : v ∈ Icc (0:ℝ) ε) (hvc : v ∈ Icc (0:ℝ) c) :
    e2ResOm U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hvε
  have huv2 : Uv 2 0 v = e2NeckData' F 2 v :=
    e2_uv_two_neck_loc hc hC2 (fun s hs => hV0 2 s hs) hψ hvc
  have huv0 : Uv 0 0 v = 0 := e2_uv_zero_neck_loc hc hC2
    (fun s hs => by rw [hV0 0 s hs, e2NeckData_zero]) hvc
  have hOv : e2IntCandV Uv 2 0 v = deriv CFT.Wedge.neckOm v :=
    e2_intCandV_two_neck Uv v
  have hU2 : U 2 0 v = CFT.Wedge.Du F.Om 0 v := by
    rw [hV0 2 v hvc, e2NeckData_two]
  have hd := hData.2 v hvε
  unfold e2ResOm
  rw [huv2, hU2, hOv, huv0, hneck.2.2, hneck.1, hneck.2.1,
    hd.2.1, hd.2.2, hd.1, e2NeckData'_two]
  simp only [CFT.Wedge.rhsOm]
  ring

/-- まとめ: 三つの残差はすべて首の光線上で 0 (区間版・データ区間 [0, c])。 -/
theorem e2_res_neck_on_loc {F : CFT.Wedge.WedgeFields} {ε c : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hc : 0 < c)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s)
    (hψ : ∀ x ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (e2NeckData F 2) (e2NeckData' F 2 x) (Icc (0:ℝ) c) x)
    {v : ℝ} (hvε : v ∈ Icc (0:ℝ) ε) (hvc : v ∈ Icc (0:ℝ) c) :
    e2ResR U Uv 0 v = 0 ∧ e2ResW U Uv 0 v = 0 ∧ e2ResOm U Uv 0 v = 0 :=
  ⟨e2_res_neck_r_loc hData hc hC2 hV0 hvε hvc,
    e2_res_neck_W_loc hData hc hC2 hV0 hvε hvc,
    e2_res_neck_Om_loc hData hc hC2 hV0 hψ hvε hvc⟩

/-- 残差 D は首の光線上で 0 (B4 の FTC の出発点。区間版・データ区間 [0, c])。 -/
theorem e2_volterra_res_neck_family_loc {F : CFT.Wedge.WedgeFields} {ε b c : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) (hc : 0 < c)
    (hbc : b < c) (hbε : b < ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s)
    (hψ : ∀ x ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (e2NeckData F 2) (e2NeckData' F 2 x) (Icc (0:ℝ) c) x)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    ∀ i, e2VolterraRes U Uv i 0 v = 0 := by
  have hvε : v ∈ Icc (0:ℝ) ε := ⟨hv.1, hv.2.trans hbε.le⟩
  have hvc : v ∈ Icc (0:ℝ) c := ⟨hv.1, hv.2.trans hbc.le⟩
  have h := e2_res_neck_on_loc hData hc hC2 hV0 hψ hvε hvc
  apply e2_forall_fin_three
  · show e2ResR U Uv 0 v = 0
    exact h.1
  · show e2ResW U Uv 0 v = 0
    exact h.2.1
  · show e2ResOm U Uv 0 v = 0
    exact h.2.2

/-! ### B4 の区間版 -/

/-- B4 主定理の区間版: 首の光線族の出発点を `e2_volterra_res_neck_family_loc`
    に置き換えたもの。行 0・1 は原本、行 2 は第8段の `e2_volterra_b4_Om_on`
    をそのまま使う。 -/
theorem e2_volterra_b4_loc {F : CFT.Wedge.WedgeFields} {ε a b c M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hc : 0 < c) (hbc : b < c) (hbε : b < ε)
    (hψ : ∀ x ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (e2NeckData F 2) (e2NeckData' F 2 x) (Icc (0:ℝ) c) x)
    (haε : a ≤ ε) (hb : 0 < b)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraRes U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
            (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
            (e2VolterraRes U Uv) t v := by
  have hEqs : CFT.WedgeUniq.WedgeEqsOn a b F := by
    intro u hu v hv
    exact hEq u ⟨hu.1, hu.2.trans haε⟩ v ⟨hv.1, hv.2.trans hbε.le⟩
  have hNeck : ∀ v ∈ Icc (0:ℝ) b, ∀ i, e2VolterraRes U Uv i 0 v = 0 :=
    fun v hv i =>
      e2_volterra_res_neck_family_loc hData hc hbc hbε hC2 hV0 hψ hv i
  apply e2_forall_fin_three
  · intro u hu v hv
    exact e2_volterra_b4_R hreg hC1 hC2 hB hSys hR hOm hNeck hu hv
  · intro u hu v hv
    exact e2_volterra_b4_W hreg hC1 hC2 hB hSys hR hOm hNeck hu hv
  · intro u hu v hv
    exact e2_volterra_b4_Om_on hreg hC1 hC2 hB hEqs hSys hR hOm hNeck hu hv

/-! ### B2 の出発点と B2 本体の区間版 -/

/-- duδ は帽子 (v = 0) 上で 0 (区間版・帽子データは区間 [0, a] の上)。 -/
theorem e2_volterra_deltaU_cap_loc {F : CFT.Wedge.WedgeFields} {ε a : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (haε : a < ε)
    {U : Fin 3 → ℝ → ℝ → ℝ}
    (hU0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, U i u 0 = e2CapData i u) :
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
    rw [hU0 0 u hu, (hcap u hu).1, sub_self]
  · intro u hu
    rw [e2VolterraDeltaU_one]
    show U 1 u 0 - CFT.Wedge.Du F.W u 0 = 0
    rw [hU0 1 u hu, (hcap u hu).2.1, sub_self]
  · intro u hu
    rw [e2VolterraDeltaU_two]
    show U 2 u 0 - CFT.Wedge.Du F.Om u 0 = 0
    rw [hU0 2 u hu, (hcap u hu).2.2, sub_self]

/-- B2: |Duδ_i(u,v)| ≤ ∫₀^v (|D_i(u,s)| + L23·W(u,s)) ds の区間版。
    原本 `e2_volterra_b2_data_on` との違いは FTC の出発点
    `e2_volterra_deltaU_cap_loc` と帽子データの区間形だけである。 -/
theorem e2_volterra_b2_data_loc {F : CFT.Wedge.WedgeFields} {ε a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEqs : CFT.WedgeUniq.WedgeEqsOn a b F)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hU0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, U i u 0 = e2CapData i u)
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
    e2_volterra_deltaU_cap_loc hData hRu0 hQu0 hSo0 haε hU0 i u hu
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

/-! ### Volterra の組立て全体の区間版 -/

/-- 16b-4 主定理の区間版: B1〜B4 を共通の定数 L := e2LB23 + e2LB4 に
    弱めて `e2_volterra_unique` に入れる。長方形の上で
    δ ≡ 0 ∧ D ≡ 0 ∧ Duδ ≡ 0 ∧ Dvδ ≡ 0。
    第10段の `e2_volterra_assemble_on` との違いは、B2・B4 の出発点が
    要る光線データの一致を区間 [0, a]・[0, c] (b < c) の形で取ること
    だけで、証明の本体は同一である。その帰結として hSo・hDeriv0 は
    要らない (首データの C¹ 性 hψ が [0, c] の上で直接効く)。 -/
theorem e2_volterra_assemble_loc {F : CFT.Wedge.WedgeFields} {ε a b c M m : ℝ}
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
    (haε : a < ε) (hb : 0 < b) (hbε : b < ε)
    (hc : 0 < c) (hbc : b < c)
    (hψ : ∀ x ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (e2NeckData F 2) (e2NeckData' F 2 x) (Icc (0:ℝ) c) x)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hU0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, U i u 0 = e2CapData i u)
    (hV0 : ∀ i, ∀ s ∈ Icc (0:ℝ) c, U i 0 s = e2NeckData F i s)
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
    have h2 := e2_volterra_b2_data_loc hreg hC1 hC2 hB hEqs hComm hU0 hR hOm hData hRu0 hQu0 hSo0 haε i u hu v hv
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
    have h4 := e2_volterra_b4_loc hreg hC1 hC2 hB hEq hData hc hbc hbε hψ haε.le hb hSys hR hOm hV0 i u hu v hv
    refine h4.trans ?_
    have hWint : IntervalIntegrable
        (fun t => e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) volume 0 u :=
      ((e2_volterra_W_continuousOn hreg hC1 hC2 hR hOm hv).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
    have hint1 : IntervalIntegrable
        (fun t => e2LB4 M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v) volume 0 u :=
      hWint.const_mul _
    have hint2 : IntervalIntegrable
        (fun t => e2LVolterra M m * e2VolterraW (e2VolterraDelta F U)
          (e2VolterraDeltaU F U) (e2VolterraDeltaV F U Uv)
          (e2VolterraRes U Uv) t v) volume 0 u :=
      hWint.const_mul _
    apply intervalIntegral.integral_mono_on hu0 hint1 hint2
    intro t _
    have hWnn : 0 ≤ e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
        (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v := e2VolterraW_nonneg t v
    exact mul_le_mul_of_nonneg_right (e2LB4_le_LVolterra M m hm hM) hWnn
  exact e2_volterra_unique (δ := e2VolterraDelta F U) (duδ := e2VolterraDeltaU F U)
    (dvδ := e2VolterraDeltaV F U Uv) (D := e2VolterraRes U Uv)
    (L := e2LVolterra M m) hLnn hδ hdu hdv hD hB1 hB2 hB3 hB4

/-! ### 主定理: `e2_du_eq_of_globalC2` の WedgeEqsOn 版 -/

/-- Volterra の組立てによる a posteriori の同一視 (`WedgeEqsOn ε ε` 版)。
    第7段の存在解 U* は小さい長方形の上で Du F と一致し、候補は F と
    一致する。原本 `e2_du_eq_of_globalC2` との違いは、発展方程式と
    特性データを `WedgeEqsOn ε ε` / `WedgeDataOn ε ε` に弱め、角の値を
    仮説として取ることだけである。存在は c = ε/2 の長方形で取り、
    組立ては δ' = min δ₁ (ε/4) の長方形で行う (首データの区間 [0, c] が
    組立ての長方形を厳密に含むようにするため)。
    なお hDeriv0 はこの証明では使わない (首の残差の消滅は区間 [0, c]
    の上での微分の一意性で落とした)。companion が角の値を落とす際の
    一覧との整合のため、仮説として残してある。 -/
theorem e2_du_eq_of_globalC2_on {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (hDvr0 : CFT.Wedge.Dv F.r 0 0 = 0)
    (hDvW0 : CFT.Wedge.Dv F.W 0 0 = 0)
    (hDvOm0 : CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0) :
    ∃ δ > 0, ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) ∧
      (∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ → U i u v = CFT.Wedge.Du (e2Fields F i) u v) ∧
      (∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ → e2IntCand U i u v = e2Fields F i u v) ∧
      (∀ i u v, u ∈ Icc (0:ℝ) δ → v ∈ Icc (0:ℝ) δ → e2IntCandV Uv i u v = CFT.Wedge.Dv (e2Fields F i) u v) := by
  obtain ⟨hreg, hC1, hComm, hDv, hSo, hCommOm⟩ :=
    e2_background_regularity_of_globalC2 hF hr hOm
  -- 存在を取る長方形の一辺 c = ε/2
  set c := ε / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; exact half_pos hε
  have hcε : c < ε := by rw [hc_def]; linarith
  have hSo_c : ∀ v ∈ Icc (0:ℝ) c,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) c) v := by
    intro v _
    have h := (hSo v).hasDerivAt
    rw [hCommOm v] at h
    exact h.hasDerivWithinAt
  -- 光線データの C¹ 性 (区間 [0, c] 版): 首データの微分 hψ を後で使う
  obtain ⟨-, hψ, -, -, -⟩ :=
    e2_diff_ray_data_c1_on hEq hData hRu0 hQu0 hSo0 hSo_c hc.le hc hcε
  -- 存在の半分 (長方形 [0, c]×[0, c])
  obtain ⟨U, Uu, Uv, Uuv, hC2, hU0e, hV0e, hSys⟩ :=
    e2_diff_system_exists_ray_data_on (a := c) (b := c) hc.le hc hcε hreg
      hEq hData hRu0 hQu0 hSo0 hSo_c
  -- 候補の非零の局所化と組立ての長方形 δ' = min δ₁ (ε/4)
  obtain ⟨δ₁, hδ₁, hδnz⟩ := e2_int_cand_nonzero_small_rect hC2
  set δ' := min δ₁ (ε / 4) with hδ'def
  have hδ' : 0 < δ' := lt_min hδ₁ (by linarith)
  have hδ'le : δ' ≤ δ₁ := min_le_left δ₁ (ε / 4)
  have hδ'4 : δ' ≤ ε / 4 := min_le_right δ₁ (ε / 4)
  have hδ'c : δ' < c := by
    apply lt_of_le_of_lt hδ'4
    rw [hc_def]; linarith
  have hδ'ε : δ' < ε := lt_of_le_of_lt hδ'4 (by linarith)
  have hδnz' : ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ',
      e2IntCand U 0 u v ≠ 0 ∧ e2IntCand U 2 u v ≠ 0 :=
    fun u hu v hv => hδnz u ⟨hu.1, hu.2.trans hδ'le⟩ v ⟨hv.1, hv.2.trans hδ'le⟩
  obtain ⟨M, m, hB⟩ :=
    e2_volterra_bounds_of_reg (a := δ') (b := δ') hδ'.le hδ'.le hreg hC1 hC2 hδnz'
  have hSys' : ∀ i, ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ',
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v) :=
    fun i u hu v hv => hSys i u ⟨hu.1, hu.2.trans hδ'c.le⟩ v ⟨hv.1, hv.2.trans hδ'c.le⟩
  have hU0' : ∀ i, ∀ u ∈ Icc (0:ℝ) δ', U i u 0 = e2CapData i u :=
    fun i u hu => hU0e i u ⟨hu.1, hu.2.trans hδ'c.le⟩
  have hR' : ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ', e2IntCand U 0 u v ≠ 0 :=
    fun u hu v hv => (hδnz' u hu v hv).1
  have hOm' : ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ', e2IntCand U 2 u v ≠ 0 :=
    fun u hu v hv => (hδnz' u hu v hv).2
  have hAsm : ∀ i, ∀ u ∈ Icc (0:ℝ) δ', ∀ v ∈ Icc (0:ℝ) δ',
      e2VolterraDelta F U i u v = 0 ∧ e2VolterraRes U Uv i u v = 0 ∧
        e2VolterraDeltaU F U i u v = 0 ∧ e2VolterraDeltaV F U Uv i u v = 0 :=
    e2_volterra_assemble_loc (a := δ') (b := δ') (c := c) hreg hC1 hC2 hB hEq hData
      hRu0 hQu0 hSo0 hDvr0 hDvW0 hDvOm0 hδ'ε hδ' hδ'ε hc hδ'c (hψ 2)
      hComm hDv hSys' hU0' hV0e hR' hOm'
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

end CFT.E2
