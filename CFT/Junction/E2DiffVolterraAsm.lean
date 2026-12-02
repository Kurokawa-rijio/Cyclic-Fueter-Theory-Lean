import CFT.Junction.E2DiffVolterraB23
import CFT.Junction.E2DiffVolterraB4
import CFT.Junction.E2DiffIntCand

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第4部 (E2-2c-16b-4) (2026-11-24 夜間):
  B1〜B4 の組立て (`e2_volterra_unique` への適用) と、
  候補が発展方程式を満たすこと。

  16b の細分 (更新):
  - 16b-1 [済]: 残差の定義と首の光線上の消滅 D(0, v) = 0。
  - 16b-2 [済]: 残差の u 微分の公式 (r・W・Om 三行とも係数差の形)。
  - 16b-3 [済]: 連立 Volterra 系の一意性 (Gronwall 核心部、
    `e2_volterra_unique`)。
  - 16b-3b-1 [済]: B1 の導出 (FTC と δ(0, v) = 0 から)。
  - 16b-3b-2 [済]: 係数差のリプシッツ評価 (14 係数)。
  - 16b-3b-3 [済]: B4 の導出。
  - 16b-3b-4 [済]: B2・B3 の導出。
  - 16b-4 [この段]: 組立て。B2・B3 は L = e2LB23、B4 は L = e2LB4 を
      使うため、共通の定数 L := e2LB23 + e2LB4 (`e2LVolterra`) に弱めて
      `e2_volterra_unique` に入れる (W ≥ 0 による積分の単調性)。
      結論は長方形の上で δ ≡ 0 ∧ D ≡ 0 ∧ Duδ ≡ 0 ∧ Dvδ ≡ 0、
      すなわち候補 = F、U = Du F、e2IntCandV Uv = Dv F、残差 = 0。
      さらに候補の混合微分は Duv (候補) = Uv (大域的、16b-4a) で、
      D = 0 と合わせると候補は発展方程式の三本を長方形の上で満たす
      (`e2_volterra_candidate_eqs`、16b-4b)。
  - 16c [次回以降]: 元の系の一意性への帰着。仮定 hComm・hDv・hSo・
      hCommOm・hSys・hU0・hV0 と F 側の切片の微分可能性
      (E2BackgroundC1) の discharge (ウェッジ存在の GlobalC2 から)、
      および内部での D̃ < 0 の符号の解析的な証明。

  注意: この段の仮定は B1〜B4 のものの和集合であり、条件付きの形。
  16c で discharge する段に回す。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 組立て用の共通の定数 L := e2LB23 + e2LB4。 -/
noncomputable def e2LVolterra (M m : ℝ) : ℝ := e2LB23 M m + e2LB4 M m

/-- e2LB4 の非負性 (L0・L1・L2 の非負性の和)。 -/
theorem e2LB4_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) : 0 ≤ e2LB4 M m := by
  unfold e2LB4
  exact add_nonneg (add_nonneg (e2LB0_nonneg M m hm hM) (e2LB1_nonneg M m hm hM))
    (e2LB2_nonneg M m hm hM)

/-- e2LVolterra の非負性。 -/
theorem e2LVolterra_nonneg (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    0 ≤ e2LVolterra M m :=
  add_nonneg (e2LB23_nonneg M m hm hM) (e2LB4_nonneg M m hm hM)

/-- e2LB23 ≤ e2LVolterra。 -/
theorem e2LB23_le_LVolterra (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    e2LB23 M m ≤ e2LVolterra M m :=
  le_add_of_nonneg_right (e2LB4_nonneg M m hm hM)

/-- e2LB4 ≤ e2LVolterra。 -/
theorem e2LB4_le_LVolterra (M m : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    e2LB4 M m ≤ e2LVolterra M m :=
  le_add_of_nonneg_left (e2LB23_nonneg M m hm hM)

/-- 候補関数の u 微分は U i (大域的)。 -/
theorem e2_int_cand_Du {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Wedge.Du (e2IntCand U i) u v = U i u v :=
  (e2_int_cand_hasDerivAt_u hC2 i u v).deriv

/-- 候補関数の v 微分は e2IntCandV Uv i (大域的)。 -/
theorem e2_int_cand_Dv {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Wedge.Dv (e2IntCand U i) u v = e2IntCandV Uv i u v :=
  (e2_int_cand_hasDerivAt_v hC2 i u v).deriv

/-- 候補関数の混合微分は Uv i (大域的)。 -/
theorem e2_int_cand_Duv {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Wedge.Duv (e2IntCand U i) u v = Uv i u v := by
  show deriv (fun u' => deriv (fun v' => e2IntCand U i u' v') v) u = Uv i u v
  have hinner : (fun u' => deriv (fun v' => e2IntCand U i u' v') v)
      = fun u' => e2IntCandV Uv i u' v := by
    funext u'
    exact (e2_int_cand_hasDerivAt_v hC2 i u' v).deriv
  rw [hinner]
  exact (e2_int_candV_hasDerivAt_u hC2 i u v).deriv

/-- 16b-4 主定理: B1〜B4 を共通の定数 L := e2LB23 + e2LB4 に弱めて
    `e2_volterra_unique` に入れる。長方形の上で
    δ ≡ 0 ∧ D ≡ 0 ∧ Duδ ≡ 0 ∧ Dvδ ≡ 0。
    仮定は B1〜B4 のものの和集合 (16c で discharge する段に回す)。 -/
theorem e2_volterra_assemble {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hData : CFT.Wedge.HasWedgeData F)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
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
    e2_volterra_delta_b1 hData hC1 hC2
  -- B2 を L := e2LB23 + e2LB4 に弱める (W ≥ 0 による積分の単調性)
  have hB2 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaU F U i u v|
        ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LVolterra M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
    intro i u hu v hv
    have hv0 : (0:ℝ) ≤ v := hv.1
    have h2 := e2_volterra_b2 hreg hC1 hC2 hB hEv hComm hU0 hR hOm hData i u hu v hv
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
    have h3 := e2_volterra_b3 hreg hC1 hC2 hB hEv hDv hR hOm hData i u hu v hv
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
    have h4 := e2_volterra_b4 hreg hC1 hC2 hB hEv hData hSo hCommOm hSys hR hOm hV0 i u hu v hv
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

/-- 16b-4 の系: 残差が消えれば候補は発展方程式の三本を長方形の上で満たす。
    すなわち候補 (e2IntCand U 0, e2IntCand U 2, e2IntCand U 1) は
    WedgeEvolutionEqs の長方形版を満たす (Du・Dv・Duv は 16b-4a の
    大域的な同定による)。 -/
theorem e2_volterra_candidate_eqs {a b : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hD0 : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2VolterraRes U Uv i u v = 0) :
    ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      CFT.Wedge.Duv (e2IntCand U 0) u v
        = CFT.Wedge.rhsR (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (U 0 u v) (e2IntCandV Uv 0 u v) (e2IntCand U 0 u v)
      ∧ CFT.Wedge.Duv (e2IntCand U 2) u v
        = CFT.Wedge.rhsOm (e2IntCand U 2 u v) (U 2 u v)
            (e2IntCandV Uv 2 u v) (Uv 0 u v) (e2IntCand U 0 u v) (e2IntCand U 1 u v)
      ∧ CFT.Wedge.Duv (e2IntCand U 1) u v
        = CFT.Wedge.rhsW (e2IntCand U 2 u v) (e2IntCand U 1 u v)
            (e2IntCand U 0 u v) := by
  intro u hu v hv
  have h0 := hD0 0 u hu v hv
  have h1 := hD0 1 u hu v hv
  have h2 := hD0 2 u hu v hv
  rw [e2_volterra_res_eq] at h0 h1 h2
  have e0 : Uv 0 u v = e2RhsCand U Uv 0 u v := sub_eq_zero.mp h0
  have e1 : Uv 1 u v = e2RhsCand U Uv 1 u v := sub_eq_zero.mp h1
  have e2 : Uv 2 u v = e2RhsCand U Uv 2 u v := sub_eq_zero.mp h2
  rw [e2RhsCand_zero] at e0
  rw [e2RhsCand_one] at e1
  rw [e2RhsCand_two] at e2
  refine ⟨?_, ?_, ?_⟩
  · rw [e2_int_cand_Duv hC2 0 u v]
    exact e0
  · rw [e2_int_cand_Duv hC2 2 u v]
    exact e2
  · rw [e2_int_cand_Duv hC2 1 u v]
    exact e1

end CFT.E2
