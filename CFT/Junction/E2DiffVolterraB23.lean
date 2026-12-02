import CFT.Junction.E2DiffVolterraB23Lip
import CFT.Junction.E2DiffVolterraB4
import CFT.Junction.E2DiffRayDataC1

/-!
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第3部 (b) の第4段 (E2-2c-16b-3b-4) (2026-11-24 夜間):
  B2・B3 の導出のうち、FTC による組立て。

  16b-3b-4 [このモジュール]: B2・B3
    (B2) |Duδ_i(u,v)| ≤ ∫₀^v (|D_i(u,s)| + L·W(u,s)) ds
    (B3) |Dvδ_i(u,v)| ≤ ∫₀^u (|D_i(t,v)| + L·W(t,v)) dt
  (L = e2LB23 M m) の導出。核心は D_v(duδ_i) = D_u(dvδ_i)
  = D_i + (rhs_i(候補) − rhs_i(F)) と、
  前モジュールの |rhs(候補) − rhs(F)| ≤ L23·W。
  - B2 は v 方向の FTC。duδ_i(u,0) = 0 (帽子データ) と、
    D_v(Du F_i) = Duv F_i という交換仮定 hComm (HasDerivAt の形) を使う。
    hComm は 16c で wedge 存在の C² 性から落とす。
  - B3 は u 方向の FTC。dvδ_i(0,v) = 0 (首データ) と、
    D_u(Dv F_i) = Duv F_i (定義通り) を使う。可微分性 hDv のみ仮定する。
  - hSys (U が微分系を解くこと) は B2・B3 には要らない。
  - 数値照合: /tmp/e2_2c16b3b4_check.py
-/

open Real Set MeasureTheory

namespace CFT.E2

/- ## 消失補題 -/

/-- duδ は帽子 (v = 0) 上で 0 (候補 = 帽子データ)。 -/
theorem e2_volterra_deltaU_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F)
    {U : Fin 3 → ℝ → ℝ → ℝ}
    (hU0 : ∀ i u, U i u 0 = e2CapData i u) :
    ∀ i u, e2VolterraDeltaU F U i u 0 = 0 := by
  apply e2_forall_fin_three
  · intro u
    rw [e2VolterraDeltaU_zero]
    show U 0 u 0 - CFT.Wedge.Du F.r u 0 = 0
    rw [hU0 0 u, (e2_cap_data_du hData u).1, sub_self]
  · intro u
    rw [e2VolterraDeltaU_one]
    show U 1 u 0 - CFT.Wedge.Du F.W u 0 = 0
    rw [hU0 1 u, (e2_cap_data_du hData u).2.1, sub_self]
  · intro u
    rw [e2VolterraDeltaU_two]
    show U 2 u 0 - CFT.Wedge.Du F.Om u 0 = 0
    rw [hU0 2 u, (e2_cap_data_du hData u).2.2, sub_self]

/-- dvδ は首の光線 (u = 0) 上で 0。 -/
theorem e2_volterra_deltaV_neck {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F)
    {U Uv : Fin 3 → ℝ → ℝ → ℝ} :
    ∀ i v, e2VolterraDeltaV F U Uv i 0 v = 0 := by
  have hDvr : ∀ v, CFT.Wedge.Dv F.r 0 v = 0 := by
    intro v
    have he : (fun v' => F.r 0 v') = fun _ => (1:ℝ) :=
      funext fun v' => (hData.2 v').1
    unfold CFT.Wedge.Dv
    rw [he]
    exact deriv_const v 1
  have hDvW : ∀ v, CFT.Wedge.Dv F.W 0 v = 0 := by
    intro v
    have he : (fun v' => F.W 0 v') = fun _ => (0:ℝ) :=
      funext fun v' => (hData.2 v').2.2
    unfold CFT.Wedge.Dv
    rw [he]
    exact deriv_const v 0
  have hDvOm : ∀ v, CFT.Wedge.Dv F.Om 0 v = deriv CFT.Wedge.neckOm v := by
    intro v
    have he : (fun v' => F.Om 0 v') = CFT.Wedge.neckOm :=
      funext fun v' => (hData.2 v').2.1
    unfold CFT.Wedge.Dv
    rw [he]
  apply e2_forall_fin_three
  · intro v
    rw [e2VolterraDeltaV_zero]
    show e2IntCandV Uv 0 0 v - CFT.Wedge.Dv F.r 0 v = 0
    rw [e2_intCandV_zero_neck, hDvr v, sub_self]
  · intro v
    rw [e2VolterraDeltaV_one]
    show e2IntCandV Uv 1 0 v - CFT.Wedge.Dv F.W 0 v = 0
    rw [e2IntCandV_one]
    show CFT.Goursat.primU (Uv 1) 0 v - CFT.Wedge.Dv F.W 0 v = 0
    rw [e2_primU_zero, hDvW v, sub_self]
  · intro v
    rw [e2VolterraDeltaV_two]
    show e2IntCandV Uv 2 0 v - CFT.Wedge.Dv F.Om 0 v = 0
    rw [e2_intCandV_two_neck, hDvOm v, sub_self]

/- ## 切片の微分 -/

/-- duδ の v 切片の微分は Uv − Duv F (hComm を使う)。 -/
theorem e2_volterra_deltaU_hasDerivAt_v {F : CFT.Wedge.WedgeFields}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v) :
    ∀ i u v, HasDerivAt (fun s => e2VolterraDeltaU F U i u s)
      (Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v) v := by
  intro i u v
  have hU : HasDerivAt (fun s => U i u s) (Uv i u v) v := (hC2 i).deriv_v u v
  have hF : HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v := hComm i u v
  exact hU.sub hF

/-- dvδ の u 切片の微分は Uv − Duv F (D_u(D_v F) = Duv は定義通り)。 -/
theorem e2_volterra_deltaV_hasDerivAt_u {F : CFT.Wedge.WedgeFields}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u) :
    ∀ i u v, HasDerivAt (fun t => e2VolterraDeltaV F U Uv i t v)
      (Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v) u := by
  intro i u v
  have hU : HasDerivAt (fun t => e2IntCandV Uv i t v) (Uv i u v) u :=
    e2_int_candV_hasDerivAt_u hC2 i u v
  have hF : HasDerivAt (fun t => CFT.Wedge.Dv (e2Fields F i) t v)
      (CFT.Wedge.Duv (e2Fields F i) u v) u := (hDv i u v).hasDerivAt
  exact hU.sub hF

/- ## 変換恒等式 -/

/-- 混合微分 Duv F_i は rhs_i(F) に等しい (発展方程式)。 -/
theorem e2_volterra_duv_eq_rhsF {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) :
    ∀ i u v, CFT.Wedge.Duv (e2Fields F i) u v = e2RhsF F i u v := by
  apply e2_forall_fin_three
  · intro u v
    rw [e2Fields_zero, e2RhsF_zero]
    show CFT.Wedge.Duv F.r u v
        = CFT.Wedge.rhsR (F.Om u v) (F.W u v) (CFT.Wedge.Du F.r u v)
          (CFT.Wedge.Dv F.r u v) (F.r u v)
    exact (hEv u v).1
  · intro u v
    rw [e2Fields_one, e2RhsF_one]
    show CFT.Wedge.Duv F.W u v
        = CFT.Wedge.rhsW (F.Om u v) (F.W u v) (F.r u v)
    exact (hEv u v).2.2
  · intro u v
    rw [e2Fields_two, e2RhsF_two]
    show CFT.Wedge.Duv F.Om u v
        = CFT.Wedge.rhsOm (F.Om u v) (CFT.Wedge.Du F.Om u v)
          (CFT.Wedge.Dv F.Om u v) (CFT.Wedge.Duv F.r u v) (F.r u v) (F.W u v)
    exact (hEv u v).2.1

/-- 残差 D_i は Uv_i − rhs_i(候補) (定義)。 -/
theorem e2_volterra_res_eq {U Uv : Fin 3 → ℝ → ℝ → ℝ} :
    ∀ i u v, e2VolterraRes U Uv i u v = Uv i u v - e2RhsCand U Uv i u v := by
  apply e2_forall_fin_three
  · intro u v
    show e2ResR U Uv u v = Uv 0 u v - e2RhsCand U Uv 0 u v
    rw [e2RhsCand_zero]
    rfl
  · intro u v
    show e2ResW U Uv u v = Uv 1 u v - e2RhsCand U Uv 1 u v
    rw [e2RhsCand_one]
    rfl
  · intro u v
    show e2ResOm U Uv u v = Uv 2 u v - e2RhsCand U Uv 2 u v
    rw [e2RhsCand_two]
    rfl

/-- 三行をまとめた rhs の差の評価: |rhs(候補) − rhs(F)| ≤ L23·W。 -/
theorem e2_rhs_cand_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) a) (hv : v ∈ Icc (0:ℝ) b) :
    ∀ i, |e2RhsCand U Uv i u v - e2RhsF F i u v|
      ≤ e2LB23 M m * e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  apply e2_forall_fin_three
  · exact e2_rhsR_cand_le hB hEv hu hv
  · exact e2_rhsW_cand_le hB hEv hu hv
  · exact e2_rhsOm_cand_le hB hEv hu hv

/-- 核心の点ごとの評価: |Uv_i − Duv F_i| ≤ |D_i| + L23·W。 -/
theorem e2_volterra_duv_sub_le {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v|
        ≤ |e2VolterraRes U Uv i u v| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v := by
  intro i u hu v hv
  have hid : Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v
      = e2VolterraRes U Uv i u v
        + (e2RhsCand U Uv i u v - e2RhsF F i u v) := by
    rw [e2_volterra_duv_eq_rhsF hEv, e2_volterra_res_eq]
    ring
  calc |Uv i u v - CFT.Wedge.Duv (e2Fields F i) u v|
      = |e2VolterraRes U Uv i u v
          + (e2RhsCand U Uv i u v - e2RhsF F i u v)| := by rw [hid]
    _ ≤ |e2VolterraRes U Uv i u v|
          + |e2RhsCand U Uv i u v - e2RhsF F i u v| := abs_add_le _ _
    _ ≤ |e2VolterraRes U Uv i u v| + e2LB23 M m * e2VolterraW
          (e2VolterraDelta F U) (e2VolterraDeltaU F U)
          (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u v :=
        add_le_add_left (e2_rhs_cand_le hB hEv hu hv i) _

/- ## F 側 rhs の切片の連続性と W の v 切片の連続性 -/

/-- rhs_i(F) の v 切片の連続性 (Duv の可積分性に使う)。 -/
theorem e2_rhsF_v_continuousOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F) {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) :
    ∀ i, ContinuousOn (fun s => e2RhsF F i u s) (Icc (0:ℝ) b) := by
  obtain ⟨hr, hW, hOmF, hDur, hDvr, hDuOm, hDvOm, hDuvr, hr0, hOm0⟩ := hreg
  have hs : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      ContinuousOn (fun s => g u s) (Icc (0:ℝ) b) :=
    fun g hg => (hg.comp (continuous_const.prod_mk continuous_id)).continuousOn
  apply e2_forall_fin_three
  · rw [e2RhsF_zero]
    exact e2_continuousOn_c5 (t := Icc (0:ℝ) b)
      (e2_rhsR_continuousOn (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.2 ≠ 0})
        (fun p hp => hp))
      (hs _ hOmF) (hs _ hW) (hs _ hDur) (hs _ hDvr) (hs _ hr)
      (fun s _ => hr0 u s)
  · rw [e2RhsF_one]
    exact e2_continuousOn_c3 (t := Icc (0:ℝ) b)
      (e2_rhsW_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp))
      (hs _ hOmF) (hs _ hW) (hs _ hr)
      (fun s _ => hr0 u s)
  · rw [e2RhsF_two]
    exact e2_continuousOn_c6 (t := Icc (0:ℝ) b)
      (e2_rhsOm_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0})
        (fun p hp => hp))
      (hs _ hOmF) (hs _ hDuOm) (hs _ hDvOm) (hs _ hDuvr) (hs _ hr) (hs _ hW)
      (fun s _ => ⟨hOm0 u s, hr0 u s⟩)

/-- rhs_i(F) の u 切片の連続性 (Duv の可積分性に使う)。 -/
theorem e2_rhsF_u_continuousOn {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    ∀ i, ContinuousOn (fun t => e2RhsF F i t v) (Icc (0:ℝ) a) := by
  obtain ⟨hr, hW, hOmF, hDur, hDvr, hDuOm, hDvOm, hDuvr, hr0, hOm0⟩ := hreg
  have hs : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      ContinuousOn (fun t => g t v) (Icc (0:ℝ) a) :=
    fun g hg => (hg.comp (continuous_id.prod_mk continuous_const)).continuousOn
  apply e2_forall_fin_three
  · rw [e2RhsF_zero]
    exact e2_continuousOn_c5 (t := Icc (0:ℝ) a)
      (e2_rhsR_continuousOn (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.2 ≠ 0})
        (fun p hp => hp))
      (hs _ hOmF) (hs _ hW) (hs _ hDur) (hs _ hDvr) (hs _ hr)
      (fun t _ => hr0 t v)
  · rw [e2RhsF_one]
    exact e2_continuousOn_c3 (t := Icc (0:ℝ) a)
      (e2_rhsW_continuousOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ≠ 0})
        (fun p hp => hp))
      (hs _ hOmF) (hs _ hW) (hs _ hr)
      (fun t _ => hr0 t v)
  · rw [e2RhsF_two]
    exact e2_continuousOn_c6 (t := Icc (0:ℝ) a)
      (e2_rhsOm_continuousOn
        (s := {p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | p.1 ≠ 0 ∧ p.2.2.2.2.1 ≠ 0})
        (fun p hp => hp))
      (hs _ hOmF) (hs _ hDuOm) (hs _ hDvOm) (hs _ hDuvr) (hs _ hr) (hs _ hW)
      (fun t _ => ⟨hOm0 t v, hr0 t v⟩)

/-- W の v 切片の連続性 (B2 の積分の可積分性に使う)。 -/
theorem e2_volterra_W_continuousOn_v {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) a) :
    ContinuousOn (fun s => e2VolterraW (e2VolterraDelta F U) (e2VolterraDeltaU F U)
      (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) (Icc (0:ℝ) b) := by
  have hδ := e2_volterra_delta_cont hreg hC2
  have hdu := e2_volterra_deltaU_cont hreg hC1 hC2
  have hdv := e2_volterra_deltaV_cont hreg hC1 hC2
  have hD := e2_volterra_res_contOn hreg hC2 hR hOm
  have hslice : ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      Continuous (fun s => g u s) :=
    fun g hg => hg.comp (continuous_const.prod_mk continuous_id)
  have hsδ : ∀ i, ContinuousOn (fun s => e2VolterraDelta F U i u s) (Icc (0:ℝ) b) :=
    fun i => (hslice _ (hδ i)).continuousOn
  have hsdu : ∀ i, ContinuousOn (fun s => e2VolterraDeltaU F U i u s) (Icc (0:ℝ) b) :=
    fun i => (hslice _ (hdu i)).continuousOn
  have hsdv : ∀ i, ContinuousOn (fun s => e2VolterraDeltaV F U Uv i u s) (Icc (0:ℝ) b) :=
    fun i => (hslice _ (hdv i)).continuousOn
  have hsD : ∀ i, ContinuousOn (fun s => e2VolterraRes U Uv i u s) (Icc (0:ℝ) b) :=
    fun i => (hD i).comp ((continuous_const.prod_mk continuous_id).continuousOn)
      (fun s hs => ⟨hu, hs⟩)
  unfold e2VolterraW
  simp only [Fin.sum_univ_three]
  apply ContinuousOn.add
  · apply ContinuousOn.add
    · exact ((((hsδ 0).abs.add (hsdu 0).abs).add (hsdv 0).abs).add (hsD 0).abs)
    · exact ((((hsδ 1).abs.add (hsdu 1).abs).add (hsdv 1).abs).add (hsD 1).abs)
  · exact ((((hsδ 2).abs.add (hsdu 2).abs).add (hsdv 2).abs).add (hsD 2).abs)

/- ## B2・B3 の主定理 -/

/-- B2: |Duδ_i(u,v)| ≤ ∫₀^v (|D_i(u,s)| + L23·W(u,s)) ds。 -/
theorem e2_volterra_b2 {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hComm : ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v)
    (hU0 : ∀ i u, U i u 0 = e2CapData i u)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaU F U i u v|
        ≤ ∫ s in (0:ℝ)..v, (|e2VolterraRes U Uv i u s| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) u s) := by
  intro i u hu v hv
  have hv0 : (0:ℝ) ≤ v := hv.1
  have hg0 : (fun s => e2VolterraDeltaU F U i u s) 0 = 0 :=
    e2_volterra_deltaU_cap hData hU0 i u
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
      have heq : (fun s => CFT.Wedge.Duv (e2Fields F i) u s)
          = fun s => e2RhsF F i u s :=
        funext fun s => e2_volterra_duv_eq_rhsF hEv i u s
      rw [heq]
      exact ((e2_rhsF_v_continuousOn hreg hu i).mono
        (Set.Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc hv0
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
    exact e2_volterra_duv_sub_le hB hEv i u hu s hsIcc
  exact le_trans hftc hle

/-- B3: |Dvδ_i(u,v)| ≤ ∫₀^u (|D_i(t,v)| + L23·W(t,v)) dt。 -/
theorem e2_volterra_b3 {F : CFT.Wedge.WedgeFields} {a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEv : CFT.Wedge.WedgeEvolutionEqs F)
    (hDv : ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u)
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      |e2VolterraDeltaV F U Uv i u v|
        ≤ ∫ t in (0:ℝ)..u, (|e2VolterraRes U Uv i t v| + e2LB23 M m * e2VolterraW
            (e2VolterraDelta F U) (e2VolterraDeltaU F U)
            (e2VolterraDeltaV F U Uv) (e2VolterraRes U Uv) t v) := by
  intro i u hu v hv
  have hu0 : (0:ℝ) ≤ u := hu.1
  have hg0 : (fun t => e2VolterraDeltaV F U Uv i t v) 0 = 0 :=
    e2_volterra_deltaV_neck hData i v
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
      have heq : (fun t => CFT.Wedge.Duv (e2Fields F i) t v)
          = fun t => e2RhsF F i t v :=
        funext fun t => e2_volterra_duv_eq_rhsF hEv i t v
      rw [heq]
      exact ((e2_rhsF_u_continuousOn hreg hv i).mono
        (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu0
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
    exact e2_volterra_duv_sub_le hB hEv i t htIcc v hv
  exact le_trans hftc hle

end CFT.E2
