import CFT.Junction.E2DiffVolterra
import CFT.Junction.E2DiffPropagate

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (b) の第3部 (b) の第1段 (E2-2c-16b-3b-1) (2026-11-23 日中):
  B1 の導出。

  16b-3b の細分:
  - 16b-3b-1 [この段]: B1 (|δ_i(u,v)| ≤ ∫₀^u |Duδ_i(t,v)| dt)。
    δ(0,v) = 0 (候補 = 首データ、e2_int_cand_ray_neck) と FTC
    (e2_volterra_ftc_u) から。δ・duδ・dvδ・D の Fin 3 族の定義と、
    背景場の C¹ 正則性 E2BackgroundC1 (切片の微分可能性と Du/Dv の
    連続性) の導入もこの段で行う。F 側の切片の微分可能性は、2c-7/14 の
    hSo・hCommOm と同じ流儀で仮定として明示する (発展方程式と
    E2BackgroundReg だけからは出ない。16c の組立てでウェッジ存在の
    GlobalC2 から discharge する段に回す)。
  - 16b-3b-2 [次回以降]: 係数差のリプシッツ評価
    (多変数の平均値定理、有理関数)。
  - 16b-3b-3 [次回以降]: B4 の導出
    (16b-2 の公式 + 係数差のリプシッツ評価 + D(0,v) = 0 からの FTC)。
  - 16b-3b-4 [次回以降]: B2・B3 の導出
    (Duv δ = D + (rhs(候補) − rhs(F)) と rhs の差のリプシッツ評価)。

  この段では新しい代数はない (FTC は一般補題 e2_volterra_ftc_u として
  16b-3 で既に証明済み)。検証は Lean の定理そのものが本体である。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- 背景場の成分を Fin 3 族にまとめたもの (0 = r、1 = W、2 = Om)。 -/
noncomputable def e2Fields (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ → ℝ :=
  ![F.r, F.W, F.Om]

/-- 成分 0 の評価。 -/
theorem e2Fields_zero (F : CFT.Wedge.WedgeFields) :
    e2Fields F 0 = F.r :=
  Matrix.cons_val_zero _ _

/-- 成分 1 の評価。 -/
theorem e2Fields_one (F : CFT.Wedge.WedgeFields) :
    e2Fields F 1 = F.W :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 成分 2 の評価。 -/
theorem e2Fields_two (F : CFT.Wedge.WedgeFields) :
    e2Fields F 2 = F.Om :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 背景場の C¹ 正則性: 各成分の u・v 切片が微分可能で、Du・Dv が
    (u, v) について連続。E2BackgroundReg (値と Du/Dv/Duv の連続性) に
    切片の微分可能性を加えたもの。W の Du・Dv の連続性も含む
    (E2BackgroundReg にはないが、duδ・dvδ の連続性に要る)。 -/
def E2BackgroundC1 (F : CFT.Wedge.WedgeFields) : Prop :=
  (∀ i u v, DifferentiableAt ℝ (fun t => e2Fields F i t v) u)
    ∧ (∀ i u v, DifferentiableAt ℝ (fun s => e2Fields F i u s) v)
    ∧ (∀ i, Continuous (Function.uncurry (CFT.Wedge.Du (e2Fields F i))))
    ∧ (∀ i, Continuous (Function.uncurry (CFT.Wedge.Dv (e2Fields F i))))

/-- 差分 δ := 候補 − F (成分ごと)。 -/
noncomputable def e2VolterraDelta (F : CFT.Wedge.WedgeFields)
    (U : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  fun i u v => e2IntCand U i u v - e2Fields F i u v

/-- δ の成分 0 の評価。 -/
theorem e2VolterraDelta_zero (F : CFT.Wedge.WedgeFields) (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDelta F U 0 = fun u v => e2IntCand U 0 u v - F.r u v := by
  funext u v
  show e2IntCand U 0 u v - e2Fields F 0 u v = e2IntCand U 0 u v - F.r u v
  rw [e2Fields_zero]

/-- δ の成分 1 の評価。 -/
theorem e2VolterraDelta_one (F : CFT.Wedge.WedgeFields) (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDelta F U 1 = fun u v => e2IntCand U 1 u v - F.W u v := by
  funext u v
  show e2IntCand U 1 u v - e2Fields F 1 u v = e2IntCand U 1 u v - F.W u v
  rw [e2Fields_one]

/-- δ の成分 2 の評価。 -/
theorem e2VolterraDelta_two (F : CFT.Wedge.WedgeFields) (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDelta F U 2 = fun u v => e2IntCand U 2 u v - F.Om u v := by
  funext u v
  show e2IntCand U 2 u v - e2Fields F 2 u v = e2IntCand U 2 u v - F.Om u v
  rw [e2Fields_two]

/-- δ の u 微分 duδ := U − Du F (成分ごと)。 -/
noncomputable def e2VolterraDeltaU (F : CFT.Wedge.WedgeFields)
    (U : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  fun i u v => U i u v - CFT.Wedge.Du (e2Fields F i) u v

/-- duδ の成分 0 の評価。 -/
theorem e2VolterraDeltaU_zero (F : CFT.Wedge.WedgeFields) (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDeltaU F U 0 = fun u v => U 0 u v - CFT.Wedge.Du F.r u v := by
  funext u v
  show U 0 u v - CFT.Wedge.Du (e2Fields F 0) u v
    = U 0 u v - CFT.Wedge.Du F.r u v
  rw [e2Fields_zero]

/-- duδ の成分 1 の評価。 -/
theorem e2VolterraDeltaU_one (F : CFT.Wedge.WedgeFields) (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDeltaU F U 1 = fun u v => U 1 u v - CFT.Wedge.Du F.W u v := by
  funext u v
  show U 1 u v - CFT.Wedge.Du (e2Fields F 1) u v
    = U 1 u v - CFT.Wedge.Du F.W u v
  rw [e2Fields_one]

/-- duδ の成分 2 の評価。 -/
theorem e2VolterraDeltaU_two (F : CFT.Wedge.WedgeFields) (U : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDeltaU F U 2 = fun u v => U 2 u v - CFT.Wedge.Du F.Om u v := by
  funext u v
  show U 2 u v - CFT.Wedge.Du (e2Fields F 2) u v
    = U 2 u v - CFT.Wedge.Du F.Om u v
  rw [e2Fields_two]

/-- δ の v 微分 dvδ := e2IntCandV Uv − Dv F (成分ごと)。B2・B3 で使う。 -/
noncomputable def e2VolterraDeltaV (F : CFT.Wedge.WedgeFields)
    (U Uv : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  fun i u v => e2IntCandV Uv i u v - CFT.Wedge.Dv (e2Fields F i) u v

/-- dvδ の成分 0 の評価。 -/
theorem e2VolterraDeltaV_zero (F : CFT.Wedge.WedgeFields)
    (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDeltaV F U Uv 0 = fun u v => e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v := by
  funext u v
  show e2IntCandV Uv 0 u v - CFT.Wedge.Dv (e2Fields F 0) u v
    = e2IntCandV Uv 0 u v - CFT.Wedge.Dv F.r u v
  rw [e2Fields_zero]

/-- dvδ の成分 1 の評価。 -/
theorem e2VolterraDeltaV_one (F : CFT.Wedge.WedgeFields)
    (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDeltaV F U Uv 1 = fun u v => e2IntCandV Uv 1 u v - CFT.Wedge.Dv F.W u v := by
  funext u v
  show e2IntCandV Uv 1 u v - CFT.Wedge.Dv (e2Fields F 1) u v
    = e2IntCandV Uv 1 u v - CFT.Wedge.Dv F.W u v
  rw [e2Fields_one]

/-- dvδ の成分 2 の評価。 -/
theorem e2VolterraDeltaV_two (F : CFT.Wedge.WedgeFields)
    (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraDeltaV F U Uv 2 = fun u v => e2IntCandV Uv 2 u v - CFT.Wedge.Dv F.Om u v := by
  funext u v
  show e2IntCandV Uv 2 u v - CFT.Wedge.Dv (e2Fields F 2) u v
    = e2IntCandV Uv 2 u v - CFT.Wedge.Dv F.Om u v
  rw [e2Fields_two]

/-- 残差 D の Fin 3 族 (0 = D_r、1 = D_W、2 = D_Om)。 -/
noncomputable def e2VolterraRes (U Uv : Fin 3 → ℝ → ℝ → ℝ) : Fin 3 → ℝ → ℝ → ℝ :=
  ![fun u v => e2ResR U Uv u v, fun u v => e2ResW U Uv u v,
    fun u v => e2ResOm U Uv u v]

/-- D の成分 0 の評価。 -/
theorem e2VolterraRes_zero (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraRes U Uv 0 = fun u v => e2ResR U Uv u v :=
  Matrix.cons_val_zero _ _

/-- D の成分 1 の評価。 -/
theorem e2VolterraRes_one (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraRes U Uv 1 = fun u v => e2ResW U Uv u v :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- D の成分 2 の評価。 -/
theorem e2VolterraRes_two (U Uv : Fin 3 → ℝ → ℝ → ℝ) :
    e2VolterraRes U Uv 2 = fun u v => e2ResOm U Uv u v :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- δ は首の光線 (u = 0) 上で 0 (候補 = 首データ)。 -/
theorem e2_volterra_delta_neck {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F)
    {U : Fin 3 → ℝ → ℝ → ℝ} (v : ℝ) :
    ∀ i, e2VolterraDelta F U i 0 v = 0 := by
  have h : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck hData v
  apply e2_forall_fin_three
  · show e2IntCand U 0 0 v - F.r 0 v = 0
    rw [h.1, sub_self]
  · show e2IntCand U 1 0 v - F.W 0 v = 0
    rw [h.2.1, sub_self]
  · show e2IntCand U 2 0 v - F.Om 0 v = 0
    rw [h.2.2, sub_self]

/-- δ の u 切片の微分は duδ (候補の u 微分は U、F 側は Du)。 -/
theorem e2_volterra_delta_hasDerivAt_u {F : CFT.Wedge.WedgeFields}
    (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i)) :
    ∀ i u v, HasDerivAt (fun t => e2VolterraDelta F U i t v) (e2VolterraDeltaU F U i u v) u := by
  intro i u v
  have hF : HasDerivAt (fun t => e2Fields F i t v)
      (CFT.Wedge.Du (e2Fields F i) u v) u :=
    (hC1.1 i u v).hasDerivAt
  exact (e2_int_cand_hasDerivAt_u hC2 i u v).sub hF

/-- duδ の u 切片は連続 (U の切片と Du F の切片の差)。 -/
theorem e2_volterra_deltaU_cont_slice {F : CFT.Wedge.WedgeFields}
    (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (i : Fin 3) (v : ℝ) :
    Continuous (fun t => e2VolterraDeltaU F U i t v) := by
  have hU : Continuous (fun t => U i t v) :=
    (hC2 i).cont.comp (continuous_id.prod_mk continuous_const)
  have hD : Continuous (fun t => CFT.Wedge.Du (e2Fields F i) t v) :=
    (hC1.2.2.1 i).comp (continuous_id.prod_mk continuous_const)
  exact hU.sub hD

/-- B1: |δ_i(u,v)| ≤ ∫₀^u |duδ_i(t,v)| dt (FTC と δ(0,v) = 0 から)。
    e2_volterra_unique の hB1 と同じ形。 -/
theorem e2_volterra_delta_b1 {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    (hData : CFT.Wedge.HasWedgeData F) (hC1 : E2BackgroundC1 F)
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
  · exact e2_volterra_delta_neck hData v i

/-- 残差 D は首の光線上で 0 (B4 の FTC の出発点)。 -/
theorem e2_volterra_res_neck_family {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) (v : ℝ) :
    ∀ i, e2VolterraRes U Uv i 0 v = 0 := by
  have h := e2_res_neck hEv hData hSo hCommOm hC2 hV0 v
  apply e2_forall_fin_three
  · show e2ResR U Uv 0 v = 0
    exact h.1
  · show e2ResW U Uv 0 v = 0
    exact h.2.1
  · show e2ResOm U Uv 0 v = 0
    exact h.2.2

end CFT.E2
