import CFT.Junction.E2DiffVolterraB1

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (c) (E2-2c-16c) の第1段 (2026-11-24 夜間):
  元の系の一意性への帰着のための、背景場 F 側の正則性仮定の discharge。

  16c の細分:
  - 16c-1 [この段]: F の各成分が GlobalC2 (混合 C² 級、値・∂_u・∂_v・
      ∂_u∂_v が連続) ならば、組立て `e2_volterra_assemble` の F 側の仮定
      すべてが従う: `E2BackgroundReg F` (非零は仮定として残す)、
      `E2BackgroundC1 F`、hComm (Du の v 微分 = Duv)、hDv (Dv の u 切片
      の微分可能性)、hSo、hCommOm。鍵は GlobalC2 の二つの混合微分の
      場 `deriv_uv_u`・`deriv_uv_v` で、ContDiffAt 2 を経由しない
      (GlobalC2 は ∂_u²・∂_v² を含まないため、2c-4 の Schwarz の定理
      は要らない)。
  - 16c-2 [次回以降]: U 側——実際の三つ組 (Du F.r, Du F.W, Du F.Om) が
      微分した系を満たすこと (2c-9 `e2_diff_triple_system`、hComm は
      16c-1 の `e2_comm_of_globalC2` から) と光線データ hU0・hV0
      (2c-7 `e2_cap_data_du`・`e2_neck_data_du` から)。
  - 16c-3 [次回以降]: hB (`E2VolterraB4Bounds`) の discharge——連続性と
      長方形のコンパクト性による係数・場の bound (2c-13 の局所化の流儀)。
  - 16c-4 [次回以降]: 候補の非零 hR・hOm——角での値 1 からの連続性に
      よる小さい長方形への局所化。
  - 16c-5 [次回以降]: 組立て——同じ特性データをもつ二つのウェッジ解は
      長方形の上で一致する (元の系の一意性)。
  - 残り: 内部での D̃ < 0 の符号の解析的な証明。

  検証は Lean の定理そのものが本体である (新しい代数はない)。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-- GlobalC2 の u 微分場は `CFT.Wedge.Du` に一致する。 -/
theorem e2_du_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Wedge.Du (e2Fields F i) u v = du i u v := by
  show deriv (fun t => e2Fields F i t v) u = du i u v
  exact (hF i).deriv_u u v |>.deriv

/-- GlobalC2 の v 微分場は `CFT.Wedge.Dv` に一致する。 -/
theorem e2_dv_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Wedge.Dv (e2Fields F i) u v = dv i u v := by
  show deriv (fun s => e2Fields F i u s) v = dv i u v
  exact (hF i).deriv_v u v |>.deriv

/-- GlobalC2 の混合微分場は `CFT.Wedge.Duv` に一致する
    (`deriv_uv_u` の方を使う)。 -/
theorem e2_duv_eq {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) (u v : ℝ) :
    CFT.Wedge.Duv (e2Fields F i) u v = duv i u v := by
  have hfun : (fun u' => deriv (fun v' => e2Fields F i u' v') v)
      = fun u' => dv i u' v := by
    funext u'
    exact (hF i).deriv_v u' v |>.deriv
  show deriv (fun u' => deriv (fun v' => e2Fields F i u' v') v) u = duv i u v
  rw [hfun]
  exact (hF i).deriv_uv_u u v |>.deriv

/-- `Du` は連続 (GlobalC2 の `cont_u` から)。 -/
theorem e2_du_continuous {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) :
    Continuous (Function.uncurry (CFT.Wedge.Du (e2Fields F i))) := by
  have hfun : Function.uncurry (CFT.Wedge.Du (e2Fields F i))
      = Function.uncurry (du i) := by
    funext ⟨u, v⟩
    exact e2_du_eq hF i u v
  rw [hfun]
  exact (hF i).cont_u

/-- `Dv` は連続 (GlobalC2 の `cont_v` から)。 -/
theorem e2_dv_continuous {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) :
    Continuous (Function.uncurry (CFT.Wedge.Dv (e2Fields F i))) := by
  have hfun : Function.uncurry (CFT.Wedge.Dv (e2Fields F i))
      = Function.uncurry (dv i) := by
    funext ⟨u, v⟩
    exact e2_dv_eq hF i u v
  rw [hfun]
  exact (hF i).cont_v

/-- `Duv` は連続 (GlobalC2 の `cont_uv` から)。 -/
theorem e2_duv_continuous {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) :
    Continuous (Function.uncurry (CFT.Wedge.Duv (e2Fields F i))) := by
  have hfun : Function.uncurry (CFT.Wedge.Duv (e2Fields F i))
      = Function.uncurry (duv i) := by
    funext ⟨u, v⟩
    exact e2_duv_eq hF i u v
  rw [hfun]
  exact (hF i).cont_uv

/-- GlobalC2 から `E2BackgroundReg F` が従う (非零は仮定として残す。
    非零は角での値 1 からの連続性による局所化で 16c-4 で落とす)。 -/
theorem e2_background_reg_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    E2BackgroundReg F := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, hOm⟩
  · rw [← e2Fields_zero]
    exact (hF 0).cont
  · rw [← e2Fields_one]
    exact (hF 1).cont
  · rw [← e2Fields_two]
    exact (hF 2).cont
  · rw [← e2Fields_zero]
    exact e2_du_continuous hF 0
  · rw [← e2Fields_zero]
    exact e2_dv_continuous hF 0
  · rw [← e2Fields_two]
    exact e2_du_continuous hF 2
  · rw [← e2Fields_two]
    exact e2_dv_continuous hF 2
  · rw [← e2Fields_zero]
    exact e2_duv_continuous hF 0

/-- GlobalC2 から `E2BackgroundC1 F` が従う。 -/
theorem e2_background_c1_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    E2BackgroundC1 F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i u v
    exact ((hF i).deriv_u u v).differentiableAt
  · intro i u v
    exact ((hF i).deriv_v u v).differentiableAt
  · intro i
    exact e2_du_continuous hF i
  · intro i
    exact e2_dv_continuous hF i

/-- GlobalC2 から hComm の形の交換が従う (`deriv_uv_v` の方を使う)。
    2c-4 の Schwarz の定理は要らない。 -/
theorem e2_comm_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      (CFT.Wedge.Duv (e2Fields F i) u v) v := by
  intro i u v
  have hfun : (fun s => CFT.Wedge.Du (e2Fields F i) u s)
      = fun s => du i u s := by
    funext s
    exact e2_du_eq hF i u s
  rw [hfun, e2_duv_eq hF i u v]
  exact (hF i).deriv_uv_v u v

/-- GlobalC2 から hDv の形 (Dv の u 切片の微分可能性) が従う
    (`deriv_uv_u` の方を使う)。 -/
theorem e2_dv_diff_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u := by
  intro i u v
  have hfun : (fun t => CFT.Wedge.Dv (e2Fields F i) t v)
      = fun t => dv i t v := by
    funext t
    exact e2_dv_eq hF i t v
  rw [hfun]
  exact ((hF i).deriv_uv_u u v).differentiableAt

/-- GlobalC2 から hSo の形が従う (成分 2 = Om、u = 0)。 -/
theorem e2_so_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v := by
  intro v
  have hfun : (fun v' => CFT.Wedge.Du F.Om 0 v') = fun v' => du 2 0 v' := by
    funext v'
    rw [← e2Fields_two]
    exact e2_du_eq hF 2 0 v'
  rw [hfun]
  exact ((hF 2).deriv_uv_v 0 v).differentiableAt

/-- GlobalC2 から hCommOm の形が従う (成分 2 = Om、u = 0)。 -/
theorem e2_commOm_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i)) :
    ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v := by
  intro v
  have hfun : (fun v' => CFT.Wedge.Du F.Om 0 v') = fun v' => du 2 0 v' := by
    funext v'
    rw [← e2Fields_two]
    exact e2_du_eq hF 2 0 v'
  rw [hfun, ← e2Fields_two, e2_duv_eq hF 2 0 v]
  exact (hF 2).deriv_uv_v 0 v |>.deriv

/-- まとめ: GlobalC2 から組立て `e2_volterra_assemble` の F 側の仮定
    すべてが従う (非零は仮定として残す)。 -/
theorem e2_background_regularity_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hr : ∀ u v, F.r u v ≠ 0) (hOm : ∀ u v, F.Om u v ≠ 0) :
    E2BackgroundReg F ∧ E2BackgroundC1 F ∧
      (∀ i u v, HasDerivAt (fun s => CFT.Wedge.Du (e2Fields F i) u s)
        (CFT.Wedge.Duv (e2Fields F i) u v) v) ∧
      (∀ i u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Dv (e2Fields F i) t v) u) ∧
      (∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v) ∧
      (∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
        = CFT.Wedge.Duv F.Om 0 v) :=
  ⟨e2_background_reg_of_globalC2 hF hr hOm,
    e2_background_c1_of_globalC2 hF,
    e2_comm_of_globalC2 hF,
    e2_dv_diff_of_globalC2 hF,
    e2_so_of_globalC2 hF,
    e2_commOm_of_globalC2 hF⟩

end CFT.E2
