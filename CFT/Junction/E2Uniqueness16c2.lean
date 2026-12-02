import CFT.Junction.E2Uniqueness16c
import CFT.Junction.E2DiffSystemIdentifyUniq
import CFT.Junction.E2DiffRayDataC1

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第16段 (c) (E2-2c-16c) の第2段 (2026-11-24 夜間):
  元の系の一意性への帰着のための、U 側——実際の三つ組の系と光線データ。

  16c の細分 (更新):
  - 16c-1 [済]: F 側の正則性仮定の discharge (GlobalC2 から)。
  - 16c-2 [この段]: U 側。実際の三つ組 (Du F.r, Du F.W, Du F.Om) が
      微分した系 (e2DiffRHSof の形) を長方形の上で満たすこと
      (`e2_actual_triple_system`、2c-9 `e2_diff_triple_system` の適用。
      hComm は 16c-1 の `e2_comm_of_globalC2` から) と、光線データが
      帽子・首データに一致すること (`e2_actual_triple_cap`・
      `e2_actual_triple_neck`、2c-7 `e2_cap_data_du`・`e2_neck_data_du`
      から)。
  - 16c-3 [次回以降]: hB (`E2VolterraB4Bounds`) の discharge——連続性と
      長方形のコンパクト性による係数・場の bound (2c-13 の局所化の流儀)。
  - 16c-4 [次回以降]: 候補の非零 hR・hOm——角での値 1 からの連続性に
      よる小さい長方形への局所化。
  - 16c-5 [次回以降]: 組立て——同じ特性データをもつ二つのウェッジ解は
      長方形の上で一致する (元の系の一意性)。
  - 残り: 内部での D̃ < 0 の符号の解析的な証明。

  正直な記録 — GlobalC2 からは出ない一段の正則性 (この段の原子的な核):
  GlobalC2 は混合 C² 級 (∂_u²・∂_v² を含まない) なので、2c-9 の行の
  同一視に要る次の三つの微分可能性は GlobalC2 からは出ない:
  (i) hDu_r : (fun u' => Du F.r u' v) の u での微分可能性 (Duu r の存在)、
  (ii) hDu_Om : (fun u' => Du F.Om u' v) の u での微分可能性 (Duu Om の存在)、
  (iii) hDuv_r : (fun u' => Duv F.r u' v) の u での微分可能性
      (∂_u∂_u∂_v r の存在。`e2_diff_Om_eq` の ruv スロットの鎖則に要る)。
  行 1 (W 方程式) は 1 階微分の微分可能性だけで閉じるが、行 0・行 2 は
  (i)〜(iii) を要る。この段ではこの三つを明示的な仮定として残す
  (条件付きの形)。これらは R1 の「一段滑らかさ」の問題そのもので、
  Volterra の組立て (16b-4) による同一視 Du F = U* (U* は GlobalC2 の
  存在解、2c-15) が 16c-5 で a posteriori に落とす段に回す。すなわち
  この段で残る原子的な核は「Duu・∂_uDuv の存在」の三つに絞られた。
  なお光線データ (帽子・首) は GlobalC2 だけで閉じる (hRu・hQu は
  GlobalC2 の `deriv_uv_v` から、hComm は 16c-1 の
  `e2_comm_of_globalC2` から)。

  検証は Lean の定理そのものが本体である (新しい代数はない)。
-/

open Real Set

namespace CFT.E2

/-- GlobalC2 から成分の u 切片の微分可能性が従う。 -/
theorem e2_slice_diff_u_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) (u v : ℝ) :
    DifferentiableAt ℝ (fun t => e2Fields F i t v) u :=
  ((hF i).deriv_u u v).differentiableAt

/-- GlobalC2 から hComm の deriv 形が従う
    (16c-1 の `e2_comm_of_globalC2` の `.deriv`)。 -/
theorem e2_comm_deriv_of_globalC2 {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (i : Fin 3) (u v : ℝ) :
    deriv (fun s => CFT.Wedge.Du (e2Fields F i) u s) v
      = CFT.Wedge.Duv (e2Fields F i) u v :=
  (e2_comm_of_globalC2 hF i u v).deriv

/-- 実際の三つ組は微分した系を長方形の上で満たす
    (条件付き: Duu r・Duu Om・∂_uDuv r の存在を仮定として明示する。
    その他の仮定はすべて GlobalC2 から discharge する)。 -/
theorem e2_actual_triple_system {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hne : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, F.r u v ≠ 0 ∧ F.Om u v ≠ 0)
    (hDu_r : ∀ u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.r t v) u)
    (hDu_Om : ∀ u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.Om t v) u)
    (hDuv_r : ∀ u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Duv F.r t v) u) :
    ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2DiffDuv F i u v = e2DiffRHSof F i u v (fun j => e2DiffD F j u v)
        (fun j => e2DiffDu F j u v) (fun j => e2DiffDv F j u v) := by
  intro i u hu v hv
  obtain ⟨hr0, hOm0⟩ := hne u hu v hv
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
  have hOm : DifferentiableAt ℝ (fun u' => F.Om u' v) u := by
    have h := e2_slice_diff_u_of_globalC2 hF 2 u v
    rwa [e2Fields_two] at h
  have hW : DifferentiableAt ℝ (fun u' => F.W u' v) u := by
    have h := e2_slice_diff_u_of_globalC2 hF 1 u v
    rwa [e2Fields_one] at h
  have hr : DifferentiableAt ℝ (fun u' => F.r u' v) u := by
    have h := e2_slice_diff_u_of_globalC2 hF 0 u v
    rwa [e2Fields_zero] at h
  have hDv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' v) u := by
    have h := e2_dv_diff_of_globalC2 hF 0 u v
    rwa [e2Fields_zero] at h
  have hDvOm : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.Om u' v) u := by
    have h := e2_dv_diff_of_globalC2 hF 2 u v
    rwa [e2Fields_two] at h
  exact e2_diff_triple_system hev hComm_r hCommW hCommOm hOm hW hr
    (hDu_r u v) hDv (hDu_Om u v) hDvOm (hDuv_r u v) hr0 hOm0 i

/-- 実際の三つ組の帽子光線上のデータは帽子データに一致する
    (GlobalC2 だけで閉じる)。 -/
theorem e2_actual_triple_cap {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i u, e2DiffD F i u 0 = e2CapData i u := by
  apply e2_forall_fin_three
  · intro u
    simp only [e2DiffD, Matrix.cons_val_zero]
    exact (e2_cap_data_du hData u).1.symm
  · intro u
    simp only [e2DiffD, Matrix.cons_val_one, Matrix.head_cons]
    exact (e2_cap_data_du hData u).2.1.symm
  · intro u
    simp only [e2DiffD, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact (e2_cap_data_du hData u).2.2.symm

/-- 実際の三つ組の首光線上のデータは首データに一致する
    (GlobalC2 だけで閉じる: hRu・hQu は `deriv_uv_v` から、
    hComm は 16c-1 の `e2_comm_of_globalC2` から)。 -/
theorem e2_actual_triple_neck {F : CFT.Wedge.WedgeFields}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i v, e2DiffD F i 0 v = e2NeckData F i v := by
  have hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v := by
    intro v
    have h := ((hF 0).deriv_uv_v 0 v).differentiableAt
    have hfun : (fun v' => CFT.Wedge.Du F.r 0 v') = fun v' => du 0 0 v' := by
      funext v'
      rw [← e2Fields_zero]
      exact e2_du_eq hF 0 0 v'
    rwa [hfun]
  have hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v := by
    intro v
    have h := ((hF 1).deriv_uv_v 0 v).differentiableAt
    have hfun : (fun v' => CFT.Wedge.Du F.W 0 v') = fun v' => du 1 0 v' := by
      funext v'
      rw [← e2Fields_one]
      exact e2_du_eq hF 1 0 v'
    rwa [hfun]
  have hComm_r0 : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v := by
    intro v
    have h := e2_comm_deriv_of_globalC2 hF 0 0 v
    rwa [e2Fields_zero] at h
  have hCommW0 : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v := by
    intro v
    have h := e2_comm_deriv_of_globalC2 hF 1 0 v
    rwa [e2Fields_one] at h
  apply e2_forall_fin_three
  · intro v
    simp only [e2DiffD, Matrix.cons_val_zero]
    exact (e2_neck_data_du hev hData hRu hComm_r0 hQu hCommW0 v).1.symm
  · intro v
    simp only [e2DiffD, Matrix.cons_val_one, Matrix.head_cons]
    exact (e2_neck_data_du hev hData hRu hComm_r0 hQu hCommW0 v).2.1.symm
  · intro v
    simp only [e2DiffD, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact (e2_neck_data_du hev hData hRu hComm_r0 hQu hCommW0 v).2.2.symm

/-- まとめ: GlobalC2・発展方程式・特性データ・非零のもとで、実際の三つ組は
    微分した系を長方形の上で満たし、両光線上のデータは帽子・首データに
    一致する。ただし系の方は Duu r・Duu Om・∂_uDuv r の存在を仮定として
    明示した条件付きの形 (16c-5 で Volterra の同一視により discharge する)。 -/
theorem e2_actual_triple_of_globalC2 {F : CFT.Wedge.WedgeFields} {a b : ℝ}
    {du dv duv : Fin 3 → ℝ → ℝ → ℝ}
    (hF : ∀ i, CFT.Goursat.GlobalC2 (e2Fields F i) (du i) (dv i) (duv i))
    (hev : CFT.Wedge.WedgeEvolutionEqs F)
    (hData : CFT.Wedge.HasWedgeData F)
    (hne : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, F.r u v ≠ 0 ∧ F.Om u v ≠ 0)
    (hDu_r : ∀ u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.r t v) u)
    (hDu_Om : ∀ u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Du F.Om t v) u)
    (hDuv_r : ∀ u v, DifferentiableAt ℝ (fun t => CFT.Wedge.Duv F.r t v) u) :
    (∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      e2DiffDuv F i u v = e2DiffRHSof F i u v (fun j => e2DiffD F j u v)
        (fun j => e2DiffDu F j u v) (fun j => e2DiffDv F j u v))
      ∧ (∀ i u, e2DiffD F i u 0 = e2CapData i u)
      ∧ (∀ i v, e2DiffD F i 0 v = e2NeckData F i v) :=
  ⟨e2_actual_triple_system hF hev hne hDu_r hDu_Om hDuv_r,
    e2_actual_triple_cap hData,
    e2_actual_triple_neck hF hev hData⟩

end CFT.E2
