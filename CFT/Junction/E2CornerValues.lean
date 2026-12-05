import CFT.Spherical.WedgeExistence
import CFT.Spherical.WedgeCornerConditions
import CFT.Spherical.R1HatConstraint
import CFT.Junction.E2AssembleLocalize

/-!
  R1-5 の局所化・最終段 (2026-12-03 深掘り、最終理論ツリー葉 R1-L14):
  `wedge_local_existence` の実際の解の角の値の露出 (companion)。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  角 (0, 0) の近くの正方形 [0, ε]×[0, ε] の上に存在する実際の C² 解 F
  (`CFT.WedgeExist.wedge_local_existence`) について、Volterra の組立て
  (`e2_volterra_assemble_on`、第10段) が仮説として要求する角の値を、
  存在定理の結論 (発展方程式 `WedgeEqsOn ε ε`・特性データ `WedgeDataOn ε ε`・
  長方形の上での C² 級 `C2On ε ε`) だけから露出させる。

  露出できるもの (このモジュールで証明):
  - 角の Du の値 3 つ: Du F.r 0 0 = 0、Du F.W 0 0 = 1/√2、Du F.Om 0 0 = 0
    (`e2_corner_du_values`)。C2On は辺の点でも両側の `HasDerivAt` を課すので、
    帽子データとの [0, ε] 上の一致と合わせると、角での微分はデータの微分で
    決まる (Ioi 0 上での微分の一意性)。
  - 角の Dv の値 3 つ: Dv F.r 0 0 = 0、Dv F.W 0 0 = 0、
    Dv F.Om 0 0 = deriv neckOm 0 (`e2_corner_dv_values`)。首データによる。
  - 角の Duv の値: Duv F.r 0 0 = 0、Duv F.Om 0 0 = −1
    (`e2_corner_duv_r`、`e2_corner_duv_Om`)。発展方程式を角で評価する。
  - hDeriv0 の discharge: deriv (fun s => Du F.Om 0 s) 0 = e2NeckData' F 2 0
    (`e2_corner_hDeriv0`)。左辺は C2On の deriv_uv_v から Duv F.Om 0 0 = −1、
    右辺は e2NeckData' の定義と deriv neckOm 0 = 0・neckOm 0 = 1・
    Du F.Om 0 0 = 0 から −1。
  - hSo の露出: Icc 0 ε 上での Du F.Om 0 · の HasDerivWithinAt
    (`e2_corner_hSo`)。C2On の deriv_uv_v の hasDerivWithinAt。

  露出できないもの (正直な記録):
  - GlobalC2 の証人 (Uu/Uv/Uuv)。`GlobalC2` は平面全体での述語で、
    `wedge_local_existence` の結論は正方形の上での `C2On` に弱めてあり、
    正方形の外での F の値は結論からは一切制約されない。したがって結論だけ
    からは GlobalC2 は原理的に出ない (場そのものは証明の中では大域 Goursat 解
    ⟨U 0, U 1, U 2⟩ で大域 C² だが、証人は定理の文に現れない。
    `E2DiffLocalize` の冒頭の監査と同じ結論)。同じ理由で、組立てが取る
    hComm・hDv (平面全体での微分可能性・交換関係) も結論からは出ない。
    これらを落とすには、存在証明を証人つきで再実行する強化版の存在定理が
    別に要る (この段では作らない。既存の定理の文は変更しない)。

  代数・数値の照合: 角での rhsR・rhsOm の値は第9段の sympy 照合
  (`/tmp/r1_neck_res_check.py`) と同じ値 (rhsR = 0、rhsOm = −1、
  e2NeckData' F 2 0 = −1)。フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real Set Filter Topology

namespace CFT.E2

/-! ### 角での微分はデータで決まる (一般の補題) -/

/-- 帽子側: C2On (辺でも両側微分を課す) と [0, ε] 上でのデータとの一致から、
    角での Du はデータ関数の微分に等しい。 -/
theorem e2_du_corner_of_data {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hC : CFT.WedgeUniq.C2On ε ε f)
    (hg : DifferentiableAt ℝ g 0)
    (hdata : ∀ u ∈ Icc (0:ℝ) ε, f u 0 = g u) :
    CFT.Wedge.Du f 0 0 = deriv g 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, hε.le⟩
  have hf : HasDerivWithinAt (fun t => f t 0) (CFT.Wedge.Du f 0 0) (Ioi (0:ℝ)) 0 :=
    (hC.deriv_u 0 h0 0 h0).hasDerivWithinAt
  have hgev : (fun t => f t 0) =ᶠ[𝓝[Ioi (0:ℝ)] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact hdata t ⟨ht.1.le, ht.2.le⟩
  have hg' : HasDerivWithinAt (fun t => f t 0) (deriv g 0) (Ioi (0:ℝ)) 0 :=
    hg.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hgev (hdata 0 h0)
  exact UniqueDiffWithinAt.eq_deriv (Ioi (0:ℝ)) (uniqueDiffWithinAt_Ioi (0:ℝ)) hf hg'

/-- 首側: 同じく、角での Dv はデータ関数の微分に等しい。 -/
theorem e2_dv_corner_of_data {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hC : CFT.WedgeUniq.C2On ε ε f)
    (hg : DifferentiableAt ℝ g 0)
    (hdata : ∀ v ∈ Icc (0:ℝ) ε, f 0 v = g v) :
    CFT.Wedge.Dv f 0 0 = deriv g 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, hε.le⟩
  have hf : HasDerivWithinAt (fun s => f 0 s) (CFT.Wedge.Dv f 0 0) (Ioi (0:ℝ)) 0 :=
    (hC.deriv_v 0 h0 0 h0).hasDerivWithinAt
  have hgev : (fun s => f 0 s) =ᶠ[𝓝[Ioi (0:ℝ)] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact hdata t ⟨ht.1.le, ht.2.le⟩
  have hg' : HasDerivWithinAt (fun s => f 0 s) (deriv g 0) (Ioi (0:ℝ)) 0 :=
    hg.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq hgev (hdata 0 h0)
  exact UniqueDiffWithinAt.eq_deriv (Ioi (0:ℝ)) (uniqueDiffWithinAt_Ioi (0:ℝ)) hf hg'

/-! ### 角の Du の値 3 つ -/

/-- 角の Du の値: Du F.r 0 0 = 0、Du F.W 0 0 = 1/√2、Du F.Om 0 0 = 0。
    `e2_volterra_assemble_on` の仮説 hRu0・hQu0・hSo0 の形そのもの。 -/
theorem e2_corner_du_values {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hε : 0 < ε) (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hCr : CFT.WedgeUniq.C2On ε ε F.r) (hCOm : CFT.WedgeUniq.C2On ε ε F.Om)
    (hCW : CFT.WedgeUniq.C2On ε ε F.W) :
    CFT.Wedge.Du F.r 0 0 = 0 ∧ CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2
      ∧ CFT.Wedge.Du F.Om 0 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e2_du_corner_of_data hε hCr
      (CFT.WedgeExist.capR_cd.differentiable le_rfl).differentiableAt
      (fun u hu => (hData.1 u hu).1)]
    exact CFT.Wedge.corner_capR_slope
  · rw [e2_du_corner_of_data hε hCW
      (CFT.WedgeExist.capW_cd.differentiable le_rfl).differentiableAt
      (fun u hu => (hData.1 u hu).2.2)]
    exact CFT.Wedge.corner_capW_slope
  · rw [e2_du_corner_of_data hε hCOm
      (CFT.WedgeExist.capOm_cd.differentiable le_rfl).differentiableAt
      (fun u hu => (hData.1 u hu).2.1), CFT.R1.capOm_deriv]
    exact CFT.Wedge.corner_capR_slope

/-! ### 角の Dv の値 3 つ -/

/-- 角の Dv の値: Dv F.r 0 0 = 0、Dv F.W 0 0 = 0、
    Dv F.Om 0 0 = deriv neckOm 0。
    `e2_volterra_assemble_on` の仮説 hDvr0・hDvW0・hDvOm0 の形そのもの。 -/
theorem e2_corner_dv_values {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hε : 0 < ε) (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hCr : CFT.WedgeUniq.C2On ε ε F.r) (hCOm : CFT.WedgeUniq.C2On ε ε F.Om)
    (hCW : CFT.WedgeUniq.C2On ε ε F.W) :
    CFT.Wedge.Dv F.r 0 0 = 0 ∧ CFT.Wedge.Dv F.W 0 0 = 0
      ∧ CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := e2_dv_corner_of_data hε hCr (differentiableAt_const (1:ℝ))
      (fun v hv => (hData.2 v hv).1)
    rwa [deriv_const] at h
  · have h := e2_dv_corner_of_data hε hCW (differentiableAt_const (0:ℝ))
      (fun v hv => (hData.2 v hv).2.2)
    rwa [deriv_const] at h
  · exact e2_dv_corner_of_data hε hCOm
      (CFT.WedgeExist.neckOm_cd.differentiable le_rfl).differentiableAt
      (fun v hv => (hData.2 v hv).2.1)

/-! ### 角の Duv の値 (発展方程式の角での評価) -/

/-- 角での場の値 (データから): F.r 0 0 = 1、F.Om 0 0 = 1、F.W 0 0 = 0。 -/
theorem e2_corner_field_values {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hε : 0 < ε) (hData : CFT.WedgeUniq.WedgeDataOn ε ε F) :
    F.r 0 0 = 1 ∧ F.Om 0 0 = 1 ∧ F.W 0 0 = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, hε.le⟩
  have hd := hData.2 0 h0
  exact ⟨hd.1, hd.2.1.trans CFT.Wedge.corner_values.2.2.2, hd.2.2⟩

/-- 角で r 方程式を評価すると Duv F.r 0 0 = 0 (rhsR 1 0 0 0 1 = 0)。 -/
theorem e2_corner_duv_r {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hε : 0 < ε) (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hCr : CFT.WedgeUniq.C2On ε ε F.r) (hCOm : CFT.WedgeUniq.C2On ε ε F.Om)
    (hCW : CFT.WedgeUniq.C2On ε ε F.W) :
    CFT.Wedge.Duv F.r 0 0 = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, hε.le⟩
  obtain ⟨hR00, hOm00, hW00⟩ := e2_corner_field_values hε hData
  obtain ⟨hDu_r, hDu_W, hDu_Om⟩ := e2_corner_du_values hε hData hCr hCOm hCW
  obtain ⟨hDv_r, hDv_W, -⟩ := e2_corner_dv_values hε hData hCr hCOm hCW
  have hev := (hEq 0 h0 0 h0).1
  rw [hOm00, hW00, hDu_r, hDv_r, hR00] at hev
  rw [hev]
  simp [CFT.Wedge.rhsR]

/-- 角で Ω 方程式を評価すると Duv F.Om 0 0 = −1 (rhsOm 1 0 0 0 1 0 = −1)。 -/
theorem e2_corner_duv_Om {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hε : 0 < ε) (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hCr : CFT.WedgeUniq.C2On ε ε F.r) (hCOm : CFT.WedgeUniq.C2On ε ε F.Om)
    (hCW : CFT.WedgeUniq.C2On ε ε F.W) :
    CFT.Wedge.Duv F.Om 0 0 = -1 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, hε.le⟩
  obtain ⟨hR00, hOm00, hW00⟩ := e2_corner_field_values hε hData
  obtain ⟨hDu_r, hDu_W, hDu_Om⟩ := e2_corner_du_values hε hData hCr hCOm hCW
  obtain ⟨hDv_r, hDv_W, hDv_Om⟩ := e2_corner_dv_values hε hData hCr hCOm hCW
  have hruv : CFT.Wedge.Duv F.r 0 0 = 0 :=
    e2_corner_duv_r hε hEq hData hCr hCOm hCW
  have hev := (hEq 0 h0 0 h0).2.1
  rw [hOm00, hDu_Om, hDv_Om, CFT.WedgeCorner.deriv_neckOm_zero, hruv, hR00, hW00] at hev
  rw [hev]
  simp [CFT.Wedge.rhsOm]

/-! ### hDeriv0 の discharge -/

/-- 首データの微分の角での値: e2NeckData' F 2 0 = −1
    (定義と deriv neckOm 0 = 0・neckOm 0 = 1・Du F.Om 0 0 = 0 から)。 -/
theorem e2_neckData'_two_zero {F : CFT.Wedge.WedgeFields}
    (hDu_Om : CFT.Wedge.Du F.Om 0 0 = 0) :
    e2NeckData' F 2 0 = -1 := by
  have h := congrFun (e2NeckData'_two F) 0
  rw [h, CFT.WedgeCorner.deriv_neckOm_zero, hDu_Om, CFT.Wedge.corner_values.2.2.2]
  norm_num

/-- hDeriv0 の discharge: deriv (fun s => Du F.Om 0 s) 0 = e2NeckData' F 2 0。
    左辺は C2On の deriv_uv_v で Duv F.Om 0 0 に等しく、両辺とも −1。
    `e2_volterra_assemble_on` の仮説 hDeriv0 の形そのもの。 -/
theorem e2_corner_hDeriv0 {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hε : 0 < ε) (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hCr : CFT.WedgeUniq.C2On ε ε F.r) (hCOm : CFT.WedgeUniq.C2On ε ε F.Om)
    (hCW : CFT.WedgeUniq.C2On ε ε F.W) :
    deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, hε.le⟩
  have h1 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = CFT.Wedge.Duv F.Om 0 0 :=
    (hCOm.deriv_uv_v 0 h0 0 h0).deriv
  obtain ⟨-, -, hDu_Om⟩ := e2_corner_du_values hε hData hCr hCOm hCW
  rw [h1, e2_corner_duv_Om hε hEq hData hCr hCOm hCW,
    e2_neckData'_two_zero hDu_Om]

/-! ### hSo の露出 -/

/-- hSo の露出: Icc 0 ε 上での Du F.Om 0 · の HasDerivWithinAt。
    `e2_volterra_assemble_on` の仮説 hSo の形そのもの (C2On の deriv_uv_v から)。 -/
theorem e2_corner_hSo {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hCOm : CFT.WedgeUniq.C2On ε ε F.Om) :
    ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v := by
  intro v hv
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, le_trans hv.1 hv.2⟩
  exact (hCOm.deriv_uv_v 0 h0 v hv).hasDerivWithinAt

/-! ### まとめ: 実際の解の角のパッケージ -/

/-- `wedge_local_existence` の実際の解について、組立てが要求する角の値を
    すべて露出させた companion。GlobalC2 の証人と hComm・hDv (大域の形) は
    存在定理の結論からは出ない (モジュール冒頭の記録を参照)。 -/
theorem e2_actual_solution_corner_package :
    ∃ ε > 0, ∃ F : CFT.Wedge.WedgeFields,
      CFT.WedgeUniq.WedgeEqsOn ε ε F ∧ CFT.WedgeUniq.WedgeDataOn ε ε F
      ∧ CFT.WedgeUniq.C2On ε ε F.r ∧ CFT.WedgeUniq.C2On ε ε F.Om
      ∧ CFT.WedgeUniq.C2On ε ε F.W
      ∧ (∀ u ∈ Icc (0:ℝ) ε, ∀ v ∈ Icc (0:ℝ) ε, 0 < F.r u v ∧ 0 < F.Om u v)
      ∧ CFT.Wedge.Du F.r 0 0 = 0 ∧ CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2
      ∧ CFT.Wedge.Du F.Om 0 0 = 0
      ∧ CFT.Wedge.Dv F.r 0 0 = 0 ∧ CFT.Wedge.Dv F.W 0 0 = 0
      ∧ CFT.Wedge.Dv F.Om 0 0 = deriv CFT.Wedge.neckOm 0
      ∧ deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0
      ∧ (∀ v ∈ Icc (0:ℝ) ε,
          HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v')
            (CFT.Wedge.Duv F.Om 0 v) (Icc (0:ℝ) ε) v) := by
  obtain ⟨ε, hε, F, hEq, hData, hCr, hCOm, hCW, hpos⟩ :=
    CFT.WedgeExist.wedge_local_existence
  obtain ⟨hDu_r, hDu_W, hDu_Om⟩ := e2_corner_du_values hε hData hCr hCOm hCW
  obtain ⟨hDv_r, hDv_W, hDv_Om⟩ := e2_corner_dv_values hε hData hCr hCOm hCW
  exact ⟨ε, hε, F, hEq, hData, hCr, hCOm, hCW, hpos, hDu_r, hDu_W, hDu_Om,
    hDv_r, hDv_W, hDv_Om, e2_corner_hDeriv0 hε hEq hData hCr hCOm hCW,
    e2_corner_hSo hCOm⟩

end CFT.E2
