import CFT.Junction.E2DiffPropagate
import CFT.Junction.E2RayDataRect
import CFT.Junction.E2VolterraLocalize

/-
  R1-5 の局所化・第9段 (2026-12-03 14:26 深掘り):
  首の残差族 `e2_volterra_res_neck_family` の `WedgeDataOn` 版と、
  それを使った `e2_volterra_b4` の `WedgeEqsOn` 版
  (16c-2 (a) 側・Volterra の組立ての完成)。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  微分した系 (E2-2c) の解 U から作った候補と実際の解 F の差の残差
  D = (D_r, D_W, D_Om) が、首の光線 (u = 0) の上で消えること
  (D(0, v) = 0) を、長方形 [0, a]×[0, b] の上での発展方程式
  (`WedgeEqsOn ε ε`、b < ε) と特性データ (`WedgeDataOn ε ε`) のもとで示す。
  これが通れば、B4 の FTC の出発点 (hNeck) が長方形版で得られ、
  `e2_volterra_b4` の三行 (R・W・Om) がすべて `WedgeEqsOn` 版になる。

  ## 監査：大域の仮定がどこで使われていたか
  - `e2_res_neck_r` / `e2_res_neck_W`: `hData.2 v` (単一の v での首データ)
    と `e2_int_cand_ray_neck` (同じく単一の v) のみ。`WedgeDataOn` 版への
    写しは機械的。`hEv`・`hSo`・`hCommOm` は要らない。
  - `e2_res_neck_Om`: `e2_uv_two_neck` 経由で `e2_neck_data_hasDerivAt`
    (首データの C¹ 性) を使う。区間版は `e2_neck_data_hasDerivWithinAt_on`
    (第7段) から v ∈ Ioo 0 b で `HasDerivAt` を取る。
  - `e2_volterra_b4_R` / `b4_W`: `hEv` をそもそも取らないので原本のまま使える。
  - `e2_volterra_b4_Om_on`: 第8段で済み (`hNeck` は仮説のままだった)。
    この段で `hNeck` を `_on` 版の残差族で落とす。

  ## 角 v = 0 の論点（前回の deep_log の「次の一手」の訂正を含む）
  前回 (12:26) の記録は「角では `HasDerivAt` を経由せずに済む。
  `fun s => U 2 0 s = e2NeckData F 2` なので、その 0 での微分は定義どおり
  `Duv F.Om 0 0 = -1`」と書いたが、これは誤りである：
  `Duv` の定義は ∂_u∂_v (`deriv (fun u' => deriv (fun v' => F u' v') v) u`)
  であって、ここで要る `deriv (fun s => Du F.Om 0 s) 0` は ∂_v∂_u
  (Du 切片の v 微分) である。両者が一致するのは交換則 `hCommOm`
  (大域版の仮説) によるもので、区間版の仮説からは角では出ない。
  よって v = 0 では `Uv 2 0 0 = e2NeckData' F 2 0` を一つのスカラー仮説
  `hDeriv0 : deriv (fun s => Du F.Om 0 s) 0 = e2NeckData' F 2 0`
  として明示する。これが `_on` 版の残差族の新しい仮説である。
  値としては両辺とも −1 になる
  (`e2NeckData' F 2 0 = (0/1)·0 − 1 = −1` は角の値から出る。
  sympy で厳密に照合済み `/tmp/r1_neck_res_check.py`、7 件全 OK)。

  ## 端点 v = b の論点（この段で見つかったもの）
  `e2_uv_two_neck_on` を v ∈ Icc 0 b で証明しようとすると、v = b で
  `HasDerivAt` が取れない：区間版の C¹ 性は `Icc 0 b` 上の
  `HasDerivWithinAt` で、b はその右端点なので `Icc 0 b` は b の近傍では
  ない。区間の仮説だけでは首データ関数の b での両側微分は決まらない
  （b の右側の値は無制約）。対処として `hSo` を `Icc 0 ε` 上の形で取る
  （b < ε なので、v ∈ Icc 0 b なら v < ε で `Icc 0 ε ∈ 𝓝 v`）。
  首データの C¹ 性 (`e2_neck_data_hasDerivWithinAt_on`) は b < ε を
  要求するので、中点 b' = (v + ε) / 2 を取り、hSo を `Icc 0 b'` に制限
  してから `HasDerivAt` を取る（補題
  `e2_neck_data_hasDerivAt_two_of_mem_Ioo`）。最終的な組立てでは、
  companion が hSo を `Icc 0 ε` 上で与え、必要に応じて区間に制限する形になる。

  ## hDeriv0 の discharge の見通し（実際の解の companion で落とす段）
  実際の解では F.Om 0 s = Uu 2 0 s (GlobalC2 の `deriv_u`) なので、
  `deriv (fun s => Du F.Om 0 s) 0 = Uuv 2 0 0` (GlobalC2 の `deriv_uv_v`)。
  さらに `Uuv 2 0 0 = Duv F.Om 0 0` (GlobalC2 の `deriv_uv_u` と `Duv` の定義)
  で、発展方程式 (角 (0, 0) は `WedgeEqsOn` の範囲内) から
  `Duv F.Om 0 0 = rhsOm(1, 0, 0, 0, 1, 0) = −1`
  (首データの角の値と `Duv F.r 0 0 = 0`、`Du F.Om 0 0 = 0` を使う)。
  すなわち hDeriv0 は companion の角の値の露出と一緒に落とせる。
  この段では仮説として残す（正直な記録）。

  代数・数値の照合: 首・角での rhsR・rhsW・rhsOm の値と
  `e2NeckData' F 2 0 = −1` は sympy で厳密に照合済み
  (`/tmp/r1_neck_res_check.py`、7 件全 OK)。
  フロートの桁は証明に使わず、Lean の定理が本体。

  残り: (1) `e2_volterra_assemble` の `WedgeEqsOn` 版
  (B1 の `WedgeDataOn` 版と B2・B3・B4 の `_on` 版の組立て。
  `e2_volterra_delta_b1` は `e2_volterra_delta_neck hData` 経由で
  大域の `HasWedgeData` を使うので、`_on` 版が別に要る)、
  (2) `e2_du_eq_of_globalC2` の `WedgeEqsOn` 版、
  (3) 実際の解の角の値の露出 (`wedge_local_existence` の companion。
  角の 3 つのスカラー値と GlobalC2 の証人と hDeriv0 の discharge)、
  (4) 帽子側の同一視 `e2_cap_data_du` の区間版。
  (1)〜(4) が済めば第2〜4段を実際の C2On 解に適用して R1 が閉じる。
-/

open Real Set MeasureTheory

namespace CFT.E2

/-! ### 候補関数の首の光線上の一致（区間版） -/

/-- 候補関数は首の光線 (u = 0) 上で F と一致する (区間版)。
    原本 `e2_int_cand_ray_neck` は `hData.2 v` (単一の v での首データ) のみを
    使うので、`WedgeDataOn ε ε F` + `v ∈ Icc 0 ε` への写しは機械的。 -/
theorem e2_int_cand_ray_neck_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {U : Fin 3 → ℝ → ℝ → ℝ} {v : ℝ} (hv : v ∈ Icc (0:ℝ) ε) :
    e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := by
  have hprim : ∀ f : ℝ → ℝ → ℝ, CFT.Goursat.primU f 0 v = 0 := by
    intro f
    show ∫ t in (0:ℝ)..(0:ℝ), f t v = 0
    exact intervalIntegral.integral_same
  refine ⟨?_, ?_, ?_⟩
  · simp only [e2IntCand_zero, hprim, add_zero]
    exact (hData.2 v hv).1.symm
  · simp only [e2IntCand_one, hprim]
    exact (hData.2 v hv).2.2.symm
  · simp only [e2IntCand_two, hprim, add_zero]
    exact (hData.2 v hv).2.1.symm

/-! ### 残差の首の光線上の消滅（区間版） -/

/-- 残差 D_r は首の光線上で 0 (区間版)。 -/
theorem e2_res_neck_r_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) {v : ℝ} (hv : v ∈ Icc (0:ℝ) ε) :
    e2ResR U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hv
  have hU0 : U 0 0 v = 0 := by rw [hV0 0 v, e2NeckData_zero]
  have huv : Uv 0 0 v = 0 := e2_uv_zero_neck hC2 hV0 v
  have hrv : e2IntCandV Uv 0 0 v = 0 := e2_intCandV_zero_neck Uv v
  have hd := hData.2 v hv
  unfold e2ResR
  rw [huv, hneck.2.2, hneck.2.1, hU0, hrv, hneck.1, hd.2.1, hd.2.2, hd.1]
  simp [CFT.Wedge.rhsR]

/-- 残差 D_W は首の光線上で 0 (区間版)。 -/
theorem e2_res_neck_W_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) {v : ℝ} (hv : v ∈ Icc (0:ℝ) ε) :
    e2ResW U Uv 0 v = 0 := by
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hv
  have huv : Uv 1 0 v = 0 := e2_uv_one_neck hC2 hV0 v
  have hd := hData.2 v hv
  unfold e2ResW
  rw [huv, hneck.2.2, hneck.2.1, hneck.1, hd.2.1, hd.2.2, hd.1]
  simp [CFT.Wedge.rhsW]

/-- 首データの成分 2 は区間の内部の点で両側微分可能 (区間版)。
    `hSo` は `Icc 0 ε` 上の形で取り、中点 b' = (v + ε) / 2 を使って
    第7段の区間版の C¹ 性 (`e2_neck_data_hasDerivWithinAt_on`) を
    `[0, b']` に制限してから `HasDerivAt` を取る。
    v < b' < ε なので `Icc 0 b'` は v の近傍である。
    （`Icc 0 b` 上の hSo だけでは、右端点 v = b での両側微分は決まらない。） -/
theorem e2_neck_data_hasDerivAt_two_of_mem_Ioo {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    {v : ℝ} (hv : v ∈ Ioo (0:ℝ) ε) :
    HasDerivAt (e2NeckData F 2) (e2NeckData' F 2 v) v := by
  have hεpos : (0:ℝ) < ε := lt_trans hv.1 hv.2
  have hb'pos : (0:ℝ) < (v + ε) / 2 := by linarith [hv.1, hεpos]
  have hb'ε : (v + ε) / 2 < ε := by linarith [hv.2]
  have hvb' : v ∈ Icc (0:ℝ) ((v + ε) / 2) := ⟨hv.1.le, by linarith [hv.2]⟩
  have hSo' : ∀ w ∈ Icc (0:ℝ) ((v + ε) / 2),
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 w)
        (Icc (0:ℝ) ((v + ε) / 2)) w := by
    intro w hw
    have hwε : w ∈ Icc (0:ℝ) ε := ⟨hw.1, hw.2.trans hb'ε.le⟩
    exact (hSo w hwε).mono (Set.Icc_subset_Icc le_rfl hb'ε.le)
  have h := (e2_neck_data_hasDerivWithinAt_on hEq hData hRu0 hSo0 hSo' hb'pos hb'ε)
    2 v hvb'
  exact h.hasDerivAt (Icc_mem_nhds hv.1 (by linarith : v < (v + ε) / 2))

/-- Uv 2 は首の光線上で 2c-7 の ODE の右辺 (区間版)。
    v > 0 では第7段の区間版の C¹ 性から `HasDerivAt` を取り、
    v = 0 では角の仮説 `hDeriv0` (Du 切片の v 微分の角での値) を使う。
    `Duv` は ∂_u∂_v の定義なので、角では `e2_neck_duv_Om_eq_on` からは
    出ない——これが `hDeriv0` を仮説に取る理由である。 -/
theorem e2_uv_two_neck_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0)
    (hb : 0 < b) (hbε : b < ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    Uv 2 0 v = e2NeckData' F 2 v := by
  have h1 : deriv (fun s => U 2 0 s) v = Uv 2 0 v := ((hC2 2).deriv_v 0 v).deriv
  have hfun : (fun s => U 2 0 s) = e2NeckData F 2 := funext fun s => hV0 2 s
  rcases eq_or_lt_of_le hv.1 with h0 | h0
  · subst h0
    rw [hfun, e2NeckData_two] at h1
    rw [hDeriv0] at h1
    exact h1.symm
  · have hvIoo : v ∈ Ioo (0:ℝ) ε := ⟨h0, lt_of_le_of_lt hv.2 hbε⟩
    have h2 : deriv (e2NeckData F 2) v = e2NeckData' F 2 v :=
      (e2_neck_data_hasDerivAt_two_of_mem_Ioo hEq hData hRu0 hSo0 hSo hvIoo).deriv
    rw [hfun] at h1
    rw [h2] at h1
    exact h1.symm

/-- 残差 D_Om は首の光線上で 0 (区間版)。 -/
theorem e2_res_neck_Om_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0)
    (hb : 0 < b) (hbε : b < ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    e2ResOm U Uv 0 v = 0 := by
  have hvε : v ∈ Icc (0:ℝ) ε := ⟨hv.1, hv.2.trans hbε.le⟩
  have hneck : e2IntCand U 0 0 v = F.r 0 v ∧ e2IntCand U 1 0 v = F.W 0 v
      ∧ e2IntCand U 2 0 v = F.Om 0 v := e2_int_cand_ray_neck_on hData hvε
  have huv2 : Uv 2 0 v = e2NeckData' F 2 v :=
    e2_uv_two_neck_on hEq hData hRu0 hSo0 hSo hDeriv0 hb hbε hC2 hV0 hv
  have huv0 : Uv 0 0 v = 0 := e2_uv_zero_neck hC2 hV0 v
  have hOv : e2IntCandV Uv 2 0 v = deriv CFT.Wedge.neckOm v :=
    e2_intCandV_two_neck Uv v
  have hU2 : U 2 0 v = CFT.Wedge.Du F.Om 0 v := by
    rw [hV0 2 v, e2NeckData_two]
  have hd := hData.2 v hvε
  unfold e2ResOm
  rw [huv2, hU2, hOv, huv0, hneck.2.2, hneck.1, hneck.2.1,
    hd.2.1, hd.2.2, hd.1, e2NeckData'_two]
  simp only [CFT.Wedge.rhsOm]
  ring

/-- まとめ: 三つの残差はすべて首の光線上で 0 (区間版)。 -/
theorem e2_res_neck_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0)
    (hb : 0 < b) (hbε : b < ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    e2ResR U Uv 0 v = 0 ∧ e2ResW U Uv 0 v = 0 ∧ e2ResOm U Uv 0 v = 0 := by
  have hvε : v ∈ Icc (0:ℝ) ε := ⟨hv.1, hv.2.trans hbε.le⟩
  exact ⟨e2_res_neck_r_on hData hC2 hV0 hvε,
    e2_res_neck_W_on hData hC2 hV0 hvε,
    e2_res_neck_Om_on hEq hData hRu0 hSo0 hSo hDeriv0 hb hbε hC2 hV0 hv⟩

/-! ### 残差の首の光線族と B4 の組立て（区間版） -/

/-- 残差 D は首の光線上で 0 (B4 の FTC の出発点。区間版)。
    角 v = 0 では仮説 `hDeriv0` を使う (上の論点を参照)。 -/
theorem e2_volterra_res_neck_family_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0)
    (hb : 0 < b) (hbε : b < ε)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    ∀ i, e2VolterraRes U Uv i 0 v = 0 := by
  have h := e2_res_neck_on hEq hData hRu0 hSo0 hSo hDeriv0 hb hbε hC2 hV0 hv
  apply e2_forall_fin_three
  · show e2ResR U Uv 0 v = 0
    exact h.1
  · show e2ResW U Uv 0 v = 0
    exact h.2.1
  · show e2ResOm U Uv 0 v = 0
    exact h.2.2

/-- B4 主定理の `WedgeEqsOn` 版：`e2_volterra_unique` の hB4 と同じ形。
    行 0・1 は原本 (`e2_volterra_b4_R` / `b4_W`、大域の発展方程式を
    取らない) をそのまま使い、行 2 は第8段の `e2_volterra_b4_Om_on`、
    `hNeck` はこの段の `e2_volterra_res_neck_family_on` で落とす。
    `hEq` は `WedgeEqsOn ε ε` で、`a ≤ ε` により `WedgeEqsOn a b` に制限する。 -/
theorem e2_volterra_b4_on {F : CFT.Wedge.WedgeFields} {ε a b M m : ℝ}
    (hreg : E2BackgroundReg F) (hC1 : E2BackgroundC1 F)
    {U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ}
    (hC2 : ∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
    (hB : E2VolterraB4Bounds F U Uu Uv Uuv M m a b)
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (hSo : ∀ v ∈ Icc (0:ℝ) ε,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) ε) v)
    (hDeriv0 : deriv (fun s => CFT.Wedge.Du F.Om 0 s) 0 = e2NeckData' F 2 0)
    (haε : a ≤ ε) (hb : 0 < b) (hbε : b < ε)
    (hSys : ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
      Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
        (fun j => Uv j u v))
    (hR : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 0 u v ≠ 0)
    (hOm : ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b, e2IntCand U 2 u v ≠ 0)
    (hV0 : ∀ i v, U i 0 v = e2NeckData F i v) :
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
      e2_volterra_res_neck_family_on hEq hData hRu0 hSo0 hSo hDeriv0 hb hbε hC2 hV0
        hv i
  apply e2_forall_fin_three
  · intro u hu v hv
    exact e2_volterra_b4_R hreg hC1 hC2 hB hSys hR hOm hNeck hu hv
  · intro u hu v hv
    exact e2_volterra_b4_W hreg hC1 hC2 hB hSys hR hOm hNeck hu hv
  · intro u hu v hv
    exact e2_volterra_b4_Om_on hreg hC1 hC2 hB hEqs hSys hR hOm hNeck hu hv

end CFT.E2
