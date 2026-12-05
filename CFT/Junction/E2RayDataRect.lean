import CFT.Junction.E2DiffRayDataC1
import CFT.Junction.E2GoursatRect
import CFT.Spherical.R1InteriorAssembly

/-
  R1-5 の局所化・第7段 (2026-12-03 10:26 深掘り):
  首の光線データの C¹ 性の区間版 (`e2_diff_ray_data_c1` の `WedgeEqsOn` 版)
  と、微分した系の存在定理への組立て。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさび (double-null 座標 (u, v)、計量 −2Ω du dv + r²dΩ²) で、
  微分した系 (E2-2c) の特性データ——帽子 (v = 0) では明示式、
  首 (u = 0) では p ≡ 0、q ≡ 1/√2、s(v) = Du F.Om 0 v が線形 ODE を満たす
  三つ組——が、長方形 [0, a]×[0, b] の上だけで C¹ であること。
  これが通れば、第6段の `e2_diff_system_exists_rect_data` に渡して、
  微分した系の解の存在が長方形版で得られる (16c-2 (a) 側の存在の半分)。

  ## 監査：大域の仮定がどこで使われていたか
  `e2_diff_ray_data_c1` で大域の発展方程式 `WedgeEvolutionEqs` が使われるのは
  首の ODE の鎖のみで、すべて点 (0, v) での評価である：
    - `e2_neck_duv_eq_zero` は `(hEv 0 v).1` (r 方程式) のみ、
    - `e2_neck_duv_W_eq_zero` は `(hEv 0 v).2.2` (W 方程式) のみ、
    - `e2_neck_duv_Om_eq` は `(hEv 0 v).2.1` (Om 方程式) と上の r の式のみ。
  よって `WedgeEqsOn ε ε` + 点の所属で置き換えられる。帽子側は明示式で
  仮定なし。`e2_neck_data'_cont` は `hEv` を使わない。

  ## 端点の扱い（正直な記録）
  区間版では両側微分 `Dv F.r 0 v`・`Dv F.Om 0 v` が問題になる：
  `WedgeDataOn` はスライスを Icc 0 ε の上でしか決めないため、
  内部の点 v ∈ Ioo 0 ε では近傍の一致 (`Filter.EventuallyEq.deriv_eq`) から
  両側微分が決まるが、端点では決まらない。対処は次のとおり：
    - v = b の端点：`b < ε` とすることで b ∈ Ioo 0 ε にし、近傍の一致で処理する。
      したがって存在定理は [0, a]×[0, b] (0 ≤ a、0 < b < ε) の形になる。
      最終的な適用は小さい長方形で十分なので、これは制限にならない。
    - v = 0 の端点：`rhsR` の形 (1−W²)²/r² − 1 = 0 と `Du F.r 0 0 = 0` から
      Duv F.r 0 0 = 0 が出て (Dv F.r 0 0 は要らない)、`rhsOm` の形
      Ou·Ov/Om − 2·Om·ruv/r − Om²(1−W²)²/r⁴ と `Du F.Om 0 0 = 0` から
      Duv F.Om 0 0 = −1 が出る (Dv F.Om 0 0 は Ou = 0 に殺されて要らない)。
      角で要るのは 3 つのスカラー仮説のみ：
      `Du F.r 0 0 = 0`、`Du F.W 0 0 = 1/√2`、`Du F.Om 0 0 = 0`。
      これらは実際の解では真である (`wedge_local_existence` の構成は
      大域 Goursat 解によるので大域の `HasWedgeData` をみたす——
      `hd1`/`hd2` から出る。ただし定理の結論は `WedgeDataOn` に弱めて
      あるので、角の値の露出は companion として別に要る。残るもの (2) を見よ)。
    - 帽子側の端点 u = 0 での両側微分は、帽子データが明示式なので問題にならない。

  ## 仮説の形について（大域版との違い）
  横断微分の C¹ 性・交換の仮説は区間版の形
  `HasDerivWithinAt (fun v' => Du F.X 0 v') (Duv F.X 0 v) (Icc 0 b) v`
  (v ∈ Icc 0 b) に置き換えた。微分可能性と交換を一つの仮定にまとめた形で、
  `e2_diff_system_exists_rect_data` が要求する形に直接合う。
  なお主定理 `e2_diff_ray_data_c1_on` は hRu・hQu を仮定に取らない：
  首データの C¹ 性そのものには Om 側 (hSo) と角の値しか使われず、
  r・W 側の定数性は同一視 `e2_neck_data_du_on` の側の定理である。
  これは大域版でも同じ構造である
  (`e2_diff_ray_data_c1` の結論に hRu・hQu は使われていない)。

  代数・数値の照合: 首の ODE の代数核 (rhsR・rhsOm・rhsW の首での値と
  角での値) は sympy で厳密に照合済み (/tmp/r1_neck_rect_check.py、8 件全 OK)。
  フロートの桁は証明に使わず、Lean の定理が本体。

  残り: (1) Volterra B2・B3・B4 の局所化、(2) 実際の解の角の値の露出
  (`wedge_local_existence` の companion。角の 3 つのスカラー値と
  GlobalC2 の証人の露出)、(3) 帽子側の同一視 `e2_cap_data_du` の区間版
  (内部の u では近傍の一致で出る。角 u = 0 は仮説で処理する形)。
  (1)〜(3) が済めば `e2_du_eq_of_globalC2` の `WedgeEqsOn` 版が作れ、
  実際の解への適用で R1 が閉じる。
-/

open Real Set

namespace CFT.E2

/-! ### 近傍の一致：内部の点での両側微分 -/

/-- 首面で r ≡ 1 なので、内部の点では Dv F.r 0 v = 0。
    スライスは Ioo 0 ε の上で定数 1 に一致する。 -/
theorem dv_r_neck_eq_zero_of_mem_Ioo {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {v : ℝ} (hv : v ∈ Ioo (0:ℝ) ε) :
    CFT.Wedge.Dv F.r 0 v = 0 := by
  have hev : (fun v' => F.r 0 v') =ᶠ[nhds v] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
    exact (hData.2 v' ⟨hv'.1.le, hv'.2.le⟩).1
  show deriv (fun v' => F.r 0 v') v = 0
  rw [hev.deriv_eq]
  exact deriv_const v 1

/-- 首面で Ω = neckOm なので、内部の点では Dv F.Om 0 v = deriv neckOm v。
    スライスは Ioo 0 ε の上で neckOm に一致する。 -/
theorem dv_Om_neck_eq_deriv_of_mem_Ioo {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {v : ℝ} (hv : v ∈ Ioo (0:ℝ) ε) :
    CFT.Wedge.Dv F.Om 0 v = deriv CFT.Wedge.neckOm v := by
  have hev : (fun v' => F.Om 0 v') =ᶠ[nhds v] CFT.Wedge.neckOm := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
    exact (hData.2 v' ⟨hv'.1.le, hv'.2.le⟩).2.1
  show deriv (fun v' => F.Om 0 v') v = deriv CFT.Wedge.neckOm v
  exact hev.deriv_eq

/-! ### 首光線上の混合方程式の区間版 -/

/-- 首の r 方程式の右辺は、ru = 0 なら 0 (rv は任意)。角 v = 0 で使う。 -/
theorem e2_neck_rhsR_eq_zero_of_ru_zero (v : ℝ) (rv : ℝ) :
    CFT.Wedge.rhsR (CFT.Wedge.neckOm v) 0 0 rv 1 = 0 := by
  simp [CFT.Wedge.rhsR]

/-- 首光線上で Duv F.r 0 v = 0 (区間版)。
    v > 0 では Dv F.r 0 v = 0 (近傍の一致) を使い、
    v = 0 では Du F.r 0 0 = 0 (角の仮説) を使う。 -/
theorem e2_neck_duv_eq_zero_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    {b : ℝ} (hb : 0 < b) (hbε : b < ε) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    CFT.Wedge.Duv F.r 0 v = 0 := by
  have h0ε : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, le_trans hb.le hbε.le⟩
  have hvε : v ∈ Icc (0:ℝ) ε := ⟨hv.1, hv.2.trans hbε.le⟩
  have hev := (hEq 0 h0ε v hvε).1
  rw [(hData.2 v hvε).2.1, (hData.2 v hvε).2.2, (hData.2 v hvε).1] at hev
  rw [hev]
  rcases eq_or_lt_of_le hv.1 with h0 | h0
  · subst h0
    rw [hRu0]
    exact e2_neck_rhsR_eq_zero_of_ru_zero 0 _
  · have hDv : CFT.Wedge.Dv F.r 0 v = 0 :=
      dv_r_neck_eq_zero_of_mem_Ioo hData ⟨h0, lt_of_le_of_lt hv.2 hbε⟩
    rw [hDv]
    exact e2_neck_rhsR_eq_zero v _

/-- 横断微分 Du F.r は首光線上で恒等的に 0 (区間版)。
    区間版の定数性 `CFT.R1.const_of_deriv_eq_zero_Icc` を使う。 -/
theorem e2_neck_ru_eq_zero_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    {b : ℝ}
    (hRu : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.r 0 v') (CFT.Wedge.Duv F.r 0 v)
        (Icc (0:ℝ) b) v)
    (hb : 0 < b) (hbε : b < ε) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    CFT.Wedge.Du F.r 0 v = 0 := by
  have hcont : ContinuousOn (fun v' => CFT.Wedge.Du F.r 0 v') (Icc (0:ℝ) b) := by
    intro x hx
    exact (hRu x hx).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0:ℝ) b,
      HasDerivAt (fun v' => CFT.Wedge.Du F.r 0 v') 0 x := by
    intro x hx
    have h := (hRu x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h0 : CFT.Wedge.Duv F.r 0 x = 0 :=
      e2_neck_duv_eq_zero_on hEq hData hRu0 hb hbε ⟨hx.1.le, hx.2.le⟩
    exact h.congr_deriv h0
  have hconst : CFT.Wedge.Du F.r 0 v = CFT.Wedge.Du F.r 0 0 :=
    CFT.R1.const_of_deriv_eq_zero_Icc hb hcont hderiv v hv
  rw [hconst, hRu0]

/-- 首光線上で Duv F.W 0 v = 0 (区間版)。rhsW(neckOm, 0, 1) = 0。 -/
theorem e2_neck_duv_W_eq_zero_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    {b : ℝ} (hb : 0 < b) (hbε : b < ε) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    CFT.Wedge.Duv F.W 0 v = 0 := by
  have h0ε : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, le_trans hb.le hbε.le⟩
  have hvε : v ∈ Icc (0:ℝ) ε := ⟨hv.1, hv.2.trans hbε.le⟩
  have hev := (hEq 0 h0ε v hvε).2.2
  rw [(hData.2 v hvε).2.1, (hData.2 v hvε).2.2, (hData.2 v hvε).1] at hev
  rw [hev]
  simp [CFT.Wedge.rhsW]

/-- 横断微分 Du F.W は首光線上で恒等的に 1/√2 (区間版)。 -/
theorem e2_neck_du_W_eq_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    {b : ℝ}
    (hQu : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.W 0 v') (CFT.Wedge.Duv F.W 0 v)
        (Icc (0:ℝ) b) v)
    (hb : 0 < b) (hbε : b < ε) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    CFT.Wedge.Du F.W 0 v = 1 / Real.sqrt 2 := by
  have hcont : ContinuousOn (fun v' => CFT.Wedge.Du F.W 0 v') (Icc (0:ℝ) b) := by
    intro x hx
    exact (hQu x hx).continuousWithinAt
  have hderiv : ∀ x ∈ Ioo (0:ℝ) b,
      HasDerivAt (fun v' => CFT.Wedge.Du F.W 0 v') 0 x := by
    intro x hx
    have h := (hQu x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have h0 : CFT.Wedge.Duv F.W 0 x = 0 :=
      e2_neck_duv_W_eq_zero_on hEq hData hb hbε ⟨hx.1.le, hx.2.le⟩
    exact h.congr_deriv h0
  have hconst : CFT.Wedge.Du F.W 0 v = CFT.Wedge.Du F.W 0 0 :=
    CFT.R1.const_of_deriv_eq_zero_Icc hb hcont hderiv v hv
  rw [hconst, hQu0]

/-- 首光線上で Duv F.Om の値：線形 ODE の右辺 (区間版)。
    v > 0 では Dv F.Om 0 v = deriv neckOm v (近傍の一致) を使い、
    v = 0 では角の値 Duv F.Om 0 0 = −1 (Om 方程式 + Du F.Om 0 0 = 0) を使う。 -/
theorem e2_neck_duv_Om_eq_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {b : ℝ} (hb : 0 < b) (hbε : b < ε) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    CFT.Wedge.Duv F.Om 0 v
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v)
          * CFT.Wedge.Du F.Om 0 v
        - (CFT.Wedge.neckOm v) ^ 2 := by
  have h0ε : (0:ℝ) ∈ Icc (0:ℝ) ε := ⟨le_rfl, le_trans hb.le hbε.le⟩
  have hvε : v ∈ Icc (0:ℝ) ε := ⟨hv.1, hv.2.trans hbε.le⟩
  rcases eq_or_lt_of_le hv.1 with h0 | h0
  · subst h0
    have hOm0 : CFT.Wedge.neckOm 0 = 1 := by simp [CFT.Wedge.neckOm]
    have hduv : CFT.Wedge.Duv F.Om 0 0 = -1 := by
      have hev := (hEq 0 h0ε 0 h0ε).2.1
      have hruv : CFT.Wedge.Duv F.r 0 0 = 0 :=
        e2_neck_duv_eq_zero_on hEq hData hRu0 hb hbε ⟨le_rfl, hb.le⟩
      rw [(hData.2 0 h0ε).2.1, (hData.2 0 h0ε).2.2, (hData.2 0 h0ε).1, hSo0,
        hruv] at hev
      rw [hev]
      simp [CFT.Wedge.rhsOm, hOm0]
    rw [hduv, hSo0, CFT.WedgeCorner.deriv_neckOm_zero, hOm0]
    norm_num
  · have hvIoo : v ∈ Ioo (0:ℝ) ε := ⟨h0, lt_of_le_of_lt hv.2 hbε⟩
    have hOv : CFT.Wedge.Dv F.Om 0 v = deriv CFT.Wedge.neckOm v :=
      dv_Om_neck_eq_deriv_of_mem_Ioo hData hvIoo
    have hruv : CFT.Wedge.Duv F.r 0 v = 0 :=
      e2_neck_duv_eq_zero_on hEq hData hRu0 hb hbε hv
    have hev := (hEq 0 h0ε v hvε).2.1
    rw [(hData.2 v hvε).2.1, (hData.2 v hvε).2.2, (hData.2 v hvε).1, hOv, hruv] at hev
    rw [hev]
    simp only [CFT.Wedge.rhsOm]
    ring

/-! ### 首データと実際の Du 切片との同一視（区間版） -/

/-- 首データは実際の Du 切片と一致する (区間版)。 -/
theorem e2_neck_data_du_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    {b : ℝ}
    (hRu : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.r 0 v') (CFT.Wedge.Duv F.r 0 v)
        (Icc (0:ℝ) b) v)
    (hQu : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.W 0 v') (CFT.Wedge.Duv F.W 0 v)
        (Icc (0:ℝ) b) v)
    (hb : 0 < b) (hbε : b < ε) {v : ℝ} (hv : v ∈ Icc (0:ℝ) b) :
    e2NeckData F 0 v = CFT.Wedge.Du F.r 0 v ∧
    e2NeckData F 1 v = CFT.Wedge.Du F.W 0 v ∧
    e2NeckData F 2 v = CFT.Wedge.Du F.Om 0 v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e2NeckData_zero]
    exact (e2_neck_ru_eq_zero_on hEq hData hRu0 hRu hb hbε hv).symm
  · rw [e2NeckData_one]
    exact (e2_neck_du_W_eq_on hEq hData hQu0 hQu hb hbε hv).symm
  · rw [e2NeckData_two]

/-! ### 光線データの C¹ 性（区間版）と存在定理への組立て -/

/-- 首データは区間の上で C¹：s は ODE の右辺を微分にもつ (区間版)。 -/
theorem e2_neck_data_hasDerivWithinAt_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) b) v)
    (hb : 0 < b) (hbε : b < ε) :
    ∀ i, ∀ x ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (e2NeckData F i) (e2NeckData' F i x) (Icc (0:ℝ) b) x := by
  apply e2_forall_fin_three
  · intro x _
    rw [e2NeckData_zero, e2NeckData'_zero]
    exact (hasDerivAt_const x 0).hasDerivWithinAt
  · intro x _
    rw [e2NeckData_one, e2NeckData'_one]
    exact (hasDerivAt_const x (1 / Real.sqrt 2)).hasDerivWithinAt
  · intro x hx
    rw [e2NeckData_two, e2NeckData'_two]
    exact (hSo x hx).congr_deriv
      (e2_neck_duv_Om_eq_on hEq hData hRu0 hSo0 hb hbε hx)

/-- 首データの微分は区間の上で連続 (区間版)。 -/
theorem e2_neck_data'_continuousOn {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    {b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) b) v) :
    ∀ i, ContinuousOn (e2NeckData' F i) (Icc (0:ℝ) b) := by
  apply e2_forall_fin_three
  · rw [e2NeckData'_zero]
    exact continuous_const.continuousOn
  · rw [e2NeckData'_one]
    exact continuous_const.continuousOn
  · rw [e2NeckData'_two]
    have hneck : Continuous CFT.Wedge.neckOm := CFT.WedgeExist.neckOm_cd.continuous
    have hderiv : Continuous (deriv CFT.Wedge.neckOm) :=
      CFT.WedgeExist.neckOm_cd.continuous_deriv le_rfl
    have hs : ContinuousOn (fun v => CFT.Wedge.Du F.Om 0 v) (Icc (0:ℝ) b) := by
      intro x hx
      exact (hSo x hx).continuousWithinAt
    exact ((hderiv.continuousOn.div hneck.continuousOn
      (fun v _ => e2_neckOm_ne_zero v)).mul hs).sub (hneck.continuousOn.pow 2)

/-- 角での一致：帽子データと首データは (0, 1/√2, 0) で一致する (区間版)。
    角の 3 つのスカラー仮説を使う。 -/
theorem e2_cap_neck_data_corner_on {F : CFT.Wedge.WedgeFields}
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0) :
    ∀ i, e2CapData i 0 = e2NeckData F i 0 := by
  apply e2_forall_fin_three
  · rw [e2CapData_zero, e2NeckData_zero]
    simp
  · rw [e2CapData_one, e2NeckData_one]
    simp
  · rw [e2CapData_two, e2NeckData_two]
    show -Real.sqrt 2 * Real.cos (0 / Real.sqrt 2) * Real.sin (0 / Real.sqrt 2)
      = CFT.Wedge.Du F.Om 0 0
    rw [hSo0]
    simp

/-- まとめ：2c-7 の光線データは、区間の上での `goursat_exists_uv_rect` の
    特性データの仮定 (HasDerivWithinAt・導関数の連続性・角での一致) を
    すべて満たす (区間版)。 -/
theorem e2_diff_ray_data_c1_on {F : CFT.Wedge.WedgeFields} {ε : ℝ}
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    {a b : ℝ}
    (hSo : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) b) v)
    (ha : 0 ≤ a) (hb : 0 < b) (hbε : b < ε) :
    (∀ i, ∀ x ∈ Icc (0:ℝ) a,
      HasDerivWithinAt (e2CapData i) (e2CapData' i x) (Icc (0:ℝ) a) x)
      ∧ (∀ i, ∀ x ∈ Icc (0:ℝ) b,
        HasDerivWithinAt (e2NeckData F i) (e2NeckData' F i x) (Icc (0:ℝ) b) x)
      ∧ (∀ i, ContinuousOn (e2CapData' i) (Icc (0:ℝ) a))
      ∧ (∀ i, ContinuousOn (e2NeckData' F i) (Icc (0:ℝ) b))
      ∧ (∀ i, e2CapData i 0 = e2NeckData F i 0) :=
  ⟨fun i x _ => (e2_cap_data_hasDerivAt i x).hasDerivWithinAt,
    e2_neck_data_hasDerivWithinAt_on hEq hData hRu0 hSo0 hSo hb hbε,
    fun i => (e2_cap_data'_cont i).continuousOn,
    e2_neck_data'_continuousOn (ε := ε) hSo,
    e2_cap_neck_data_corner_on hRu0 hQu0 hSo0⟩

/-- 光線データをもつ微分した系の解の存在 (長方形への局所化版・区間のデータ版):
    2c-15 `e2_diff_system_exists_ray_data` の、特性データの C¹ 性を
    区間の上だけに弱めたもの。第6段の `e2_diff_system_exists_rect_data` に
    区間版の光線データ (`e2_diff_ray_data_c1_on`) を渡すだけの組立て。 -/
theorem e2_diff_system_exists_ray_data_on {F : CFT.Wedge.WedgeFields} {ε a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hbε : b < ε)
    (hreg : E2BackgroundReg F)
    (hEq : CFT.WedgeUniq.WedgeEqsOn ε ε F)
    (hData : CFT.WedgeUniq.WedgeDataOn ε ε F)
    (hRu0 : CFT.Wedge.Du F.r 0 0 = 0)
    (hQu0 : CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2)
    (hSo0 : CFT.Wedge.Du F.Om 0 0 = 0)
    (hSo : ∀ v ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun v' => CFT.Wedge.Du F.Om 0 v') (CFT.Wedge.Duv F.Om 0 v)
        (Icc (0:ℝ) b) v) :
    ∃ U Uu Uv Uuv : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i, CFT.Goursat.GlobalC2 (U i) (Uu i) (Uv i) (Uuv i))
      ∧ (∀ i, ∀ u ∈ Icc (0:ℝ) a, U i u 0 = e2CapData i u)
      ∧ (∀ i, ∀ v ∈ Icc (0:ℝ) b, U i 0 v = e2NeckData F i v)
      ∧ ∀ i, ∀ u ∈ Icc (0:ℝ) a, ∀ v ∈ Icc (0:ℝ) b,
        Uuv i u v = e2DiffRHSof F i u v (fun j => U j u v) (fun j => Uu j u v)
          (fun j => Uv j u v) := by
  obtain ⟨hφ, hψ, hφc, hψc, h00⟩ :=
    e2_diff_ray_data_c1_on hEq hData hRu0 hQu0 hSo0 hSo ha hb hbε
  exact e2_diff_system_exists_rect_data ha hb.le hreg e2CapData (e2NeckData F)
    e2CapData' (e2NeckData' F) hφ hψ hφc hψc h00

end CFT.E2
