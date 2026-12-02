import CFT.Junction.E2DiffOmWEquation

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第7段 (E2-2c-7) (2026-11-23 夜間): 微分した系の特性データ。

  E2-2c-5/6 で 1 階微分 (p, q, s) := (Du r, Du W, Du Om) が線形 Goursat 系を
  満たすことと角での値が揃った。Goursat 系の一意性・伝播の組立て (すなわち
  C² 性そのものの導出) には、(p, q, s) の 2 本の特性光線上のデータが要る。
  この段ではそのデータを固める。

  (a) 帽子光線 (v = 0): 特性データそのものから
        Du F.r u 0 = capR'(u) = −√2·cos(u/√2)·sin(u/√2)、
        Du F.Om u 0 = capOm'(u) = 同じ値、
        Du F.W u 0 = capW'(u) = cos(u/√2)/√2。
      角では (0, 0, 1/√2)。
  (b) 首光線 (u = 0): E2-2c-3 で Du F.r 0 v ≡ 0 が既に得られている。
      W 側は混合方程式を (0, v) で評価すると
        Duv F.W 0 v = rhsW(neckOm v, 0, 1) = 0
      なので、交換 hCommW のもとで Du F.W 0 v は v について定数で、
      角の値から Du F.W 0 v ≡ 1/√2。
      Om 側は Duv F.r 0 v = 0 (E2-2c-3) と Dv F.Om 0 v = neckOm'(v) から
        Duv F.Om 0 v = (neckOm'(v)/neckOm(v))·Du F.Om 0 v − (neckOm v)²、
      すなわち s(v) := Du F.Om 0 v は線形 ODE (強制項 −neckOm²) を満たす。
      角では neckOm(0) = 1、neckOm'(0) = 0、s(0) = 0 なので右辺は −1 で、
      `CFT.WedgeCorner.corner_Omuv` (Duv F.Om 0 0 = −1) と一致する。

  仮定について (正直に記録する): 首光線上の ODE は E2-2c-3 と同じ流儀で、
  横断微分の C¹ 性 (hQu・hSo) と混合偏微分の交換 (hCommW・hCommOm) を
  仮定として明示する。「C¹ 解に対する」形の定理であり、C¹ 性そのものの
  導出 (発展方程式からの正則性の伝播) は残る。

  数値・代数の照合: sympy (/tmp/e2_2c7_check.py) で capW'・capR'・
  rhsW(neckOm, 0, 1) = 0・rhsOm(neckOm, s, neckOm', 0, 1, 0) の形と
  角での値を確認。フロートの桁は証明に使わず、Lean の定理が本体。
  残り: 微分した系の一意性・伝播への組立て (C² 性そのものの導出)、
  内部での D̃ < 0 の符号の解析的な証明。
-/

open Real

namespace CFT.E2

/-! ### 帽子光線 (v = 0) 上の 1 階微分 -/

/-- 帽子光線上で Du F.r は capR の微分。 -/
theorem e2_cap_du_r {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    CFT.Wedge.Du F.r u 0 = deriv CFT.Wedge.capR u := by
  have hfun : (fun u' => F.r u' 0) = CFT.Wedge.capR :=
    funext fun u' => (hData.1 u').1
  simp only [CFT.Wedge.Du, hfun]

/-- 帽子光線上で Du F.r の値: −√2·cos(u/√2)·sin(u/√2)。 -/
theorem e2_cap_du_r_val {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    CFT.Wedge.Du F.r u 0
      = -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2) := by
  rw [e2_cap_du_r hData u]
  exact e2_cap_deriv_capR u

/-- 帽子光線上で Du F.Om は capOm の微分。 -/
theorem e2_cap_du_Om {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    CFT.Wedge.Du F.Om u 0 = deriv CFT.Wedge.capOm u := by
  have hfun : (fun u' => F.Om u' 0) = CFT.Wedge.capOm :=
    funext fun u' => (hData.1 u').2.1
  simp only [CFT.Wedge.Du, hfun]

/-- 帽子光線上で Du F.Om の値: capR の微分と同じ。 -/
theorem e2_cap_du_Om_val {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    CFT.Wedge.Du F.Om u 0
      = -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2) := by
  rw [e2_cap_du_Om hData u]
  have hfun : CFT.Wedge.capOm = CFT.Wedge.capR := rfl
  rw [hfun]
  exact e2_cap_deriv_capR u

/-- capW の微分: cos(u/√2)/√2。 -/
theorem e2_cap_deriv_capW (u : ℝ) :
    deriv CFT.Wedge.capW u = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  have hlin : HasDerivAt (fun u' => u' / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have hsin : HasDerivAt (fun u' => Real.sin (u' / Real.sqrt 2))
      (Real.cos (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := by
    have h := (hasDerivAt_sin (u / Real.sqrt 2)).comp u hlin
    simpa [Function.comp] using h
  have hderiv := hsin.deriv
  show deriv (fun u' => Real.sin (u' / Real.sqrt 2)) u
      = Real.cos (u / Real.sqrt 2) / Real.sqrt 2
  rw [hderiv]
  ring

/-- 帽子光線上で Du F.W は capW の微分。 -/
theorem e2_cap_du_W {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    CFT.Wedge.Du F.W u 0 = deriv CFT.Wedge.capW u := by
  have hfun : (fun u' => F.W u' 0) = CFT.Wedge.capW :=
    funext fun u' => (hData.1 u').2.2
  simp only [CFT.Wedge.Du, hfun]

/-- 帽子光線上で Du F.W の値: cos(u/√2)/√2。 -/
theorem e2_cap_du_W_val {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    CFT.Wedge.Du F.W u 0 = Real.cos (u / Real.sqrt 2) / Real.sqrt 2 := by
  rw [e2_cap_du_W hData u]
  exact e2_cap_deriv_capW u

/-- 角での 1 階微分の値: (Du r, Du Om, Du W) = (0, 0, 1/√2)。 -/
theorem e2_cap_du_corner {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) :
    CFT.Wedge.Du F.r 0 0 = 0 ∧ CFT.Wedge.Du F.Om 0 0 = 0
      ∧ CFT.Wedge.Du F.W 0 0 = 1 / Real.sqrt 2 :=
  ⟨CFT.WedgeCorner.data_r_u hData, CFT.WedgeCorner.data_Om_u hData,
    CFT.WedgeCorner.data_W_u hData⟩

/-! ### 首光線 (u = 0) 上の 1 階微分: neckOm の正値性と W・Om の ODE -/

/-- neckOm は常に正。 -/
theorem e2_neckOm_pos (v : ℝ) : 0 < CFT.Wedge.neckOm v := by
  have h : 0 < Real.cosh (v / Real.sqrt 2) := Real.cosh_pos _
  simp only [CFT.Wedge.neckOm]
  exact inv_pos.mpr (pow_pos h 2)

/-- neckOm は 0 でない。 -/
theorem e2_neckOm_ne_zero (v : ℝ) : CFT.Wedge.neckOm v ≠ 0 :=
  ne_of_gt (e2_neckOm_pos v)

/-- 首光線上で Dv F.Om は neckOm の微分。 -/
theorem e2_neck_dv_Om {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (v : ℝ) :
    CFT.Wedge.Dv F.Om 0 v = deriv CFT.Wedge.neckOm v := by
  have hslice : (fun v' => F.Om 0 v') = CFT.Wedge.neckOm :=
    CFT.WedgeCorner.slice_Om_neck hData
  simp only [CFT.Wedge.Dv, hslice]

/-- 首光線上で Duv F.W = 0 (rhsW(neckOm, 0, 1) = 0)。 -/
theorem e2_neck_duv_W_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (v : ℝ) :
    CFT.Wedge.Duv F.W 0 v = 0 := by
  have hev := (hEv 0 v).2.2
  have hOm : F.Om 0 v = CFT.Wedge.neckOm v := (hData.2 v).2.1
  have hW : F.W 0 v = 0 := (hData.2 v).2.2
  have hFr : F.r 0 v = 1 := (hData.2 v).1
  rw [hOm, hW, hFr] at hev
  rw [hev]
  simp [CFT.Wedge.rhsW]

/-- 混合偏微分の交換 (hCommW) のもとで、Du F.W 0 v の v 微分は 0。 -/
theorem e2_neck_du_W_deriv_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (v : ℝ) :
    deriv (fun v' => CFT.Wedge.Du F.W 0 v') v = 0 := by
  rw [hCommW v]
  exact e2_neck_duv_W_eq_zero hEv hData v

/-- 横断微分 Du F.W は首光線上で恒等的に 1/√2
    (C¹ 性 hQu と混合偏微分の交換 hCommW のもとで)。 -/
theorem e2_neck_du_W_eq {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (v : ℝ) :
    CFT.Wedge.Du F.W 0 v = 1 / Real.sqrt 2 := by
  have hdiff : Differentiable ℝ (fun v' => CFT.Wedge.Du F.W 0 v') :=
    fun v => hQu v
  have hderiv : ∀ x, deriv (fun v' => CFT.Wedge.Du F.W 0 v') x = 0 :=
    fun x => e2_neck_du_W_deriv_eq_zero hEv hData hCommW x
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv v 0
  rw [hconst]
  exact CFT.WedgeCorner.data_W_u hData

/-- 首光線上で Duv F.Om の値: 線形 ODE の右辺
    (neckOm'/neckOm)·Du F.Om − neckOm²。 -/
theorem e2_neck_duv_Om_eq {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (v : ℝ) :
    CFT.Wedge.Duv F.Om 0 v
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v)
          * CFT.Wedge.Du F.Om 0 v
        - (CFT.Wedge.neckOm v) ^ 2 := by
  have hev := (hEv 0 v).2.1
  have hOm : F.Om 0 v = CFT.Wedge.neckOm v := (hData.2 v).2.1
  have hW : F.W 0 v = 0 := (hData.2 v).2.2
  have hFr : F.r 0 v = 1 := (hData.2 v).1
  have hOv : CFT.Wedge.Dv F.Om 0 v = deriv CFT.Wedge.neckOm v :=
    e2_neck_dv_Om hData v
  have hruv : CFT.Wedge.Duv F.r 0 v = 0 := e2_neck_duv_eq_zero hEv hData v
  rw [hOm, hW, hOv, hruv, hFr] at hev
  rw [hev]
  simp only [CFT.Wedge.rhsOm]
  ring

/-- 混合偏微分の交換 (hCommOm) のもとで、Du F.Om 0 v の ODE:
    s' = (neckOm'/neckOm)·s − neckOm²。 -/
theorem e2_neck_du_Om_ode {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    (v : ℝ) :
    deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v)
          * CFT.Wedge.Du F.Om 0 v
        - (CFT.Wedge.neckOm v) ^ 2 := by
  rw [hCommOm v]
  exact e2_neck_duv_Om_eq hEv hData v

/-- 角での一致: 首光線の Om の ODE の右辺は v = 0 で −1
    (corner_Omuv: Duv F.Om 0 0 = −1 と一致)。 -/
theorem e2_neck_du_Om_ode_corner {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F) :
    (deriv CFT.Wedge.neckOm 0 / CFT.Wedge.neckOm 0)
        * CFT.Wedge.Du F.Om 0 0
      - (CFT.Wedge.neckOm 0) ^ 2 = -1 := by
  have hOm0 : CFT.Wedge.neckOm 0 = 1 := by simp [CFT.Wedge.neckOm]
  have hdOm0 : deriv CFT.Wedge.neckOm 0 = 0 :=
    CFT.WedgeCorner.deriv_neckOm_zero
  rw [hOm0, hdOm0, CFT.WedgeCorner.data_Om_u hData]
  norm_num

/-- まとめ: 微分した Goursat 系の両光線上の特性データ。
    帽子光線では (p, s, q) = (capR', capR', capW')、
    首光線では p ≡ 0、q ≡ 1/√2、s は線形 ODE を満たす。
    残りはこのデータを用いた一意性・伝播の組立て。 -/
theorem e2_diff_ray_data_summary {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm_r : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    (u v : ℝ) :
    (CFT.Wedge.Du F.r u 0
        = -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2))
      ∧ (CFT.Wedge.Du F.Om u 0
        = -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2))
      ∧ (CFT.Wedge.Du F.W u 0 = Real.cos (u / Real.sqrt 2) / Real.sqrt 2)
      ∧ (CFT.Wedge.Du F.r 0 v = 0)
      ∧ (CFT.Wedge.Du F.W 0 v = 1 / Real.sqrt 2)
      ∧ (deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
        = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v)
            * CFT.Wedge.Du F.Om 0 v
          - (CFT.Wedge.neckOm v) ^ 2) :=
  ⟨e2_cap_du_r_val hData u, e2_cap_du_Om_val hData u, e2_cap_du_W_val hData u,
    e2_neck_ru_eq_zero hEv hData hRu hComm_r v,
    e2_neck_du_W_eq hEv hData hQu hCommW v,
    e2_neck_du_Om_ode hEv hData hCommOm v⟩

end CFT.E2
