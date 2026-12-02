import CFT.Junction.E2RayUniqueness
import CFT.Spherical.WedgeCornerConditions

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) の解析的な証明
  への第3段 (E2-2c-3) (2026-11-23 夜間): 光線 u = 0 上での D̃ = 0。

  命題帳 E2: E2-2c-1/2 で光線 v = 0 上での D̃ = 0 が解析的に閉じた。
  残るもう一本の光線 u = 0 でも同じことを示す。

  首データ (u = 0 面): F.r 0 v = 1、F.Om 0 v = neckOm v、F.W 0 v = 0。
  横断微分 Ru(v) := Du F.r 0 v について、混合方程式を (0, v) で評価すると
    Duv F.r 0 v = rhsR (neckOm v) 0 Ru(v) 0 1 = 0
  (非斉次項 (1−W²)²/r² − 1 = 1 − 1 = 0 と、r_v = 0 による ru·rv/r = 0 のため)。
  すなわち Duv F.r 0 v = 0 (e2_neck_duv_eq_zero)。角では Ru(0) = 0
  (WedgeCornerConditions.data_r_u)。

  重要な非対称性 (この段の発見): v = 0 の光線では Duv が Rv の u 微分
  そのものだったため交換は要らなかったが、u = 0 の光線では Ru の v 微分は
  Dvu = ∂_v∂_u で、方程式が直接与える Duv = ∂_u∂_v とは別物である。
  したがって Ru ≡ 0 を得るには混合偏微分の交換 Dvu = Duv が要る。
  これは解の C² 性 (発展方程式からの正則性の伝播) に属する主張で、
  この段では仮定として明示する (hComm。E2-2c-2 の hRv と同じ流儀で、
  「C¹ 解に対する」形の定理にする)。交換の導出は残る。
  交換のもとでは deriv Ru v = Duv F.r 0 v = 0 なので Ru は定数で、
  Ru(0) = 0 から Ru ≡ 0。D̃(0, v) = √2·√Om·0 − (0 − Ru(v)) = 0。
  純粋な首解 (r ≡ 1、Ω = neckOm、W ≡ 0) でも Du ≡ 0 で D̃ = 0。

  数値・代数の照合: sympy (/tmp/e2_2c3_check.py) で
  rhsR(neckOm, 0, ru, 0, 1) = 0 (任意の ru)、deriv capR 0 = 0、
  neckOm(0) = 1 を確認。フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real

namespace CFT.E2

/-- 純粋な首解の動径: r ≡ 1。 -/
noncomputable def e2NeckR (u v : ℝ) : ℝ := 1

/-- 純粋な首解の計量関数: Ω = neckOm v。 -/
noncomputable def e2NeckOm (u v : ℝ) : ℝ := CFT.Wedge.neckOm v

/-- 純粋な首解のゲージ場: W ≡ 0。 -/
noncomputable def e2NeckW (u v : ℝ) : ℝ := 0

/-- 首データでは rhsR の値は 0 (任意の ru に対して)。
    非斉次項 (1−W²)²/r² − 1 = 1 − 1 = 0 と ru·rv/r = ru·0 = 0 のため。 -/
theorem e2_neck_rhsR_eq_zero (v : ℝ) (ru : ℝ) :
    CFT.Wedge.rhsR (CFT.Wedge.neckOm v) 0 ru 0 1 = 0 := by
  simp [CFT.Wedge.rhsR]

/-- 首面では r_v = 0 (r ≡ 1 の定数スライス)。 -/
theorem e2_neck_dv_r_eq_zero {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (v : ℝ) :
    CFT.Wedge.Dv F.r 0 v = 0 := by
  have hslice : (fun v' => F.r 0 v') = fun _ => (1 : ℝ) :=
    CFT.WedgeCorner.slice_r_neck hData
  simp only [CFT.Wedge.Dv, hslice, deriv_const]

/-- 混合方程式を (0, v) で評価すると Duv F.r 0 v = 0。 -/
theorem e2_neck_duv_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (v : ℝ) :
    CFT.Wedge.Duv F.r 0 v = 0 := by
  have hev := (hEv 0 v).1
  have hOm : F.Om 0 v = CFT.Wedge.neckOm v := (hData.2 v).2.1
  have hW : F.W 0 v = 0 := (hData.2 v).2.2
  have hFr : F.r 0 v = 1 := (hData.2 v).1
  have hDv : CFT.Wedge.Dv F.r 0 v = 0 := e2_neck_dv_r_eq_zero hData v
  rw [hOm, hW, hDv, hFr] at hev
  rw [hev]
  exact e2_neck_rhsR_eq_zero v _

/-- 角での横断微分は 0 (帽子データの傾き)。 -/
theorem e2_neck_ru_corner {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) :
    CFT.Wedge.Du F.r 0 0 = 0 :=
  CFT.WedgeCorner.data_r_u hData

/-- 混合偏微分の交換 (hComm) のもとで、Ru の微分は 0。 -/
theorem e2_neck_ru_deriv_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hComm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (v : ℝ) :
    deriv (fun v' => CFT.Wedge.Du F.r 0 v') v = 0 := by
  rw [hComm v]
  exact e2_neck_duv_eq_zero hEv hData v

/-- 横断微分 Ru は光線 u = 0 上で恒等的に 0
    (C¹ 性 hRu と混合偏微分の交換 hComm のもとで)。 -/
theorem e2_neck_ru_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (v : ℝ) :
    CFT.Wedge.Du F.r 0 v = 0 := by
  have hdiff : Differentiable ℝ (fun v' => CFT.Wedge.Du F.r 0 v') :=
    fun v => hRu v
  have hderiv : ∀ x, deriv (fun v' => CFT.Wedge.Du F.r 0 v') x = 0 :=
    fun x => e2_neck_ru_deriv_eq_zero hEv hData hComm x
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv v 0
  rw [hconst]
  exact e2_neck_ru_corner hData

/-- 光線 u = 0 上で D̃ = 0 (C¹ 性と混合偏微分の交換のもとで)。 -/
theorem e2_neck_dtilde_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (v : ℝ) :
    e2Dtilde F.Om F.W F.r 0 v = 0 := by
  have hW : F.W 0 v = 0 := (hData.2 v).2.2
  have hDv : CFT.Wedge.Dv F.r 0 v = 0 := e2_neck_dv_r_eq_zero hData v
  have hRu0 : CFT.Wedge.Du F.r 0 v = 0 := e2_neck_ru_eq_zero hEv hData hRu hComm v
  simp [e2Dtilde, hW, hDv, hRu0]

/-- 純粋な首解では横断微分は恒等的に 0。 -/
theorem e2_neck_r_du_zero (v : ℝ) : CFT.Wedge.Du e2NeckR 0 v = 0 := by
  simp [CFT.Wedge.Du, e2NeckR]

/-- 純粋な首解は u = 0 面上で首データと一致する。 -/
theorem e2_neck_data (v : ℝ) :
    e2NeckR 0 v = 1 ∧ e2NeckOm 0 v = CFT.Wedge.neckOm v
      ∧ e2NeckW 0 v = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- 純粋な首解では光線 u = 0 上で D̃ = 0。 -/
theorem e2_neck_pure_dtilde (v : ℝ) :
    e2Dtilde e2NeckOm e2NeckW e2NeckR 0 v = 0 := by
  have hDu : CFT.Wedge.Du e2NeckR 0 v = 0 := e2_neck_r_du_zero v
  simp [e2Dtilde, e2NeckW, e2NeckR, CFT.Wedge.Dv, hDu]

/-- まとめ: 光線 u = 0 上での Duv = 0・角の初期値・Ru ≡ 0 と D̃ = 0、
    純粋な首解の D̃ = 0。残りは混合偏微分の交換 (C² 性) の導出と
    内部での D̃ < 0 の符号の解析的な証明。 -/
theorem e2_neck_ray_summary {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (v : ℝ) :
    (∀ v', CFT.Wedge.Du F.r 0 v' = 0)
      ∧ e2Dtilde F.Om F.W F.r 0 v = 0
      ∧ CFT.Wedge.Du F.r 0 0 = 0
      ∧ CFT.Wedge.Du e2NeckR 0 v = 0 :=
  ⟨fun v' => e2_neck_ru_eq_zero hEv hData hRu hComm v',
    e2_neck_dtilde_eq_zero hEv hData hRu hComm v,
    e2_neck_ru_corner hData, e2_neck_r_du_zero v⟩

end CFT.E2
