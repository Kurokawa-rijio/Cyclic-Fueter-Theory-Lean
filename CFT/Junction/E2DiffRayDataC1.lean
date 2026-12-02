import CFT.Junction.E2DiffRayData
import CFT.Junction.E2DiffSystemLipschitz
import CFT.Spherical.WedgeExistence

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (c) の解析的な証明
  への第14段 (E2-2c-14) (2026-11-23 日中): 特性データの C¹ 性。

  E2-2c-13 の `e2_diff_system_exists_rect` は特性データ φ・ψ を一般の仮定
  として置いていたが、適用には 2c-7 の光線データが `goursat_exists_uv` の
  仮定 (HasDerivAt とその導関数の連続性、角での一致) を満たすことが要る。
  この段ではその C¹ 性を形式化する。

  (a) 帽子光線 (v = 0): データは明示式
        p(u) = −√2·cos(u/√2)·sin(u/√2)、q(u) = cos(u/√2)/√2、s(u) = p(u)
      で、微分は
        p′(u) = −(cos²(u/√2) − sin²(u/√2))、q′(u) = −sin(u/√2)/2。
      sympy で照合済み。角では (p, q, s) = (0, 1/√2, 0)。
  (b) 首光線 (u = 0): p ≡ 0、q ≡ 1/√2、s(v) = Du F.Om 0 v は
      2c-7 の ODE s′ = (neckOm′/neckOm)·s − neckOm² を満たす。
      neckOm は C¹ (CFT.WedgeExist.neckOm_cd) で常に正なので、s′ の式は
      連続関数の組立てで連続。すなわち s は C¹。
  (c) 組立て `e2_diff_ray_data_c1`: 上の五つの仮定が揃い、
      `e2_diff_system_exists_rect` に 2c-7 のデータをそのまま渡せる。
      実際の Du 切片との同一視も付ける。

  仮定について (正直に記録する): 首光線側の C¹ 性は 2c-7 と同じ流儀で、
  横断微分の C¹ 性 (hRu・hQu・hSo) と混合偏微分の交換 (hComm_r・hCommW・
  hCommOm) を仮定として明示する。C¹ 性そのものの導出 (発展方程式からの
  正則性の伝播) は残る。帽子光線側は特性データそのものから仮定なしで
  C¹ である。

  数値・代数の照合: sympy で p′・q′ の式と角での値を照合。
  フロートの桁は証明に使わず、Lean の定理が本体。
  残り: 適用と同一視による C² 性の導出、内部での D̃ < 0 の符号の
  解析的な証明。
-/

open Real

namespace CFT.E2

/-! ### 帽子光線 (v = 0) 上の特性データの明示形とその微分 -/

/-- 帽子光線上の特性データ (p, q, s) の明示形。
    添字の順は三つ組 (Du r, Du W, Du Om) の順 (2c-9 と同じ)。 -/
noncomputable def e2CapData : Fin 3 → ℝ → ℝ :=
  ![fun u => -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2),
    fun u => Real.cos (u / Real.sqrt 2) / Real.sqrt 2,
    fun u => -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2)]

/-- 帽子データの微分 (p′, q′, s′) の明示形。 -/
noncomputable def e2CapData' : Fin 3 → ℝ → ℝ :=
  ![fun u => -(Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2),
    fun u => -Real.sin (u / Real.sqrt 2) / 2,
    fun u => -(Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2)]

/-- 成分 0 の評価。 -/
theorem e2CapData_zero : e2CapData 0 =
    fun u => -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2) :=
  Matrix.cons_val_zero _ _

/-- 成分 1 の評価。 -/
theorem e2CapData_one : e2CapData 1 =
    fun u => Real.cos (u / Real.sqrt 2) / Real.sqrt 2 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 成分 2 の評価。 -/
theorem e2CapData_two : e2CapData 2 =
    fun u => -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2) :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 微分の成分 0 の評価。 -/
theorem e2CapData'_zero : e2CapData' 0 =
    fun u => -(Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2) :=
  Matrix.cons_val_zero _ _

/-- 微分の成分 1 の評価。 -/
theorem e2CapData'_one : e2CapData' 1 =
    fun u => -Real.sin (u / Real.sqrt 2) / 2 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 微分の成分 2 の評価。 -/
theorem e2CapData'_two : e2CapData' 2 =
    fun u => -(Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2) :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- cos(u/√2) の微分。 -/
theorem e2_cap_cos_hasDerivAt (u : ℝ) :
    HasDerivAt (fun u' => Real.cos (u' / Real.sqrt 2))
      (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := by
  have hlin : HasDerivAt (fun u' => u' / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have h := (hasDerivAt_cos (u / Real.sqrt 2)).comp u hlin
  simpa [Function.comp] using h

/-- sin(u/√2) の微分。 -/
theorem e2_cap_sin_hasDerivAt (u : ℝ) :
    HasDerivAt (fun u' => Real.sin (u' / Real.sqrt 2))
      (Real.cos (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := by
  have hlin : HasDerivAt (fun u' => u' / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have h := (hasDerivAt_sin (u / Real.sqrt 2)).comp u hlin
  simpa [Function.comp] using h

/-- p(u) = −√2·cos(u/√2)·sin(u/√2) の微分。 -/
theorem e2_cap_data_p_hasDerivAt (u : ℝ) :
    HasDerivAt
      (fun u' => -Real.sqrt 2 * Real.cos (u' / Real.sqrt 2) * Real.sin (u' / Real.sqrt 2))
      (-(Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2)) u := by
  have h1s : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), div_mul_eq_mul_div, one_mul,
      div_eq_iff h2]
    exact hsq.symm
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := ((e2_cap_cos_hasDerivAt u).mul (e2_cap_sin_hasDerivAt u)).const_mul
    (-Real.sqrt 2)
  convert h using 1
  · ext x
    ring
  · have hval : (-Real.sqrt 2) * ((-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2))
          * Real.sin (u / Real.sqrt 2)
        + Real.cos (u / Real.sqrt 2)
          * (Real.cos (u / Real.sqrt 2) * (1 / Real.sqrt 2)))
        = -(Real.sqrt 2 ^ 2 / 2)
          * (Real.cos (u / Real.sqrt 2) ^ 2 - Real.sin (u / Real.sqrt 2) ^ 2) := by
      rw [h1s]
      ring
    rw [hval, hsq2]
    norm_num

/-- q(u) = cos(u/√2)/√2 の微分。 -/
theorem e2_cap_data_q_hasDerivAt (u : ℝ) :
    HasDerivAt (fun u' => Real.cos (u' / Real.sqrt 2) / Real.sqrt 2)
      (-Real.sin (u / Real.sqrt 2) / 2) u := by
  have h := (e2_cap_cos_hasDerivAt u).div_const (Real.sqrt 2)
  have hval : (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2)) / Real.sqrt 2
      = -Real.sin (u / Real.sqrt 2) / 2 := by
    rw [mul_one_div, div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hval] at h
  exact h

/-- 帽子データは C¹: 各成分が微分可能で、微分は上の明示形。 -/
theorem e2_cap_data_hasDerivAt :
    ∀ i x, HasDerivAt (e2CapData i) (e2CapData' i x) x := by
  apply e2_forall_fin_three
  · intro x
    rw [e2CapData_zero, e2CapData'_zero]
    exact e2_cap_data_p_hasDerivAt x
  · intro x
    rw [e2CapData_one, e2CapData'_one]
    exact e2_cap_data_q_hasDerivAt x
  · intro x
    rw [e2CapData_two, e2CapData'_two]
    exact e2_cap_data_p_hasDerivAt x

/-- 帽子データの微分は連続。 -/
theorem e2_cap_data'_cont : ∀ i, Continuous (e2CapData' i) := by
  apply e2_forall_fin_three
  · rw [e2CapData'_zero]
    exact (((Real.continuous_cos.comp (continuous_id.div_const _)).pow 2).sub
      ((Real.continuous_sin.comp (continuous_id.div_const _)).pow 2)).neg
  · rw [e2CapData'_one]
    exact (Real.continuous_sin.comp (continuous_id.div_const _)).neg.div_const _
  · rw [e2CapData'_two]
    exact (((Real.continuous_cos.comp (continuous_id.div_const _)).pow 2).sub
      ((Real.continuous_sin.comp (continuous_id.div_const _)).pow 2)).neg

/-! ### 首光線 (u = 0) 上の特性データの明示形とその微分 -/

/-- 首光線上の特性データ (p, q, s) の明示形: p ≡ 0、q ≡ 1/√2、
    s(v) = Du F.Om 0 v。 -/
noncomputable def e2NeckData (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 0, fun _ => 1 / Real.sqrt 2, fun v => CFT.Wedge.Du F.Om 0 v]

/-- 首データの微分: p′ ≡ 0、q′ ≡ 0、s′ は 2c-7 の ODE の右辺。 -/
noncomputable def e2NeckData' (F : CFT.Wedge.WedgeFields) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 0, fun _ => 0,
    fun v => (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v)
        * CFT.Wedge.Du F.Om 0 v - (CFT.Wedge.neckOm v) ^ 2]

/-- 成分 0 の評価。 -/
theorem e2NeckData_zero (F : CFT.Wedge.WedgeFields) :
    e2NeckData F 0 = fun _ => (0 : ℝ) :=
  Matrix.cons_val_zero _ _

/-- 成分 1 の評価。 -/
theorem e2NeckData_one (F : CFT.Wedge.WedgeFields) :
    e2NeckData F 1 = fun _ => 1 / Real.sqrt 2 :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 成分 2 の評価。 -/
theorem e2NeckData_two (F : CFT.Wedge.WedgeFields) :
    e2NeckData F 2 = fun v => CFT.Wedge.Du F.Om 0 v :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 微分の成分 0 の評価。 -/
theorem e2NeckData'_zero (F : CFT.Wedge.WedgeFields) :
    e2NeckData' F 0 = fun _ => (0 : ℝ) :=
  Matrix.cons_val_zero _ _

/-- 微分の成分 1 の評価。 -/
theorem e2NeckData'_one (F : CFT.Wedge.WedgeFields) :
    e2NeckData' F 1 = fun _ => (0 : ℝ) :=
  (Matrix.cons_val_one _ _).trans (Matrix.head_cons _ _)

/-- 微分の成分 2 の評価。 -/
theorem e2NeckData'_two (F : CFT.Wedge.WedgeFields) :
    e2NeckData' F 2 = fun v => (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v)
        * CFT.Wedge.Du F.Om 0 v - (CFT.Wedge.neckOm v) ^ 2 :=
  (Matrix.cons_val_two _ _).trans
    ((congrArg Matrix.vecHead (Matrix.tail_cons _ _)).trans (Matrix.head_cons _ _))

/-- 首データは C¹: p・q は定数、s は 2c-7 の ODE による。 -/
theorem e2_neck_data_hasDerivAt {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v) :
    ∀ i x, HasDerivAt (e2NeckData F i) (e2NeckData' F i x) x := by
  apply e2_forall_fin_three
  · intro x
    rw [e2NeckData_zero, e2NeckData'_zero]
    exact hasDerivAt_const x 0
  · intro x
    rw [e2NeckData_one, e2NeckData'_one]
    exact hasDerivAt_const x (1 / Real.sqrt 2)
  · intro x
    rw [e2NeckData_two, e2NeckData'_two]
    have h := (hSo x).hasDerivAt
    rw [e2_neck_du_Om_ode hEv hData hCommOm x] at h
    exact h

/-- 首データの微分は連続: neckOm は C¹ で常に正、s は連続。 -/
theorem e2_neck_data'_cont {F : CFT.Wedge.WedgeFields}
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v) :
    ∀ i, Continuous (e2NeckData' F i) := by
  apply e2_forall_fin_three
  · rw [e2NeckData'_zero]
    exact continuous_const
  · rw [e2NeckData'_one]
    exact continuous_const
  · rw [e2NeckData'_two]
    have hneck : Continuous CFT.Wedge.neckOm := CFT.WedgeExist.neckOm_cd.continuous
    have hderiv : Continuous (deriv CFT.Wedge.neckOm) :=
      CFT.WedgeExist.neckOm_cd.continuous_deriv le_rfl
    have hs : Continuous (fun v => CFT.Wedge.Du F.Om 0 v) :=
      Differentiable.continuous (fun v => hSo v)
    exact ((hderiv.div hneck (fun v => e2_neckOm_ne_zero v)).mul hs).sub
      (hneck.pow 2)

/-! ### 角での一致と実際の Du 切片との同一視 -/

/-- 角での一致: 帽子データと首データは (0, 1/√2, 0) で一致する。 -/
theorem e2_cap_neck_data_corner {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) :
    ∀ i, e2CapData i 0 = e2NeckData F i 0 := by
  apply e2_forall_fin_three
  · rw [e2CapData_zero, e2NeckData_zero]
    simp
  · rw [e2CapData_one, e2NeckData_one]
    simp
  · rw [e2CapData_two, e2NeckData_two]
    show -Real.sqrt 2 * Real.cos (0 / Real.sqrt 2) * Real.sin (0 / Real.sqrt 2)
      = CFT.Wedge.Du F.Om 0 0
    rw [CFT.WedgeCorner.data_Om_u hData]
    simp

/-- 帽子データは実際の Du 切片と一致する。 -/
theorem e2_cap_data_du {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ) :
    e2CapData 0 u = CFT.Wedge.Du F.r u 0 ∧
    e2CapData 1 u = CFT.Wedge.Du F.W u 0 ∧
    e2CapData 2 u = CFT.Wedge.Du F.Om u 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e2CapData_zero]
    exact (e2_cap_du_r_val hData u).symm
  · rw [e2CapData_one]
    exact (e2_cap_du_W_val hData u).symm
  · rw [e2CapData_two]
    exact (e2_cap_du_Om_val hData u).symm

/-- 首データは実際の Du 切片と一致する。 -/
theorem e2_neck_data_du {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm_r : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (v : ℝ) :
    e2NeckData F 0 v = CFT.Wedge.Du F.r 0 v ∧
    e2NeckData F 1 v = CFT.Wedge.Du F.W 0 v ∧
    e2NeckData F 2 v = CFT.Wedge.Du F.Om 0 v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [e2NeckData_zero]
    exact (e2_neck_ru_eq_zero hEv hData hRu hComm_r v).symm
  · rw [e2NeckData_one]
    exact (e2_neck_du_W_eq hEv hData hQu hCommW v).symm
  · rw [e2NeckData_two]

/-- まとめ: 2c-7 の光線データは `goursat_exists_uv` の特性データの
    仮定 (HasDerivAt・導関数の連続性・角での一致) をすべて満たす。 -/
theorem e2_diff_ray_data_c1 {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm_r : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v) :
    (∀ i x, HasDerivAt (e2CapData i) (e2CapData' i x) x)
      ∧ (∀ i x, HasDerivAt (e2NeckData F i) (e2NeckData' F i x) x)
      ∧ (∀ i, Continuous (e2CapData' i))
      ∧ (∀ i, Continuous (e2NeckData' F i))
      ∧ (∀ i, e2CapData i 0 = e2NeckData F i 0) :=
  ⟨e2_cap_data_hasDerivAt,
    e2_neck_data_hasDerivAt hEv hData hSo hCommOm,
    e2_cap_data'_cont,
    e2_neck_data'_cont hSo,
    e2_cap_neck_data_corner hData⟩

end CFT.E2
