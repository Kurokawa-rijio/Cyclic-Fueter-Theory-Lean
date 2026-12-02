import CFT.Junction.E2DiffRayData
import CFT.Spherical.WedgeExistence

/-
  E2 第2段 (c-7b) (2026-11-24 日中): 首光線のデータ s(v) := Du F.Om 0 v の一意性と明示式。

  E2-2c-7 で s(v) は線形 ODE s' = (neckOm'/neckOm)·s − neckOm² を満たすことが
  示された (e2_neck_du_Om_ode)。この段では、その ODE の解が neckOm だけで
  決まること (ODE の一意性) と、明示式
    s(v) = −√2·neckOm(v)·tanh(v/√2) = −neckOm(v)·∫₀^v neckOm(t) dt
  を示す。角では s(0) = 0、s'(0) = −1 (corner_Omuv: Duv F.Om 0 0 = −1 と一致)。

  仮定について (正直に記録する): 主定理は E2-2c-7 と同じ流儀で、横断微分の
  C¹ 性 (hSo) と混合偏微分の交換 (hCommOm) を仮定として明示する。
  「C¹ 解に対する」形の定理であり、C¹ 性そのものの導出は残る。

  数値・代数の照合: sympy で a(v) = neckOm'/neckOm = −√2·tanh(v/√2)、
  明示式の ODE の成立 (s*' − (a·s* − neckOm²) = 0)、s*(0) = 0、s*'(0) = −1、
  ∫₀^v neckOm = √2·tanh(v/√2) を確認。フロートの桁は証明に使わず、
  Lean の定理が本体。
  残り: 内部での D̃ < 0 の符号の解析的な証明。
-/

open Real

namespace CFT.E2

/-! ### neckOm の微分 -/

/-- neckOm の微分係数の明示式。 -/
theorem e2_neckOm_hasDerivAt (v : ℝ) :
    HasDerivAt CFT.Wedge.neckOm
      (-Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) * CFT.Wedge.neckOm v) v := by
  have hlin : HasDerivAt (fun v' : ℝ => v' / Real.sqrt 2) (1 / Real.sqrt 2) v := by
    simpa using (hasDerivAt_id v).div_const (Real.sqrt 2)
  have hcosh : HasDerivAt (fun v' : ℝ => Real.cosh (v' / Real.sqrt 2))
      (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2)) v := by
    have h := (Real.hasDerivAt_cosh (v / Real.sqrt 2)).comp v hlin
    simpa [Function.comp] using h
  have hcosh_ne : Real.cosh (v / Real.sqrt 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hpow : HasDerivAt (fun v' : ℝ => (Real.cosh (v' / Real.sqrt 2)) ^ 2)
      ((2 : ℝ) * Real.cosh (v / Real.sqrt 2) ^ (2 - 1)
        * (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2))) v :=
    hcosh.pow 2
  have hinv := hpow.inv (pow_ne_zero 2 hcosh_ne)
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hval : -((2 : ℝ) * Real.cosh (v / Real.sqrt 2) ^ (2 - 1)
          * (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2)))
        / (Real.cosh (v / Real.sqrt 2) ^ 2) ^ 2
      = -Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) * CFT.Wedge.neckOm v := by
    rw [Real.tanh_eq_sinh_div_cosh]
    simp only [CFT.Wedge.neckOm]
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    field_simp
    ring_nf
    rw [h2]
    ring
  exact hinv.congr_deriv hval

/-- neckOm の deriv の明示式。 -/
theorem e2_deriv_neckOm (v : ℝ) :
    deriv CFT.Wedge.neckOm v
      = -Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) * CFT.Wedge.neckOm v :=
  (e2_neckOm_hasDerivAt v).deriv

/-- 対数微分 a(v) = neckOm'/neckOm = −√2·tanh(v/√2)。 -/
theorem e2_neckOm_ratio (v : ℝ) :
    deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v
      = -Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) := by
  rw [e2_deriv_neckOm v]
  exact mul_div_cancel_right₀ _ (e2_neckOm_ne_zero v)

/-! ### tanh(v/√2) の微分 -/

/-- tanh(v/√2) の微分係数: neckOm(v)/√2。 -/
theorem e2_tanh_scaled_hasDerivAt (v : ℝ) :
    HasDerivAt (fun v' : ℝ => Real.tanh (v' / Real.sqrt 2))
      (CFT.Wedge.neckOm v * (1 / Real.sqrt 2)) v := by
  have hlin : HasDerivAt (fun v' : ℝ => v' / Real.sqrt 2) (1 / Real.sqrt 2) v := by
    simpa using (hasDerivAt_id v).div_const (Real.sqrt 2)
  have hsinh : HasDerivAt (fun v' : ℝ => Real.sinh (v' / Real.sqrt 2))
      (Real.cosh (v / Real.sqrt 2) * (1 / Real.sqrt 2)) v := by
    have h := (Real.hasDerivAt_sinh (v / Real.sqrt 2)).comp v hlin
    simpa [Function.comp] using h
  have hcosh : HasDerivAt (fun v' : ℝ => Real.cosh (v' / Real.sqrt 2))
      (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2)) v := by
    have h := (Real.hasDerivAt_cosh (v / Real.sqrt 2)).comp v hlin
    simpa [Function.comp] using h
  have hcosh_ne : Real.cosh (v / Real.sqrt 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hdiv : HasDerivAt (fun v' : ℝ => Real.tanh (v' / Real.sqrt 2))
      ((Real.cosh (v / Real.sqrt 2) * (1 / Real.sqrt 2) * Real.cosh (v / Real.sqrt 2)
        - Real.sinh (v / Real.sqrt 2) * (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2)))
        / Real.cosh (v / Real.sqrt 2) ^ 2) v := by
    simpa only [Real.tanh_eq_sinh_div_cosh] using hsinh.div hcosh hcosh_ne
  have hcs : Real.cosh (v / Real.sqrt 2) ^ 2 - Real.sinh (v / Real.sqrt 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hval : (Real.cosh (v / Real.sqrt 2) * (1 / Real.sqrt 2) * Real.cosh (v / Real.sqrt 2)
        - Real.sinh (v / Real.sqrt 2) * (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2)))
        / Real.cosh (v / Real.sqrt 2) ^ 2
      = CFT.Wedge.neckOm v * (1 / Real.sqrt 2) := by
    have e1 : Real.cosh (v / Real.sqrt 2) * (1 / Real.sqrt 2) * Real.cosh (v / Real.sqrt 2)
        - Real.sinh (v / Real.sqrt 2) * (Real.sinh (v / Real.sqrt 2) * (1 / Real.sqrt 2))
        = (1 / Real.sqrt 2)
          * (Real.cosh (v / Real.sqrt 2) ^ 2 - Real.sinh (v / Real.sqrt 2) ^ 2) := by
      ring
    rw [e1, hcs, mul_one]
    simp only [CFT.Wedge.neckOm]
    rw [div_eq_mul_inv, mul_comm]
  exact hdiv.congr_deriv hval

/-! ### 明示式 s*(v) = −√2·neckOm(v)·tanh(v/√2) -/

/-- 首光線のデータ s(v) の明示式。 -/
noncomputable def e2NeckS (v : ℝ) : ℝ :=
  -Real.sqrt 2 * (CFT.Wedge.neckOm v * Real.tanh (v / Real.sqrt 2))

/-- 明示式は ODE s' = (neckOm'/neckOm)·s − neckOm² を満たす。 -/
theorem e2_neckS_hasDerivAt (v : ℝ) :
    HasDerivAt e2NeckS
      ((deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v) * e2NeckS v
        - (CFT.Wedge.neckOm v) ^ 2) v := by
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod := (e2_neckOm_hasDerivAt v).mul (e2_tanh_scaled_hasDerivAt v)
  have hs := hprod.const_mul (-Real.sqrt 2)
  have hval : (-Real.sqrt 2)
        * ((-Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) * CFT.Wedge.neckOm v)
            * Real.tanh (v / Real.sqrt 2)
          + CFT.Wedge.neckOm v * (CFT.Wedge.neckOm v * (1 / Real.sqrt 2)))
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v) * e2NeckS v
        - (CFT.Wedge.neckOm v) ^ 2 := by
    rw [e2_neckOm_ratio v]
    show (-Real.sqrt 2)
          * ((-Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) * CFT.Wedge.neckOm v)
              * Real.tanh (v / Real.sqrt 2)
            + CFT.Wedge.neckOm v * (CFT.Wedge.neckOm v * (1 / Real.sqrt 2)))
        = (-Real.sqrt 2 * Real.tanh (v / Real.sqrt 2))
          * (-Real.sqrt 2 * (CFT.Wedge.neckOm v * Real.tanh (v / Real.sqrt 2)))
          - (CFT.Wedge.neckOm v) ^ 2
    field_simp
    ring_nf
  exact hs.congr_deriv hval

/-- 明示式の deriv は ODE の右辺。 -/
theorem e2_neckS_deriv (v : ℝ) :
    deriv e2NeckS v
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v) * e2NeckS v
        - (CFT.Wedge.neckOm v) ^ 2 :=
  (e2_neckS_hasDerivAt v).deriv

/-- 明示式の角での値: s*(0) = 0。 -/
theorem e2_neckS_zero : e2NeckS 0 = 0 := by
  simp [e2NeckS, Real.tanh_zero]

/-- 明示式の角での微分: s*'(0) = −1 (corner_Omuv と一致)。 -/
theorem e2_neckS_deriv_zero : deriv e2NeckS 0 = -1 := by
  rw [e2_neckS_deriv, e2_neckS_zero]
  have hN0 : CFT.Wedge.neckOm 0 = 1 := by simp [CFT.Wedge.neckOm]
  rw [hN0]
  simp

/-! ### 線形 ODE の一意性 (積分因子 1/neckOm) -/

/-- 同じ線形 ODE と同じ初期値をもつ C¹ 関数 s₁, s₂ は一致する。 -/
theorem e2_neck_s_unique {s₁ s₂ : ℝ → ℝ}
    (h₁ : ∀ v, DifferentiableAt ℝ s₁ v) (h₂ : ∀ v, DifferentiableAt ℝ s₂ v)
    (hode₁ : ∀ v, deriv s₁ v
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v) * s₁ v
        - (CFT.Wedge.neckOm v) ^ 2)
    (hode₂ : ∀ v, deriv s₂ v
      = (deriv CFT.Wedge.neckOm v / CFT.Wedge.neckOm v) * s₂ v
        - (CFT.Wedge.neckOm v) ^ 2)
    (h0 : s₁ 0 = s₂ 0) (v : ℝ) : s₁ v = s₂ v := by
  have hd_diff : ∀ x, DifferentiableAt ℝ (fun x => s₁ x - s₂ x) x :=
    fun x => (h₁ x).sub (h₂ x)
  have hd_deriv : ∀ x, deriv (fun x => s₁ x - s₂ x) x
      = (deriv CFT.Wedge.neckOm x / CFT.Wedge.neckOm x) * (s₁ x - s₂ x) := by
    intro x
    rw [deriv_sub (h₁ x) (h₂ x), hode₁ x, hode₂ x]
    ring
  have hg_deriv : ∀ x,
      HasDerivAt (fun x => (s₁ x - s₂ x) / CFT.Wedge.neckOm x) 0 x := by
    intro x
    have hN0 : CFT.Wedge.neckOm x ≠ 0 := e2_neckOm_ne_zero x
    have hd' : HasDerivAt (fun x => s₁ x - s₂ x)
        (deriv (fun x => s₁ x - s₂ x) x) x :=
      (hd_diff x).hasDerivAt
    have hN' : HasDerivAt CFT.Wedge.neckOm (deriv CFT.Wedge.neckOm x) x :=
      (e2_neckOm_hasDerivAt x).congr_deriv (e2_deriv_neckOm x).symm
    have hdiv := hd'.div hN' hN0
    have hval : (deriv (fun x => s₁ x - s₂ x) x * CFT.Wedge.neckOm x
          - (s₁ x - s₂ x) * deriv CFT.Wedge.neckOm x)
          / CFT.Wedge.neckOm x ^ 2 = 0 := by
      rw [hd_deriv x]
      have hcancel : (deriv CFT.Wedge.neckOm x / CFT.Wedge.neckOm x) * (s₁ x - s₂ x)
            * CFT.Wedge.neckOm x
          = (s₁ x - s₂ x) * deriv CFT.Wedge.neckOm x := by
        field_simp
        ring
      rw [hcancel, sub_self, zero_div]
    exact hdiv.congr_deriv hval
  have hg_diff : Differentiable ℝ (fun x => (s₁ x - s₂ x) / CFT.Wedge.neckOm x) :=
    fun x => (hg_deriv x).differentiableAt
  have hg_deriv0 : ∀ x,
      deriv (fun x => (s₁ x - s₂ x) / CFT.Wedge.neckOm x) x = 0 :=
    fun x => (hg_deriv x).deriv
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv0 v 0
  have hconst' : (s₁ v - s₂ v) / CFT.Wedge.neckOm v
      = (s₁ 0 - s₂ 0) / CFT.Wedge.neckOm 0 := hconst
  have hg0 : (s₁ 0 - s₂ 0) / CFT.Wedge.neckOm 0 = 0 := by
    rw [h0, sub_self, zero_div]
  rw [← hconst'] at hg0
  have hdiff0 : s₁ v - s₂ v = 0 :=
    (div_eq_zero_iff.mp hg0).resolve_right (e2_neckOm_ne_zero v)
  exact sub_eq_zero.mp hdiff0

/-! ### 主定理: s(v) は neckOm だけで決まる -/

/-- 実際の s(v) := Du F.Om 0 v は明示式に等しい。 -/
theorem e2_neck_du_Om_eq_explicit {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    (v : ℝ) :
    CFT.Wedge.Du F.Om 0 v = e2NeckS v := by
  have hode₁ : ∀ x, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') x
      = (deriv CFT.Wedge.neckOm x / CFT.Wedge.neckOm x)
          * CFT.Wedge.Du F.Om 0 x - (CFT.Wedge.neckOm x) ^ 2 :=
    fun x => e2_neck_du_Om_ode hEv hData hCommOm x
  exact e2_neck_s_unique hSo (fun x => (e2_neckS_hasDerivAt x).differentiableAt)
    hode₁ (fun x => e2_neckS_deriv x)
    (by show CFT.Wedge.Du F.Om 0 0 = e2NeckS 0
        rw [CFT.WedgeCorner.data_Om_u hData, e2_neckS_zero]) v

/-- 角での微分: deriv (Du F.Om 0 ·) 0 = −1 (corner_Omuv と一致)。 -/
theorem e2_neck_du_Om_deriv_corner {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v) :
    deriv (fun v' => CFT.Wedge.Du F.Om 0 v') 0 = -1 := by
  have hfun : (fun v' => CFT.Wedge.Du F.Om 0 v') = e2NeckS :=
    funext fun v => e2_neck_du_Om_eq_explicit hEv hData hSo hCommOm v
  rw [hfun, e2_neckS_deriv_zero]

/-! ### 積分形: s*(v) = −neckOm(v)·∫₀^v neckOm -/

/-- neckOm の積分: ∫₀^v neckOm = √2·tanh(v/√2)。 -/
theorem e2_neckOm_integral (v : ℝ) :
    ∫ t in (0 : ℝ)..v, CFT.Wedge.neckOm t
      = Real.sqrt 2 * Real.tanh (v / Real.sqrt 2) := by
  have hne : (Real.sqrt 2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) v,
      HasDerivAt (fun t => Real.sqrt 2 * Real.tanh (t / Real.sqrt 2))
        (CFT.Wedge.neckOm x) x := by
    intro x _
    have hval : Real.sqrt 2 * (CFT.Wedge.neckOm x * (1 / Real.sqrt 2))
        = CFT.Wedge.neckOm x := by
      rw [mul_comm (Real.sqrt 2) _, mul_assoc, one_div_mul_cancel hne, mul_one]
    exact ((e2_tanh_scaled_hasDerivAt x).const_mul (Real.sqrt 2)).congr_deriv hval
  have hcont : IntervalIntegrable CFT.Wedge.neckOm MeasureTheory.volume 0 v :=
    (CFT.WedgeExist.neckOm_cd.continuous).intervalIntegrable 0 v
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  rw [h]
  simp

/-- 明示式の積分形。 -/
theorem e2_neckS_eq_integral (v : ℝ) :
    e2NeckS v
      = -CFT.Wedge.neckOm v * ∫ t in (0 : ℝ)..v, CFT.Wedge.neckOm t := by
  rw [e2_neckOm_integral v, e2NeckS]
  ring

/-! ### まとめ: 首光線のデータは neckOm だけで決まる -/

/-- 首光線上の 1 階微分は neckOm だけで決まる
    (r 側は 0、W 側は 1/√2、Om 側は明示式)。 -/
theorem e2_neck_ray_data_determined {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.r 0 v') v)
    (hComm_r : ∀ v, deriv (fun v' => CFT.Wedge.Du F.r 0 v') v
      = CFT.Wedge.Duv F.r 0 v)
    (hQu : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.W 0 v') v)
    (hCommW : ∀ v, deriv (fun v' => CFT.Wedge.Du F.W 0 v') v
      = CFT.Wedge.Duv F.W 0 v)
    (hSo : ∀ v, DifferentiableAt ℝ (fun v' => CFT.Wedge.Du F.Om 0 v') v)
    (hCommOm : ∀ v, deriv (fun v' => CFT.Wedge.Du F.Om 0 v') v
      = CFT.Wedge.Duv F.Om 0 v)
    (v : ℝ) :
    CFT.Wedge.Du F.r 0 v = 0
      ∧ CFT.Wedge.Du F.W 0 v = 1 / Real.sqrt 2
      ∧ CFT.Wedge.Du F.Om 0 v = e2NeckS v :=
  ⟨e2_neck_ru_eq_zero hEv hData hRu hComm_r v,
    e2_neck_du_W_eq hEv hData hQu hCommW v,
    e2_neck_du_Om_eq_explicit hEv hData hSo hCommOm v⟩

end CFT.E2
