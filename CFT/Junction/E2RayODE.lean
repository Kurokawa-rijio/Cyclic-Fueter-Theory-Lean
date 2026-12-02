import CFT.Junction.E2LightCone

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) の解析的な証明
  への第1段 (E2-2c-1) (2026-11-23 夜間): 光線 v = 0 上での横断微分の ODE。

  命題帳 E2: E2-2b で光円錐の内側では W = r′ は保たれないことが数値診断で
  分かったが、境界の2本の光線の上では D̃ = 0 になることの解析的な証明が残る。
  この段では、光線 v = 0 上での横断微分 Rv(u) := Dv F.r u 0 の ODE を導く。

  枠組み (ℓ = 1 単位、WedgeEYMSystem の二重ヌル系):
  混合方程式 r_uv = rhsR(Om, W, r_u, r_v, r) を v = 0 に制限すると、
  Rv の u 微分は帽子データ (capR, capOm, capW) だけで決まる。
  帽子データでは 1 − capW² = capR かつ capOm = capR なので rhsR の
  非斉次項 (1/2)·Om·((1−W²)²/r² − 1)/r は恒等的に 0 になり、ODE は
  斉次線形になる:
    Rv'(u) = −(capR'(u)/capR(u))·Rv(u)。
  角では Rv(0) = 0 (首のデータ F.r 0 v = 1 から)。
  純粋な帽子解でも Rv_cap ≡ 0 (e2_cap_rv_zero)。
  よって Rv(u) = 0 なら D̃(u, 0) = 0 (e2_ray_dtilde_of_rv_zero):
  √2·√capOm·capW + capR' = 0 (cos ≥ 0 の範囲) による。
  次段は ODE の一意性による Rv ≡ 0 の証明 (E2-2c-2)。

  数値・代数の照合: sympy (/tmp/e2_2c_check.py) で 1 − capW² − capR = 0、
  非斉次項 = 0、capR' + √2·cos·sin = 0、組立て √2·√capOm·capW + capR' = 0、
  Dv e2CapR (v = 0) = 0 を確認。フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real

namespace CFT.E2

/-- 帽子データでは 1 − W² = r。 -/
theorem e2_capW_sq (u : ℝ) : 1 - CFT.Wedge.capW u ^ 2 = CFT.Wedge.capR u := by
  simp only [CFT.Wedge.capW, CFT.Wedge.capR, Real.sin_sq]
  ring

/-- 光線 v = 0 上での横断微分 Rv(u) = Dv F.r u 0 の ODE:
    斉次線形で、係数は帽子データの対数微分 −capR'/capR。 -/
theorem e2_ray_rv_ode {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (u : ℝ) (hR : CFT.Wedge.capR u ≠ 0) :
    deriv (fun u' => CFT.Wedge.Dv F.r u' 0) u
      = -(deriv CFT.Wedge.capR u / CFT.Wedge.capR u)
        * CFT.Wedge.Dv F.r u 0 := by
  have hev := (hEv u 0).1
  have hOm : F.Om u 0 = CFT.Wedge.capOm u := (hData.1 u).2.1
  have hW : F.W u 0 = CFT.Wedge.capW u := (hData.1 u).2.2
  have hFr : F.r u 0 = CFT.Wedge.capR u := (hData.1 u).1
  have hDu : CFT.Wedge.Du F.r u 0 = deriv CFT.Wedge.capR u := by
    have hfun : (fun u' => F.r u' 0) = CFT.Wedge.capR :=
      funext fun u' => (hData.1 u').1
    simp only [CFT.Wedge.Du, hfun]
  have hDuv : CFT.Wedge.Duv F.r u 0
      = deriv (fun u' => CFT.Wedge.Dv F.r u' 0) u := rfl
  rw [hDuv, hOm, hW, hDu, hFr] at hev
  rw [hev]
  have h1w : 1 - CFT.Wedge.capW u ^ 2 = CFT.Wedge.capR u := e2_capW_sq u
  have hOmR : CFT.Wedge.capOm u = CFT.Wedge.capR u := rfl
  have hrhs : CFT.Wedge.rhsR (CFT.Wedge.capOm u) (CFT.Wedge.capW u)
      (deriv CFT.Wedge.capR u) (CFT.Wedge.Dv F.r u 0) (CFT.Wedge.capR u)
      = -(deriv CFT.Wedge.capR u / CFT.Wedge.capR u)
        * CFT.Wedge.Dv F.r u 0 := by
    simp only [CFT.Wedge.rhsR, hOmR, h1w]
    rw [div_self (pow_ne_zero 2 hR)]
    field_simp
  exact hrhs

/-- 角 (0,0) での横断微分は 0 (首のデータ F.r 0 v = 1 から)。 -/
theorem e2_ray_rv_corner {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) :
    CFT.Wedge.Dv F.r 0 0 = 0 := by
  have hfun : (fun v' => F.r 0 v') = fun _ => 1 :=
    funext fun v' => (hData.2 v').1
  simp only [CFT.Wedge.Dv, hfun, deriv_const]

/-- 純粋な帽子解では横断微分は恒等的に 0。 -/
theorem e2_cap_rv_zero (u : ℝ) : CFT.Wedge.Dv e2CapR u 0 = 0 := by
  have h1 : HasDerivAt (fun v' => Real.cos (Real.sqrt 2 * v'))
      (-Real.sin (Real.sqrt 2 * 0) * Real.sqrt 2) 0 := by
    have h := (hasDerivAt_cos (Real.sqrt 2 * 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt 2))
    simpa using h
  have h2 : HasDerivAt (fun v' => (Real.cos (Real.sqrt 2 * u)
      + Real.cos (Real.sqrt 2 * v')) / 2) 0 0 := by
    have h3 := (h1.const_add (Real.cos (Real.sqrt 2 * u))).div_const 2
    simpa using h3
  have hderiv := h2.deriv
  simp only [CFT.Wedge.Dv, e2CapR]
  exact hderiv

/-- 帽子データの u 微分: capR' = −√2·cos(u/√2)·sin(u/√2)。 -/
theorem e2_cap_deriv_capR (u : ℝ) :
    deriv CFT.Wedge.capR u
      = -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2) := by
  have hlin : HasDerivAt (fun u' => u' / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have hcos : HasDerivAt (fun u' => Real.cos (u' / Real.sqrt 2))
      (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := by
    have h := (hasDerivAt_cos (u / Real.sqrt 2)).comp u hlin
    simpa [Function.comp] using h
  have hpow := hcos.pow 2
  have hderiv := hpow.deriv
  have h1s : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), div_mul_eq_mul_div, one_mul,
      div_eq_iff h2]
    exact hsq.symm
  rw [h1s] at hderiv
  have h2m1 : (2 : ℕ) - 1 = 1 := rfl
  rw [h2m1, pow_one] at hderiv
  show deriv (fun u' => (Real.cos (u' / Real.sqrt 2)) ^ 2) u
      = -Real.sqrt 2 * Real.cos (u / Real.sqrt 2) * Real.sin (u / Real.sqrt 2)
  rw [hderiv]
  ring

/-- Rv(u) = 0 なら光線上の D̃(u, 0) = 0。 -/
theorem e2_ray_dtilde_of_rv_zero {F : CFT.Wedge.WedgeFields}
    (hData : CFT.Wedge.HasWedgeData F) (u : ℝ)
    (hcos : 0 ≤ Real.cos (u / Real.sqrt 2))
    (hRv : CFT.Wedge.Dv F.r u 0 = 0) :
    e2Dtilde F.Om F.W F.r u 0 = 0 := by
  have hOm : F.Om u 0 = CFT.Wedge.capOm u := (hData.1 u).2.1
  have hW : F.W u 0 = CFT.Wedge.capW u := (hData.1 u).2.2
  have hDu : CFT.Wedge.Du F.r u 0 = deriv CFT.Wedge.capR u := by
    have hfun : (fun u' => F.r u' 0) = CFT.Wedge.capR :=
      funext fun u' => (hData.1 u').1
    simp only [CFT.Wedge.Du, hfun]
  have hsqrt : Real.sqrt (CFT.Wedge.capOm u)
      = Real.cos (u / Real.sqrt 2) := by
    simp only [CFT.Wedge.capOm]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hcos]
  simp only [e2Dtilde, hOm, hW, hDu, hRv, hsqrt, CFT.Wedge.capW]
  rw [e2_cap_deriv_capR]
  ring

/-- まとめ: 光線 v = 0 上での Rv の ODE・角の初期値・帽子解の Rv・
    Rv = 0 のもとでの D̃ = 0。次段 (E2-2c-2) は ODE の一意性による Rv ≡ 0。 -/
theorem e2_ray_ode_summary {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (u : ℝ) (hR : CFT.Wedge.capR u ≠ 0)
    (hcos : 0 ≤ Real.cos (u / Real.sqrt 2))
    (hRv : CFT.Wedge.Dv F.r u 0 = 0) :
    deriv (fun u' => CFT.Wedge.Dv F.r u' 0) u
        = -(deriv CFT.Wedge.capR u / CFT.Wedge.capR u)
          * CFT.Wedge.Dv F.r u 0
      ∧ CFT.Wedge.Dv F.r 0 0 = 0
      ∧ CFT.Wedge.Dv e2CapR u 0 = 0
      ∧ e2Dtilde F.Om F.W F.r u 0 = 0 :=
  ⟨e2_ray_rv_ode hEv hData u hR, e2_ray_rv_corner hData, e2_cap_rv_zero u,
    e2_ray_dtilde_of_rv_zero hData u hcos hRv⟩

end CFT.E2
