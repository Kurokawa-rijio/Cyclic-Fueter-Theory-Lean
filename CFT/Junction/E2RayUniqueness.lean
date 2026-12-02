import CFT.Junction.E2RayODE

/-
  E2 スピン接続型でないデータ (W ≠ r′) での時間発展・第2段 (b) の解析的な証明
  への第2段 (E2-2c-2) (2026-11-23 夜間): 光線 v = 0 上での横断微分 Rv の
  ODE の一意性による Rv ≡ 0 と光線上の D̃ = 0。

  命題帳 E2: E2-2c-1 で光線 v = 0 上での Rv(u) := Dv F.r u 0 の ODE
    Rv'(u) = −(capR'(u)/capR(u))·Rv(u)、Rv(0) = 0
  を導いた。この段では積分因子法で一意性を示す:
    P(u) := capR(u)·Rv(u) と置くと、ODE から P'(u) = 0。
  すなわち P は区間 I := (−π/√2, π/√2)（capR = cos²(u/√2) > 0 の範囲）
  で定数で、P(0) = capR(0)·Rv(0) = 1·0 = 0 なので P ≡ 0。
  capR ≠ 0 より Rv ≡ 0。e2_ray_dtilde_of_rv_zero から光線上の D̃ = 0。

  仮定について (正直に記録する): 発展方程式 `WedgeEvolutionEqs` は
  `deriv` の値の等式のみで、Rv の微分可能性を与えない。`deriv f x = g x`
  が区間で成り立っても、g が連続でなければ f が微分可能とは限らない
  （例: f = |x| は deriv が符号関数と一致するが 0 で微分可能でない）。
  したがって一意性の段では、Rv が光線上で C¹ であること
  (hRv : 区間の各点で DifferentiableAt) を仮定として明示する。
  これは Picard–Lindelöf の流儀 (WedgeTransportODE) と同じく、
  「C¹ 解に対する一意性」の形である。C¹ 性そのものの導出
  (発展方程式からの正則性の伝播) は残る。

  数値・代数の照合: sympy (/tmp/e2_2c2_check.py) で
  P' = capR'·Rv + capR·Rv' = 0、一般解 Rv = C/capR が ODE を満たすこと、
  capR(0) = 1、|u| < π/√2 で capR > 0 を確認。
  フロートの桁は証明に使わず、Lean の定理が本体。
-/

open Real
open Set

namespace CFT.E2

/-- 区間 I := (−π/√2, π/√2) では cos(u/√2) > 0 (|u/√2| < π/2 から)。 -/
theorem e2_cos_pos_of_mem_Ioo {u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    0 < Real.cos (u / Real.sqrt 2) := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have huabs : |u| < Real.pi / Real.sqrt 2 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have habs : |u / Real.sqrt 2| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hsqrt2]
    calc |u| / Real.sqrt 2
        < (Real.pi / Real.sqrt 2) / Real.sqrt 2 := by gcongr
      _ = Real.pi / 2 := by
          rw [div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp habs)

/-- 区間 I では capR > 0 (cos(u/√2) > 0 の二乗)。 -/
theorem e2_capR_pos_of_mem_Ioo {u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    0 < CFT.Wedge.capR u := by
  simp only [CFT.Wedge.capR]
  exact pow_pos (e2_cos_pos_of_mem_Ioo hu) 2

/-- 区間 I では capR ≠ 0。 -/
theorem e2_capR_ne_zero_of_mem_Ioo {u : ℝ}
    (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    CFT.Wedge.capR u ≠ 0 :=
  ne_of_gt (e2_capR_pos_of_mem_Ioo hu)

/-- 0 は区間 I の中にある。 -/
theorem e2_ray_interval_zero_mem :
    (0 : ℝ) ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2) := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · exact neg_lt_zero.mpr (div_pos Real.pi_pos hsqrt2)
  · exact div_pos Real.pi_pos hsqrt2

/-- capR は C¹ で、微分は deriv の値。 -/
theorem e2_capR_hasDerivAt (u : ℝ) :
    HasDerivAt CFT.Wedge.capR (deriv CFT.Wedge.capR u) u := by
  have hlin : HasDerivAt (fun u' => u' / Real.sqrt 2) (1 / Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).div_const (Real.sqrt 2)
  have hcos : HasDerivAt (fun u' => Real.cos (u' / Real.sqrt 2))
      (-Real.sin (u / Real.sqrt 2) * (1 / Real.sqrt 2)) u := by
    have h := (hasDerivAt_cos (u / Real.sqrt 2)).comp u hlin
    simpa [Function.comp] using h
  have hpow := hcos.pow 2
  have hd := hpow.deriv
  have hcap : deriv CFT.Wedge.capR u
      = deriv (fun u' => (Real.cos (u' / Real.sqrt 2)) ^ 2) u := rfl
  rw [hcap, hd]
  exact hpow

/-- 積分因子 P(u) = capR(u)·Rv(u) の微分は 0
    (ODE と積の規則から。capR u ≠ 0 の点で)。 -/
theorem e2_ray_product_hasDerivAt {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (u : ℝ)
    (hRv : DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    (hR : CFT.Wedge.capR u ≠ 0) :
    HasDerivAt (fun u' => CFT.Wedge.capR u' * CFT.Wedge.Dv F.r u' 0) 0 u := by
  have hcap : HasDerivAt CFT.Wedge.capR (deriv CFT.Wedge.capR u) u :=
    e2_capR_hasDerivAt u
  have hrv : HasDerivAt (fun u' => CFT.Wedge.Dv F.r u' 0)
      (deriv (fun u' => CFT.Wedge.Dv F.r u' 0) u) u := hRv.hasDerivAt
  have hmul := hcap.mul hrv
  have hode := e2_ray_rv_ode hEv hData u hR
  rw [hode] at hmul
  have hval : deriv CFT.Wedge.capR u * CFT.Wedge.Dv F.r u 0
      + CFT.Wedge.capR u
        * (-(deriv CFT.Wedge.capR u / CFT.Wedge.capR u)
          * CFT.Wedge.Dv F.r u 0) = 0 := by
    field_simp
    ring
  rw [hval] at hmul
  exact hmul

/-- P は区間 I で恒等的に 0 (P(0) = 0 と Lagrange の平均値定理から)。 -/
theorem e2_ray_product_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    (u : ℝ) (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    CFT.Wedge.capR u * CFT.Wedge.Dv F.r u 0 = 0 := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi2 : (0 : ℝ) < Real.pi / Real.sqrt 2 := div_pos Real.pi_pos hsqrt2
  set P : ℝ → ℝ := fun u' => CFT.Wedge.capR u' * CFT.Wedge.Dv F.r u' 0 with hP
  have hP0 : P 0 = 0 := by
    simp only [hP]
    rw [e2_ray_rv_corner hData, mul_zero]
  have hPeq : P u = P 0 := by
    have hdiff : ∀ x ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
        DifferentiableAt ℝ P x := by
      intro x hx
      exact ((e2_capR_hasDerivAt x).mul (hRv x hx).hasDerivAt).differentiableAt
    have hderiv : ∀ x ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
        HasDerivAt P 0 x := fun x hx =>
      e2_ray_product_hasDerivAt hEv hData x (hRv x hx)
        (e2_capR_ne_zero_of_mem_Ioo hx)
    rcases lt_trichotomy u 0 with hneg | hzero | hpos
    · -- u < 0: [u, 0] で平均値定理
      have hdiffOn : DifferentiableOn ℝ P (Set.Icc u 0) := by
        intro x hx
        exact (hdiff x ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩).differentiableWithinAt
      have hcont : ContinuousOn P (Set.Icc u 0) := hdiffOn.continuousOn
      have hff' : ∀ x ∈ Set.Ioo u 0, HasDerivAt P 0 x := by
        intro x hx
        exact hderiv x ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
      obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope P (fun _ => 0) hneg hcont hff'
      change (0 : ℝ) = (P 0 - P u) / (0 - u) at hceq
      have : P 0 - P u = 0 := by
        have hne : (0 : ℝ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hneg))
        exact (div_eq_zero_iff.mp hceq.symm).resolve_right hne
      linarith
    · subst hzero
      rfl
    · -- 0 < u: [0, u] で平均値定理
      have hdiffOn : DifferentiableOn ℝ P (Set.Icc 0 u) := by
        intro x hx
        exact (hdiff x ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩).differentiableWithinAt
      have hcont : ContinuousOn P (Set.Icc 0 u) := hdiffOn.continuousOn
      have hff' : ∀ x ∈ Set.Ioo 0 u, HasDerivAt P 0 x := by
        intro x hx
        exact hderiv x ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩
      obtain ⟨c, _, hceq⟩ := exists_hasDerivAt_eq_slope P (fun _ => 0) hpos hcont hff'
      change (0 : ℝ) = (P u - P 0) / (u - 0) at hceq
      have : P u - P 0 = 0 := by
        have hne' : (u : ℝ) - 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hpos)
        exact (div_eq_zero_iff.mp hceq.symm).resolve_right hne'
      linarith
  have hPu : P u = 0 := by rw [hPeq, hP0]
  exact hPu

/-- ODE の一意性: 区間 I で Rv ≡ 0。 -/
theorem e2_ray_rv_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    (u : ℝ) (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    CFT.Wedge.Dv F.r u 0 = 0 := by
  have hP := e2_ray_product_eq_zero hEv hData hRv u hu
  have hR := e2_capR_ne_zero_of_mem_Ioo hu
  exact (mul_eq_zero.mp hP).resolve_left hR

/-- 光線 v = 0 の区間 I 上で D̃ = 0。 -/
theorem e2_ray_dtilde_eq_zero {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    (u : ℝ) (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    e2Dtilde F.Om F.W F.r u 0 = 0 := by
  apply e2_ray_dtilde_of_rv_zero hData u _ (e2_ray_rv_eq_zero hEv hData hRv u hu)
  exact le_of_lt (e2_cos_pos_of_mem_Ioo hu)

/-- まとめ: 光線 v = 0 上での Rv の ODE・角の初期値・区間 I での Rv ≡ 0 と D̃ = 0。
    残りは E2-2c-3 (u = 0 の光線) と内部での D̃ < 0 の符号の解析的な証明。 -/
theorem e2_ray_uniqueness_summary {F : CFT.Wedge.WedgeFields}
    (hEv : CFT.Wedge.WedgeEvolutionEqs F) (hData : CFT.Wedge.HasWedgeData F)
    (hRv : ∀ u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
      DifferentiableAt ℝ (fun u' => CFT.Wedge.Dv F.r u' 0) u)
    (u : ℝ) (hu : u ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2)) :
    (∀ u' ∈ Set.Ioo (-(Real.pi / Real.sqrt 2)) (Real.pi / Real.sqrt 2),
        CFT.Wedge.Dv F.r u' 0 = 0)
      ∧ e2Dtilde F.Om F.W F.r u 0 = 0
      ∧ CFT.Wedge.Dv F.r 0 0 = 0
      ∧ CFT.Wedge.Dv e2CapR u 0 = 0 :=
  ⟨fun u' hu' => e2_ray_rv_eq_zero hEv hData hRv u' hu',
    e2_ray_dtilde_eq_zero hEv hData hRv u hu,
    e2_ray_rv_corner hData, e2_cap_rv_zero u⟩

end CFT.E2
