import CFT.Spherical.WedgeLinearConstraint
import CFT.Spherical.R1InteriorAssembly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-
  小分け帳 A1-10.9b.2・A1-10.9c（輸送からの拘束保存、解析版）と
  A1-10.10（純ゲージ三つ組の関数レベルの定義）・
  A1-10.12.1〜A1-10.12.3（背景関数の導関数）の Lean 化。

  物理（どの物理の、どの場合か）:
  球対称 EYM のくさびでトールマン背景まわりの線形摂動を考える。
  線形化拘束 δC_u は輸送方程式 ∂_v δC_u = τ_u·δC_u
  （τ_u = −rv₀/r₀、導分代数版は `WedgeLinearSystem` の
  `lin_dv_linCu`）に従う。積分因子 r₀ を掛けると
  ∂_v(δC_u·r₀) = 0 となり、帽子 v = 0 で δC_u = 0 なら
  区間全体で δC_u = 0（r₀ ≠ 0 の範囲）。δC_v の首版も鏡像。
  Gronwall は不要（A1-10.9a の決定どおり）で、区間定数性は
  非線形版と同じ `CFT.R1.const_of_deriv_eq_zero_Icc` を使う。

  正直な記録 — 残る橋（A1-10.9b.1）:
  本モジュールの輸送定理は、v 切片の関数 δC_u(u, ·)・r₀(u, ·) が
  `HasDerivAt` の意味で輸送方程式をみたすことを仮定として受け取る。
  導分代数版（`lin_dv_linCu`）からこの解析版仮定への移行は、
  場を ℝ² 上の関数として実現し du・dv を偏微分と同一視する段
  （トールマン橋 A1-10.3d と関数レベルの実現）であり、本葉では
  仮定の形を確定するところまでとする。

  純ゲージ三つ組（A1-10.10）は ξ・ζ を ℝ → ℝ の関数とし、
  δΩ の密度項 (ξ′+ζ′)·Ω₀ に本物の導関数 `deriv` を使う形で定義する。
  jet レベルで線形化方程式をみたすことは A1-10.11（sympy 確認済み）、
  関数レベルへの格上げの本体（積の微分則の組立て A1-10.12.4）は
  本モジュールの `GaugeDerivs` 節。
  背景関数の導関数（A1-10.12.1〜.3）の値は sympy で照合済み
  （検証記録、フロート不使用）。
-/

namespace CFT.WedgeLinear

set_option maxHeartbeats 0

section TransportAnalytic

/-- A1-10.9b.2：積分因子 φ = δC·r₀ の微分は 0（Leibniz 展開と
    τ = −rv₀/r₀ の代入）。v 切片でも u 切片でも同じ 1 次元補題で、
    δC_u 版・δC_v 版の両方に使う。 -/
theorem lin_hasDerivAt_mul_r_zero {C r rv : ℝ → ℝ} {x : ℝ}
    (hC : HasDerivAt C (linTau_u (rv x) (r x) * C x) x)
    (hr : HasDerivAt r (rv x) x) (hr0 : r x ≠ 0) :
    HasDerivAt (fun t => C t * r t) 0 x := by
  have h := hC.mul hr
  convert h using 1
  simp only [linTau_u]
  field_simp
  ring

/-- A1-10.9c：初期面で 0 の線形化拘束は区間全体で 0。
    φ = δC·r₀ は [0, V] 上連続、内部で微分 0 なので定数で、
    φ(0) = 0 から φ(v) = 0、r₀(v) ≠ 0 で割って δC(v) = 0。 -/
theorem lin_eq_zero_of_initial {C r rv : ℝ → ℝ} {V v : ℝ}
    (hV : 0 < V) (hv : v ∈ Set.Icc 0 V)
    (hcont : ContinuousOn (fun t => C t * r t) (Set.Icc 0 V))
    (htrans : ∀ t ∈ Set.Ioo 0 V,
      HasDerivAt C (linTau_u (rv t) (r t) * C t) t ∧
      HasDerivAt r (rv t) t ∧ r t ≠ 0)
    (hinit : C 0 = 0) (hrv : r v ≠ 0) :
    C v = 0 := by
  have hφ : (fun t => C t * r t) v = (fun t => C t * r t) 0 :=
    CFT.R1.const_of_deriv_eq_zero_Icc hV hcont
      (fun t ht =>
        lin_hasDerivAt_mul_r_zero (htrans t ht).1 (htrans t ht).2.1
          (htrans t ht).2.2)
      v hv
  simp only [hinit, zero_mul] at hφ
  exact (mul_eq_zero.mp hφ).resolve_right hrv

/-- A1-10.9（δC_u 版）：帽子 v = 0 で 0 なら、固定した u の
    v 切片全体で δC_u = 0（r₀ ≠ 0 の点）。 -/
theorem linCu_eq_zero_of_cap {dCu r0 rv0 : ℝ → ℝ} {V v : ℝ}
    (hV : 0 < V) (hv : v ∈ Set.Icc 0 V)
    (hcont : ContinuousOn (fun t => dCu t * r0 t) (Set.Icc 0 V))
    (htrans : ∀ t ∈ Set.Ioo 0 V,
      HasDerivAt dCu (linTau_u (rv0 t) (r0 t) * dCu t) t ∧
      HasDerivAt r0 (rv0 t) t ∧ r0 t ≠ 0)
    (hinit : dCu 0 = 0) (hrv : r0 v ≠ 0) :
    dCu v = 0 :=
  lin_eq_zero_of_initial hV hv hcont htrans hinit hrv

/-- A1-10.9（δC_v 版・鏡像）：首 u = 0 で 0 なら、固定した v の
    u 切片全体で δC_v = 0（r₀ ≠ 0 の点）。τ_v = −ru₀/r₀ は
    `linTau_v` で、定義式は `linTau_u` と同じ形なので同じ補題で閉じる。 -/
theorem linCv_eq_zero_of_neck {dCv r0 ru0 : ℝ → ℝ} {U u : ℝ}
    (hU : 0 < U) (hu : u ∈ Set.Icc 0 U)
    (hcont : ContinuousOn (fun t => dCv t * r0 t) (Set.Icc 0 U))
    (htrans : ∀ t ∈ Set.Ioo 0 U,
      HasDerivAt dCv (linTau_v (ru0 t) (r0 t) * dCv t) t ∧
      HasDerivAt r0 (ru0 t) t ∧ r0 t ≠ 0)
    (hinit : dCv 0 = 0) (hru : r0 u ≠ 0) :
    dCv u = 0 :=
  lin_eq_zero_of_initial hU hu hcont htrans hinit hru

end TransportAnalytic

section GaugeTriple

/-- A1-10.10：純ゲージ摂動の δr 成分
    δr = ξ(u)·ru₀ + ζ(v)·rv₀（ξ・ζ は ℝ → ℝ の関数）。 -/
noncomputable def gaugeDr (ξ ζ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ξ u * tolmanRu u + ζ v * tolmanRv v

/-- A1-10.10：純ゲージ摂動の δW 成分
    δW = ξ(u)·Wu₀ + ζ(v)·Wv₀。 -/
noncomputable def gaugeDW (ξ ζ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ξ u * tolmanWu u v + ζ v * tolmanWv u v

/-- A1-10.10：純ゲージ摂動の δΩ 成分
    δΩ = ξ(u)·Ou₀ + ζ(v)·Ov₀ + (ξ′(u)+ζ′(v))·Ω₀。
    Ω は重み (1,1) の密度なので密度項 (ξ′+ζ′)·Ω₀ が本質的で、
    ξ′・ζ′ には本物の導関数 `deriv` を使う。 -/
noncomputable def gaugeDOm (ξ ζ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ξ u * tolmanO u v + ζ v * tolmanO u v
    + (deriv ξ u + deriv ζ v) * tolmanOm u v

/-- δr の帽子での値：rv₀(0) = 0 より δr(u, 0) = ξ(u)·ru₀(u)。 -/
theorem gaugeDr_cap (ξ ζ : ℝ → ℝ) (u : ℝ) :
    gaugeDr ξ ζ u 0 = ξ u * tolmanRu u := by
  simp [gaugeDr, tolmanRv_zero]

/-- δr の首での値：ru₀(0) = 0 より δr(0, v) = ζ(v)·rv₀(v)。 -/
theorem gaugeDr_neck (ξ ζ : ℝ → ℝ) (v : ℝ) :
    gaugeDr ξ ζ 0 v = ζ v * tolmanRv v := by
  simp [gaugeDr, tolmanRu_zero]

/-- δr の角での値：δr(0, 0) = 0（ξ・ζ によらない）。 -/
theorem gaugeDr_corner (ξ ζ : ℝ → ℝ) : gaugeDr ξ ζ 0 0 = 0 := by
  simp [gaugeDr, tolmanRu_zero, tolmanRv_zero]

/-- スライス条件の純ゲージ側（A1-10.13 の入力）：
    ru₀(u) ≠ 0 なら、δr(u, 0) = 0 は ξ(u) = 0 と同値。 -/
theorem gaugeDr_cap_eq_zero_iff (ξ ζ : ℝ → ℝ) (u : ℝ)
    (hu : tolmanRu u ≠ 0) :
    gaugeDr ξ ζ u 0 = 0 ↔ ξ u = 0 := by
  rw [gaugeDr_cap]
  exact mul_eq_zero_iff_right hu

/-- スライス条件の首側の鏡像：
    rv₀(v) ≠ 0 なら、δr(0, v) = 0 は ζ(v) = 0 と同値。 -/
theorem gaugeDr_neck_eq_zero_iff (ξ ζ : ℝ → ℝ) (v : ℝ)
    (hv : tolmanRv v ≠ 0) :
    gaugeDr ξ ζ 0 v = 0 ↔ ζ v = 0 := by
  rw [gaugeDr_neck]
  exact mul_eq_zero_iff_right hv

/-- δW の帽子での値：Wu₀(u,0) = −Wv₀(u,0) = cos(u/√2)/√2 より
    δW(u, 0) = (ξ(u) − ζ(0))·cos(u/√2)/√2。 -/
theorem gaugeDW_cap (ξ ζ : ℝ → ℝ) (u : ℝ) :
    gaugeDW ξ ζ u 0
      = (ξ u - ζ 0) * (Real.cos (u / Real.sqrt 2) / Real.sqrt 2) := by
  rw [gaugeDW, tolmanWu_cap, tolmanWv_cap]
  ring

/-- δW の首での値：δW(0, v) = (ξ(0) − ζ(v))·cos(v/√2)/√2。 -/
theorem gaugeDW_neck (ξ ζ : ℝ → ℝ) (v : ℝ) :
    gaugeDW ξ ζ 0 v
      = (ξ 0 - ζ v) * (Real.cos (v / Real.sqrt 2) / Real.sqrt 2) := by
  rw [gaugeDW, tolmanWu_neck, tolmanWv_neck]
  ring

/-- Ω₀ の帽子での値：Ω₀(u, 0) = cos²(u/√2)。 -/
theorem tolmanOm_cap (u : ℝ) :
    tolmanOm u 0 = Real.cos (u / Real.sqrt 2) ^ 2 := by
  have heta : tolmanEta u 0 = u / Real.sqrt 2 := by
    simp only [tolmanEta]; ring
  rw [tolmanOm, heta]

/-- Ω₀ の首での値：Ω₀(0, v) = cos²(v/√2)。 -/
theorem tolmanOm_neck (v : ℝ) :
    tolmanOm 0 v = Real.cos (v / Real.sqrt 2) ^ 2 := by
  have heta : tolmanEta 0 v = v / Real.sqrt 2 := by
    simp only [tolmanEta]; ring
  rw [tolmanOm, heta]

/-- δΩ の帽子での値（密度項込み）。 -/
theorem gaugeDOm_cap (ξ ζ : ℝ → ℝ) (u : ℝ) :
    gaugeDOm ξ ζ u 0
      = (ξ u + ζ 0)
          * (-Real.sqrt 2 * Real.sin (u / Real.sqrt 2)
              * Real.cos (u / Real.sqrt 2))
        + (deriv ξ u + deriv ζ 0) * Real.cos (u / Real.sqrt 2) ^ 2 := by
  rw [gaugeDOm, tolmanO_cap, tolmanOm_cap]
  ring

/-- δΩ の首での値（密度項込み）。 -/
theorem gaugeDOm_neck (ξ ζ : ℝ → ℝ) (v : ℝ) :
    gaugeDOm ξ ζ 0 v
      = (ξ 0 + ζ v)
          * (-Real.sqrt 2 * Real.sin (v / Real.sqrt 2)
              * Real.cos (v / Real.sqrt 2))
        + (deriv ξ 0 + deriv ζ v) * Real.cos (v / Real.sqrt 2) ^ 2 := by
  rw [gaugeDOm, tolmanO_neck, tolmanOm_neck]
  ring

end GaugeTriple

section BackgroundDerivs

/-- (1/√2)·(1/√2) = 1/2（内部補題）。 -/
theorem inv_sqrt2_mul_self : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- A1-10.12.1：d/du ru₀ = −cos(√2u)（角 u = 0 で −1）。 -/
theorem hasDerivAt_tolmanRu (u : ℝ) :
    HasDerivAt tolmanRu (-Real.cos (Real.sqrt 2 * u)) u := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hmul : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) u := by
    simpa using (hasDerivAt_id u).const_mul (Real.sqrt 2)
  have h1 : HasDerivAt (fun t => Real.sin (Real.sqrt 2 * t))
      (Real.cos (Real.sqrt 2 * u) * Real.sqrt 2) u :=
    (Real.hasDerivAt_sin _).comp u hmul
  have h2 := (h1.neg).div_const (Real.sqrt 2)
  refine h2.congr_deriv ?_
  field_simp

/-- A1-10.12.1（鏡像）：d/dv rv₀ = −cos(√2v)。 -/
theorem hasDerivAt_tolmanRv (v : ℝ) :
    HasDerivAt tolmanRv (-Real.cos (Real.sqrt 2 * v)) v := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hmul : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) v := by
    simpa using (hasDerivAt_id v).const_mul (Real.sqrt 2)
  have h1 : HasDerivAt (fun t => Real.sin (Real.sqrt 2 * t))
      (Real.cos (Real.sqrt 2 * v) * Real.sqrt 2) v :=
    (Real.hasDerivAt_sin _).comp v hmul
  have h2 := (h1.neg).div_const (Real.sqrt 2)
  refine h2.congr_deriv ?_
  field_simp

/-- η 切片の導関数：d/du η = 1/√2（内部補題）。 -/
theorem hasDerivAt_tolmanEta_u (u v : ℝ) :
    HasDerivAt (fun t => tolmanEta t v) (1 / Real.sqrt 2) u :=
  ((hasDerivAt_id u).add_const v).div_const (Real.sqrt 2)

/-- η 切片の導関数：d/dv η = 1/√2（内部補題）。 -/
theorem hasDerivAt_tolmanEta_v (u v : ℝ) :
    HasDerivAt (fun t => tolmanEta u t) (1 / Real.sqrt 2) v := by
  have h := ((hasDerivAt_const v u).add (hasDerivAt_id v)).div_const
    (Real.sqrt 2)
  refine h.congr_deriv ?_
  simp

/-- A1-10.12.2：d/du Ou₀ = −cos(√2(u+v))（= −cos 2η、角で −1）。 -/
theorem hasDerivAt_tolmanO_u (u v : ℝ) :
    HasDerivAt (fun t => tolmanO t v)
      (-Real.cos (Real.sqrt 2 * (u + v))) u := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  have heta := hasDerivAt_tolmanEta_u u v
  have hsin := (Real.hasDerivAt_sin _).comp u heta
  have hcos := (Real.hasDerivAt_cos _).comp u heta
  have h := (hsin.mul hcos).const_mul (-Real.sqrt 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanO, Function.comp_apply]
    ring
  · simp only [Function.comp_apply]
    have h2eta : Real.sqrt 2 * (u + v) = 2 * tolmanEta u v := by
      simp only [tolmanEta]
      field_simp
      linear_combination (u + v) * hsq
    have step : -Real.sqrt 2
        * (Real.cos (tolmanEta u v) * (1 / Real.sqrt 2)
            * Real.cos (tolmanEta u v)
          + Real.sin (tolmanEta u v)
            * (-Real.sin (tolmanEta u v) * (1 / Real.sqrt 2)))
        = -(Real.cos (tolmanEta u v) ^ 2
            - Real.sin (tolmanEta u v) ^ 2) := by
      have hfactor : (Real.cos (tolmanEta u v) * (1 / Real.sqrt 2)
            * Real.cos (tolmanEta u v)
          + Real.sin (tolmanEta u v)
            * (-Real.sin (tolmanEta u v) * (1 / Real.sqrt 2)))
          = (Real.cos (tolmanEta u v) ^ 2
              - Real.sin (tolmanEta u v) ^ 2) * (1 / Real.sqrt 2) := by
        ring
      rw [hfactor]
      field_simp
      ring
    rw [step, h2eta, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (tolmanEta u v)
    linarith [hsc]

/-- A1-10.12.2（鏡像）：d/dv Ov₀ = −cos(√2(u+v))。 -/
theorem hasDerivAt_tolmanO_v (u v : ℝ) :
    HasDerivAt (fun t => tolmanO u t)
      (-Real.cos (Real.sqrt 2 * (u + v))) v := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  have heta := hasDerivAt_tolmanEta_v u v
  have hsin := (Real.hasDerivAt_sin _).comp v heta
  have hcos := (Real.hasDerivAt_cos _).comp v heta
  have h := (hsin.mul hcos).const_mul (-Real.sqrt 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanO, Function.comp_apply]
    ring
  · simp only [Function.comp_apply]
    have h2eta : Real.sqrt 2 * (u + v) = 2 * tolmanEta u v := by
      simp only [tolmanEta]
      field_simp
      linear_combination (u + v) * hsq
    have step : -Real.sqrt 2
        * (Real.cos (tolmanEta u v) * (1 / Real.sqrt 2)
            * Real.cos (tolmanEta u v)
          + Real.sin (tolmanEta u v)
            * (-Real.sin (tolmanEta u v) * (1 / Real.sqrt 2)))
        = -(Real.cos (tolmanEta u v) ^ 2
            - Real.sin (tolmanEta u v) ^ 2) := by
      have hfactor : (Real.cos (tolmanEta u v) * (1 / Real.sqrt 2)
            * Real.cos (tolmanEta u v)
          + Real.sin (tolmanEta u v)
            * (-Real.sin (tolmanEta u v) * (1 / Real.sqrt 2)))
          = (Real.cos (tolmanEta u v) ^ 2
              - Real.sin (tolmanEta u v) ^ 2) * (1 / Real.sqrt 2) := by
        ring
      rw [hfactor]
      field_simp
      ring
    rw [step, h2eta, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (tolmanEta u v)
    linarith [hsc]

/-- χ 切片の導関数：d/du χ = −1/√2（内部補題）。 -/
theorem hasDerivAt_tolmanChi_u (u v : ℝ) :
    HasDerivAt (fun t => tolmanChi t v) (-(1 / Real.sqrt 2)) u := by
  have h := ((hasDerivAt_const u (Real.pi / 2)).add
    (((hasDerivAt_const u v).sub (hasDerivAt_id u)).div_const
      (Real.sqrt 2)))
  refine h.congr_deriv ?_
  ring

/-- χ 切片の導関数：d/dv χ = 1/√2（内部補題）。 -/
theorem hasDerivAt_tolmanChi_v (u v : ℝ) :
    HasDerivAt (fun t => tolmanChi u t) (1 / Real.sqrt 2) v := by
  have h := ((hasDerivAt_const v (Real.pi / 2)).add
    (((hasDerivAt_id v).sub_const u).div_const (Real.sqrt 2)))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanChi, id_eq]
  · simp

/-- A1-10.12.3：d/du Wu₀ = −cos χ/2。 -/
theorem hasDerivAt_tolmanWu_u (u v : ℝ) :
    HasDerivAt (fun t => tolmanWu t v)
      (-Real.cos (tolmanChi u v) / 2) u := by
  have h := ((Real.hasDerivAt_sin _).comp u
    (hasDerivAt_tolmanChi_u u v)).div_const (Real.sqrt 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanWu, Function.comp_apply]
  · have step : Real.cos (tolmanChi u v) * -(1 / Real.sqrt 2)
        / Real.sqrt 2
        = -Real.cos (tolmanChi u v)
          * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
    rw [step, inv_sqrt2_mul_self]
    ring

/-- A1-10.12.3：d/dv Wu₀ = +cos χ/2。 -/
theorem hasDerivAt_tolmanWu_v (u v : ℝ) :
    HasDerivAt (fun t => tolmanWu u t)
      (Real.cos (tolmanChi u v) / 2) v := by
  have h := ((Real.hasDerivAt_sin _).comp v
    (hasDerivAt_tolmanChi_v u v)).div_const (Real.sqrt 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanWu, Function.comp_apply]
  · have step : Real.cos (tolmanChi u v) * (1 / Real.sqrt 2)
        / Real.sqrt 2
        = Real.cos (tolmanChi u v)
          * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
    rw [step, inv_sqrt2_mul_self]
    ring

/-- A1-10.12.3：d/du Wv₀ = +cos χ/2。 -/
theorem hasDerivAt_tolmanWv_u (u v : ℝ) :
    HasDerivAt (fun t => tolmanWv t v)
      (Real.cos (tolmanChi u v) / 2) u := by
  have h := (((Real.hasDerivAt_sin _).comp u
    (hasDerivAt_tolmanChi_u u v)).neg).div_const (Real.sqrt 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanWv, Function.comp_apply]
  · have step : -(Real.cos (tolmanChi u v) * -(1 / Real.sqrt 2))
        / Real.sqrt 2
        = Real.cos (tolmanChi u v)
          * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
    rw [step, inv_sqrt2_mul_self]
    ring

/-- A1-10.12.3：d/dv Wv₀ = −cos χ/2。 -/
theorem hasDerivAt_tolmanWv_v (u v : ℝ) :
    HasDerivAt (fun t => tolmanWv u t)
      (-Real.cos (tolmanChi u v) / 2) v := by
  have h := (((Real.hasDerivAt_sin _).comp v
    (hasDerivAt_tolmanChi_v u v)).neg).div_const (Real.sqrt 2)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanWv, Function.comp_apply]
  · have step : -(Real.cos (tolmanChi u v) * (1 / Real.sqrt 2))
        / Real.sqrt 2
        = -Real.cos (tolmanChi u v)
          * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
    rw [step, inv_sqrt2_mul_self]
    ring

end BackgroundDerivs

section GaugeDerivs

/-
  A1-10.12.4：積の微分則の組立てと jet から微分への格上げの本体。
  純ゲージ三つ組の各成分の u・v 微分を、背景関数の導関数
  （A1-10.12.1〜.3）と ξ′・ζ′（δΩ では ξ′′・ζ′′ も）で書き下す。
  述べ方は `HasDerivAt` の仮定の形に決める（A1-10.12.1 の申し送り）：
  ξ′・ζ′ は仮定 `HasDerivAt ξ ξ' u` の値として受け取り、
  δΩ の密度項に現れる本物の `deriv ξ u` とは、仮定を
  `HasDerivAt ξ (deriv ξ u) u` と取ることで同一視する。
  公式は sympy で差 0 を確認済み
  （検証記録、フロート不使用）。
-/

/-- A1-10.12.4 の入力：d/du Ω₀ = Ou₀（Ω₀ = cos²η の微分は
    −√2 sin η cos η で、定義どおり `tolmanO`）。 -/
theorem hasDerivAt_tolmanOm_u (u v : ℝ) :
    HasDerivAt (fun t => tolmanOm t v) (tolmanO u v) u := by
  have h := ((Real.hasDerivAt_cos _).comp u
    (hasDerivAt_tolmanEta_u u v)).pow 2
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanOm, Function.comp_apply]
  · simp only [Function.comp_apply, tolmanO]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linear_combination
      (-(Real.sin (tolmanEta u v) * Real.cos (tolmanEta u v))) * hsq2

/-- A1-10.12.4 の入力（鏡像）：d/dv Ω₀ = Ov₀。 -/
theorem hasDerivAt_tolmanOm_v (u v : ℝ) :
    HasDerivAt (fun t => tolmanOm u t) (tolmanO u v) v := by
  have h := ((Real.hasDerivAt_cos _).comp v
    (hasDerivAt_tolmanEta_v u v)).pow 2
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [tolmanOm, Function.comp_apply]
  · simp only [Function.comp_apply, tolmanO]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    linear_combination
      (-(Real.sin (tolmanEta u v) * Real.cos (tolmanEta u v))) * hsq2

/-- A1-10.12.4：δr の u 微分
    ∂_u δr = ξ′·ru₀ + ξ·(−cos(√2u))。 -/
theorem hasDerivAt_gaugeDr_u {ξ ζ : ℝ → ℝ} {ξ' u v : ℝ}
    (hξ : HasDerivAt ξ ξ' u) :
    HasDerivAt (fun t => gaugeDr ξ ζ t v)
      (ξ' * tolmanRu u + ξ u * (-Real.cos (Real.sqrt 2 * u))) u := by
  have h := (hξ.mul (hasDerivAt_tolmanRu u)).add_const
    (ζ v * tolmanRv v)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [gaugeDr]
  · ring

/-- A1-10.12.4（鏡像）：δr の v 微分
    ∂_v δr = ζ′·rv₀ + ζ·(−cos(√2v))。 -/
theorem hasDerivAt_gaugeDr_v {ξ ζ : ℝ → ℝ} {ζ' u v : ℝ}
    (hζ : HasDerivAt ζ ζ' v) :
    HasDerivAt (fun t => gaugeDr ξ ζ u t)
      (ζ' * tolmanRv v + ζ v * (-Real.cos (Real.sqrt 2 * v))) v := by
  have h := (hasDerivAt_const v (ξ u * tolmanRu u)).add
    (hζ.mul (hasDerivAt_tolmanRv v))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [gaugeDr]
  · ring

/-- A1-10.12.4：δW の u 微分
    ∂_u δW = ξ′·Wu₀ + ξ·(−cos χ/2) + ζ(v)·(cos χ/2)。 -/
theorem hasDerivAt_gaugeDW_u {ξ ζ : ℝ → ℝ} {ξ' u v : ℝ}
    (hξ : HasDerivAt ξ ξ' u) :
    HasDerivAt (fun t => gaugeDW ξ ζ t v)
      (ξ' * tolmanWu u v + ξ u * (-Real.cos (tolmanChi u v) / 2)
        + ζ v * (Real.cos (tolmanChi u v) / 2)) u := by
  have h := (hξ.mul (hasDerivAt_tolmanWu_u u v)).add
    ((hasDerivAt_const u (ζ v)).mul (hasDerivAt_tolmanWv_u u v))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [gaugeDW]
  · ring

/-- A1-10.12.4（鏡像）：δW の v 微分
    ∂_v δW = ξ(u)·(cos χ/2) + ζ′·Wv₀ + ζ·(−cos χ/2)。 -/
theorem hasDerivAt_gaugeDW_v {ξ ζ : ℝ → ℝ} {ζ' u v : ℝ}
    (hζ : HasDerivAt ζ ζ' v) :
    HasDerivAt (fun t => gaugeDW ξ ζ u t)
      (ξ u * (Real.cos (tolmanChi u v) / 2)
        + ζ' * tolmanWv u v
        + ζ v * (-Real.cos (tolmanChi u v) / 2)) v := by
  have h := ((hasDerivAt_const v (ξ u)).mul
    (hasDerivAt_tolmanWu_v u v)).add
    (hζ.mul (hasDerivAt_tolmanWv_v u v))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [gaugeDW]
  · ring

/-- A1-10.12.4：δΩ の u 微分。密度項 (ξ′+ζ′)·Ω₀ の微分には
    ξ′′ が要るので、`deriv ξ` の微分可能性を仮定として受け取る：
    ∂_u δΩ = ξ′·Ou₀ + (ξ+ζ)·(−cos(√2(u+v))) + ξ′′·Ω₀ + (ξ′+ζ′)·Ou₀
    （ここで ξ′ = deriv ξ u、ζ′ = deriv ζ v）。 -/
theorem hasDerivAt_gaugeDOm_u {ξ ζ : ℝ → ℝ} {ξ'' u v : ℝ}
    (hξ : HasDerivAt ξ (deriv ξ u) u)
    (hξ2 : HasDerivAt (deriv ξ) ξ'' u) :
    HasDerivAt (fun t => gaugeDOm ξ ζ t v)
      (deriv ξ u * tolmanO u v
        + (ξ u + ζ v) * (-Real.cos (Real.sqrt 2 * (u + v)))
        + ξ'' * tolmanOm u v
        + (deriv ξ u + deriv ζ v) * tolmanO u v) u := by
  have h1 := hξ.mul (hasDerivAt_tolmanO_u u v)
  have h2 := (hasDerivAt_const u (ζ v)).mul (hasDerivAt_tolmanO_u u v)
  have h3 := (hξ2.add_const (deriv ζ v)).mul (hasDerivAt_tolmanOm_u u v)
  have h := (h1.add h2).add h3
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [gaugeDOm]
  · ring

/-- A1-10.12.4（鏡像）：δΩ の v 微分（ζ′′ が要る）。 -/
theorem hasDerivAt_gaugeDOm_v {ξ ζ : ℝ → ℝ} {ζ'' u v : ℝ}
    (hζ : HasDerivAt ζ (deriv ζ v) v)
    (hζ2 : HasDerivAt (deriv ζ) ζ'' v) :
    HasDerivAt (fun t => gaugeDOm ξ ζ u t)
      (deriv ζ v * tolmanO u v
        + (ξ u + ζ v) * (-Real.cos (Real.sqrt 2 * (u + v)))
        + ζ'' * tolmanOm u v
        + (deriv ξ u + deriv ζ v) * tolmanO u v) v := by
  have h1 := (hasDerivAt_const v (ξ u)).mul (hasDerivAt_tolmanO_v u v)
  have h2 := hζ.mul (hasDerivAt_tolmanO_v u v)
  have h3 := ((hasDerivAt_const v (deriv ξ u)).add hζ2).mul
    (hasDerivAt_tolmanOm_v u v)
  have h := (h1.add h2).add h3
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards with t
    simp only [gaugeDOm]
  · ring

end GaugeDerivs

section SliceCorner

/-
  A1-10.13（スライス条件の関数レベル定式化と一意交差）と
  A1-10.14（角での正則性）の Lean 化。

  物理: トールマン背景まわりの球対称線形摂動で、帽子 v = 0 上の
  スライス条件 δr(u, 0) = 0 は、各ゲージ軌道とちょうど一度ずつ
  交わる。鍵は ru₀(u) = −sin(√2u)/√2 が u ∈ (0, π/√2) で
  0 にならないこと（A1-10.13.1 の区間評価の Lean 版は
  sin の符号そのもの）。角 u = 0 では分母が消えるので、
  帽子データが δr_cap = u³·h(u)（h は 0 で連続、すなわち
  δr(0,0) = δr_u = δr_uu = 0 の関数レベル形）なら
  ξ は ξ(0) = ξ′(0) = 0 で延びる（A1-10.14a・b）。
  sharpness: δr_cap = u² では ξ′(0) = 1（O(u²) では足りない）、
  δr_cap = u(1+u) では ξ → 1（ξ(0) = 0 すら崩れる）。
  公式は sympy で照合済み
  （検証記録、フロート不使用）。
  正直な記録: 逆向きは本節では o(u²) の形
  （ξ(0) = ξ′(0) = 0 ⇒ δr_cap/u² → 0）までで、
  滑らかさ込みの O(u³) は ξ′′ の仮定が要る別段。
-/

open Filter Topology

/-- A1-10.13.1（Lean 版）：u ∈ (0, π/√2) で ru₀(u) < 0。
    √2u ∈ (0, π) で sin(√2u) > 0 であることそのもの。 -/
theorem tolmanRu_neg_of_mem {u : ℝ} (h0 : 0 < u)
    (h1 : u < Real.pi / Real.sqrt 2) : tolmanRu u < 0 := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin : 0 < Real.sin (Real.sqrt 2 * u) := by
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hsqrt h0)
    rw [lt_div_iff₀ hsqrt] at h1
    linarith [h1]
  rw [tolmanRu]
  exact div_neg_of_neg_of_pos (by linarith [hsin]) hsqrt

/-- A1-10.13.1：u ∈ (0, π/√2) で ru₀(u) ≠ 0（スライスの分母）。 -/
theorem tolmanRu_ne_zero_of_mem {u : ℝ} (h0 : 0 < u)
    (h1 : u < Real.pi / Real.sqrt 2) : tolmanRu u ≠ 0 :=
  ne_of_lt (tolmanRu_neg_of_mem h0 h1)

/-- A1-10.13.1（首側の鏡像）：v ∈ (0, π/√2) で rv₀(v) < 0。 -/
theorem tolmanRv_neg_of_mem {v : ℝ} (h0 : 0 < v)
    (h1 : v < Real.pi / Real.sqrt 2) : tolmanRv v < 0 := by
  have hsqrt : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsin : 0 < Real.sin (Real.sqrt 2 * v) := by
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hsqrt h0)
    rw [lt_div_iff₀ hsqrt] at h1
    linarith [h1]
  rw [tolmanRv]
  exact div_neg_of_neg_of_pos (by linarith [hsin]) hsqrt

/-- A1-10.13.1（首側）：v ∈ (0, π/√2) で rv₀(v) ≠ 0。 -/
theorem tolmanRv_ne_zero_of_mem {v : ℝ} (h0 : 0 < v)
    (h1 : v < Real.pi / Real.sqrt 2) : tolmanRv v ≠ 0 :=
  ne_of_lt (tolmanRv_neg_of_mem h0 h1)

/-- A1-10.13 (ii)：純ゲージ解が帽子のスライス条件をみたすのは
    ξ(u) = 0 のときに限る（u ∈ (0, π/√2)）。 -/
theorem gaugeDr_cap_eq_zero_iff_of_mem (ξ ζ : ℝ → ℝ) {u : ℝ}
    (h0 : 0 < u) (h1 : u < Real.pi / Real.sqrt 2) :
    gaugeDr ξ ζ u 0 = 0 ↔ ξ u = 0 :=
  gaugeDr_cap_eq_zero_iff ξ ζ u (tolmanRu_ne_zero_of_mem h0 h1)

/-- A1-10.13 (ii)（首側の鏡像）：ζ(v) = 0 のときに限る。 -/
theorem gaugeDr_neck_eq_zero_iff_of_mem (ξ ζ : ℝ → ℝ) {v : ℝ}
    (h0 : 0 < v) (h1 : v < Real.pi / Real.sqrt 2) :
    gaugeDr ξ ζ 0 v = 0 ↔ ζ v = 0 :=
  gaugeDr_neck_eq_zero_iff ξ ζ v (tolmanRv_ne_zero_of_mem h0 h1)

/-- A1-10.13 (i)：帽子データ δr_cap に対するスライスの ξ。
    ξ(u) = −δr_cap(u)/ru₀(u) = √2·δr_cap(u)/sin(√2u)。 -/
noncomputable def sliceXi (dCap : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.sqrt 2 * dCap u / Real.sin (Real.sqrt 2 * u)

/-- A1-10.13 (i)（首側の鏡像）：ζ(v) = √2·δr_neck(v)/sin(√2v)。 -/
noncomputable def sliceZeta (dNeck : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.sqrt 2 * dNeck v / Real.sin (Real.sqrt 2 * v)

/-- A1-10.13 (i)：この ξ でゲージ変換すると帽子で δr′ = 0。
    δr_cap(u) + gaugeDr (sliceXi δr_cap) ζ u 0 = 0
    （u ∈ (0, π/√2)、ζ は任意——帽子では ζ 項が消える）。 -/
theorem sliceXi_spec (dCap ζ : ℝ → ℝ) {u : ℝ}
    (h0 : 0 < u) (h1 : u < Real.pi / Real.sqrt 2) :
    dCap u + gaugeDr (sliceXi dCap) ζ u 0 = 0 := by
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsin : Real.sin (Real.sqrt 2 * u) ≠ 0 := by
    have h := tolmanRu_ne_zero_of_mem h0 h1
    rw [tolmanRu] at h
    exact fun hs => h (by rw [hs]; simp)
  rw [gaugeDr_cap, sliceXi, tolmanRu]
  field_simp
  ring

/-- A1-10.13（一意交差）：帽子で δr′ = 0 にする ξ の値は
    sliceXi の値に限る。存在（sliceXi_spec）と合わせて
    スライスは各ゲージ軌道とちょうど一度ずつ交わる。 -/
theorem sliceXi_unique (dCap ξ : ℝ → ℝ) {u : ℝ}
    (h0 : 0 < u) (h1 : u < Real.pi / Real.sqrt 2)
    (h : dCap u + ξ u * tolmanRu u = 0) :
    ξ u = sliceXi dCap u := by
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsin : Real.sin (Real.sqrt 2 * u) ≠ 0 := by
    have hne := tolmanRu_ne_zero_of_mem h0 h1
    rw [tolmanRu] at hne
    exact fun hs => hne (by rw [hs]; simp)
  rw [sliceXi, tolmanRu] at *
  field_simp at h ⊢
  linarith [h]

/-- A1-10.13 (i)（首側の鏡像）：この ζ で首で δr′ = 0。 -/
theorem sliceZeta_spec (dNeck ξ : ℝ → ℝ) {v : ℝ}
    (h0 : 0 < v) (h1 : v < Real.pi / Real.sqrt 2) :
    dNeck v + gaugeDr ξ (sliceZeta dNeck) 0 v = 0 := by
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsin : Real.sin (Real.sqrt 2 * v) ≠ 0 := by
    have h := tolmanRv_ne_zero_of_mem h0 h1
    rw [tolmanRv] at h
    exact fun hs => h (by rw [hs]; simp)
  rw [gaugeDr_neck, sliceZeta, tolmanRv]
  field_simp
  ring

/-- A1-10.14 の鍵：sin(√2u)/(√2u) → 1（u → 0、u ≠ 0）。
    sin の 0 での導関数が 1 であることの slope 形。 -/
theorem tendsto_sin_sqrt2_div :
    Tendsto (fun u : ℝ => Real.sin (Real.sqrt 2 * u)
        / (Real.sqrt 2 * u)) (𝓝[≠] 0) (𝓝 1) := by
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  have hderiv : HasDerivAt (fun u : ℝ => Real.sin (Real.sqrt 2 * u))
      (Real.sqrt 2) 0 := by
    have hmul : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t)
        (Real.sqrt 2) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_mul (Real.sqrt 2)
    have h := (Real.hasDerivAt_sin _).comp (0:ℝ) hmul
    refine h.congr_deriv ?_
    simp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  have hdiv := hslope.div_const (Real.sqrt 2)
  have hval : Real.sqrt 2 / Real.sqrt 2 = 1 := div_self hsqrt
  rw [hval] at hdiv
  refine Tendsto.congr' ?_ hdiv
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero]
  rw [show Real.sin (Real.sqrt 2 * 0) = 0 by simp, sub_zero,
    div_eq_div_iff hsqrt (mul_ne_zero hsqrt hu)]
  field_simp
  ring

/-- 角の近傍（u ≠ 0）では sin(√2u) ≠ 0（比が 1 に近づくことから）。
    field_simp の分母条件として使う内部補題。 -/
theorem eventually_sin_sqrt2_ne_zero :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), Real.sin (Real.sqrt 2 * u) ≠ 0 := by
  have hpos := tendsto_sin_sqrt2_div.eventually
    (eventually_gt_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hpos] with u hu hs
  rw [hs] at hu
  simp at hu

/-- A1-10.14a：帽子データが u³·h(u)（h は 0 で連続）なら、
    スライスの ξ は角で ξ(0) = 0 と延びる
    （Lean の 0 除算の値がそのまま延びた値になる）。 -/
theorem sliceXi_cube_zero (h : ℝ → ℝ) :
    sliceXi (fun u => u ^ 3 * h u) 0 = 0 := by
  simp [sliceXi]

/-- A1-10.14a・b (i)：δr_cap = u³·h(u)（h は 0 で連続）なら
    ξ は角で微分可能で ξ′(0) = 0。ξ(0) = 0 と合わせて
    角を 1 次まで固定する条件 ξ(0) = ξ′(0) = 0 がみたされる。 -/
theorem hasDerivAt_sliceXi_cube (h : ℝ → ℝ)
    (hh : ContinuousAt h 0) :
    HasDerivAt (sliceXi (fun u => u ^ 3 * h u)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun u : ℝ => u * h u
        / (Real.sin (Real.sqrt 2 * u) / (Real.sqrt 2 * u)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hnum : Tendsto (fun u : ℝ => u * h u) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * h u) (𝓝 0)
          (𝓝 (0 * h 0)) :=
        tendsto_id.mul hh
      simpa using h1.mono_left nhdsWithin_le_nhds
    have h2 := hnum.div tendsto_sin_sqrt2_div (by norm_num)
    simpa using h2
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, eventually_sin_sqrt2_ne_zero] with u hu hsin
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero,
    sliceXi_cube_zero, sub_zero]
  rw [sliceXi]
  field_simp
  ring

/-- A1-10.14b (iii) sharpness：δr_cap = u²（O(u²)）では
    ξ(0) = 0 だが ξ′(0) = 1 ≠ 0。ξ′(0) = 0 には O(u³) が要る。 -/
theorem hasDerivAt_sliceXi_sq :
    HasDerivAt (sliceXi (fun u : ℝ => u ^ 2)) 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun u : ℝ => (1:ℝ)
        / (Real.sin (Real.sqrt 2 * u) / (Real.sqrt 2 * u)))
      (𝓝[≠] 0) (𝓝 1) := by
    have h2 := (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[≠] 0) (𝓝 1)).div
      tendsto_sin_sqrt2_div (by norm_num : (1:ℝ) ≠ 0)
    simpa only [Pi.div_apply, div_one] using h2
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, eventually_sin_sqrt2_ne_zero] with u hu hsin
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  have hzero : sliceXi (fun u : ℝ => u ^ 2) 0 = 0 := by
    simp [sliceXi]
  simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, hzero,
    sub_zero]
  rw [sliceXi]
  field_simp
  ring

/-- A1-10.14c 対比例：δr_cap = u(1+u)（δr_u(0,0) ≠ 0）では
    ξ(u) → 1（u → 0、u ≠ 0）で、ξ(0) = 0 すら崩れる。 -/
theorem tendsto_sliceXi_linear :
    Tendsto (sliceXi (fun u : ℝ => u * (1 + u))) (𝓝[≠] 0) (𝓝 1) := by
  have hlim : Tendsto (fun u : ℝ => (1 + u)
        / (Real.sin (Real.sqrt 2 * u) / (Real.sqrt 2 * u)))
      (𝓝[≠] 0) (𝓝 1) := by
    have hnum : Tendsto (fun u : ℝ => (1:ℝ) + u) (𝓝[≠] 0) (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ => (1:ℝ) + u) (𝓝 0) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_id
      simpa using h1.mono_left nhdsWithin_le_nhds
    have h2 := hnum.div tendsto_sin_sqrt2_div (by norm_num)
    simpa using h2
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, eventually_sin_sqrt2_ne_zero] with u hu hsin
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  have hsqrt : Real.sqrt 2 ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [sliceXi]
  field_simp
  ring

/-- A1-10.14b (ii) の梯子：ξ(0) = 0・ξ′(0) = c なら、純ゲージの
    帽子データ δr_cap(u) = ξ(u)·sin(√2u)/√2 は
    δr_cap(u)/u² → c。特に c = 0 なら δr_cap = o(u²)
    （滑らかさ込みの O(u³) は ξ′′ の仮定が要る別段）。 -/
theorem tendsto_gaugeDr_cap_div_sq {ξ : ℝ → ℝ} {c : ℝ}
    (hξ0 : ξ 0 = 0) (hξ : HasDerivAt ξ c 0) :
    Tendsto (fun u : ℝ => ξ u * Real.sin (Real.sqrt 2 * u)
        / Real.sqrt 2 / u ^ 2) (𝓝[≠] 0) (𝓝 c) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hξ
  have hlim : Tendsto (fun u : ℝ => (ξ u / u)
        * (Real.sin (Real.sqrt 2 * u) / (Real.sqrt 2 * u)))
      (𝓝[≠] 0) (𝓝 c) := by
    have h2 := hslope.mul tendsto_sin_sqrt2_div
    rw [mul_one] at h2
    refine Tendsto.congr' ?_ h2
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
      simp only [slope, vsub_eq_sub, smul_eq_mul, sub_zero, hξ0,
        sub_zero]
      field_simp
  refine Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin, eventually_sin_sqrt2_ne_zero] with u hu hsin
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  rw [div_mul_div_comm, div_div]
  congr 1
  ring

/-- A1-10.14b (ii)：ξ(0) = ξ′(0) = 0 なら δr_cap = o(u²)。 -/
theorem tendsto_gaugeDr_cap_div_sq_zero {ξ : ℝ → ℝ}
    (hξ0 : ξ 0 = 0) (hξ : HasDerivAt ξ 0 0) :
    Tendsto (fun u : ℝ => ξ u * Real.sin (Real.sqrt 2 * u)
        / Real.sqrt 2 / u ^ 2) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_gaugeDr_cap_div_sq hξ0 hξ

end SliceCorner

end CFT.WedgeLinear
