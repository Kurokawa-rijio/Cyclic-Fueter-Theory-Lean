/-
  IX.14 の段 1′：Euclid の AdS₂ の円板を一周できる曲線の外的曲率。

  * 計量 dρ² + sinh²ρ dθ²（半径 1、座標 x 0 = θ、x 1 = ρ、`dg`）。Christoffel 記号・共変加速度・内積は、計量を引数にとる
    一般の式（`gGam`・`gAccel`・`gIp`）で定義する。Poincaré 座標の `CFT.SchwBdy` の定義はその特別な場合（`poincare_same`）。
  * 法線 `dn` は、θ が増える向きに進むとき ρ が増える側（円板の外側）を向く。K = −g(n, ∇_u γ′)/g(γ′, γ′)（`Kd`）。
  * `Kd_circle`：半径 ρ の円で K = coth ρ。
  * sinh ρ = 1/(εe^σ)、q = √(1 + ε²e^{2σ})、w = √(1 − ε²σ′²/q²)、θ′ = e^σ w とおくと、
    長さの条件 g(γ′, γ′) = 1/ε²（`disk_length`）が成り立ち、
    K = wq + ε²(σ″/q − ε²e^{2σ}σ′²/q³)/w（`Kd_exact`、近似はない）、
    (K − 1)/ε² = (e^{2σ} − σ′²)/(wq + 1) + (σ″/q − ε²e^{2σ}σ′²/q³)/w（`Kd_sub_one`）。
  範囲：ε は一つに固定した式。ε → 0 の極限と、曲線が閉じる条件は次の段。半径 ℓ のとき K が 1/ℓ 倍になることは示していない。
-/
import CFT.Quantum.SchwarzianBoundaryCurve
import Mathlib.Analysis.SpecialFunctions.Arsinh

namespace CFT.SchwDisk

open Real Filter Topology CFT.SchwBdy

/-! ### 計量を引数にとる一般の式 -/

/-- Christoffel 記号。g は計量、gi は逆計量（定義） -/
noncomputable def gGam (g gi : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (a b c : Fin 2) : ℝ :=
  1 / 2 * ∑ e, gi x a e * (pd b (fun y => g y e c) x + pd c (fun y => g y e b) x - pd e (fun y => g y b c) x)

/-- 共変加速度（定義） -/
noncomputable def gAccel (g gi : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (γ : ℝ → Fin 2 → ℝ) (u : ℝ) (a : Fin 2) : ℝ :=
  deriv (fun t => vel γ t a) u + ∑ b, ∑ c, gGam g gi (γ u) a b c * vel γ u b * vel γ u c

/-- 内積（定義） -/
noncomputable def gIp (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) (v w : Fin 2 → ℝ) : ℝ := ∑ a, ∑ b, g x a b * v a * w b

/-- Poincaré 座標の定義は、この一般の式に計量 `met` を入れたもの -/
theorem poincare_same : Gam = gGam met inv ∧ accel = gAccel met inv ∧ ip = gIp met := ⟨rfl, rfl, rfl⟩

/-! ### 円板 -/

/-- 計量 dρ² + sinh²ρ dθ²（定義） -/
noncomputable def dg (x : Fin 2 → ℝ) (a b : Fin 2) : ℝ := if a = b then (if a = 0 then sinh (x 1) ^ 2 else 1) else 0

/-- 逆計量（定義） -/
noncomputable def dgi (x : Fin 2 → ℝ) (a b : Fin 2) : ℝ := if a = b then (if a = 0 then (sinh (x 1) ^ 2)⁻¹ else 1) else 0

theorem dg_inv {x : Fin 2 → ℝ} (hx : sinh (x 1) ≠ 0) (a c : Fin 2) : ∑ b, dg x a b * dgi x b c = if a = c then 1 else 0 := by
  have h2 : sinh (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  fin_cases a <;> fin_cases c <;> simp [dg, dgi, Fin.sum_univ_two, h2]

theorem pd_dg (x : Fin 2 → ℝ) (a b c : Fin 2) :
    pd c (fun y => dg y a b) x = if a = 0 ∧ b = 0 ∧ c = 1 then 2 * sinh (x 1) * cosh (x 1) else 0 := by
  have k : HasDerivAt (fun s : ℝ => sinh s ^ 2) (2 * sinh (x 1) * cosh (x 1)) (x 1) :=
    ((Real.hasDerivAt_sinh (x 1)).pow 2).congr_deriv (by push_cast; ring)
  unfold pd dg
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Function.update_apply]
  exact k.deriv.trans (by ring)

theorem gGam_table {x : Fin 2 → ℝ} (hx : sinh (x 1) ≠ 0) :
    gGam dg dgi x 0 0 0 = 0 ∧ gGam dg dgi x 0 0 1 = cosh (x 1) / sinh (x 1) ∧ gGam dg dgi x 0 1 0 = cosh (x 1) / sinh (x 1) ∧
    gGam dg dgi x 0 1 1 = 0 ∧ gGam dg dgi x 1 0 0 = -(sinh (x 1) * cosh (x 1)) ∧ gGam dg dgi x 1 0 1 = 0 ∧
    gGam dg dgi x 1 1 0 = 0 ∧ gGam dg dgi x 1 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold gGam
    simp only [pd_dg, dgi, Fin.sum_univ_two]
    simp
    try (field_simp; ring)

/-- 外側を向く単位法線（定義）。θ が増える向きに進むとき ρ が増える側 -/
noncomputable def dn (γ : ℝ → Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![-(vel γ u 1 / (sinh (γ u 1) * √(gIp dg (γ u) (vel γ u) (vel γ u)))), sinh (γ u 1) * vel γ u 0 / √(gIp dg (γ u) (vel γ u) (vel γ u))]

/-- 外的曲率（定義） -/
noncomputable def Kd (γ : ℝ → Fin 2 → ℝ) (u : ℝ) : ℝ :=
  -(gIp dg (γ u) (dn γ u) (gAccel dg dgi γ u)) / gIp dg (γ u) (vel γ u) (vel γ u)

theorem gIp_dg (x v w : Fin 2 → ℝ) : gIp dg x v w = sinh (x 1) ^ 2 * v 0 * w 0 + v 1 * w 1 := by
  simp [gIp, dg, Fin.sum_univ_two]

/-- 法線は速度に直交し、長さ 1 -/
theorem dn_spec {γ : ℝ → Fin 2 → ℝ} {u : ℝ} (hs : sinh (γ u 1) ≠ 0) (hv : 0 < gIp dg (γ u) (vel γ u) (vel γ u)) :
    gIp dg (γ u) (dn γ u) (vel γ u) = 0 ∧ gIp dg (γ u) (dn γ u) (dn γ u) = 1 := by
  have h1 : √(gIp dg (γ u) (vel γ u) (vel γ u)) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have h2 : √(gIp dg (γ u) (vel γ u) (vel γ u)) ^ 2 = sinh (γ u 1) ^ 2 * vel γ u 0 * vel γ u 0 + vel γ u 1 * vel γ u 1 := by
    rw [Real.sq_sqrt hv.le, gIp_dg]
  have n0 : dn γ u 0 = -(vel γ u 1 / (sinh (γ u 1) * √(gIp dg (γ u) (vel γ u) (vel γ u)))) := rfl
  have n1 : dn γ u 1 = sinh (γ u 1) * vel γ u 0 / √(gIp dg (γ u) (vel γ u) (vel γ u)) := rfl
  rw [gIp_dg, gIp_dg, n0, n1]
  generalize √(gIp dg (γ u) (vel γ u) (vel γ u)) = s at h1 h2 ⊢
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination (-(sinh (γ u 1)) ^ 2 * s ^ 2) * h2

/-- 外的曲率の式。v は速さ -/
theorem Kd_formula {θ ρ θ1 ρ1 : ℝ → ℝ} {θ2 ρ2 u v : ℝ} (hθ : ∀ᶠ t in 𝓝 u, HasDerivAt θ (θ1 t) t) (hθ1 : HasDerivAt θ1 θ2 u)
    (hρ : ∀ᶠ t in 𝓝 u, HasDerivAt ρ (ρ1 t) t) (hρ1 : HasDerivAt ρ1 ρ2 u) (hs : sinh (ρ u) ≠ 0) (hv : 0 < v)
    (hv2 : sinh (ρ u) ^ 2 * θ1 u ^ 2 + ρ1 u ^ 2 = v ^ 2) :
    gIp dg (curve θ ρ u) (vel (curve θ ρ) u) (vel (curve θ ρ) u) = v ^ 2 ∧
    Kd (curve θ ρ) u = (sinh (ρ u) * (ρ1 u * θ2 - θ1 u * ρ2) + 2 * cosh (ρ u) * ρ1 u ^ 2 * θ1 u
      + sinh (ρ u) ^ 2 * cosh (ρ u) * θ1 u ^ 3) / v ^ 3 := by
  have v0 : vel (curve θ ρ) u 0 = θ1 u := hθ.self_of_nhds.deriv
  have v1 : vel (curve θ ρ) u 1 = ρ1 u := hρ.self_of_nhds.deriv
  have a0 : deriv (fun t => vel (curve θ ρ) t 0) u = θ2 :=
    (Filter.EventuallyEq.deriv_eq (hθ.mono fun t h => h.deriv)).trans hθ1.deriv
  have a1 : deriv (fun t => vel (curve θ ρ) t 1) u = ρ2 :=
    (Filter.EventuallyEq.deriv_eq (hρ.mono fun t h => h.deriv)).trans hρ1.deriv
  have c1 : curve θ ρ u 1 = ρ u := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := gGam_table (x := curve θ ρ u) hs
  have A0 : gAccel dg dgi (curve θ ρ) u 0 = θ2 + 2 * (cosh (ρ u) / sinh (ρ u)) * ρ1 u * θ1 u := by
    unfold gAccel
    simp only [Fin.sum_univ_two, g1, g2, g3, g4, v0, v1, a0, c1]
    ring
  have A1 : gAccel dg dgi (curve θ ρ) u 1 = ρ2 - sinh (ρ u) * cosh (ρ u) * θ1 u ^ 2 := by
    unfold gAccel
    simp only [Fin.sum_univ_two, g5, g6, g7, g8, v0, v1, a1, c1]
    ring
  have M : gIp dg (curve θ ρ u) (vel (curve θ ρ) u) (vel (curve θ ρ) u) = v ^ 2 := by
    rw [gIp_dg, v0, v1, c1, ← hv2]
    ring
  refine ⟨M, ?_⟩
  have n0 : dn (curve θ ρ) u 0 = -(ρ1 u / (sinh (ρ u) * v)) := by
    show -(vel (curve θ ρ) u 1 / (sinh (curve θ ρ u 1) * √(gIp dg (curve θ ρ u) (vel (curve θ ρ) u) (vel (curve θ ρ) u)))) = _
    rw [M, Real.sqrt_sq hv.le, v1, c1]
  have n1 : dn (curve θ ρ) u 1 = sinh (ρ u) * θ1 u / v := by
    show sinh (curve θ ρ u 1) * vel (curve θ ρ) u 0 / √(gIp dg (curve θ ρ u) (vel (curve θ ρ) u) (vel (curve θ ρ) u)) = _
    rw [M, Real.sqrt_sq hv.le, v0, c1]
  unfold Kd
  rw [M, gIp_dg, n0, n1, A0, A1, c1]
  have hv' := hv.ne'
  field_simp
  ring

/-- 半径 ρ の円では K = coth ρ -/
theorem Kd_circle {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k) (u : ℝ) :
    Kd (curve (fun t => k * t) (fun _ => ρ)) u = cosh ρ / sinh ρ := by
  have hs : 0 < sinh ρ := Real.sinh_pos_iff.mpr hρ
  have h := (Kd_formula (θ := fun t => k * t) (ρ := fun _ => ρ) (θ1 := fun _ => k) (ρ1 := fun _ => 0) (θ2 := 0) (ρ2 := 0) (u := u)
    (v := sinh ρ * k) (Eventually.of_forall fun t => ((hasDerivAt_id t).const_mul k).congr_deriv (mul_one k)) (hasDerivAt_const u k)
    (Eventually.of_forall fun t => hasDerivAt_const t ρ) (hasDerivAt_const u 0) hs.ne' (mul_pos hs hk) (by ring)).2
  rw [h]
  have := hs.ne'
  have := hk.ne'
  field_simp
  ring

/-! ### 長さの条件をみたす曲線 -/

/-- √(1 + ε²e^{2σ})（定義） -/
noncomputable def qq (ε : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ := √(1 + ε ^ 2 * rexp (σ t) ^ 2)

/-- √(1 − ε²σ′²/q²)（定義） -/
noncomputable def ww (ε : ℝ) (σ σ1 : ℝ → ℝ) (t : ℝ) : ℝ := √(1 - ε ^ 2 * σ1 t ^ 2 * (qq ε σ t)⁻¹ ^ 2)

/-- sinh ρ = 1/(εe^σ) となる動径（定義） -/
noncomputable def rho (ε : ℝ) (σ : ℝ → ℝ) (t : ℝ) : ℝ := arsinh (ε⁻¹ * (rexp (σ t))⁻¹)

variable {σ σ1 σ2 θ : ℝ → ℝ} {ε : ℝ}

theorem qq_sq (ε : ℝ) (σ : ℝ → ℝ) (t : ℝ) : qq ε σ t ^ 2 = 1 + ε ^ 2 * rexp (σ t) ^ 2 := Real.sq_sqrt (by positivity)

theorem qq_pos (ε : ℝ) (σ : ℝ → ℝ) (t : ℝ) : 0 < qq ε σ t := Real.sqrt_pos.mpr (by positivity)

theorem one_le_qq (ε : ℝ) (σ : ℝ → ℝ) (t : ℝ) : 1 ≤ qq ε σ t := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε * rexp (σ t))])

theorem ww_arg {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) : ε ^ 2 * σ1 t ^ 2 * (qq ε σ t)⁻¹ ^ 2 < 1 := by
  have a : (qq ε σ t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_qq ε σ t)
  have b : 0 < (qq ε σ t)⁻¹ := inv_pos.mpr (qq_pos ε σ t)
  have c : (qq ε σ t)⁻¹ ^ 2 ≤ 1 := by nlinarith
  have d : 0 ≤ ε ^ 2 * σ1 t ^ 2 := by positivity
  nlinarith

theorem ww_pos {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) : 0 < ww ε σ σ1 t := Real.sqrt_pos.mpr (by linarith [ww_arg (σ := σ) h])

theorem ww_sq {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) : ww ε σ σ1 t ^ 2 = 1 - ε ^ 2 * σ1 t ^ 2 * (qq ε σ t)⁻¹ ^ 2 :=
  Real.sq_sqrt (by linarith [ww_arg (σ := σ) h])

theorem sinh_rho (ε : ℝ) (σ : ℝ → ℝ) (t : ℝ) : sinh (rho ε σ t) = ε⁻¹ * (rexp (σ t))⁻¹ := Real.sinh_arsinh _

theorem root_eq (hε : 0 < ε) (σ : ℝ → ℝ) (t : ℝ) : √(1 + (ε⁻¹ * (rexp (σ t))⁻¹) ^ 2) = qq ε σ t * ε⁻¹ * (rexp (σ t))⁻¹ := by
  have h : 1 + (ε⁻¹ * (rexp (σ t))⁻¹) ^ 2 = (qq ε σ t * ε⁻¹ * (rexp (σ t))⁻¹) ^ 2 := by
    have e1 := (Real.exp_pos (σ t)).ne'
    have e2 := hε.ne'
    have e3 : (qq ε σ t * ε⁻¹ * (rexp (σ t))⁻¹) ^ 2 = qq ε σ t ^ 2 * (ε⁻¹ * (rexp (σ t))⁻¹) ^ 2 := by ring
    rw [e3, qq_sq]
    field_simp
    ring
  rw [h, Real.sqrt_sq]
  have := qq_pos ε σ t
  positivity

theorem cosh_rho (hε : 0 < ε) (σ : ℝ → ℝ) (t : ℝ) : cosh (rho ε σ t) = qq ε σ t * ε⁻¹ * (rexp (σ t))⁻¹ := by
  unfold rho
  rw [Real.cosh_arsinh, root_eq hε]

theorem hasDerivAt_rho (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (t : ℝ) :
    HasDerivAt (rho ε σ) (-σ1 t * (qq ε σ t)⁻¹) t := by
  have e1 := (Real.exp_pos (σ t)).ne'
  have e2 := hε.ne'
  have e3 := (qq_pos ε σ t).ne'
  have h1 : HasDerivAt (fun s => ε⁻¹ * (rexp (σ s))⁻¹) (ε⁻¹ * (-(rexp (σ t) * σ1 t) / rexp (σ t) ^ 2)) t :=
    ((h0 t).exp.inv e1).const_mul ε⁻¹
  have h2 := (Real.hasDerivAt_arsinh (ε⁻¹ * (rexp (σ t))⁻¹)).comp t h1
  refine h2.congr_deriv ?_
  rw [root_eq hε]
  field_simp
  ring

theorem hasDerivAt_qqinv (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (t : ℝ) :
    HasDerivAt (fun s => (qq ε σ s)⁻¹) (-(ε ^ 2 * rexp (σ t) ^ 2 * σ1 t) * (qq ε σ t)⁻¹ ^ 3) t := by
  have e3 := (qq_pos ε σ t).ne'
  have h1 : HasDerivAt (fun s => 1 + ε ^ 2 * rexp (σ s) ^ 2) (ε ^ 2 * (2 * rexp (σ t) * (rexp (σ t) * σ1 t))) t :=
    ((((h0 t).exp.pow 2).const_mul (ε ^ 2)).const_add 1).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (qq ε σ) (ε ^ 2 * (2 * rexp (σ t) * (rexp (σ t) * σ1 t)) / (2 * qq ε σ t)) t := h1.sqrt (by positivity)
  refine (h2.inv e3).congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_ww (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) :
    HasDerivAt (ww ε σ σ1) (-ε ^ 2 * σ1 t * (σ2 t * (qq ε σ t)⁻¹ ^ 2 - ε ^ 2 * rexp (σ t) ^ 2 * σ1 t ^ 2 * (qq ε σ t)⁻¹ ^ 4)
      * (ww ε σ σ1 t)⁻¹) t := by
  have e3 := (qq_pos ε σ t).ne'
  have e4 := (ww_pos (σ := σ) h).ne'
  have k1 : HasDerivAt (fun s => ε ^ 2 * σ1 s ^ 2) (ε ^ 2 * (2 * σ1 t * σ2 t)) t :=
    (((h1 t).pow 2).const_mul (ε ^ 2)).congr_deriv (by push_cast; ring)
  have k2 := (k1.mul ((hasDerivAt_qqinv (ε := ε) h0 t).pow 2)).const_sub 1
  have k3 := k2.sqrt (sub_pos.mpr (ww_arg (σ := σ) h)).ne'
  refine k3.congr_deriv ?_
  show _ / (2 * ww ε σ σ1 t) = _
  rw [div_eq_iff (by positivity)]
  have k4 : (ww ε σ σ1 t)⁻¹ * ww ε σ σ1 t = 1 := inv_mul_cancel₀ e4
  push_cast
  linear_combination (2 * ε ^ 2 * σ1 t * (σ2 t * (qq ε σ t)⁻¹ ^ 2 - ε ^ 2 * rexp (σ t) ^ 2 * σ1 t ^ 2 * (qq ε σ t)⁻¹ ^ 4)) * k4

/-- 速さの代数 -/
theorem alg_speed {e ie E iE q iq w iw s1 : ℝ} (he : e * ie - 1 = 0) (hE : E * iE - 1 = 0) (hq : q * iq - 1 = 0) (hw : w * iw - 1 = 0)
    (hq2 : q ^ 2 - 1 - e ^ 2 * E ^ 2 = 0) (hw2 : w ^ 2 * q ^ 2 - q ^ 2 + e ^ 2 * s1 ^ 2 = 0) :
    (ie * iE) ^ 2 * (E * w) ^ 2 + (-s1 * iq) ^ 2 = ie ^ 2 := by
  linear_combination (-iq^4*iw*q^2*s1^2*w*(e*ie + 1)) * he + (ie^2*w^2*(E*iE + 1)) * hE + (-iw*w*(iq*q + 1)*(ie^2*iq^2*q^2*w^2 - ie^2*iq^2*q^2 + ie^2*w^2 - ie^2 + iq^2*s1^2)) * hq + (-ie^2*w^2 + ie^2 - iq^2*s1^2) * hw + (ie^2*iq^4*iw*w*(e^2*s1^2 + q^2*w^2 - q^2)) * hq2 + (ie^2*iq^4*iw*w*(E^2*e^2 + 1)) * hw2

/-- 外的曲率の代数 -/
theorem alg_K {e ie E iE q iq w iw s1 s2 : ℝ} (he : e * ie - 1 = 0) (hE : E * iE - 1 = 0) (hq : q * iq - 1 = 0) (hw : w * iw - 1 = 0)
    (hq2 : q ^ 2 - 1 - e ^ 2 * E ^ 2 = 0) (hw2 : w ^ 2 * q ^ 2 - q ^ 2 + e ^ 2 * s1 ^ 2 = 0) :
    (ie * iE * (-s1 * iq * (E * s1 * w + E * (-e ^ 2 * s1 * (s2 * iq ^ 2 - e ^ 2 * E ^ 2 * s1 ^ 2 * iq ^ 4) * iw))
        - E * w * (-s2 * iq + e ^ 2 * E ^ 2 * s1 ^ 2 * iq ^ 3))
      + 2 * (q * ie * iE) * (-s1 * iq) ^ 2 * (E * w) + (ie * iE) ^ 2 * (q * ie * iE) * (E * w) ^ 3) * e ^ 3
      = w * q + e ^ 2 * (s2 * iq - e ^ 2 * E ^ 2 * s1 ^ 2 * iq ^ 3) * iw := by
  linear_combination (-E^3*e^6*iE*iq^5*iw*s1^4 - E^3*e^4*iE*iq^3*s1^2*w + E^3*e^2*iE^3*ie^2*q*w^3 + E^3*e*iE^3*ie*q*w^3 + E^3*iE^3*q*w^3 + E^2*e^7*ie*iq^5*iw*s1^4 + E^2*e^6*iq^5*iw*s1^4 + E^2*e^5*ie*iq^5*iw*q^2*s1^2*w^2 - E^2*e^5*ie*iq^5*iw*q^2*s1^2 + E^2*e^4*iq^5*iw*q^2*s1^2*w^2 - E^2*e^4*iq^5*iw*q^2*s1^2 + E*e^4*iE*iq^3*iw*s1^2*s2 + 2*E*e^2*iE*iq^2*q*s1^2*w - E*e^2*iE*iq*s1^2*w + E*e^2*iE*iq*s2*w - e^5*ie*iq^5*iw*q^2*s1^2*s2 - e^4*iq^5*iw*q^2*s1^2*s2 - e^3*ie*iq^5*iw*q^4*s1^2*w^2 - e^3*ie*iq^5*iw*q^4*s2*w^2 + e^3*ie*iq^5*iw*q^4*s2 - e^2*iq^5*iw*q^4*s1^2*w^2 - e^2*iq^5*iw*q^4*s2*w^2 + e^2*iq^5*iw*q^4*s2 - e*ie*iq^5*iw*q^6*w^4 + e*ie*iq^5*iw*q^6*w^2 - iq^5*iw*q^6*w^4 + iq^5*iw*q^6*w^2) * he + (-E^2*e^6*iq^5*iw*s1^4 - E^2*e^4*iq^3*s1^2*w + E^2*iE^2*q*w^3 + E*iE*q*w^3 + e^4*iq^3*iw*s1^2*s2 + 2*e^2*iq^2*q*s1^2*w - e^2*iq*s1^2*w + e^2*iq*s2*w + q*w^3) * hE + (E^2*e^4*iq^4*iw*q*s1^2*w^2 - E^2*e^4*iq^4*iw*q*s1^2 + E^2*e^4*iq^3*iw*s1^2*w^2 - E^2*e^4*iq^3*iw*s1^2 - e^4*iq^4*iw*q*s1^2*s2 - e^4*iq^3*iw*s1^2*s2 - e^2*iq^4*iw*q^3*s1^2*w^2 - e^2*iq^4*iw*q^3*s2*w^2 + e^2*iq^4*iw*q^3*s2 - e^2*iq^3*iw*q^2*s1^2*w^2 - e^2*iq^3*iw*q^2*s2*w^2 + e^2*iq^3*iw*q^2*s2 - e^2*iq^2*iw*q*s1^2*w^2 - e^2*iq^2*iw*q*s2*w^2 + e^2*iq^2*iw*q*s2 - e^2*iq*iw*s1^2*w^2 - e^2*iq*iw*s2*w^2 + e^2*iq*iw*s2 + 2*e^2*iq*s1^2*w - iq^4*iw*q^5*w^4 + iq^4*iw*q^5*w^2 - iq^3*iw*q^4*w^4 + iq^3*iw*q^4*w^2 - iq^2*iw*q^3*w^4 + iq^2*iw*q^3*w^2 - iq*iw*q^2*w^4 + iq*iw*q^2*w^2 - iw*q*w^4 + iw*q*w^2) * hq + (-w*(-E^2*e^4*iq^3*s1^2 + e^2*iq*s1^2 + e^2*iq*s2 + q*w^2 - q)) * hw + (e^2*ie^2*iq^5*iw*(e^2*s1^2 + q^2*w^2 - q^2)*(E^2*e^2*w^2 + e^2*s2 + q^2*w^2 + w^2)) * hq2 + (-e^2*ie^2*iq^5*iw*(-E^4*e^4*w^2 + E^2*e^4*s1^2 - E^2*e^4*s2 - 2*E^2*e^2*w^2 - e^2*s2 - w^2)) * hw2

/-- 関係式の束 -/
theorem rels (hε : 0 < ε) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    ε * ε⁻¹ - 1 = 0 ∧ rexp (σ u) * (rexp (σ u))⁻¹ - 1 = 0 ∧ qq ε σ u * (qq ε σ u)⁻¹ - 1 = 0 ∧ ww ε σ σ1 u * (ww ε σ σ1 u)⁻¹ - 1 = 0 ∧
    qq ε σ u ^ 2 - 1 - ε ^ 2 * rexp (σ u) ^ 2 = 0 ∧ ww ε σ σ1 u ^ 2 * qq ε σ u ^ 2 - qq ε σ u ^ 2 + ε ^ 2 * σ1 u ^ 2 = 0 := by
  have hq := mul_inv_cancel₀ (qq_pos ε σ u).ne'
  refine ⟨sub_eq_zero.mpr (mul_inv_cancel₀ hε.ne'), sub_eq_zero.mpr (mul_inv_cancel₀ (Real.exp_pos _).ne'), sub_eq_zero.mpr hq,
    sub_eq_zero.mpr (mul_inv_cancel₀ (ww_pos (σ := σ) hu).ne'), ?_, ?_⟩
  · rw [qq_sq]
    ring
  · rw [ww_sq hu]
    linear_combination (-(ε ^ 2 * σ1 u ^ 2) * (qq ε σ u * (qq ε σ u)⁻¹ + 1)) * hq

theorem disk_speed (hε : 0 < ε) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    sinh (rho ε σ u) ^ 2 * (rexp (σ u) * ww ε σ σ1 u) ^ 2 + (-σ1 u * (qq ε σ u)⁻¹) ^ 2 = ε⁻¹ ^ 2 := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rels (σ := σ) hε hu
  rw [sinh_rho]
  exact alg_speed r1 r2 r3 r4 r5 r6

/-- 長さの条件 g(γ′, γ′) = 1/ε² と、外的曲率の厳密な式 -/
theorem disk_curve (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hθ : ∀ t, HasDerivAt θ (rexp (σ t) * ww ε σ σ1 t) t) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    gIp dg (curve θ (rho ε σ) u) (vel (curve θ (rho ε σ)) u) (vel (curve θ (rho ε σ)) u) = ε⁻¹ ^ 2 ∧
    Kd (curve θ (rho ε σ)) u = ww ε σ σ1 u * qq ε σ u
      + ε ^ 2 * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹ := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rels (σ := σ) hε hu
  have hθ1 : HasDerivAt (fun t => rexp (σ t) * ww ε σ σ1 t) (rexp (σ u) * σ1 u * ww ε σ σ1 u + rexp (σ u)
      * (-ε ^ 2 * σ1 u * (σ2 u * (qq ε σ u)⁻¹ ^ 2 - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 4) * (ww ε σ σ1 u)⁻¹)) u :=
    (h0 u).exp.mul (hasDerivAt_ww h0 h1 hu)
  have hρ1 : HasDerivAt (fun t => -σ1 t * (qq ε σ t)⁻¹) (-σ2 u * (qq ε σ u)⁻¹ + ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) u :=
    ((h1 u).neg.mul (hasDerivAt_qqinv h0 u)).congr_deriv (by ring)
  have hs : sinh (rho ε σ u) ≠ 0 := by
    rw [sinh_rho]
    have := Real.exp_pos (σ u)
    positivity
  obtain ⟨a, b⟩ := Kd_formula (Eventually.of_forall hθ) hθ1 (Eventually.of_forall (hasDerivAt_rho hε h0)) hρ1 hs (inv_pos.mpr hε)
    (disk_speed (σ := σ) hε hu)
  refine ⟨a, ?_⟩
  have d : ∀ x : ℝ, x / ε⁻¹ ^ 3 = x * ε ^ 3 := fun x => by rw [inv_pow, div_inv_eq_mul]
  rw [b, sinh_rho, cosh_rho hε, d]
  exact alg_K r1 r2 r3 r4 r5 r6

/-- (K − 1)/ε² にあたる式（定義） -/
noncomputable def kd (ε : ℝ) (σ σ1 σ2 : ℝ → ℝ) (u : ℝ) : ℝ :=
  (rexp (σ u) ^ 2 - σ1 u ^ 2) / (ww ε σ σ1 u * qq ε σ u + 1)
    + (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹

/-- (K − 1)/ε² の厳密な式 -/
theorem Kd_sub_one (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hθ : ∀ t, HasDerivAt θ (rexp (σ t) * ww ε σ σ1 t) t) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    (Kd (curve θ (rho ε σ)) u - 1) / ε ^ 2 = kd ε σ σ1 σ2 u := by
  obtain ⟨-, -, -, -, r5, r6⟩ := rels (σ := σ) hε hu
  have hp : ww ε σ σ1 u * qq ε σ u + 1 ≠ 0 := by
    have := mul_pos (ww_pos (σ := σ) hu) (qq_pos ε σ u)
    positivity
  have key : ww ε σ σ1 u * qq ε σ u - 1 = ε ^ 2 * ((rexp (σ u) ^ 2 - σ1 u ^ 2) / (ww ε σ σ1 u * qq ε σ u + 1)) := by
    rw [← mul_div_assoc, eq_div_iff hp]
    linear_combination r6 + r5
  rw [(disk_curve hε h0 h1 hθ hu).2, div_eq_iff (pow_ne_zero 2 hε.ne')]
  unfold kd
  linear_combination key

end CFT.SchwDisk
