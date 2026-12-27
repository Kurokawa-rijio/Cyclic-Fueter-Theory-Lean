/-
  IX.14 の段 3：円板の上の JT の作用と S₀ + C∫Sch。

  * `scalR_disk`：計量 dρ² + sinh²ρ dθ² のスカラー曲率は −2（Christoffel 記号の微分から計算。sinh ρ ≠ 0 の点）。
  * `dilaton_eq`：φ = φ_h cosh ρ は dilaton の方程式 ∇_a∇_bφ − g_ab□φ + g_abφ = 0 をみたす（sinh ρ ≠ 0 の点）。
  * `turning`：境界の曲線で K ds = θ′cosh ρ du − d(arcsin y)、y = −εσ′/q。
  * `gauss_bonnet`：閉じた曲線で ∫R + 2∮K ds = 4π。ε によらず厳密に成り立つ。
  * `mI`：作用の符号を変えたもの −I = (1/16πG₂)[φ₀(∫R + 2∮K ds) + ∫φ(R + 2) + 2∮φ_b(K − 1)ds]（定義）。
  * `mI_exact`：−I = φ₀/(4G₂) + (1/8πG₂)∮φ_b(K − 1)ds。中の φ によらない（R = −2 だから）。
  * `schwarzian_from_disk`：円周の取り直し θ に対し、−I → φ₀/(4G₂) + C∫₀^β Sch(tan(θ/2)) du、C = φ_r/(8πG₂)。
  * `disk_saddle`・`circle_action`：θ = 2πu/β では C∫Sch = 2π²C/β。円 sinh ρ_b = β/(2πε) で −I → φ₀/(4G₂) + 2π²C/β
    （停留点であることは示していない）。
  * `phi_h_limit`：円の境界で φ_h cosh ρ_b = φ_r/ε とすると φ_h → 2πφ_r/β。
  範囲：内側の積分 `bulk` は、角度を境界の時刻 u で表した極座標の二重積分として定義した。内側の面積分になるのは、θ′ > 0、ρ > 0 で
  ちょうど一周する曲線のとき（`schwarzian_from_disk` の曲線はこれをみたす）。面積要素は sinh ρ dρ dθ。原点 ρ = 0 は座標の外で、
  θ の周期が 2π なので滑らかな点になる（このことは型の外）。
  `mI` の中の φ と境界の値 φ_b は独立な引数。計量を R = −2 に固定したので、中の φ は作用に効かない。dilaton の方程式の解
  φ_h cosh ρ は、同心の円の境界でなら φ_r/ε に合わせられる（`phi_h_limit`）。一般の θ は、dilaton の方程式を課さない経路である。
  K − 1 の「−1」は発散を消すために足す項で、曲率の計算からは出ない。半径は ℓ = 1。1 ループの寄与は含まない。
-/
import CFT.Quantum.SchwarzianReparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace CFT.SchwDisk

open Real Filter Topology CFT.SchwBdy CFT.SchwClassical MeasureTheory

variable {σ σ1 σ2 θ : ℝ → ℝ}

/-! ### スカラー曲率と dilaton の方程式 -/

/-- スカラー曲率 g^{bd}(∂_aΓ^a_{bd} − ∂_dΓ^a_{ba} + Γ^a_{ae}Γ^e_{bd} − Γ^a_{de}Γ^e_{ba})（定義） -/
noncomputable def scalR (g gi : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ b, ∑ d, gi x b d * ∑ a, (pd a (fun y => gGam g gi y a b d) x - pd d (fun y => gGam g gi y a b a) x
    + ∑ e, (gGam g gi x a a e * gGam g gi x e b d - gGam g gi x a d e * gGam g gi x e b a))

/-- 円板の Christoffel 記号を ρ の関数として書いたもの（定義） -/
noncomputable def gf (a b c : Fin 2) (r : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 ∧ c = 1 ∨ a = 0 ∧ b = 1 ∧ c = 0 then cosh r / sinh r else if a = 1 ∧ b = 0 ∧ c = 0 then -(sinh r * cosh r) else 0

theorem gGam_gf {y : Fin 2 → ℝ} (hy : sinh (y 1) ≠ 0) (a b c : Fin 2) : gGam dg dgi y a b c = gf a b c (y 1) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := gGam_table hy
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [gf, g1, g2, g3, g4, g5, g6, g7, g8]

theorem pd_one {F : (Fin 2 → ℝ) → ℝ} {f : ℝ → ℝ} (h : ∀ y : Fin 2 → ℝ, sinh (y 1) ≠ 0 → F y = f (y 1)) {x : Fin 2 → ℝ}
    (hx : sinh (x 1) ≠ 0) : pd 1 F x = deriv f (x 1) := by
  unfold pd
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Real.continuous_sinh.continuousAt.eventually_ne hx] with s hs
  have e : Function.update x 1 s 1 = s := by simp
  have := h (Function.update x 1 s) (by rwa [e])
  rwa [e] at this

theorem pd_zero {F : (Fin 2 → ℝ) → ℝ} {f : ℝ → ℝ} (h : ∀ y : Fin 2 → ℝ, sinh (y 1) ≠ 0 → F y = f (y 1)) {x : Fin 2 → ℝ}
    (hx : sinh (x 1) ≠ 0) : pd 0 F x = 0 := by
  unfold pd
  have e : (fun s => F (Function.update x 0 s)) = fun _ => f (x 1) := funext fun s => by
    have e1 : Function.update x 0 s 1 = x 1 := by simp [Function.update_apply]
    have := h (Function.update x 0 s) (by rwa [e1])
    rwa [e1] at this
  rw [e]
  exact deriv_const _ _

theorem deriv_coth {r : ℝ} (hr : sinh r ≠ 0) : deriv (fun s => cosh s / sinh s) r = -1 / sinh r ^ 2 := by
  have h := ((Real.hasDerivAt_cosh r).div (Real.hasDerivAt_sinh r) hr).deriv
  refine h.trans ?_
  congr 1
  linear_combination -Real.cosh_sq r

theorem deriv_sc (r : ℝ) : deriv (fun s => -(sinh s * cosh s)) r = -(cosh r ^ 2 + sinh r ^ 2) := by
  have h := ((Real.hasDerivAt_sinh r).mul (Real.hasDerivAt_cosh r)).neg.deriv
  refine h.trans ?_
  ring

/-- 円板のスカラー曲率は −2 -/
theorem scalR_disk {x : Fin 2 → ℝ} (hx : sinh (x 1) ≠ 0) : scalR dg dgi x = -2 := by
  have P1 : ∀ a b c, pd 1 (fun y => gGam dg dgi y a b c) x = deriv (gf a b c) (x 1) := fun a b c => pd_one (fun y hy => gGam_gf hy a b c) hx
  have P0 : ∀ a b c, pd 0 (fun y => gGam dg dgi y a b c) x = 0 := fun a b c => pd_zero (fun y hy => gGam_gf hy a b c) hx
  have d000 : deriv (gf 0 0 0) (x 1) = 0 := by
    have : gf 0 0 0 = fun _ => 0 := by funext r; simp [gf]
    rw [this, deriv_const]
  have d001 : deriv (gf 0 0 1) (x 1) = -1 / sinh (x 1) ^ 2 := by
    have : gf 0 0 1 = fun s => cosh s / sinh s := by funext r; simp [gf]
    rw [this, deriv_coth hx]
  have d010 : deriv (gf 0 1 0) (x 1) = -1 / sinh (x 1) ^ 2 := by
    have : gf 0 1 0 = fun s => cosh s / sinh s := by funext r; simp [gf]
    rw [this, deriv_coth hx]
  have d011 : deriv (gf 0 1 1) (x 1) = 0 := by
    have : gf 0 1 1 = fun _ => 0 := by funext r; simp [gf]
    rw [this, deriv_const]
  have d100 : deriv (gf 1 0 0) (x 1) = -(cosh (x 1) ^ 2 + sinh (x 1) ^ 2) := by
    have : gf 1 0 0 = fun s => -(sinh s * cosh s) := by funext r; simp [gf]
    rw [this, deriv_sc]
  have d101 : deriv (gf 1 0 1) (x 1) = 0 := by
    have : gf 1 0 1 = fun _ => 0 := by funext r; simp [gf]
    rw [this, deriv_const]
  have d110 : deriv (gf 1 1 0) (x 1) = 0 := by
    have : gf 1 1 0 = fun _ => 0 := by funext r; simp [gf]
    rw [this, deriv_const]
  have d111 : deriv (gf 1 1 1) (x 1) = 0 := by
    have : gf 1 1 1 = fun _ => 0 := by funext r; simp [gf]
    rw [this, deriv_const]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := gGam_table hx
  have i0 : dgi x 0 0 = (sinh (x 1) ^ 2)⁻¹ := by simp [dgi]
  have i1 : dgi x 1 1 = 1 := by simp [dgi]
  have i2 : dgi x 0 1 = 0 := by simp [dgi]
  have i3 : dgi x 1 0 = 0 := by simp [dgi]
  unfold scalR
  simp only [Fin.sum_univ_two, P1, P0, d000, d001, d010, d011, d100, d101, d110, d111, g1, g2, g3, g4, g5, g6, g7, g8, i0, i1, i2, i3]
  have cs := Real.cosh_sq (x 1)
  generalize cosh (x 1) = C at cs ⊢
  generalize sinh (x 1) = S at hx cs ⊢
  field_simp
  linear_combination (-S ^ 7) * cs

/-- 共変の 2 階微分 ∇_a∇_bφ（定義） -/
noncomputable def hess (g gi : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (a b : Fin 2) : ℝ :=
  pd a (fun y => pd b φ y) x - ∑ c, gGam g gi x c a b * pd c φ x

/-- □φ（定義） -/
noncomputable def box (g gi : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ := ∑ a, ∑ b, gi x a b * hess g gi φ x a b

/-- φ = φ_h cosh ρ は dilaton の方程式をみたす -/
theorem dilaton_eq (φh : ℝ) {x : Fin 2 → ℝ} (hx : sinh (x 1) ≠ 0) (a b : Fin 2) :
    hess dg dgi (fun y => φh * cosh (y 1)) x a b - dg x a b * box dg dgi (fun y => φh * cosh (y 1)) x + dg x a b * (φh * cosh (x 1)) = 0 := by
  have p1 : ∀ y : Fin 2 → ℝ, sinh (y 1) ≠ 0 → pd 1 (fun y : Fin 2 → ℝ => φh * cosh (y 1)) y = φh * sinh (y 1) := fun y hy =>
    (pd_one (f := fun r => φh * cosh r) (fun _ _ => rfl) hy).trans ((Real.hasDerivAt_cosh (y 1)).const_mul φh).deriv
  have p0 : ∀ y : Fin 2 → ℝ, sinh (y 1) ≠ 0 → pd 0 (fun y : Fin 2 → ℝ => φh * cosh (y 1)) y = 0 := fun y hy =>
    pd_zero (f := fun r => φh * cosh r) (fun _ _ => rfl) hy
  have q11 : pd 1 (fun y => pd 1 (fun y : Fin 2 → ℝ => φh * cosh (y 1)) y) x = φh * cosh (x 1) :=
    (pd_one (f := fun r => φh * sinh r) p1 hx).trans ((Real.hasDerivAt_sinh (x 1)).const_mul φh).deriv
  have q01 : pd 0 (fun y => pd 1 (fun y : Fin 2 → ℝ => φh * cosh (y 1)) y) x = 0 := pd_zero (f := fun r => φh * sinh r) p1 hx
  have q10 : pd 1 (fun y => pd 0 (fun y : Fin 2 → ℝ => φh * cosh (y 1)) y) x = 0 :=
    (pd_one (f := fun _ => 0) p0 hx).trans (deriv_const _ _)
  have q00 : pd 0 (fun y => pd 0 (fun y : Fin 2 → ℝ => φh * cosh (y 1)) y) x = 0 := pd_zero (f := fun _ => 0) p0 hx
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := gGam_table hx
  have i0 : dgi x 0 0 = (sinh (x 1) ^ 2)⁻¹ := by simp [dgi]
  have i1 : dgi x 1 1 = 1 := by simp [dgi]
  have i2 : dgi x 0 1 = 0 := by simp [dgi]
  have i3 : dgi x 1 0 = 0 := by simp [dgi]
  have h00 : hess dg dgi (fun y => φh * cosh (y 1)) x 0 0 = sinh (x 1) * cosh (x 1) * (φh * sinh (x 1)) := by
    unfold hess
    rw [Fin.sum_univ_two, q00, g1, g5, p1 x hx, p0 x hx]
    ring
  have h01 : hess dg dgi (fun y => φh * cosh (y 1)) x 0 1 = 0 := by
    unfold hess
    rw [Fin.sum_univ_two, q01, g2, g6, p1 x hx, p0 x hx]
    ring
  have h10 : hess dg dgi (fun y => φh * cosh (y 1)) x 1 0 = 0 := by
    unfold hess
    rw [Fin.sum_univ_two, q10, g3, g7, p1 x hx, p0 x hx]
    ring
  have h11 : hess dg dgi (fun y => φh * cosh (y 1)) x 1 1 = φh * cosh (x 1) := by
    unfold hess
    rw [Fin.sum_univ_two, q11, g4, g8, p1 x hx, p0 x hx]
    ring
  have hb : box dg dgi (fun y => φh * cosh (y 1)) x = 2 * (φh * cosh (x 1)) := by
    unfold box
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, i0, i1, i2, i3]
    field_simp
    ring
  have e00 : dg x 0 0 = sinh (x 1) ^ 2 := by simp [dg]
  have e01 : dg x 0 1 = 0 := by simp [dg]
  have e10 : dg x 1 0 = 0 := by simp [dg]
  have e11 : dg x 1 1 = 1 := by simp [dg]
  have A : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases A a with rfl | rfl <;> rcases A b with rfl | rfl
  · rw [h00, hb, e00]; ring
  · rw [h01, hb, e01]; ring
  · rw [h10, hb, e10]; ring
  · rw [h11, hb, e11]; ring

/-! ### 作用 -/

/-- 曲線の内側での F の積分：∮ dθ ∫₀^{ρ(θ)} F sinh r dr（定義） -/
noncomputable def bulk (F : (Fin 2 → ℝ) → ℝ) (β : ℝ) (γ : ℝ → Fin 2 → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..β, vel γ u 0 * ∫ r in (0 : ℝ)..γ u 1, F ![γ u 0, r] * sinh r

/-- 境界の線素での積分 ∮ f ds（定義） -/
noncomputable def bdry (f : ℝ → ℝ) (β : ℝ) (γ : ℝ → Fin 2 → ℝ) : ℝ := ∫ u in (0 : ℝ)..β, f u * √(gIp dg (γ u) (vel γ u) (vel γ u))

/-- 作用の符号を変えたもの −I（定義） -/
noncomputable def mI (G2 φ0 φb : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (β : ℝ) (γ : ℝ → Fin 2 → ℝ) : ℝ :=
  1 / (16 * π * G2) * (φ0 * (bulk (scalR dg dgi) β γ + 2 * bdry (Kd γ) β γ) + bulk (fun x => φ x * (scalR dg dgi x + 2)) β γ
    + 2 * bdry (fun u => φb * (Kd γ u - 1)) β γ)

theorem inner_R (t ρ : ℝ) : ∫ r in (0 : ℝ)..ρ, scalR dg dgi ![t, r] * sinh r = -2 * (cosh ρ - 1) := by
  have e : ∀ r : ℝ, scalR dg dgi ![t, r] * sinh r = -2 * sinh r := fun r => by
    by_cases h : sinh r = 0
    · rw [h, mul_zero, mul_zero]
    · rw [scalR_disk (x := ![t, r]) h]
  have i : ∫ r in (0 : ℝ)..ρ, sinh r = cosh ρ - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => Real.hasDerivAt_cosh r) (Real.continuous_sinh.intervalIntegrable _ _), Real.cosh_zero]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, i]

theorem inner_phi (φ : (Fin 2 → ℝ) → ℝ) (t ρ : ℝ) : ∫ r in (0 : ℝ)..ρ, φ ![t, r] * (scalR dg dgi ![t, r] + 2) * sinh r = 0 := by
  have e : ∀ r : ℝ, φ ![t, r] * (scalR dg dgi ![t, r] + 2) * sinh r = 0 := fun r => by
    by_cases h : sinh r = 0
    · rw [h, mul_zero]
    · rw [scalR_disk (x := ![t, r]) h]
      ring
  simp only [e, intervalIntegral.integral_zero]

/-- K ds = θ′cosh ρ du − d(arcsin y)、y = −εσ′/q -/
theorem turning {ε : ℝ} (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hθ : ∀ t, HasDerivAt θ (rexp (σ t) * ww ε σ σ1 t) t) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    HasDerivAt (fun t => arcsin (-ε * σ1 t * (qq ε σ t)⁻¹))
      (-ε * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹) u ∧
    Kd (curve θ (rho ε σ)) u * √(gIp dg (curve θ (rho ε σ) u) (vel (curve θ (rho ε σ)) u) (vel (curve θ (rho ε σ)) u))
      = rexp (σ u) * ww ε σ σ1 u * cosh (rho ε σ u)
        - -ε * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹ := by
  have hy : (-ε * σ1 u * (qq ε σ u)⁻¹) ^ 2 < 1 := by
    have := ww_arg (σ := σ) hu
    calc (-ε * σ1 u * (qq ε σ u)⁻¹) ^ 2 = ε ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 2 := by ring
      _ < 1 := this
  constructor
  · have d : HasDerivAt (fun t => -ε * σ1 t * (qq ε σ t)⁻¹)
        (-ε * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3)) u :=
      (((h1 u).const_mul (-ε)).mul (hasDerivAt_qqinv (ε := ε) h0 u)).congr_deriv (by ring)
    have n1 : -ε * σ1 u * (qq ε σ u)⁻¹ ≠ -1 := fun h => by rw [h] at hy; norm_num at hy
    have n2 : -ε * σ1 u * (qq ε σ u)⁻¹ ≠ 1 := fun h => by rw [h] at hy; norm_num at hy
    refine ((Real.hasDerivAt_arcsin n1 n2).comp u d).congr_deriv ?_
    have e : √(1 - (-ε * σ1 u * (qq ε σ u)⁻¹) ^ 2) = ww ε σ σ1 u := by
      unfold ww
      congr 1
      ring
    rw [e, one_div]
    ring
  · obtain ⟨a, b⟩ := disk_curve hε h0 h1 hθ hu
    rw [a, Real.sqrt_sq (inv_pos.mpr hε).le, b, cosh_rho hε]
    have e1 : rexp (σ u) * (rexp (σ u))⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    have e2 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    linear_combination (-(ww ε σ σ1 u * qq ε σ u * ε⁻¹)) * e1
      + (ε * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹) * e2

/-- Gauss–Bonnet：閉じた曲線で ∫R + 2∮K ds = 4π -/
theorem gauss_bonnet {ε β : ℝ} (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) (h2 : Continuous σ2)
    (hp : ∀ u, σ (u + β) = σ u) (hp1 : ∀ u, σ1 (u + β) = σ1 u) (hθ : ∀ t, HasDerivAt θ (rexp (σ t) * ww ε σ σ1 t) t)
    (hs : ∀ t, ε ^ 2 * σ1 t ^ 2 < 1) (hw : θ β = θ 0 + 2 * π) :
    bulk (scalR dg dgi) β (curve θ (rho ε σ)) + 2 * bdry (Kd (curve θ (rho ε σ))) β (curve θ (rho ε σ)) = 4 * π := by
  have c0 : Continuous σ := continuous_iff_continuousAt.mpr fun t => (h0 t).continuousAt
  have c1 : Continuous σ1 := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  have cE : Continuous fun u => rexp (σ u) := Real.continuous_exp.comp c0
  have cw : Continuous fun u => ww ε σ σ1 u := by simpa only [add_zero] using cont_ww_u c0 c1 ε 0
  have cq : Continuous fun u => (qq ε σ u)⁻¹ := by
    refine Continuous.inv₀ ?_ fun u => (qq_pos _ _ _).ne'
    unfold qq
    fun_prop
  have cwi : Continuous fun u => (ww ε σ σ1 u)⁻¹ := cw.inv₀ fun u => (ww_pos (σ := σ) (hs u)).ne'
  have cρ : Continuous fun u => cosh (rho ε σ u) :=
    Real.continuous_cosh.comp (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_rho hε h0 t).continuousAt)
  have ct : Continuous fun u => rexp (σ u) * ww ε σ σ1 u := cE.mul cw
  have cD : Continuous fun u => -ε * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹ :=
    (continuous_const.mul ((h2.mul cq).sub (((continuous_const.mul (cE.pow 2)).mul (c1.pow 2)).mul (cq.pow 3)))).mul cwi
  have iD : ∫ u in (0 : ℝ)..β, -ε * (σ2 u * (qq ε σ u)⁻¹ - ε ^ 2 * rexp (σ u) ^ 2 * σ1 u ^ 2 * (qq ε σ u)⁻¹ ^ 3) * (ww ε σ σ1 u)⁻¹ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (turning hε h0 h1 hθ (hs t)).1) (cD.intervalIntegrable _ _)]
    have a := hp 0
    have b := hp1 0
    rw [zero_add] at a b
    unfold qq
    rw [a, b, sub_self]
  have iθ : ∫ u in (0 : ℝ)..β, rexp (σ u) * ww ε σ σ1 u = 2 * π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hθ t) (ct.intervalIntegrable _ _), hw]
    ring
  have B : bdry (Kd (curve θ (rho ε σ))) β (curve θ (rho ε σ)) = ∫ u in (0 : ℝ)..β, rexp (σ u) * ww ε σ σ1 u * cosh (rho ε σ u) := by
    unfold bdry
    rw [intervalIntegral.integral_congr fun u _ => (turning hε h0 h1 hθ (hs u)).2]
    rw [intervalIntegral.integral_sub ((ct.mul cρ).intervalIntegrable _ _) (cD.intervalIntegrable _ _), iD, sub_zero]
  have A : bulk (scalR dg dgi) β (curve θ (rho ε σ))
      = ∫ u in (0 : ℝ)..β, (2 * (rexp (σ u) * ww ε σ σ1 u) - 2 * (rexp (σ u) * ww ε σ σ1 u * cosh (rho ε σ u))) := by
    unfold bulk
    refine intervalIntegral.integral_congr fun u _ => ?_
    have v0 : vel (curve θ (rho ε σ)) u 0 = rexp (σ u) * ww ε σ σ1 u := (hθ u).deriv
    beta_reduce
    rw [v0, inner_R]
    show rexp (σ u) * ww ε σ σ1 u * (-2 * (cosh (rho ε σ u) - 1)) = _
    ring
  rw [A, B, intervalIntegral.integral_sub ((continuous_const.mul ct).intervalIntegrable _ _) ((continuous_const.mul (ct.mul cρ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, iθ]
  ring

/-- −I = φ₀/(4G₂) + (1/8πG₂)∮φ_b(K − 1)ds。円板の中の φ によらない -/
theorem mI_exact {G2 φ0 φb β : ℝ} (hG : G2 ≠ 0) (φ : (Fin 2 → ℝ) → ℝ) {γ : ℝ → Fin 2 → ℝ}
    (hgb : bulk (scalR dg dgi) β γ + 2 * bdry (Kd γ) β γ = 4 * π) :
    mI G2 φ0 φb φ β γ = φ0 / (4 * G2) + 1 / (8 * π * G2) * bdry (fun u => φb * (Kd γ u - 1)) β γ := by
  have z : bulk (fun x => φ x * (scalR dg dgi x + 2)) β γ = 0 := by
    unfold bulk
    simp only [inner_phi, mul_zero, intervalIntegral.integral_zero]
  unfold mI
  rw [hgb, z]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- 円周の取り直し θ から、JT の作用の極限として S₀ + C∫Sch(tan(θ/2)) が出る。C = φ_r/(8πG₂)、S₀ = φ₀/(4G₂) -/
theorem schwarzian_from_disk {β G2 : ℝ} (hβ : 0 < β) (hG : G2 ≠ 0) (φ0 φr : ℝ) (h0 : ∀ t, HasDerivAt σ (σ1 t) t)
    (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) (h2 : Continuous σ2) (hθ : ∀ t, HasDerivAt θ (rexp (σ t)) t) (hw : ∀ u, θ (u + β) = θ u + 2 * π) :
    ∃ γ : ℝ → ℝ → Fin 2 → ℝ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ u, γ ε (u + β) 0 = γ ε u 0 + 2 * π ∧ γ ε (u + β) 1 = γ ε u 1) ∧
        (∀ u, 0 < vel (γ ε) u 0) ∧ (∀ u, 0 < γ ε u 1) ∧ (∀ u, √(gIp dg (γ ε u) (vel (γ ε) u) (vel (γ ε) u)) = 1 / ε) ∧
        bdry (fun _ => 1) β (γ ε) = β / ε ∧
        bulk (scalR dg dgi) β (γ ε) + 2 * bdry (Kd (γ ε)) β (γ ε) = 4 * π) ∧
      (∀ u, Tendsto (fun ε => γ ε u 0) (𝓝[>] 0) (𝓝 (θ u))) ∧
      ∀ φ : (Fin 2 → ℝ) → ℝ, Tendsto (fun ε => mI G2 φ0 (φr / ε) φ β (γ ε)) (𝓝[>] 0)
        (𝓝 (φ0 / (4 * G2) + φr / (8 * π * G2) * ∫ u in (0 : ℝ)..β, sch (fun t => tan (θ t / 2)) u)) := by
  obtain ⟨p0, p1⟩ := periodic_of_winding h0 hθ hw
  obtain ⟨c, TT, -, hT, ev, lim, act⟩ := closed_family hβ h0 h1 h2 hθ hw
  have gb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), bulk (scalR dg dgi) β (curve (TT ε) (rho ε fun s => σ s + c ε))
      + 2 * bdry (Kd (curve (TT ε) (rho ε fun s => σ s + c ε))) β (curve (TT ε) (rho ε fun s => σ s + c ε)) = 4 * π := by
    filter_upwards [ev, self_mem_nhdsWithin] with ε he hε
    refine gauss_bonnet (σ := fun s => σ s + c ε) hε (fun t => (h0 t).add_const (c ε)) h1 h2 (fun u => ?_) p1 (hT ε) he.1 ?_
    · show σ (u + β) + c ε = σ u + c ε
      rw [p0]
    · have := (he.2.2.1 0).2
      rwa [zero_add] at this
  refine ⟨fun ε => curve (TT ε) (rho ε fun s => σ s + c ε), ?_, lim, fun φ => ?_⟩
  · filter_upwards [ev, gb, self_mem_nhdsWithin] with ε he hg hε
    refine ⟨fun u => ⟨(he.2.2.1 u).2, (he.2.2.1 u).1⟩, fun u => ?_, fun u => ?_, he.2.2.2.1, ?_, hg⟩
    · have v0 : vel (curve (TT ε) (rho ε fun s => σ s + c ε)) u 0 = rexp (σ u + c ε) * ww ε (fun s => σ s + c ε) σ1 u := (hT ε u).deriv
      rw [v0]
      exact he.2.1 u
    · have hε0 : (0 : ℝ) < ε := hε
      exact Real.arsinh_pos_iff.mpr (mul_pos (inv_pos.mpr hε0) (inv_pos.mpr (Real.exp_pos _)))
    · unfold bdry
      simp only [one_mul]
      exact he.2.2.2.2
  · have a := ((act φr).const_mul (1 / (8 * π * G2))).const_add (φ0 / (4 * G2))
    have e : φ0 / (4 * G2) + 1 / (8 * π * G2) * (φr * ∫ u in (0 : ℝ)..β, sch (fun t => tan (θ t / 2)) u)
        = φ0 / (4 * G2) + φr / (8 * π * G2) * ∫ u in (0 : ℝ)..β, sch (fun t => tan (θ t / 2)) u := by ring
    rw [e] at a
    refine a.congr' ?_
    filter_upwards [gb] with ε hg
    exact (mI_exact hG φ hg).symm

/-- θ = 2πu/β での値：C∫₀^β Sch(tan(πu/β)) du = 2π²C/β -/
theorem disk_saddle (C : ℝ) {β : ℝ} (hβ : 0 < β) :
    C * ∫ u in (0 : ℝ)..β, sch (fun t => tan (2 * π / β * t / 2)) u = 2 * π ^ 2 * C / β := by
  have a := (example_circle hβ).1
  have h := integral_sg_eq_sch (σ1 := fun _ => 0) (σ2 := fun _ => 0) β (fun t => hasDerivAt_const t (Real.log (2 * π / β)))
    (fun t => hasDerivAt_const t (0 : ℝ)) a
  rw [← h]
  exact (saddle_value C hβ).2

/-- 円 θ = 2πu/β、sinh ρ_b = β/(2πε)：閉じていて、速さは 1/ε。作用の極限は −I → φ₀/(4G₂) + 2π²C/β、C = φ_r/(8πG₂) -/
theorem circle_action {β G2 : ℝ} (hβ : 0 < β) (hG : G2 ≠ 0) (φ0 φr : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ u, √(gIp dg (curve (fun t => 2 * π / β * t) (fun _ => arsinh (β / (2 * π * ε))) u)
        (vel (curve (fun t => 2 * π / β * t) (fun _ => arsinh (β / (2 * π * ε)))) u)
        (vel (curve (fun t => 2 * π / β * t) (fun _ => arsinh (β / (2 * π * ε)))) u)) = 1 / ε) ∧
      ∀ φ : (Fin 2 → ℝ) → ℝ, Tendsto (fun ε => mI G2 φ0 (φr / ε) φ β (curve (fun t => 2 * π / β * t) (fun _ => arsinh (β / (2 * π * ε)))))
        (𝓝[>] 0) (𝓝 (φ0 / (4 * G2) + 2 * π ^ 2 * (φr / (8 * π * G2)) / β)) := by
  have h : 0 < 2 * π / β := div_pos (mul_pos two_pos Real.pi_pos) hβ
  obtain ⟨a, b⟩ := example_circle hβ
  have w1 : ∀ ε t, ww ε (fun _ => Real.log (2 * π / β)) (fun _ => 0) t = 1 := fun ε t => by simp [ww]
  have hr : ∀ ε, rho ε (fun _ => Real.log (2 * π / β)) = fun _ => arsinh (β / (2 * π * ε)) := fun ε => by
    funext t
    unfold rho
    rw [Real.exp_log h]
    congr 1
    rw [inv_div, ← div_eq_inv_mul, div_div]
  have hT : ∀ ε t : ℝ, HasDerivAt (fun u => 2 * π / β * u) (rexp ((fun _ : ℝ => Real.log (2 * π / β)) t) * ww ε (fun _ => Real.log (2 * π / β)) (fun _ => 0) t) t :=
    fun ε t => by rw [w1, mul_one]; exact a t
  have z0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => Real.log (2 * π / β)) ((fun _ : ℝ => (0 : ℝ)) t) t := fun t => hasDerivAt_const t _
  have z1 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) t) t := fun t => hasDerivAt_const t _
  have hs : ∀ ε t : ℝ, ε ^ 2 * (fun _ : ℝ => (0 : ℝ)) t ^ 2 < 1 := fun ε t => by norm_num
  refine ⟨fun ε hε u => ?_, fun φ => ?_⟩
  · have := (disk_curve (u := u) hε z0 z1 (hT ε) (hs ε u)).1
    rw [hr] at this
    rw [this, Real.sqrt_sq (inv_pos.mpr hε).le, one_div]
  · have hT' : ∀ ε t : ℝ, HasDerivAt ((fun (_ : ℝ) (u : ℝ) => 2 * π / β * u) ε)
        (rexp ((fun _ : ℝ => Real.log (2 * π / β)) t + (fun _ : ℝ => (0 : ℝ)) ε) * ww ε (fun s => (fun _ : ℝ => Real.log (2 * π / β)) s + (fun _ : ℝ => (0 : ℝ)) ε) (fun _ => 0) t) t :=
      fun ε t => by simpa only [add_zero] using hT ε t
    have act := disk_action_limit (σ := fun _ => Real.log (2 * π / β)) (σ1 := fun _ => 0) (σ2 := fun _ => 0) (M := 0) φr β z0 z1 continuous_const
      (fun u => by simp) (c := fun _ => 0) tendsto_const_nhds (fun _ u => 2 * π / β * u) hT'
    simp only [add_zero, hr] at act
    rw [(saddle_value φr hβ).2] at act
    have r := (act.const_mul (1 / (8 * π * G2))).const_add (φ0 / (4 * G2))
    have e : φ0 / (4 * G2) + 1 / (8 * π * G2) * (2 * π ^ 2 * φr / β) = φ0 / (4 * G2) + 2 * π ^ 2 * (φr / (8 * π * G2)) / β := by ring
    rw [e] at r
    refine r.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have gb := gauss_bonnet (β := β) hε z0 z1 continuous_const (fun _ => rfl) (fun _ => rfl) (hT ε) (hs ε) (by have := b 0; simpa using this)
    rw [hr] at gb
    exact (mI_exact hG φ gb).symm

/-- 円の境界 sinh ρ_b = β/(2πε) で φ_h cosh ρ_b = φ_r/ε とすると、φ_h → 2πφ_r/β -/
theorem phi_h_limit (φr : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ε => φr / ε / cosh (arsinh (β / (2 * π * ε)))) (𝓝[>] 0) (𝓝 (2 * π * φr / β)) := by
  have p := Real.pi_pos
  have c : ContinuousAt (fun ε : ℝ => 2 * π * φr / √((2 * π * ε) ^ 2 + β ^ 2)) 0 := by
    refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
    rw [mul_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hβ.le]
    exact hβ.ne'
  have t := c.tendsto
  rw [mul_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hβ.le] at t
  refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  have q : 0 < 2 * π * ε := by positivity
  have e : √(1 + (β / (2 * π * ε)) ^ 2) = √((2 * π * ε) ^ 2 + β ^ 2) / (2 * π * ε) := by
    rw [← Real.sqrt_sq q.le, ← Real.sqrt_div (by positivity), Real.sqrt_sq q.le]
    congr 1
    field_simp
  have r : 0 < √((2 * π * ε) ^ 2 + β ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.cosh_arsinh, e]
  have r' := r.ne'
  have e' := hε0.ne'
  field_simp
  ring

end CFT.SchwDisk
