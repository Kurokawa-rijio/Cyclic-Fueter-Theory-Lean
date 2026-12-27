/-
  IX.14 の段 1：AdS₂ の境界の近くの曲線の外的曲率と Schwarz 微分。

  * Euclid の AdS₂（半径 1、Poincaré 座標 (T, Z)）の計量 (dT² + dZ²)/Z²（`met`）から、Christoffel 記号（`Gam`）、
    曲線の共変加速度（`accel`）、Z が減る側を向いた単位法線（`normal`）、外的曲率 K = −g(n, ∇_u γ′)/g(γ′, γ′)（`Kext`）を定義する。
  * `Kext_formula`：K = (T′(T′² + Z′²) + Z(T′Z″ − Z′T″))/(T′² + Z′²)^{3/2}。
  * `Kext_exact`：Z = εe^σ、T′ = e^σ√(1 − ε²σ′²) なら、長さの条件 g(γ′, γ′) = 1/ε²（`length_condition`）が成り立ち、
    K = √(1 − ε²σ′²) + ε²σ″/√(1 − ε²σ′²)。近似はない。
  * `curve_form`：逆に、Z > 0、T1 > 0 で (T1² + Z′²)/Z² = 1/ε² なら、T1 と Z はこの形になる（T1 は T′ にあたる関数で、T1 については代数的な主張）。
  * `Kext_limit`：σ を固定して ε → 0 とすると (K − 1)/ε² → σ″ − σ′²/2。f′ = e^σ の Schwarz 微分に等しい（`sch_exp`）。
  * `boundary_action_limit`：∫₀^β φ_r (K − 1)/ε² du → φ_r ∫₀^β Sch(f) du。
  範囲：T が実数値で T′ > 0 の、開いた曲線の片だけ。σ は実数値の 2 階微分できる関数で、ε によらない（T が ε による）。
  円板を一周する閉じた曲線、とくに f = tan(πu/β) は、この設定には入らない（f′ が途中で発散する）。円板を一周する場合は
  `SchwarzianDiskCurve` の座標 (θ, ρ) と `SchwarzianDiskLimit` で扱う。T が f に近づくことはここでは述べていない（K は T の平行移動によらない）。
  φ_r(K − 1)/ε² は、境界の値 φ_b = φ_r/ε と線素 du/ε の積。バルクの項、位相の項、作用全体の係数は含まない。半径は ℓ = 1。
  `normal` は進む向きの右側の法線。
-/
import CFT.Quantum.SchwarzianClassical
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace CFT.SchwBdy

open Real Filter Topology CFT.SchwClassical

/-! ### 計量と Christoffel 記号 -/

/-- 計量 (dT² + dZ²)/Z²。座標は x 0 = T、x 1 = Z（定義） -/
noncomputable def met (x : Fin 2 → ℝ) (a b : Fin 2) : ℝ := if a = b then ((x 1) ^ 2)⁻¹ else 0

/-- 逆計量（定義） -/
noncomputable def inv (x : Fin 2 → ℝ) (a b : Fin 2) : ℝ := if a = b then (x 1) ^ 2 else 0

/-- 逆計量は計量の逆行列 -/
theorem met_inv {x : Fin 2 → ℝ} (hx : x 1 ≠ 0) (a c : Fin 2) : ∑ b, met x a b * inv x b c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [met, inv, Fin.sum_univ_two, hx]

/-- 座標 c についての偏微分（定義） -/
noncomputable def pd (c : Fin 2) (F : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun s => F (Function.update x c s)) (x c)

/-- Christoffel 記号 Γ^a_{bc}（定義） -/
noncomputable def Gam (x : Fin 2 → ℝ) (a b c : Fin 2) : ℝ :=
  1 / 2 * ∑ e, inv x a e * (pd b (fun y => met y e c) x + pd c (fun y => met y e b) x - pd e (fun y => met y b c) x)

theorem pd_met {x : Fin 2 → ℝ} (hx : x 1 ≠ 0) (a b c : Fin 2) :
    pd c (fun y => met y a b) x = if a = b ∧ c = 1 then -2 / (x 1) ^ 3 else 0 := by
  unfold pd met
  by_cases hab : a = b
  · have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl
    · simp [hab, Function.update_apply]
    · have h : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 / (x 1) ^ 3) (x 1) := by
        have h1 := (hasDerivAt_pow 2 (x 1)).inv (pow_ne_zero 2 hx)
        refine h1.congr_deriv ?_
        field_simp
        ring
      simp only [hab, if_true, Function.update_apply, true_and]
      exact h.deriv
  · simp [hab]

/-- Christoffel 記号の表 -/
theorem Gam_table {x : Fin 2 → ℝ} (hx : x 1 ≠ 0) :
    Gam x 0 0 0 = 0 ∧ Gam x 0 0 1 = -1 / x 1 ∧ Gam x 0 1 0 = -1 / x 1 ∧ Gam x 0 1 1 = 0 ∧
    Gam x 1 0 0 = 1 / x 1 ∧ Gam x 1 0 1 = 0 ∧ Gam x 1 1 0 = 0 ∧ Gam x 1 1 1 = -1 / x 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold Gam
    simp only [pd_met hx, inv, Fin.sum_univ_two]
    simp
    try (field_simp; ring)

/-! ### 曲線の外的曲率 -/

/-- 曲線 u ↦ (T, Z)（定義） -/
def curve (T Z : ℝ → ℝ) (u : ℝ) : Fin 2 → ℝ := ![T u, Z u]

/-- 速度の成分（定義） -/
noncomputable def vel (γ : ℝ → Fin 2 → ℝ) (u : ℝ) (a : Fin 2) : ℝ := deriv (fun t => γ t a) u

/-- 共変加速度 ∇_u γ′（定義） -/
noncomputable def accel (γ : ℝ → Fin 2 → ℝ) (u : ℝ) (a : Fin 2) : ℝ :=
  deriv (fun t => vel γ t a) u + ∑ b, ∑ c, Gam (γ u) a b c * vel γ u b * vel γ u c

/-- 二つのベクトルの内積（定義） -/
noncomputable def ip (x : Fin 2 → ℝ) (v w : Fin 2 → ℝ) : ℝ := ∑ a, ∑ b, met x a b * v a * w b

/-- 法線（定義）：T′ > 0 のとき Z が減る側（AdS₂ の境界の側）を向く -/
noncomputable def normal (γ : ℝ → Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![γ u 1 * vel γ u 1 / √(vel γ u 0 ^ 2 + vel γ u 1 ^ 2), -(γ u 1 * vel γ u 0 / √(vel γ u 0 ^ 2 + vel γ u 1 ^ 2))]

/-- 外的曲率 K = −g(n, ∇_u γ′)/g(γ′, γ′)（定義） -/
noncomputable def Kext (γ : ℝ → Fin 2 → ℝ) (u : ℝ) : ℝ :=
  -(ip (γ u) (normal γ u) (accel γ u)) / ip (γ u) (vel γ u) (vel γ u)

/-- 法線は速度に直交し、長さ 1 -/
theorem normal_spec {γ : ℝ → Fin 2 → ℝ} {u : ℝ} (hz : γ u 1 ≠ 0) (hv : 0 < vel γ u 0 ^ 2 + vel γ u 1 ^ 2) :
    ip (γ u) (normal γ u) (vel γ u) = 0 ∧ ip (γ u) (normal γ u) (normal γ u) = 1 := by
  have hs : √(vel γ u 0 ^ 2 + vel γ u 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hs2 : √(vel γ u 0 ^ 2 + vel γ u 1 ^ 2) ^ 2 = vel γ u 0 ^ 2 + vel γ u 1 ^ 2 := Real.sq_sqrt hv.le
  unfold ip normal
  simp only [Fin.sum_univ_two, met]
  generalize √(vel γ u 0 ^ 2 + vel γ u 1 ^ 2) = s at hs hs2 ⊢
  constructor
  · simp
    field_simp
    ring
  · simp
    field_simp
    linear_combination (-(γ u 1) ^ 2) * hs2

/-- 外的曲率の式 -/
theorem Kext_formula {T Z T1 Z1 : ℝ → ℝ} {T2 Z2 u : ℝ} (hT : ∀ᶠ t in 𝓝 u, HasDerivAt T (T1 t) t) (hT1 : HasDerivAt T1 T2 u)
    (hZ : ∀ᶠ t in 𝓝 u, HasDerivAt Z (Z1 t) t) (hZ1 : HasDerivAt Z1 Z2 u) (hz : Z u ≠ 0) (hv : 0 < T1 u ^ 2 + Z1 u ^ 2) :
    Kext (curve T Z) u = (T1 u * (T1 u ^ 2 + Z1 u ^ 2) + Z u * (T1 u * Z2 - Z1 u * T2)) / √(T1 u ^ 2 + Z1 u ^ 2) ^ 3 := by
  have v0 : vel (curve T Z) u 0 = T1 u := hT.self_of_nhds.deriv
  have v1 : vel (curve T Z) u 1 = Z1 u := hZ.self_of_nhds.deriv
  have a0 : deriv (fun t => vel (curve T Z) t 0) u = T2 :=
    (Filter.EventuallyEq.deriv_eq (hT.mono fun t h => h.deriv)).trans hT1.deriv
  have a1 : deriv (fun t => vel (curve T Z) t 1) u = Z2 :=
    (Filter.EventuallyEq.deriv_eq (hZ.mono fun t h => h.deriv)).trans hZ1.deriv
  have c1 : curve T Z u 1 = Z u := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := Gam_table (x := curve T Z u) hz
  have A0 : accel (curve T Z) u 0 = T2 - 2 * T1 u * Z1 u / Z u := by
    unfold accel
    simp only [Fin.sum_univ_two, g1, g2, g3, g4, v0, v1, a0, c1]
    field_simp
    ring
  have A1 : accel (curve T Z) u 1 = Z2 + (T1 u ^ 2 - Z1 u ^ 2) / Z u := by
    unfold accel
    simp only [Fin.sum_univ_two, g5, g6, g7, g8, v0, v1, a1, c1]
    field_simp
    ring
  have hs : √(T1 u ^ 2 + Z1 u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hs2 : √(T1 u ^ 2 + Z1 u ^ 2) ^ 2 = T1 u ^ 2 + Z1 u ^ 2 := Real.sq_sqrt hv.le
  have N : ip (curve T Z u) (normal (curve T Z) u) (accel (curve T Z) u)
      = (Z1 u * (T2 - 2 * T1 u * Z1 u / Z u) - T1 u * (Z2 + (T1 u ^ 2 - Z1 u ^ 2) / Z u)) / (Z u * √(T1 u ^ 2 + Z1 u ^ 2)) := by
    have n0 : normal (curve T Z) u 0 = Z u * Z1 u / √(T1 u ^ 2 + Z1 u ^ 2) := by
      show curve T Z u 1 * vel (curve T Z) u 1 / √(vel (curve T Z) u 0 ^ 2 + vel (curve T Z) u 1 ^ 2) = _
      rw [v0, v1, c1]
    have n1 : normal (curve T Z) u 1 = -(Z u * T1 u / √(T1 u ^ 2 + Z1 u ^ 2)) := by
      show -(curve T Z u 1 * vel (curve T Z) u 0 / √(vel (curve T Z) u 0 ^ 2 + vel (curve T Z) u 1 ^ 2)) = _
      rw [v0, v1, c1]
    have m0 : met (curve T Z u) 0 0 = (Z u ^ 2)⁻¹ := if_pos rfl
    have m1 : met (curve T Z u) 1 1 = (Z u ^ 2)⁻¹ := if_pos rfl
    have m2 : met (curve T Z u) 0 1 = 0 := if_neg (by decide)
    have m3 : met (curve T Z u) 1 0 = 0 := if_neg (by decide)
    unfold ip
    simp only [Fin.sum_univ_two, n0, n1, A0, A1, m0, m1, m2, m3]
    generalize √(T1 u ^ 2 + Z1 u ^ 2) = s at hs ⊢
    field_simp
    ring
  have M : ip (curve T Z u) (vel (curve T Z) u) (vel (curve T Z) u) = √(T1 u ^ 2 + Z1 u ^ 2) ^ 2 / Z u ^ 2 := by
    have m0 : met (curve T Z u) 0 0 = (Z u ^ 2)⁻¹ := if_pos rfl
    have m1 : met (curve T Z u) 1 1 = (Z u ^ 2)⁻¹ := if_pos rfl
    have m2 : met (curve T Z u) 0 1 = 0 := if_neg (by decide)
    have m3 : met (curve T Z u) 1 0 = 0 := if_neg (by decide)
    unfold ip
    simp only [Fin.sum_univ_two, v0, v1, m0, m1, m2, m3, hs2]
    field_simp
    ring
  unfold Kext
  rw [N, M]
  generalize √(T1 u ^ 2 + Z1 u ^ 2) = s at hs ⊢
  field_simp
  ring

/-! ### 長さの条件をみたす曲線 -/

/-- √(1 − ε²σ′²)（定義） -/
noncomputable def cc (ε : ℝ) (σ1 : ℝ → ℝ) (t : ℝ) : ℝ := √(1 - ε ^ 2 * σ1 t ^ 2)

variable {σ σ1 σ2 T : ℝ → ℝ} {ε : ℝ}

theorem cc_pos {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) : 0 < cc ε σ1 t := Real.sqrt_pos.mpr (by linarith)

theorem cc_sq {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) : cc ε σ1 t ^ 2 = 1 - ε ^ 2 * σ1 t ^ 2 := Real.sq_sqrt (by linarith)

/-- Euclid の長さの 2 乗 T′² + Z′² = e^{2σ} -/
theorem euclid_speed {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) :
    (rexp (σ t) * cc ε σ1 t) ^ 2 + (ε * rexp (σ t) * σ1 t) ^ 2 = rexp (σ t) ^ 2 := by
  linear_combination rexp (σ t) ^ 2 * cc_sq h

theorem hasDerivAt_Z (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (t : ℝ) :
    HasDerivAt (fun s => ε * rexp (σ s)) (ε * rexp (σ t) * σ1 t) t :=
  ((h0 t).exp.const_mul ε).congr_deriv (by ring)

/-- 長さの条件 g(γ′, γ′) = 1/ε² -/
theorem length_condition (hε : ε ≠ 0) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (hT : ∀ t, HasDerivAt T (rexp (σ t) * cc ε σ1 t) t)
    {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    ip (curve T (fun s => ε * rexp (σ s)) u) (vel (curve T (fun s => ε * rexp (σ s))) u) (vel (curve T (fun s => ε * rexp (σ s))) u)
      = 1 / ε ^ 2 := by
  have v0 : vel (curve T (fun s => ε * rexp (σ s))) u 0 = rexp (σ u) * cc ε σ1 u := (hT u).deriv
  have v1 : vel (curve T (fun s => ε * rexp (σ s))) u 1 = ε * rexp (σ u) * σ1 u := (hasDerivAt_Z h0 u).deriv
  have m0 : met (curve T (fun s => ε * rexp (σ s)) u) 0 0 = ((ε * rexp (σ u)) ^ 2)⁻¹ := if_pos rfl
  have m1 : met (curve T (fun s => ε * rexp (σ s)) u) 1 1 = ((ε * rexp (σ u)) ^ 2)⁻¹ := if_pos rfl
  have m2 : met (curve T (fun s => ε * rexp (σ s)) u) 0 1 = 0 := if_neg (by decide)
  have m3 : met (curve T (fun s => ε * rexp (σ s)) u) 1 0 = 0 := if_neg (by decide)
  have e := euclid_speed (σ := σ) hu
  have he : rexp (σ u) ≠ 0 := (Real.exp_pos _).ne'
  unfold ip
  simp only [Fin.sum_univ_two, v0, v1, m0, m1, m2, m3]
  have : ((ε * rexp (σ u)) ^ 2)⁻¹ * ((rexp (σ u) * cc ε σ1 u) ^ 2 + (ε * rexp (σ u) * σ1 u) ^ 2) = 1 / ε ^ 2 := by
    rw [e]
    field_simp
    ring
  rw [← this]
  ring

theorem hasDerivAt_cc (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t) {t : ℝ} (h : ε ^ 2 * σ1 t ^ 2 < 1) :
    HasDerivAt (cc ε σ1) (-(ε ^ 2 * σ1 t * σ2 t) / cc ε σ1 t) t := by
  have h2 : HasDerivAt (fun s => 1 - ε ^ 2 * σ1 s ^ 2) (-(ε ^ 2 * (2 * σ1 t * σ2 t))) t := by
    have := (((h1 t).pow 2).const_mul (ε ^ 2)).const_sub 1
    refine this.congr_deriv ?_
    push_cast
    ring
  have h3 := h2.sqrt (sub_pos.mpr h).ne'
  refine h3.congr_deriv ?_
  show -(ε ^ 2 * (2 * σ1 t * σ2 t)) / (2 * cc ε σ1 t) = _
  have := (cc_pos h).ne'
  field_simp
  ring

/-- 外的曲率の厳密な式 -/
theorem Kext_exact (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hT : ∀ t, HasDerivAt T (rexp (σ t) * cc ε σ1 t) t) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    Kext (curve T (fun s => ε * rexp (σ s))) u = cc ε σ1 u + ε ^ 2 * σ2 u / cc ε σ1 u := by
  have hE : 0 < rexp (σ u) := Real.exp_pos _
  have hc := cc_pos hu
  have e := euclid_speed (σ := σ) hu
  have hT1 : HasDerivAt (fun t => rexp (σ t) * cc ε σ1 t)
      (rexp (σ u) * σ1 u * cc ε σ1 u + rexp (σ u) * (-(ε ^ 2 * σ1 u * σ2 u) / cc ε σ1 u)) u :=
    (h0 u).exp.mul (hasDerivAt_cc h1 hu)
  have hZ1 : HasDerivAt (fun t => ε * rexp (σ t) * σ1 t) (ε * rexp (σ u) * σ1 u * σ1 u + ε * rexp (σ u) * σ2 u) u :=
    (hasDerivAt_Z h0 u).mul (h1 u)
  rw [Kext_formula (T1 := fun t => rexp (σ t) * cc ε σ1 t) (Z1 := fun t => ε * rexp (σ t) * σ1 t)
    (Eventually.of_forall hT) hT1 (Eventually.of_forall (hasDerivAt_Z h0)) hZ1 (mul_pos hε hE).ne' (by rw [e]; positivity)]
  beta_reduce
  rw [e, Real.sqrt_sq hE.le]
  have hcs := cc_sq hu
  generalize cc ε σ1 u = c at hc hcs ⊢
  have hE' := hE.ne'
  have hc' := hc.ne'
  field_simp
  linear_combination (rexp (σ u) ^ 3 * ε ^ 2 * σ2 u * c) * hcs

/-- 逆：Z > 0、T1 > 0 で (T1² + Z′²)/Z² = 1/ε² なら、σ = log(Z/ε) として上の形になる（T1 は T′ にあたる関数） -/
theorem curve_form (hε : 0 < ε) {Z Z1 T1 : ℝ → ℝ} (hZ : ∀ t, HasDerivAt Z (Z1 t) t) (hpos : ∀ t, 0 < Z t) (hT1 : ∀ t, 0 < T1 t)
    (hl : ∀ t, (T1 t ^ 2 + Z1 t ^ 2) / Z t ^ 2 = 1 / ε ^ 2) (t : ℝ) :
    Z t = ε * rexp (Real.log (Z t / ε)) ∧ HasDerivAt (fun s => Real.log (Z s / ε)) (Z1 t / Z t) t ∧
    ε ^ 2 * (Z1 t / Z t) ^ 2 < 1 ∧ T1 t = rexp (Real.log (Z t / ε)) * cc ε (fun s => Z1 s / Z s) t := by
  have hz := hpos t
  have hz' := hz.ne'
  have hε' := hε.ne'
  have e1 : rexp (Real.log (Z t / ε)) = Z t / ε := Real.exp_log (div_pos hz hε)
  have key : T1 t ^ 2 = (Z t / ε) ^ 2 * (1 - ε ^ 2 * (Z1 t / Z t) ^ 2) := by
    have := hl t
    field_simp at this ⊢
    linear_combination (Z t ^ 2) * this
  have hlt : ε ^ 2 * (Z1 t / Z t) ^ 2 < 1 := by
    have h1 : 0 < (Z t / ε) ^ 2 * (1 - ε ^ 2 * (Z1 t / Z t) ^ 2) := key ▸ pow_pos (hT1 t) 2
    have h2 := (pos_iff_pos_of_mul_pos h1).mp (by positivity)
    linarith
  refine ⟨by rw [e1]; field_simp, ?_, hlt, ?_⟩
  · refine (((hZ t).div_const ε).log (div_pos hz hε).ne').congr_deriv ?_
    field_simp
  · rw [e1]
    have h3 : √(T1 t ^ 2) = √((Z t / ε) ^ 2 * (1 - ε ^ 2 * (Z1 t / Z t) ^ 2)) := by rw [key]
    rw [Real.sqrt_sq (hT1 t).le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hz hε).le] at h3
    exact h3

/-! ### ε → 0 の極限 -/

/-- (K − 1)/ε² にあたる式（定義） -/
noncomputable def kk (ε : ℝ) (σ1 σ2 : ℝ → ℝ) (u : ℝ) : ℝ := σ2 u / cc ε σ1 u - σ1 u ^ 2 / (1 + cc ε σ1 u)

/-- (K − 1)/ε² の厳密な式 -/
theorem Kext_sub_one (hε : 0 < ε) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hT : ∀ t, HasDerivAt T (rexp (σ t) * cc ε σ1 t) t) {u : ℝ} (hu : ε ^ 2 * σ1 u ^ 2 < 1) :
    (Kext (curve T (fun s => ε * rexp (σ s))) u - 1) / ε ^ 2 = kk ε σ1 σ2 u := by
  rw [Kext_exact hε h0 h1 hT hu]
  unfold kk
  have hc := cc_pos hu
  have hcs := cc_sq hu
  generalize cc ε σ1 u = c at hc hcs ⊢
  have a1 := hc.ne'
  have a2 : 1 + c ≠ 0 := by positivity
  have a3 := hε.ne'
  field_simp
  linear_combination (c ^ 2) * hcs

theorem cc_tendsto (σ1 : ℝ → ℝ) (u : ℝ) : Tendsto (fun ε => cc ε σ1 u) (𝓝 0) (𝓝 1) := by
  have h : Continuous fun ε : ℝ => cc ε σ1 u := by
    unfold cc
    fun_prop
  have := h.tendsto 0
  have e : cc 0 σ1 u = 1 := by simp [cc]
  rwa [e] at this

theorem kk_tendsto (σ1 σ2 : ℝ → ℝ) (u : ℝ) : Tendsto (fun ε => kk ε σ1 σ2 u) (𝓝 0) (𝓝 (σ2 u - σ1 u ^ 2 / 2)) := by
  have h := cc_tendsto σ1 u
  have a := (tendsto_const_nhds (x := σ2 u)).div h one_ne_zero
  have b := (tendsto_const_nhds (x := σ1 u ^ 2)).div ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
  have := a.sub b
  have e : σ2 u / 1 - σ1 u ^ 2 / (1 + 1) = σ2 u - σ1 u ^ 2 / 2 := by norm_num
  rw [e] at this
  exact this

theorem small_eventually (σ1 : ℝ → ℝ) (u : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * σ1 u ^ 2 < 1 := by
  have h : Continuous fun ε : ℝ => ε ^ 2 * σ1 u ^ 2 := by fun_prop
  have h2 := h.tendsto 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
  exact (h2.eventually (gt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds

/-- (K − 1)/ε² → Sch(f)、f′ = e^σ -/
theorem Kext_limit {f : ℝ → ℝ} (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (hf : ∀ t, HasDerivAt f (rexp (σ t)) t) (TT : ℝ → ℝ → ℝ) (hT : ∀ ε t, HasDerivAt (TT ε) (rexp (σ t) * cc ε σ1 t) t) (u : ℝ) :
    Tendsto (fun ε => (Kext (curve (TT ε) (fun s => ε * rexp (σ s))) u - 1) / ε ^ 2) (𝓝[>] 0) (𝓝 (sch f u)) := by
  rw [sch_exp hf h0 h1 u]
  refine ((kk_tendsto σ1 σ2 u).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [small_eventually σ1 u, self_mem_nhdsWithin] with ε hu hε
  exact (Kext_sub_one hε h0 h1 (hT ε) hu).symm

/-- 境界の作用の極限：∫₀^β φ_r (K − 1)/ε² du → φ_r ∫₀^β Sch(f) du -/
theorem boundary_action_limit {f : ℝ → ℝ} (φr β : ℝ) (h0 : ∀ t, HasDerivAt σ (σ1 t) t) (h1 : ∀ t, HasDerivAt σ1 (σ2 t) t)
    (h2 : Continuous σ2) (hf : ∀ t, HasDerivAt f (rexp (σ t)) t) (TT : ℝ → ℝ → ℝ)
    (hT : ∀ ε t, HasDerivAt (TT ε) (rexp (σ t) * cc ε σ1 t) t) :
    Tendsto (fun ε => ∫ u in (0 : ℝ)..β, φr * ((Kext (curve (TT ε) (fun s => ε * rexp (σ s))) u - 1) / ε ^ 2)) (𝓝[>] 0)
      (𝓝 (φr * ∫ u in (0 : ℝ)..β, sch f u)) := by
  have c1 : Continuous σ1 := continuous_iff_continuousAt.mpr fun t => (h1 t).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn c1.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 Set.left_mem_uIcc)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 * M ^ 2 < 3 / 4 := by
    have h : Continuous fun ε : ℝ => ε ^ 2 * M ^ 2 := by fun_prop
    have h2 := h.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h2
    exact (h2.eventually (gt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have pt : ∀ ε, ε ^ 2 * M ^ 2 < 3 / 4 → ∀ u ∈ Set.uIcc (0 : ℝ) β, ε ^ 2 * σ1 u ^ 2 < 3 / 4 := fun ε h u hu => by
    have a := hM u hu
    rw [Real.norm_eq_abs] at a
    have b : σ1 u ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
    nlinarith [sq_nonneg ε]
  rw [← intervalIntegral.integral_const_mul]
  have main : Tendsto (fun ε => ∫ u in (0 : ℝ)..β, φr * kk ε σ1 σ2 u) (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..β, φr * sch f u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => |φr| * (2 * |σ2 u| + σ1 u ^ 2)) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      have cm : Measurable fun u => cc ε σ1 u := by
        unfold cc
        exact (measurable_const.sub (measurable_const.mul (c1.measurable.pow_const 2))).sqrt
      exact (measurable_const.mul ((h2.measurable.div cm).sub ((c1.measurable.pow_const 2).div (measurable_const.add cm)))).aestronglyMeasurable
    · filter_upwards [small] with ε hε
      filter_upwards with u hu
      have h34 := pt ε hε u (Set.uIoc_subset_uIcc hu)
      have hc : 1 / 2 ≤ cc ε σ1 u := by
        unfold cc
        exact Real.le_sqrt_of_sq_le (by linarith)
      have hcp : 0 < cc ε σ1 u := by linarith
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold kk
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
        nlinarith [abs_nonneg (σ2 u)]
      · rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg (σ1 u)]
    · exact (continuous_const.mul ((continuous_const.mul h2.abs).add (c1.pow 2))).intervalIntegrable _ _
    · filter_upwards with u _
      rw [sch_exp hf h0 h1 u]
      exact ((kk_tendsto σ1 σ2 u).mono_left nhdsWithin_le_nhds).const_mul φr
  refine main.congr' ?_
  filter_upwards [small, self_mem_nhdsWithin] with ε hs hε
  refine intervalIntegral.integral_congr fun u hu => ?_
  beta_reduce
  rw [Kext_sub_one hε h0 h1 (hT ε) (by linarith [pt ε hs u hu])]

/-- 例：σ = 0 のとき、曲線はホロサイクル Z = ε で K = 1 -/
theorem example_horocycle (hε : 0 < ε) (u : ℝ) : Kext (curve (fun s => s) (fun _ => ε * rexp 0)) u = 1 := by
  have h := Kext_exact (σ := fun _ => 0) (σ1 := fun _ => 0) (σ2 := fun _ => 0) (T := fun s => s) hε
    (fun t => hasDerivAt_const t 0) (fun t => hasDerivAt_const t 0)
    (fun t => by simpa [cc] using hasDerivAt_id t) (u := u) (by norm_num)
  simpa [cc] using h

end CFT.SchwBdy
