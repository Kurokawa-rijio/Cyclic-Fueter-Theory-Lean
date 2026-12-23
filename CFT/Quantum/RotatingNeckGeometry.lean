/-
  鍵 C の続き（XV.24）：回転する首の断面の面積と丸さ、a = 0 の極限、極限 Kerr–Newman 解との同定。

  * `sec_area`：断面（t, ρ 一定）の面積は t, ρ によらず 4π(Q² + 2a²)。面積密度 √(ΣΓ) = B sin θ を積分する（仮定：r₀ > 0）。
  * `sec_gauss`：断面の Gauss 曲率は K = B(r₀² − 3a²cos²θ)/Σ³。`sec_gauss_const_iff`：K が一定 ⇔ a = 0。
  * `kn_round`：a = 0 では AdS₂ × S²（どちらも半径 |Q|）に戻る。
  * `kn_limit`：極限 Kerr–Newman 計量（Boyer–Lindquist 座標、M² = a² + Q²）を
      t = Bt′/ε、r = M + ερ、φ = φ′ + at′/ε で引き戻して ε → 0 とすると、成分ごとに回転する首に収束する。
-/
import CFT.Quantum.RotatingNeckKerrNewman
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace CFT.RotatingNeck

set_option maxHeartbeats 3000000

open CFT.DiagonalMetricCurvature CFT.NullSplit Real Filter Topology

/-! ### 断面の面積 -/

/-- 点 (t, ρ, θ, φ)（定義） -/
def pt (t ρ θ φ : ℝ) : Fin 4 → ℝ := ![t, ρ, θ, φ]

/-- 断面（t, ρ 一定）の面積 ∫∫ √(g_θθ g_φφ − g_θφ²) dθ dφ（定義） -/
noncomputable def secArea (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (t ρ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π,
    √(g (pt t ρ θ φ) 2 2 * g (pt t ρ θ φ) 3 3 - g (pt t ρ θ φ) 2 3 * g (pt t ρ θ φ) 3 2)

/-- 首の断面の面積（定理・中）：t, ρ によらず 4π(Q² + 2a²)。仮定：r₀ > 0 -/
theorem sec_area (a Q : ℝ) (h : 0 < knR a Q) (t ρ : ℝ) :
    secArea (knMetric a Q) t ρ = 4 * π * (Q ^ 2 + 2 * a ^ 2) := by
  have hB := knB_pos a Q h
  have e : ∀ φ θ : ℝ, θ ∈ Set.uIcc (0 : ℝ) π →
      √(knMetric a Q (pt t ρ θ φ) 2 2 * knMetric a Q (pt t ρ θ φ) 3 3
        - knMetric a Q (pt t ρ θ φ) 2 3 * knMetric a Q (pt t ρ θ φ) 3 2) = knB a Q * sin θ := by
    intro φ θ hθ
    rw [Set.uIcc_of_le pi_pos.le] at hθ
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1 : knS a Q θ * (knS a Q θ)⁻¹ = 1 := mul_inv_cancel₀ (knS_pos a Q θ h).ne'
    have e1 : knMetric a Q (pt t ρ θ φ) 2 2 * knMetric a Q (pt t ρ θ φ) 3 3
        - knMetric a Q (pt t ρ θ φ) 2 3 * knMetric a Q (pt t ρ θ φ) 3 2
        = (knB a Q * sin θ) ^ 2 := by
      show knS a Q θ * (knB a Q ^ 2 * (sin θ ^ 2 * (knS a Q θ)⁻¹)) - 0 * 0 = _
      linear_combination knB a Q ^ 2 * sin θ ^ 2 * h1
    rw [e1, sqrt_sq (mul_nonneg hB.le hs)]
  have i1 : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..π,
      √(knMetric a Q (pt t ρ θ φ) 2 2 * knMetric a Q (pt t ρ θ φ) 3 3
        - knMetric a Q (pt t ρ θ φ) 2 3 * knMetric a Q (pt t ρ θ φ) 3 2)) = knB a Q * 2 := by
    intro φ
    rw [intervalIntegral.integral_congr (fun θ hθ => e φ θ hθ),
      intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_pi]
    ring1
  unfold secArea
  simp only [i1]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hr := knR_sq a Q
  unfold knB
  linear_combination 4 * π * hr

/-! ### 断面の Gauss 曲率 -/

/-- 2 次元の計量 S dθ² + G dφ² の Gauss 曲率 R/2（定義）。微分は `deriv` で取る -/
noncomputable def gaussK (S G : ℝ → ℝ) (θ : ℝ) : ℝ :=
  scalarOf (diagInv ![S θ, G θ])
    (ricciOf (jet2 (S θ) (G θ) (deriv S θ) 0 (deriv G θ) 0 (deriv (deriv S) θ) 0 0
        (deriv (deriv G) θ) 0 0).chr2
      (jet2 (S θ) (G θ) (deriv S θ) 0 (deriv G θ) 0 (deriv (deriv S) θ) 0 0
        (deriv (deriv G) θ) 0 0).dchr2) / 2

/-- 計算（重）：曲率の分子の恒等式（一点での値） -/
theorem gauss_values (a Q r0 s c S Si B be sg : ℝ)
    (hSi : S * Si = 1) (hbe : B * be = 1) (hsg : s * sg = 1) (hS : S = r0^2 + a^2*c^2)
    (hB : B = r0^2 + a^2) (hcs : s^2 + c^2 = 1) (hr0 : r0^2 = a^2 + Q^2) :
    -2*S*(B^2*Si*s^2)*(2*B^3*(4*Si^3*a^2*c^2*s^2 + Si^2*(c^2 - s^2))) + S*(2*B^3*Si^2*c*s)^2 + (-2*a^2*c*s)*(B^2*Si*s^2)*(2*B^3*Si^2*c*s)
      = 4*S^2*(B^2*Si*s^2)^2*(B*(r0^2 - 3*a^2*c^2)*Si^3) := by
  linear_combination (-4*B^6*S*Si^4*c^2*s^2 + 4*B^5*S^2*Si^4*c^2*s^2 - 4*B^5*S^2*Si^4*s^4 + 20*B^5*S*Si^4*a^2*c^2*s^4 + 4*B^5*S*Si^3*c^2*s^2 - 4*B^5*S*Si^3*s^4 + 4*B^5*Si^3*a^2*c^2*s^4) * hSi + (Si^5*(4*B^6*S*c^2*s^2 + 4*B^6*a^2*c^4*s^2 + 4*B^6*c^2*r0^2*s^2 - 4*B^5*S^2*c^2*s^2 + 4*B^5*S^2*s^4 - 4*B^5*S*a^2*c^4*s^2 - 4*B^5*S*a^2*c^2*s^4 - 4*B^5*S*c^2*r0^2*s^2 - 4*B^5*a^4*c^6*s^2 - 4*B^5*a^4*c^4*s^4 - 8*B^5*a^2*c^4*r0^2*s^2 - 4*B^5*a^2*c^2*r0^2*s^4 - 4*B^5*c^2*r0^4*s^2)) * hS + (Si^5*(4*B^5*a^4*c^6*s^2 + 8*B^5*a^2*c^4*r0^2*s^2 + 4*B^5*c^2*r0^4*s^2 - 4*B^4*a^6*c^8*s^2 - 4*B^4*a^6*c^6*s^4 + 4*B^4*a^6*c^6*s^2 - 8*B^4*a^4*c^6*r0^2*s^2 - 8*B^4*a^4*c^4*r0^2*s^4 + 8*B^4*a^4*c^4*r0^2*s^2 - 4*B^4*a^2*c^4*r0^4*s^2 - 4*B^4*a^2*c^2*r0^4*s^4 + 4*B^4*a^2*c^2*r0^4*s^2 - 4*B^3*a^8*c^8*s^2 - 4*B^3*a^8*c^6*s^4 + 4*B^3*a^8*c^6*s^2 - 4*B^3*a^6*c^8*r0^2*s^2 - 4*B^3*a^6*c^6*r0^2*s^4 - 4*B^3*a^6*c^6*r0^2*s^2 - 8*B^3*a^6*c^4*r0^2*s^4 + 8*B^3*a^6*c^4*r0^2*s^2 - 8*B^3*a^4*c^6*r0^4*s^2 - 8*B^3*a^4*c^4*r0^4*s^4 + 4*B^3*a^4*c^4*r0^4*s^2 - 4*B^3*a^4*c^2*r0^4*s^4 + 4*B^3*a^4*c^2*r0^4*s^2 - 4*B^3*a^2*c^4*r0^6*s^2 - 4*B^3*a^2*c^2*r0^6*s^4 + 4*B^3*a^2*c^2*r0^6*s^2 - 4*B^2*a^10*c^8*s^2 - 4*B^2*a^10*c^6*s^4 + 4*B^2*a^10*c^6*s^2 - 8*B^2*a^8*c^8*r0^2*s^2 - 8*B^2*a^8*c^6*r0^2*s^4 - 8*B^2*a^8*c^4*r0^2*s^4 + 8*B^2*a^8*c^4*r0^2*s^2 - 4*B^2*a^6*c^8*r0^4*s^2 - 4*B^2*a^6*c^6*r0^4*s^4 - 12*B^2*a^6*c^6*r0^4*s^2 - 16*B^2*a^6*c^4*r0^4*s^4 + 12*B^2*a^6*c^4*r0^4*s^2 - 4*B^2*a^6*c^2*r0^4*s^4 + 4*B^2*a^6*c^2*r0^4*s^2 - 8*B^2*a^4*c^6*r0^6*s^2 - 8*B^2*a^4*c^4*r0^6*s^4 - 8*B^2*a^4*c^2*r0^6*s^4 + 8*B^2*a^4*c^2*r0^6*s^2 - 4*B^2*a^2*c^4*r0^8*s^2 - 4*B^2*a^2*c^2*r0^8*s^4 + 4*B^2*a^2*c^2*r0^8*s^2 - 4*B*a^12*c^8*s^2 - 4*B*a^12*c^6*s^4 + 4*B*a^12*c^6*s^2 - 12*B*a^10*c^8*r0^2*s^2 - 12*B*a^10*c^6*r0^2*s^4 + 4*B*a^10*c^6*r0^2*s^2 - 8*B*a^10*c^4*r0^2*s^4 + 8*B*a^10*c^4*r0^2*s^2 - 12*B*a^8*c^8*r0^4*s^2 - 12*B*a^8*c^6*r0^4*s^4 - 12*B*a^8*c^6*r0^4*s^2 - 24*B*a^8*c^4*r0^4*s^4 + 20*B*a^8*c^4*r0^4*s^2 - 4*B*a^8*c^2*r0^4*s^4 + 4*B*a^8*c^2*r0^4*s^2 - 4*B*a^6*c^8*r0^6*s^2 - 4*B*a^6*c^6*r0^6*s^4 - 20*B*a^6*c^6*r0^6*s^2 - 24*B*a^6*c^4*r0^6*s^4 + 12*B*a^6*c^4*r0^6*s^2 - 12*B*a^6*c^2*r0^6*s^4 + 12*B*a^6*c^2*r0^6*s^2 - 8*B*a^4*c^6*r0^8*s^2 - 8*B*a^4*c^4*r0^8*s^4 - 4*B*a^4*c^4*r0^8*s^2 - 12*B*a^4*c^2*r0^8*s^4 + 12*B*a^4*c^2*r0^8*s^2 - 4*B*a^2*c^4*r0^10*s^2 - 4*B*a^2*c^2*r0^10*s^4 + 4*B*a^2*c^2*r0^10*s^2 - 4*a^14*c^8*s^2 - 4*a^14*c^6*s^4 + 4*a^14*c^6*s^2 - 16*a^12*c^8*r0^2*s^2 - 16*a^12*c^6*r0^2*s^4 + 8*a^12*c^6*r0^2*s^2 - 8*a^12*c^4*r0^2*s^4 + 8*a^12*c^4*r0^2*s^2 - 24*a^10*c^8*r0^4*s^2 - 24*a^10*c^6*r0^4*s^4 - 8*a^10*c^6*r0^4*s^2 - 32*a^10*c^4*r0^4*s^4 + 28*a^10*c^4*r0^4*s^2 - 4*a^10*c^2*r0^4*s^4 + 4*a^10*c^2*r0^4*s^2 - 16*a^8*c^8*r0^6*s^2 - 16*a^8*c^6*r0^6*s^4 - 32*a^8*c^6*r0^6*s^2 - 48*a^8*c^4*r0^6*s^4 + 32*a^8*c^4*r0^6*s^2 - 16*a^8*c^2*r0^6*s^4 + 16*a^8*c^2*r0^6*s^2 - 4*a^6*c^8*r0^8*s^2 - 4*a^6*c^6*r0^8*s^4 - 28*a^6*c^6*r0^8*s^2 - 32*a^6*c^4*r0^8*s^4 + 8*a^6*c^4*r0^8*s^2 - 24*a^6*c^2*r0^8*s^4 + 24*a^6*c^2*r0^8*s^2 - 8*a^4*c^6*r0^10*s^2 - 8*a^4*c^4*r0^10*s^4 - 8*a^4*c^4*r0^10*s^2 - 16*a^4*c^2*r0^10*s^4 + 16*a^4*c^2*r0^10*s^2 - 4*a^2*c^4*r0^12*s^2 - 4*a^2*c^2*r0^12*s^4 + 4*a^2*c^2*r0^12*s^2)) * hB + (Si^5*(-4*a^16*c^6*s^2 - 20*a^14*c^6*r0^2*s^2 - 8*a^14*c^4*r0^2*s^2 - 40*a^12*c^6*r0^4*s^2 - 40*a^12*c^4*r0^4*s^2 - 4*a^12*c^2*r0^4*s^2 - 40*a^10*c^6*r0^6*s^2 - 80*a^10*c^4*r0^6*s^2 - 20*a^10*c^2*r0^6*s^2 - 20*a^8*c^6*r0^8*s^2 - 80*a^8*c^4*r0^8*s^2 - 40*a^8*c^2*r0^8*s^2 - 4*a^6*c^6*r0^10*s^2 - 40*a^6*c^4*r0^10*s^2 - 40*a^6*c^2*r0^10*s^2 - 8*a^4*c^4*r0^12*s^2 - 20*a^4*c^2*r0^12*s^2 - 4*a^2*c^2*r0^14*s^2)) * hcs

/-- 断面の Gauss 曲率（定理・重）：K = B(r₀² − 3a²cos²θ)/Σ³。仮定：r₀ > 0、sin θ ≠ 0 -/
theorem sec_gauss (a Q θ : ℝ) (h : 0 < knR a Q) (hs : sin θ ≠ 0) :
    gaussK (knS a Q) (knG a Q) θ
      = knB a Q * (knR a Q ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / knS a Q θ ^ 3 := by
  have hS := (knS_pos a Q θ h).ne'
  have hB := (knB_pos a Q h).ne'
  have hG := knG_ne a Q θ h hs
  have d1 : deriv (knS a Q) = knS1 a := funext fun y => (knS_deriv a Q y).deriv
  have d2 : deriv (knG a Q) = knG1 a Q := funext fun y => (knG_deriv a Q y h).deriv
  have V := gauss_values a Q (knR a Q) (sin θ) (cos θ) (knS a Q θ) (knS a Q θ)⁻¹ (knB a Q) (knB a Q)⁻¹
    (sin θ)⁻¹ (mul_inv_cancel₀ hS) (mul_inv_cancel₀ hB) (mul_inv_cancel₀ hs) rfl rfl
    (sin_sq_add_cos_sq θ) (knR_sq a Q)
  have W : -2 * knS a Q θ * knG a Q θ * knG2 a Q θ + knS a Q θ * knG1 a Q θ ^ 2
      + knS1 a θ * knG a Q θ * knG1 a Q θ
      = 4 * knS a Q θ ^ 2 * knG a Q θ ^ 2
        * (knB a Q * (knR a Q ^ 2 - 3 * a ^ 2 * cos θ ^ 2) * (knS a Q θ)⁻¹ ^ 3) := by
    unfold knG knG1 knG2 knS1
    linear_combination V
  unfold gaussK
  rw [scalarOf_jet2 (hE := hS) (hG := hG), d1, d2, (knG1_deriv a Q θ h).deriv]
  unfold ric2Num
  rw [div_div, div_eq_div_iff (by positivity) (pow_ne_zero 3 hS)]
  have h1 : knS a Q θ * (knS a Q θ)⁻¹ = 1 := mul_inv_cancel₀ hS
  have h3 : knS a Q θ ^ 3 * (knS a Q θ)⁻¹ ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
  linear_combination knS a Q θ ^ 3 * W + 4 * knS a Q θ ^ 2 * knG a Q θ ^ 2
    * (knB a Q * (knR a Q ^ 2 - 3 * a ^ 2 * cos θ ^ 2)) * h3

/-- 首の断面が丸いのは a = 0 のときだけ（定理・中）：0 < θ < π で Gauss 曲率が一定 ⇔ a = 0。
    仮定：r₀ > 0 -/
theorem sec_gauss_const_iff (a Q : ℝ) (h : 0 < knR a Q) :
    (∃ K, ∀ θ, 0 < θ → θ < π → gaussK (knS a Q) (knG a Q) θ = K) ↔ a = 0 := by
  have hB := knB_pos a Q h
  constructor
  · rintro ⟨K, hK⟩
    by_contra ha
    have hp := pi_pos
    have h1 := hK (π / 2) (by linarith) (by linarith)
    have h2 := hK (π / 3) (by linarith) (by linarith)
    have s1 : sin (π / 2) ≠ 0 := by rw [sin_pi_div_two]; exact one_ne_zero
    have s2 : sin (π / 3) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    rw [sec_gauss a Q _ h s1] at h1
    rw [sec_gauss a Q _ h s2, ← h1] at h2
    have p1 := pow_pos (knS_pos a Q (π / 2) h) 3
    have p2 := pow_pos (knS_pos a Q (π / 3) h) 3
    rw [div_eq_div_iff p2.ne' p1.ne'] at h2
    unfold knS at h2
    rw [cos_pi_div_two, cos_pi_div_three] at h2
    have hR : 0 < knR a Q ^ 2 := by positivity
    have hA : 0 < a ^ 2 := by positivity
    generalize knR a Q ^ 2 = R at h2 hR
    generalize a ^ 2 = A at h2 hA
    have h3 : (R - 3 / 4 * A) * R ^ 3 = R * (R + A / 4) ^ 3 := by
      refine mul_left_cancel₀ hB.ne' ?_
      linear_combination h2
    have h4 : 0 < 3 / 2 * R ^ 3 * A + 3 / 16 * R ^ 2 * A ^ 2 + R * A ^ 3 / 64 := by positivity
    have h5 : R * (R + A / 4) ^ 3 - (R - 3 / 4 * A) * R ^ 3
        = 3 / 2 * R ^ 3 * A + 3 / 16 * R ^ 2 * A ^ 2 + R * A ^ 3 / 64 := by ring1
    linarith
  · rintro rfl
    refine ⟨1 / knR 0 Q ^ 2, fun θ h0 h1 => ?_⟩
    rw [sec_gauss 0 Q θ h (sin_pos_of_pos_of_lt_pi h0 h1).ne']
    have hR := h.ne'
    have e1 : knS 0 Q θ = knR 0 Q ^ 2 := by unfold knS; ring1
    have e2 : knB 0 Q = knR 0 Q ^ 2 := by unfold knB; ring1
    rw [e1, e2, div_eq_div_iff (pow_ne_zero 3 (pow_ne_zero 2 hR)) (pow_ne_zero 2 hR)]
    ring1

/-! ### a = 0 -/

/-- a = 0 の首（定理・中）：−Q²ρ²dt² + Q²dρ²/ρ² + Q²(dθ² + sin²θ dφ²)、すなわち半径 |Q| の AdS₂ × S²。
    仮定：Q ≠ 0 -/
theorem kn_round (Q : ℝ) (hQ : Q ≠ 0) (y : Fin 4 → ℝ) (i j : Fin 4) :
    knMetric 0 Q y i j = diagMetric (sphH (Q * y 1) (Q * (y 1)⁻¹) Q (sin (y 2))) i j := by
  have hr : knR 0 Q ^ 2 = Q ^ 2 := by rw [knR_sq]; ring1
  have e1 : knS 0 Q (y 2) = Q ^ 2 := by unfold knS; rw [hr]; ring1
  have e2 : knB 0 Q = Q ^ 2 := by unfold knB; rw [hr]; ring1
  have e3 : knK 0 Q = 0 := by unfold knK; ring1
  have e4 : knG 0 Q (y 2) = Q ^ 2 * sin (y 2) ^ 2 := by
    have := mul_inv_cancel₀ (pow_ne_zero 2 hQ)
    unfold knG
    rw [e1, e2]
    linear_combination Q ^ 2 * sin (y 2) ^ 2 * this
  have T : knMetric 0 Q y i j
      = sblk (-(Q * y 1) ^ 2) 0 ((Q * (y 1)⁻¹) ^ 2) (Q ^ 2) (Q ^ 2 * sin (y 2) ^ 2) i j := by
    refine sblk_congr ?_ ?_ ?_ e1 e4 i j
    · rw [e3, e1]; ring1
    · rw [e3]; ring1
    · rw [e1]; ring1
  rw [T]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### 極限 Kerr–Newman 計量の地平線の近くの極限 -/

/-- 極限 Kerr–Newman 計量（定義）。Boyer–Lindquist 座標 (t, r, θ, φ)、M = √(a² + Q²)、Δ = (r − M)²、
    Σ = r² + a²cos²θ：ds² = −(Δ/Σ)(dt − a sin²θ dφ)² + (sin²θ/Σ)((r² + a²)dφ − a dt)² + Σ(dr²/Δ + dθ²) -/
noncomputable def blMetric (a Q : ℝ) (y : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  sblk ((y 1 ^ 2 + a ^ 2 * cos (y 2) ^ 2)⁻¹ * (-(y 1 - knR a Q) ^ 2 + sin (y 2) ^ 2 * a ^ 2))
    ((y 1 ^ 2 + a ^ 2 * cos (y 2) ^ 2)⁻¹ * ((y 1 - knR a Q) ^ 2 * (a * sin (y 2) ^ 2)
      - sin (y 2) ^ 2 * a * (y 1 ^ 2 + a ^ 2)))
    ((y 1 ^ 2 + a ^ 2 * cos (y 2) ^ 2) * ((y 1 - knR a Q) ^ 2)⁻¹)
    (y 1 ^ 2 + a ^ 2 * cos (y 2) ^ 2)
    ((y 1 ^ 2 + a ^ 2 * cos (y 2) ^ 2)⁻¹ * (-(y 1 - knR a Q) ^ 2 * (a * sin (y 2) ^ 2) ^ 2
      + sin (y 2) ^ 2 * (y 1 ^ 2 + a ^ 2) ^ 2))

/-- 拡大の座標変換（定義）：t = Bt′/ε、r = M + ερ、φ = φ′ + at′/ε -/
noncomputable def zoom (a Q ε : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![knB a Q * ε⁻¹ * x 0, knR a Q + ε * x 1, x 2, x 3 + a * ε⁻¹ * x 0]

/-- 座標変換 Y による計量の引き戻し Σ ∂_iY^m ∂_jY^n g_mn(Y(x))（定義）。偏微分は実際の微分 -/
noncomputable def pull (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (Y : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ m, ∑ n, pd i (fun y => Y y m) x * pd j (fun y => Y y n) x * g (Y x) m n

/-- ヤコビ行列の表（定義）。δ = 1/ε -/
def jac (a B ε δ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![B*δ, 0, 0, 0], ![0, ε, 0, 0], ![0, 0, 1, 0], ![a*δ, 0, 0, 1]]

theorem jac_00 (a B ε δ : ℝ) : jac a B ε δ 0 0 = B*δ := rfl
theorem jac_01 (a B ε δ : ℝ) : jac a B ε δ 0 1 = 0 := rfl
theorem jac_02 (a B ε δ : ℝ) : jac a B ε δ 0 2 = 0 := rfl
theorem jac_03 (a B ε δ : ℝ) : jac a B ε δ 0 3 = 0 := rfl
theorem jac_10 (a B ε δ : ℝ) : jac a B ε δ 1 0 = 0 := rfl
theorem jac_11 (a B ε δ : ℝ) : jac a B ε δ 1 1 = ε := rfl
theorem jac_12 (a B ε δ : ℝ) : jac a B ε δ 1 2 = 0 := rfl
theorem jac_13 (a B ε δ : ℝ) : jac a B ε δ 1 3 = 0 := rfl
theorem jac_20 (a B ε δ : ℝ) : jac a B ε δ 2 0 = 0 := rfl
theorem jac_21 (a B ε δ : ℝ) : jac a B ε δ 2 1 = 0 := rfl
theorem jac_22 (a B ε δ : ℝ) : jac a B ε δ 2 2 = 1 := rfl
theorem jac_23 (a B ε δ : ℝ) : jac a B ε δ 2 3 = 0 := rfl
theorem jac_30 (a B ε δ : ℝ) : jac a B ε δ 3 0 = a*δ := rfl
theorem jac_31 (a B ε δ : ℝ) : jac a B ε δ 3 1 = 0 := rfl
theorem jac_32 (a B ε δ : ℝ) : jac a B ε δ 3 2 = 0 := rfl
theorem jac_33 (a B ε δ : ℝ) : jac a B ε δ 3 3 = 1 := rfl

/-- 補題（軽）：1 次式の偏微分は係数 -/
theorem pd_affine (e : Fin 4) (c0 c1 c2 c3 d : ℝ) (x : Fin 4 → ℝ) :
    pd e (fun y => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3 + d) x = ![c0, c1, c2, c3] e := by
  have L : ∀ c b z : ℝ, deriv (fun τ : ℝ => c * τ + b) z = c := fun c b z => by
    rw [(((hasDerivAt_id' z).const_mul c).add_const b).deriv, mul_one]
  have w : ∀ (e i : Fin 4) (τ : ℝ), i ≠ e → Function.update x e τ i = x i :=
    fun e i τ h => Function.update_of_ne h τ x
  fin_cases e
  · refine Eq.trans (congrArg (fun F : ℝ → ℝ => deriv F (x 0)) (funext fun τ => ?_))
      (L c0 (c1 * x 1 + c2 * x 2 + c3 * x 3 + d) (x 0))
    show c0 * Function.update x 0 τ 0 + c1 * Function.update x 0 τ 1 + c2 * Function.update x 0 τ 2
      + c3 * Function.update x 0 τ 3 + d = _
    rw [Function.update_self, w 0 1 τ (by decide), w 0 2 τ (by decide), w 0 3 τ (by decide)]; ring1
  · refine Eq.trans (congrArg (fun F : ℝ → ℝ => deriv F (x 1)) (funext fun τ => ?_))
      (L c1 (c0 * x 0 + c2 * x 2 + c3 * x 3 + d) (x 1))
    show c0 * Function.update x 1 τ 0 + c1 * Function.update x 1 τ 1 + c2 * Function.update x 1 τ 2
      + c3 * Function.update x 1 τ 3 + d = _
    rw [Function.update_self, w 1 0 τ (by decide), w 1 2 τ (by decide), w 1 3 τ (by decide)]; ring1
  · refine Eq.trans (congrArg (fun F : ℝ → ℝ => deriv F (x 2)) (funext fun τ => ?_))
      (L c2 (c0 * x 0 + c1 * x 1 + c3 * x 3 + d) (x 2))
    show c0 * Function.update x 2 τ 0 + c1 * Function.update x 2 τ 1 + c2 * Function.update x 2 τ 2
      + c3 * Function.update x 2 τ 3 + d = _
    rw [Function.update_self, w 2 0 τ (by decide), w 2 1 τ (by decide), w 2 3 τ (by decide)]; ring1
  · refine Eq.trans (congrArg (fun F : ℝ → ℝ => deriv F (x 3)) (funext fun τ => ?_))
      (L c3 (c0 * x 0 + c1 * x 1 + c2 * x 2 + d) (x 3))
    show c0 * Function.update x 3 τ 0 + c1 * Function.update x 3 τ 1 + c2 * Function.update x 3 τ 2
      + c3 * Function.update x 3 τ 3 + d = _
    rw [Function.update_self, w 3 0 τ (by decide), w 3 1 τ (by decide), w 3 2 τ (by decide)]; ring1

/-- 計算（中）：`zoom` の実際のヤコビ行列は表 `jac` -/
theorem zoom_jac (a Q ε : ℝ) (x : Fin 4 → ℝ) (m i : Fin 4) :
    pd i (fun y => zoom a Q ε y m) x = jac a (knB a Q) ε ε⁻¹ m i := by
  fin_cases m
  · have e : (fun y => zoom a Q ε y 0)
        = fun y => knB a Q * ε⁻¹ * y 0 + 0 * y 1 + 0 * y 2 + 0 * y 3 + 0 := by
      funext y; show knB a Q * ε⁻¹ * y 0 = _; ring1
    exact (congrArg (fun F => pd i F x) e).trans (pd_affine i _ _ _ _ _ x)
  · have e : (fun y => zoom a Q ε y 1) = fun y => 0 * y 0 + ε * y 1 + 0 * y 2 + 0 * y 3 + knR a Q := by
      funext y; show knR a Q + ε * y 1 = _; ring1
    exact (congrArg (fun F => pd i F x) e).trans (pd_affine i _ _ _ _ _ x)
  · have e : (fun y => zoom a Q ε y 2) = fun y => 0 * y 0 + 0 * y 1 + 1 * y 2 + 0 * y 3 + 0 := by
      funext y; show y 2 = _; ring1
    exact (congrArg (fun F => pd i F x) e).trans (pd_affine i _ _ _ _ _ x)
  · have e : (fun y => zoom a Q ε y 3) = fun y => a * ε⁻¹ * y 0 + 0 * y 1 + 0 * y 2 + 1 * y 3 + 0 := by
      funext y; show y 3 + a * ε⁻¹ * y 0 = _; ring1
    exact (congrArg (fun F => pd i F x) e).trans (pd_affine i _ _ _ _ _ x)

/-- 計算（重）：引き戻しの成分（一点での値）。ε の負のべきは相殺する。Se = Σ(r)、Sn = 1/Σ(r)、p = 1/ρ -/
theorem pull_values (a M B s c ρ p ε δ Se Sn : ℝ) (h1 : ε * δ = 1) (hB : B = M^2 + a^2)
    (hcs : s^2 + c^2 = 1) (i j : Fin 4) :
    (∑ m, ∑ n, jac a B ε δ m i * jac a B ε δ n j * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) i j := by
  have c00 : (∑ m, ∑ n, jac a B ε δ m 0 * jac a B ε δ n 0 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 0 0 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-B^2*ρ^2*Sn*δ*ε - B^2*ρ^2*Sn - 4*B*M*ρ*Sn*a^2*δ*s^2 + 4*M^3*ρ*Sn*a^2*δ*s^2 + 6*M^2*ρ^2*Sn*a^2*δ*ε*s^2 + 6*M^2*ρ^2*Sn*a^2*s^2 + 4*M*ρ^3*Sn*a^2*δ*ε^2*s^2 + 4*M*ρ^3*Sn*a^2*ε*s^2 + 4*M*ρ*Sn*a^4*δ*s^2 + ρ^4*Sn*a^2*δ*ε^3*s^2 + ρ^4*Sn*a^2*ε^2*s^2 - ρ^2*Sn*a^4*δ*ε*s^4 + 2*ρ^2*Sn*a^4*δ*ε*s^2 - ρ^2*Sn*a^4*s^4 + 2*ρ^2*Sn*a^4*s^2) * h1 + (-B*ρ^2*Sn + B*Sn*a^2*δ^2*s^2 - M^2*ρ^2*Sn - M^2*Sn*a^2*δ^2*s^2 - 4*M*ρ*Sn*a^2*δ*s^2 - ρ^2*Sn*a^2 - Sn*a^4*δ^2*s^2) * hB + (2*M^2*ρ^2*Sn*a^2 + ρ^2*Sn*a^4*c^2 - ρ^2*Sn*a^4*s^2 + ρ^2*Sn*a^4) * hcs
  have c01 : (∑ m, ∑ n, jac a B ε δ m 0 * jac a B ε δ n 1 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 0 1 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c02 : (∑ m, ∑ n, jac a B ε δ m 0 * jac a B ε δ n 2 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 0 2 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c03 : (∑ m, ∑ n, jac a B ε δ m 0 * jac a B ε δ n 3 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 0 3 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-2*B*M*ρ*Sn*a*s^2 + 4*M^3*ρ*Sn*a*s^2 + 6*M^2*ρ^2*Sn*a*ε*s^2 + 4*M*ρ^3*Sn*a*ε^2*s^2 + 4*M*ρ*Sn*a^3*s^2 + ρ^4*Sn*a*ε^3*s^2 - ρ^2*Sn*a^3*ε*s^4 + 2*ρ^2*Sn*a^3*ε*s^2) * h1 + (-M^2*Sn*a*δ*s^2 - 2*M*ρ*Sn*a*s^2 - Sn*a^3*δ*s^2) * hB + (-ρ^2*Sn*a^3*ε*s^2) * hcs
  have c10 : (∑ m, ∑ n, jac a B ε δ m 1 * jac a B ε δ n 0 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 1 0 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c11 : (∑ m, ∑ n, jac a B ε δ m 1 * jac a B ε δ n 1 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 1 1 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (Se*δ*ε*p^2 + Se*p^2) * h1
  have c12 : (∑ m, ∑ n, jac a B ε δ m 1 * jac a B ε δ n 2 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 1 2 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c13 : (∑ m, ∑ n, jac a B ε δ m 1 * jac a B ε δ n 3 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 1 3 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c20 : (∑ m, ∑ n, jac a B ε δ m 2 * jac a B ε δ n 0 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 2 0 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c21 : (∑ m, ∑ n, jac a B ε δ m 2 * jac a B ε δ n 1 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 2 1 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c22 : (∑ m, ∑ n, jac a B ε δ m 2 * jac a B ε δ n 2 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 2 2 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c23 : (∑ m, ∑ n, jac a B ε δ m 2 * jac a B ε δ n 3 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 2 3 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c30 : (∑ m, ∑ n, jac a B ε δ m 3 * jac a B ε δ n 0 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 3 0 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (-2*B*M*ρ*Sn*a*s^2 + 4*M^3*ρ*Sn*a*s^2 + 6*M^2*ρ^2*Sn*a*ε*s^2 + 4*M*ρ^3*Sn*a*ε^2*s^2 + 4*M*ρ*Sn*a^3*s^2 + ρ^4*Sn*a*ε^3*s^2 - ρ^2*Sn*a^3*ε*s^4 + 2*ρ^2*Sn*a^3*ε*s^2) * h1 + (-M^2*Sn*a*δ*s^2 - 2*M*ρ*Sn*a*s^2 - Sn*a^3*δ*s^2) * hB + (-ρ^2*Sn*a^3*ε*s^2) * hcs
  have c31 : (∑ m, ∑ n, jac a B ε δ m 3 * jac a B ε δ n 1 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 3 1 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c32 : (∑ m, ∑ n, jac a B ε δ m 3 * jac a B ε δ n 2 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 3 2 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  have c33 : (∑ m, ∑ n, jac a B ε δ m 3 * jac a B ε δ n 3 * sblk (Sn*(-ρ^2*ε^2 + a^2*s^2)) (Sn*(ρ^2*a*ε^2*s^2 - a*s^2*(a^2 + (M + ρ*ε)^2))) (Se*δ^2*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) m n)
      = sblk (Sn*(-ρ^2*(M^2 + a^2*c^2)^2 + a^2*s^2*(2*M*ρ + ρ^2*ε)^2)) (Sn*(ρ^2*a*ε*s^2*(M^2 + a^2*c^2) + a*s^2*(a^2 + (M + ρ*ε)^2)*(2*M*ρ + ρ^2*ε))) (Se*p^2) (Se) (Sn*(-ρ^2*a^2*ε^2*s^4 + s^2*(a^2 + (M + ρ*ε)^2)^2)) 3 3 := by
    simp only [Fin.sum_univ_four, jac_00, jac_01, jac_02, jac_03, jac_10, jac_11, jac_12, jac_13, jac_20, jac_21, jac_22, jac_23, jac_30, jac_31, jac_32, jac_33,
      sblk_00, sblk_01, sblk_02, sblk_03, sblk_10, sblk_11, sblk_12, sblk_13, sblk_20, sblk_21, sblk_22, sblk_23, sblk_30, sblk_31, sblk_32, sblk_33, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, zero_div, neg_zero, sub_self]
    <;> linear_combination (0 : ℝ)
  fin_cases i <;> fin_cases j
  exacts [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]

/-- 補題（軽）：`sblk` の成分ごとの極限 -/
theorem sblk_tendsto {l : Filter ℝ} {a b c d e : ℝ → ℝ} {a' b' c' d' e' : ℝ} (ha : Tendsto a l (𝓝 a'))
    (hb : Tendsto b l (𝓝 b')) (hc : Tendsto c l (𝓝 c')) (hd : Tendsto d l (𝓝 d'))
    (he : Tendsto e l (𝓝 e')) (i j : Fin 4) :
    Tendsto (fun ε => sblk (a ε) (b ε) (c ε) (d ε) (e ε) i j) l (𝓝 (sblk a' b' c' d' e' i j)) := by
  have z : Tendsto (fun _ : ℝ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
  fin_cases i <;> fin_cases j
  exacts [ha, z, z, hb, z, hc, z, z, z, z, hd, z, hb, z, z, he]

/-- 首の同定（定理・重）：極限 Kerr–Newman 計量を t = Bt′/ε、r = M + ερ、φ = φ′ + at′/ε で引き戻すと、
    ε → 0 で成分ごとに回転する首 `knMetric` に収束する。仮定：r₀ = M > 0、ρ ≠ 0 -/
theorem kn_limit (a Q : ℝ) (h : 0 < knR a Q) (x : Fin 4 → ℝ) (hx : x 1 ≠ 0) (i j : Fin 4) :
    Tendsto (fun ε => pull (blMetric a Q) (zoom a Q ε) x i j) (𝓝[≠] 0) (𝓝 (knMetric a Q x i j)) := by
  have hS := knS_pos a Q (x 2) h
  have hSe : (knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2 ≠ 0 := by
    have : (knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := by unfold knS; ring1
    rw [this]; exact hS.ne'
  have ci : ContinuousAt (fun ε : ℝ => ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹) 0 :=
    ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop)) hSe
  have T := fun i j => (sblk_tendsto (l := 𝓝 (0 : ℝ))
    (a := fun ε => ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
      * (-(x 1 ^ 2 * (knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2) ^ 2)
        + sin (x 2) ^ 2 * (a * (2 * knR a Q * x 1 + ε * x 1 ^ 2)) ^ 2))
    (b := fun ε => ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
      * (ε * x 1 ^ 2 * (knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2) * (a * sin (x 2) ^ 2)
        + sin (x 2) ^ 2 * (a * (2 * knR a Q * x 1 + ε * x 1 ^ 2) * ((knR a Q + ε * x 1) ^ 2 + a ^ 2))))
    (c := fun ε => ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2) * (x 1)⁻¹ ^ 2)
    (d := fun ε => (knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)
    (e := fun ε => ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
      * (-(ε ^ 2 * x 1 ^ 2 * (a * sin (x 2) ^ 2) ^ 2)
        + sin (x 2) ^ 2 * ((knR a Q + ε * x 1) ^ 2 + a ^ 2) ^ 2))
    (ci.mul (Continuous.continuousAt (by fun_prop))).tendsto
    (ci.mul (Continuous.continuousAt (by fun_prop))).tendsto
    (Continuous.continuousAt (by fun_prop)).tendsto
    (Continuous.continuousAt (by fun_prop)).tendsto
    (ci.mul (Continuous.continuousAt (by fun_prop))).tendsto i j)
  -- ε = 0 での値は首の計量
  have val : knMetric a Q x i j = _ := (sblk_congr (a := (knK a Q ^ 2 * knG a Q (x 2) - knS a Q (x 2)) * x 1 ^ 2)
    (b := knK a Q * knG a Q (x 2) * x 1) (c := knS a Q (x 2) * (x 1)⁻¹ ^ 2) (d := knS a Q (x 2))
    (e := knG a Q (x 2))
    (a' := ((knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
      * (-(x 1 ^ 2 * (knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2) ^ 2)
        + sin (x 2) ^ 2 * (a * (2 * knR a Q * x 1 + 0 * x 1 ^ 2)) ^ 2))
    (b' := ((knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
      * (0 * x 1 ^ 2 * (knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2) * (a * sin (x 2) ^ 2)
        + sin (x 2) ^ 2 * (a * (2 * knR a Q * x 1 + 0 * x 1 ^ 2) * ((knR a Q + 0 * x 1) ^ 2 + a ^ 2))))
    (c' := ((knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2) * (x 1)⁻¹ ^ 2)
    (d' := (knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)
    (e' := ((knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
      * (-(0 ^ 2 * x 1 ^ 2 * (a * sin (x 2) ^ 2) ^ 2)
        + sin (x 2) ^ 2 * ((knR a Q + 0 * x 1) ^ 2 + a ^ 2) ^ 2))
    (by
      have e0 : (knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := by unfold knS; ring1
      have e1 : knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := rfl
      have e2 : knB a Q = knR a Q ^ 2 + a ^ 2 := rfl
      have k1 := mul_inv_cancel₀ hS.ne'
      have k2 := mul_inv_cancel₀ (knB_pos a Q h).ne'
      rw [e0, e1]
      unfold knG knK
      generalize (knS a Q (x 2))⁻¹ = Si at k1 ⊢
      generalize knS a Q (x 2) = S at k1 ⊢
      generalize (knB a Q)⁻¹ = be at k2 ⊢
      generalize knB a Q = B at k2 e2 ⊢
      linear_combination (4 * a ^ 2 * knR a Q ^ 2 * sin (x 2) ^ 2 * Si * x 1 ^ 2 * (B * be + 1)) * k2
        + S * x 1 ^ 2 * k1) (by
      have e0 : (knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := by unfold knS; ring1
      have e1 : knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := rfl
      have e2 : knB a Q = knR a Q ^ 2 + a ^ 2 := rfl
      have k1 := mul_inv_cancel₀ hS.ne'
      have k2 := mul_inv_cancel₀ (knB_pos a Q h).ne'
      rw [e0, e1]
      unfold knG knK
      generalize (knS a Q (x 2))⁻¹ = Si at k1 ⊢
      generalize knS a Q (x 2) = S at k1 ⊢
      generalize (knB a Q)⁻¹ = be at k2 ⊢
      generalize knB a Q = B at k2 e2 ⊢
      linear_combination (2 * a * knR a Q * B * sin (x 2) ^ 2 * Si * x 1) * k2
        + 2 * a * knR a Q * sin (x 2) ^ 2 * Si * x 1 * e2) (by unfold knS; ring1) (by unfold knS; ring1) (by
      have e0 : (knR a Q + 0 * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := by unfold knS; ring1
      have e1 : knR a Q ^ 2 + a ^ 2 * cos (x 2) ^ 2 = knS a Q (x 2) := rfl
      have e2 : knB a Q = knR a Q ^ 2 + a ^ 2 := rfl
      have k1 := mul_inv_cancel₀ hS.ne'
      have k2 := mul_inv_cancel₀ (knB_pos a Q h).ne'
      rw [e0]
      unfold knG
      generalize (knS a Q (x 2))⁻¹ = Si at k1 ⊢
      generalize knS a Q (x 2) = S at k1 ⊢
      generalize (knB a Q)⁻¹ = be at k2 ⊢
      generalize knB a Q = B at k2 e2 ⊢
      linear_combination sin (x 2) ^ 2 * Si * (B + knR a Q ^ 2 + a ^ 2) * e2) i j)
  rw [val]
  refine ((T i j).mono_left nhdsWithin_le_nhds).congr' ?_
  refine eventually_nhdsWithin_of_forall fun ε hε => ?_
  have hε' : ε ≠ 0 := hε
  have P := pull_values a (knR a Q) (knB a Q) (sin (x 2)) (cos (x 2)) (x 1) (x 1)⁻¹ ε ε⁻¹
    ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)
    ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹ (mul_inv_cancel₀ hε') rfl
    (sin_sq_add_cos_sq _) i j
  have Di : ((knR a Q + ε * x 1 - knR a Q) ^ 2)⁻¹ = ε⁻¹ ^ 2 * (x 1)⁻¹ ^ 2 := by
    rw [add_sub_cancel_left, mul_pow, mul_inv, inv_pow, inv_pow]
  refine Eq.trans ?_ (P.symm.trans ?_)
  · exact sblk_congr (by ring1) (by ring1) (by ring1) (by ring1) (by ring1) i j
  · unfold pull
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [zoom_jac, zoom_jac]
    refine congrArg (fun z => jac a (knB a Q) ε ε⁻¹ m i * jac a (knB a Q) ε ε⁻¹ n j * z) ?_
    refine sblk_congr ?_ ?_ ?_ ?_ ?_ m n
    · show _ = ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
        * (-(knR a Q + ε * x 1 - knR a Q) ^ 2 + sin (x 2) ^ 2 * a ^ 2)
      ring1
    · show _ = ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
        * ((knR a Q + ε * x 1 - knR a Q) ^ 2 * (a * sin (x 2) ^ 2)
          - sin (x 2) ^ 2 * a * ((knR a Q + ε * x 1) ^ 2 + a ^ 2))
      ring1
    · show _ = ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)
        * ((knR a Q + ε * x 1 - knR a Q) ^ 2)⁻¹
      rw [Di]; ring1
    · rfl
    · show _ = ((knR a Q + ε * x 1) ^ 2 + a ^ 2 * cos (x 2) ^ 2)⁻¹
        * (-(knR a Q + ε * x 1 - knR a Q) ^ 2 * (a * sin (x 2) ^ 2) ^ 2
          + sin (x 2) ^ 2 * ((knR a Q + ε * x 1) ^ 2 + a ^ 2) ^ 2)
      ring1

end CFT.RotatingNeck
