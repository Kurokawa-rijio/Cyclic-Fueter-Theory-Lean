/-
  調和振動子の方程式の、任意のエネルギーでの厳密な解（VI.8-B の道具）。

  φ_ν(x) = ∫_{−π}^{π} a(re^{−iη}; x)e^{iνη}dη − 2 sin(πν)∫_0^∞ a(−re^τ; x)e^{−ντ}dτ
  定理（`phi_eq`）：どの実数 ν でも、すべての x で −ε²φ″ + x²φ = (2ν + 1)εφ。端の項が打ち消し合う。
  主な部分は、円の上を回る波束の重ね合わせ（中心 2r cos η）。x > 0 では第 2 項は指数的に小さい（別のファイル）。
-/
import CFT.Quantum.CoherentRayEq

namespace CFT.Coherent

open Complex MeasureTheory Set Filter Topology

variable {ε r ν : ℝ}

attribute [local irreducible] ck rw' rz

theorem rz_zero (r : ℝ) : rz r 0 = -r := by unfold rz; rw [Real.exp_zero]; push_cast; ring
theorem rw_zero (ν : ℝ) : rw' ν 0 = 1 := by unfold rw'; rw [mul_zero, neg_zero, Real.exp_zero, ofReal_one]

/-- 定理（中）：(h_x − (2ν + 1)ε)ρ = −2ε a(−r; x) -/
theorem ray_eq (hε : 0 < ε) (hr : 0 < r) (x : ℝ) :
    -(ε : ℂ) ^ 2 * ra2 ε r ν x + ((x : ℂ) ^ 2 - (2 * ν + 1) * ε) * ra ε r ν x = -2 * ε * ck ε (-r) x := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne'
  obtain ⟨i0, i2, lim⟩ := ray_int hε hr ν x
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ => ck ε (rz r τ) x * rw' ν τ)
      ((2 * x - 2 * rz r τ) * rz r τ / ε * ck ε (rz r τ) x * rw' ν τ + ck ε (rz r τ) x * (-ν * rw' ν τ)) τ := fun τ => by
    have h1 := ck_curve (ε := ε) (rz_deriv r τ) x
    exact h1.mul (rw_deriv ν τ)
  have e : ∀ τ : ℝ, -(ε : ℂ) ^ 2 * ((((2 * rz r τ - x) / (ε : ℂ)) ^ 2 - 1 / ε) * ck ε (rz r τ) x * rw' ν τ)
        + ((x : ℂ) ^ 2 - (2 * ν + 1) * ε) * (1 * ck ε (rz r τ) x * rw' ν τ)
      = 2 * ε * ((2 * x - 2 * rz r τ) * rz r τ / ε * ck ε (rz r τ) x * rw' ν τ + ck ε (rz r τ) x * (-ν * rw' ν τ)) := fun τ => by
    field_simp
    ring
  have ii : IntegrableOn (fun τ => 2 * ε * ((2 * x - 2 * rz r τ) * rz r τ / ε * ck ε (rz r τ) x * rw' ν τ + ck ε (rz r τ) x * (-ν * rw' ν τ))) (Ioi 0) := by
    refine ((i2.const_mul (-(ε : ℂ) ^ 2)).add (i0.const_mul ((x : ℂ) ^ 2 - (2 * ν + 1) * ε))).congr ?_
    exact Eventually.of_forall fun τ => e τ
  have ft := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun τ _ => (hd τ).const_mul (2 * (ε : ℂ))) ii (lim.const_mul (2 * (ε : ℂ)))
  rw [rz_zero, rw_zero, mul_zero, mul_one, zero_sub] at ft
  unfold ra2 ra
  rw [← integral_mul_left, ← integral_mul_left, ← integral_add (i2.const_mul _) (i0.const_mul _), integral_congr_ae (Eventually.of_forall e), ft]
  ring

/-- 厳密な解 φ_ν とその微分（定義） -/
noncomputable def ph0 (ε r ν x : ℝ) : ℂ := ci ε r ν x + -(2 * Real.sin (Real.pi * ν)) * ra ε r ν x
noncomputable def ph1 (ε r ν x : ℝ) : ℂ := ci1 ε r ν x + -(2 * Real.sin (Real.pi * ν)) * ra1 ε r ν x
noncomputable def ph2 (ε r ν x : ℝ) : ℂ := ci2 ε r ν x + -(2 * Real.sin (Real.pi * ν)) * ra2 ε r ν x

theorem ph0_deriv (hε : 0 < ε) (hr : 0 < r) (x : ℝ) : HasDerivAt (ph0 ε r ν) (ph1 ε r ν x) x :=
  (ci_deriv hε.ne' x).add ((ra_deriv hε hr x).const_mul _)

theorem ph1_deriv (hε : 0 < ε) (hr : 0 < r) (x : ℝ) : HasDerivAt (ph1 ε r ν) (ph2 ε r ν x) x :=
  (ci1_deriv hε.ne' x).add ((ra1_deriv hε hr x).const_mul _)

/-- 定理（中・主）：−ε²φ″ + x²φ = (2ν + 1)εφ（どの実数 ν でも） -/
theorem phi_eq (hε : 0 < ε) (hr : 0 < r) (x : ℝ) :
    -(ε : ℂ) ^ 2 * ph2 ε r ν x + (x : ℂ) ^ 2 * ph0 ε r ν x = (2 * ν + 1) * ε * ph0 ε r ν x := by
  have h1 := circle_eq (r := r) (ν := ν) hε.ne' x
  have h2 := ray_eq (ν := ν) hε hr x
  unfold ph2 ph0
  linear_combination h1 - 2 * Real.sin (Real.pi * ν) * h2

end CFT.Coherent
