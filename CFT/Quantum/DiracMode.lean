import CFT.Quantum.ScalarTraceAnomaly

/-!
# 質量 m の Dirac 場のモードの断熱展開（V.7 の部品）

S³ の上の振動数 k のモードは 2 成分の方程式 iψ′ = (kσ₁ + Mσ₃)ψ（M = ma）になる。向き s = ψ†σψ（|s| = 1）は
s′ = 2B × s、B = (k, 0, M) をみたし、エネルギーは k s₁ + M s₃。低い方の状態を s = s₀ + εs₁ + … + ε⁴s₄ と展開する
（ε は時間微分の回数）。偶数次は x・z、奇数次は y だけが 0 でない。文字：u = 1/ω、ω² = k² + m²a²。
-/

open Real

namespace CFT.DiracMode

/-- 定理（中）：iψ′ = (kσ₁ + Mσ₃)ψ（ψ = (p₁ + ip₂, q₁ + iq₂)）から、向き s は s′ = 2B × s をみたし、長さの 2 乗は |ψ|⁴ で、
    エネルギーは ψ†(kσ₁ + Mσ₃)ψ = k s₁ + M s₃ -/
theorem bloch {p1 p2 q1 q2 : ℝ → ℝ} {k M t : ℝ} (h1 : HasDerivAt p1 (M * p2 t + k * q2 t) t)
    (h2 : HasDerivAt p2 (-(M * p1 t + k * q1 t)) t) (h3 : HasDerivAt q1 (k * p2 t - M * q2 t) t)
    (h4 : HasDerivAt q2 (-(k * p1 t - M * q1 t)) t) :
    HasDerivAt (fun s => 2 * (p1 s * q1 s + p2 s * q2 s)) (-2 * M * (2 * (p1 t * q2 t - p2 t * q1 t))) t ∧
    HasDerivAt (fun s => 2 * (p1 s * q2 s - p2 s * q1 s))
      (2 * (M * (2 * (p1 t * q1 t + p2 t * q2 t)) - k * (p1 t ^ 2 + p2 t ^ 2 - q1 t ^ 2 - q2 t ^ 2))) t ∧
    HasDerivAt (fun s => p1 s ^ 2 + p2 s ^ 2 - q1 s ^ 2 - q2 s ^ 2) (2 * k * (2 * (p1 t * q2 t - p2 t * q1 t))) t ∧
    (2 * (p1 t * q1 t + p2 t * q2 t)) ^ 2 + (2 * (p1 t * q2 t - p2 t * q1 t)) ^ 2 + (p1 t ^ 2 + p2 t ^ 2 - q1 t ^ 2 - q2 t ^ 2) ^ 2
      = (p1 t ^ 2 + p2 t ^ 2 + q1 t ^ 2 + q2 t ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, by ring⟩
  · exact (((h1.mul h3).add (h2.mul h4)).const_mul 2).congr_deriv (by ring)
  · exact (((h1.mul h4).sub (h2.mul h3)).const_mul 2).congr_deriv (by ring)
  · exact ((((h1.pow 2).add (h2.pow 2)).sub (h3.pow 2)).sub (h4.pow 2)).congr_deriv (by push_cast; ring)

/-- 0 次の x（定義） -/
noncomputable def x0 (a m k u : ℝ) : ℝ := -k*u
/-- 0 次の z（定義） -/
noncomputable def z0 (a m k u : ℝ) : ℝ := -a*m*u
/-- 1 次の y（定義） -/
noncomputable def y1 (a a1 m k u : ℝ) : ℝ := -a1*k*m*u^3/2
/-- 2 次の x（定義） -/
noncomputable def x2 (a a1 a2 m k u : ℝ) : ℝ := 5*a^2*a1^2*k*m^4*u^7/8 + u^5*(-a*a2*k*m^2/4 + a1^2*k*m^2/8)
/-- 2 次の z（定義） -/
noncomputable def z2 (a a1 a2 m k u : ℝ) : ℝ := 5*a^3*a1^2*m^5*u^7/8 + a2*m*u^3/4 + u^5*(-a^2*a2*m^3/4 - 5*a*a1^2*m^3/8)
/-- 3 次の y（定義） -/
noncomputable def y3 (a a1 a2 a3 m k u : ℝ) : ℝ := 35*a^2*a1^3*k*m^5*u^9/16 + a3*k*m*u^5/8 + u^7*(-5*a*a1*a2*k*m^3/4 - 5*a1^3*k*m^3/16)
/-- 4 次の x（定義） -/
noncomputable def x4 (a a1 a2 a3 a4 m k u : ℝ) : ℝ := -1155*a^4*a1^4*k*m^8*u^13/128 + u^11*(231*a^3*a1^2*a2*k*m^6/32 + 147*a^2*a1^4*k*m^6/64) + u^9*(-7*a^2*a1*a3*k*m^4/8 - 21*a^2*a2^2*k*m^4/32 - 21*a*a1^2*a2*k*m^4/32 + 21*a1^4*k*m^4/128) + u^7*(a*a4*k*m^2/16 - a1*a3*k*m^2/16 + a2^2*k*m^2/32)
/-- 4 次の z（定義） -/
noncomputable def z4 (a a1 a2 a3 a4 m k u : ℝ) : ℝ := -1155*a^5*a1^4*m^9*u^13/128 - a4*m*u^5/16 + u^11*(231*a^4*a1^2*a2*m^7/32 + 777*a^3*a1^4*m^7/64) + u^9*(-7*a^3*a1*a3*m^5/8 - 21*a^3*a2^2*m^5/32 - 133*a^2*a1^2*a2*m^5/16 - 399*a*a1^4*m^5/128) + u^7*(a^2*a4*m^3/16 + 7*a*a1*a3*m^3/8 + 21*a*a2^2*m^3/32 + 35*a1^2*a2*m^3/32)
/-- 2 次のエネルギー（定義） -/
noncomputable def E2 (a a1 m u : ℝ) : ℝ := -a^2*a1^2*m^4*u^5/8 + a1^2*m^2*u^3/8
/-- 4 次のエネルギー（定義） -/
noncomputable def E4 (a a1 a2 a3 m u : ℝ) : ℝ := 105*a^4*a1^4*m^8*u^11/128 + u^9*(-7*a^3*a1^2*a2*m^6/16 - 63*a^2*a1^4*m^6/64) + u^7*(a^2*a1*a3*m^4/16 - a^2*a2^2*m^4/32 + 7*a*a1^2*a2*m^4/16 + 21*a1^4*m^4/128) + u^5*(-a1*a3*m^2/16 + a2^2*m^2/32)

section
variable {a a1 a2 a3 u : ℝ → ℝ} {a4 m k t : ℝ} (h : ∀ s, HasDerivAt a (a1 s) s) (h1 : ∀ s, HasDerivAt a1 (a2 s) s)
  (h2 : ∀ s, HasDerivAt a2 (a3 s) s) (h3 : HasDerivAt a3 a4 t) (hu : ∀ s, HasDerivAt u (-(m ^ 2 * a s * a1 s * u s ^ 3)) s)
  (hr : ∀ s, u s ^ 2 * (k ^ 2 + m ^ 2 * a s ^ 2) = 1)
include h h1 h2 h3 hu hr

/-- 補題（中）：x₀′ = −2My₁ -/
theorem x0_deriv : HasDerivAt (fun s => x0 (a s) m k (u s)) (-2 * (m * a t) * (y1 (a t) (a1 t) m k (u t))) t := by
  have e : (fun s => x0 (a s) m k (u s)) = fun s => (-k) * u s ^ 1 := by
    funext s; unfold x0; ring
  rw [e]
  refine (((hu t).pow 1).const_mul (-k)).congr_deriv ?_
  have r := hr t
  unfold y1
  push_cast
  linear_combination (0) * r

/-- 補題（中）：z₀′ = 2ky₁ -/
theorem z0_deriv : HasDerivAt (fun s => z0 (a s) m k (u s)) (2 * k * (y1 (a t) (a1 t) m k (u t))) t := by
  have e : (fun s => z0 (a s) m k (u s)) = fun s => (-m) * (a s ^ 1 * u s ^ 1) := by
    funext s; unfold z0; ring
  rw [e]
  refine ((((h t).pow 1).mul ((hu t).pow 1)).const_mul (-m)).congr_deriv ?_
  have r := hr t
  unfold y1
  push_cast
  linear_combination (a1 t*m*u t) * r

/-- 補題（中）：y₁′ = 2(Mx₂ − kz₂) -/
theorem y1_deriv : HasDerivAt (fun s => y1 (a s) (a1 s) m k (u s)) (2 * (m * a t * (x2 (a t) (a1 t) (a2 t) m k (u t)) - k * (z2 (a t) (a1 t) (a2 t) m k (u t)))) t := by
  have e : (fun s => y1 (a s) (a1 s) m k (u s)) = fun s => (-k*m/2) * (a1 s ^ 1 * u s ^ 3) := by
    funext s; unfold y1; ring
  rw [e]
  refine ((((h1 t).pow 1).mul ((hu t).pow 3)).const_mul (-k*m/2)).congr_deriv ?_
  have r := hr t
  unfold x2 z2
  push_cast
  linear_combination (0) * r

/-- 補題（中）：x₂′ = −2My₃ -/
theorem x2_deriv : HasDerivAt (fun s => x2 (a s) (a1 s) (a2 s) m k (u s)) (-2 * (m * a t) * (y3 (a t) (a1 t) (a2 t) (a3 t) m k (u t))) t := by
  have e : (fun s => x2 (a s) (a1 s) (a2 s) m k (u s)) = fun s => k*m^2/8 * (a1 s ^ 2 * u s ^ 5) + (-k*m^2/4) * ((a s ^ 1 * a2 s ^ 1) * u s ^ 5) + 5*k*m^4/8 * ((a s ^ 2 * a1 s ^ 2) * u s ^ 7) := by
    funext s; unfold x2; ring
  rw [e]
  refine ((((((h1 t).pow 2).mul ((hu t).pow 5)).const_mul (k*m^2/8)).add
      (((((h t).pow 1).mul ((h2 t).pow 1)).mul ((hu t).pow 5)).const_mul (-k*m^2/4))).add
      (((((h t).pow 2).mul ((h1 t).pow 2)).mul ((hu t).pow 7)).const_mul (5*k*m^4/8))).congr_deriv ?_
  have r := hr t
  unfold y3
  push_cast
  linear_combination (0) * r

/-- 補題（中）：z₂′ = 2ky₃ -/
theorem z2_deriv : HasDerivAt (fun s => z2 (a s) (a1 s) (a2 s) m k (u s)) (2 * k * (y3 (a t) (a1 t) (a2 t) (a3 t) m k (u t))) t := by
  have e : (fun s => z2 (a s) (a1 s) (a2 s) m k (u s)) = fun s => m/4 * (a2 s ^ 1 * u s ^ 3) + (-5*m^3/8) * ((a s ^ 1 * a1 s ^ 2) * u s ^ 5) + (-m^3/4) * ((a s ^ 2 * a2 s ^ 1) * u s ^ 5) + 5*m^5/8 * ((a s ^ 3 * a1 s ^ 2) * u s ^ 7) := by
    funext s; unfold z2; ring
  rw [e]
  refine (((((((h2 t).pow 1).mul ((hu t).pow 3)).const_mul (m/4)).add
      (((((h t).pow 1).mul ((h1 t).pow 2)).mul ((hu t).pow 5)).const_mul (-5*m^3/8))).add
      (((((h t).pow 2).mul ((h2 t).pow 1)).mul ((hu t).pow 5)).const_mul (-m^3/4))).add
      (((((h t).pow 3).mul ((h1 t).pow 2)).mul ((hu t).pow 7)).const_mul (5*m^5/8))).congr_deriv ?_
  have r := hr t
  unfold y3
  push_cast
  linear_combination (-35*a t^2*a1 t^3*m^5*u t^7/8 + 5*a t*a1 t*a2 t*m^3*u t^5/2 + 5*a1 t^3*m^3*u t^5/8 - a3 t*m*u t^3/4) * r

/-- 補題（中）：y₃′ = 2(Mx₄ − kz₄) -/
theorem y3_deriv : HasDerivAt (fun s => y3 (a s) (a1 s) (a2 s) (a3 s) m k (u s)) (2 * (m * a t * (x4 (a t) (a1 t) (a2 t) (a3 t) a4 m k (u t)) - k * (z4 (a t) (a1 t) (a2 t) (a3 t) a4 m k (u t)))) t := by
  have e : (fun s => y3 (a s) (a1 s) (a2 s) (a3 s) m k (u s)) = fun s => (-5*k*m^3/16) * (a1 s ^ 3 * u s ^ 7) + k*m/8 * (a3 s ^ 1 * u s ^ 5) + 35*k*m^5/16 * ((a s ^ 2 * a1 s ^ 3) * u s ^ 9) + (-5*k*m^3/4) * (((a s ^ 1 * a1 s ^ 1) * a2 s ^ 1) * u s ^ 7) := by
    funext s; unfold y3; ring
  rw [e]
  refine (((((((h1 t).pow 3).mul ((hu t).pow 7)).const_mul (-5*k*m^3/16)).add
      (((h3.pow 1).mul ((hu t).pow 5)).const_mul (k*m/8))).add
      (((((h t).pow 2).mul ((h1 t).pow 3)).mul ((hu t).pow 9)).const_mul (35*k*m^5/16))).add
      ((((((h t).pow 1).mul ((h1 t).pow 1)).mul ((h2 t).pow 1)).mul ((hu t).pow 7)).const_mul (-5*k*m^3/4))).congr_deriv ?_
  have r := hr t
  unfold x4 z4
  push_cast
  linear_combination (0) * r

end

/-- 定理（重）：展開の代数の関係：0 次の向き、長さ |s|² = 1（4 次まで）、エネルギーの 2 次と 4 次 -/
theorem algebra (a a1 a2 a3 a4 m k u : ℝ) (hr : u ^ 2 * (k ^ 2 + m ^ 2 * a ^ 2) = 1) :
    m * a * x0 a m k u - k * z0 a m k u = 0 ∧
    x0 a m k u ^ 2 + z0 a m k u ^ 2 = 1 ∧
    2 * (x0 a m k u * x2 a a1 a2 m k u + z0 a m k u * z2 a a1 a2 m k u) + y1 a a1 m k u ^ 2 = 0 ∧
    2 * (x0 a m k u * x4 a a1 a2 a3 a4 m k u + z0 a m k u * z4 a a1 a2 a3 a4 m k u) + x2 a a1 a2 m k u ^ 2 + z2 a a1 a2 m k u ^ 2 + 2 * y1 a a1 m k u * y3 a a1 a2 a3 m k u = 0 ∧
    k * x2 a a1 a2 m k u + m * a * z2 a a1 a2 m k u = E2 a a1 m u ∧
    k * x4 a a1 a2 a3 a4 m k u + m * a * z4 a a1 a2 a3 a4 m k u = E4 a a1 a2 a3 m u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold x0 z0
    linear_combination (0) * hr
  · unfold x0 z0
    linear_combination (1) * hr
  · unfold x0 z0 x2 z2 y1
    linear_combination (-5*a^2*a1^2*m^4*u^6/4 + a*a2*m^2*u^4/2) * hr
  · unfold x0 z0 x2 z2 y1 x4 z4 y3
    linear_combination (295*a^4*a1^4*m^8*u^12/16 - 59*a^3*a1^2*a2*m^6*u^10/4 - 53*a^2*a1^4*m^6*u^10/8 + 7*a^2*a1*a3*m^4*u^8/4 + 11*a^2*a2^2*m^4*u^8/8 + 5*a*a1^2*a2*m^4*u^8/2 - a*a4*m^2*u^6/8 - a2^2*m^2*u^6/16) * hr
  · unfold x2 z2 E2
    linear_combination (5*a^2*a1^2*m^4*u^5/8 - a*a2*m^2*u^3/4 + a1^2*m^2*u^3/8) * hr
  · unfold x4 z4 E4
    linear_combination (-1155*a^4*a1^4*m^8*u^11/128 + 231*a^3*a1^2*a2*m^6*u^9/32 + 147*a^2*a1^4*m^6*u^9/64 - 7*a^2*a1*a3*m^4*u^7/8 - 21*a^2*a2^2*m^4*u^7/32 - 21*a*a1^2*a2*m^4*u^7/32 + a*a4*m^2*u^5/16 + 21*a1^4*m^4*u^7/128 - a1*a3*m^2*u^5/16 + a2^2*m^2*u^5/32) * hr

end CFT.DiracMode
