/-
  II.5（10 の続き）：λ のどれかの方向の微分が消える C2 枠を調べるための、点の値の間の恒等式。

  P は点のデータ (p, q, r, λ₂, α, β, γ, η, f)、p = q − r、N = q² − qr + r²。
  1. `const_alg`：α = β = γ = 0、f₂ = 0、X₀α = X₁β = 0、B = 0 なら 4r²p²N = 0。
  2. `single_alg`：α = β = 0、f₀ = f₁ = f₃ = 0、γη = 0、X₀α = X₁β = 0、B = 0、e₂B = 0 なら qrp²·Q·γ = 0、Q = 12q⁴ − 39q³r + 50q²r² − 39qr³ + 12r⁴。
  3. `double_alg`：実数で γ = η = 0、f = 0、B = 0、e₀B = e₁B = 0 なら αβ = 0。α² と β² を解くと、p の符号について逆の符号になる：
       48p⁵N²M·α² = −r²A₁、48p⁵N²M·β² = q²A₂、M = 2q² + 3qr + 2r²。A₁, A₂, N, M > 0。
-/
import CFT.Cartan.SecondStageProlong

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R] (P : Pt R) (hp : P.p = P.q - P.r) (h1 : P.p * P.ip = 1) (h3 : P.r * P.ir = 1) (hh : 2 * P.h = 1)
include hp h1 h3 hh

/-- 種類：定理（中）。λ が一定（α = β = γ = 0）のときの恒等式 -/
theorem const_alg (ha : P.al = 0) (hb : P.be = 0) (hc : P.ga = 0) (hf : P.f2 = 0) (x03 : X P 0 3 = 0) (x14 : X P 1 4 = 0) (hB : BB P = 0) :
    4*P.r^2*P.p^2*(P.q^2 - P.q*P.r + P.r^2) = 0 := by
  have y03 := nX03 P h1 hh
  have y14 := nX14 P h1 h3 hh
  rw [x03] at y03
  rw [x14] at y14
  simp only [BB, ha, hb, hc, hf, hp] at y03 y14 hB ⊢
  linear_combination (P.r^3*(5*P.q^2 - 5*P.q*P.r + 2*P.r^2)) * y03 + (P.q*(2*P.q^2 - 5*P.q*P.r + 5*P.r^2)) * y14 - (2*(P.q - P.r)^2*(2*P.q - P.r)) * hB

/-- 種類：定理（中）。α = β = 0 のときの恒等式 -/
theorem single_alg (ha : P.al = 0) (hb : P.be = 0) (hce : P.ga * P.et = 0) (hf0 : P.f0 = 0) (hf1 : P.f1 = 0) (hf3 : P.f3 = 0)
    (x03 : X P 0 3 = 0) (x14 : X P 1 4 = 0) (hB : BB P = 0) (hL : Lw P 2 = 0) :
    P.q*P.r*P.p^2*(12*P.q^4 - 39*P.q^3*P.r + 50*P.q^2*P.r^2 - 39*P.q*P.r^3 + 12*P.r^4)*P.ga = 0 := by
  have y03 := nX03 P h1 hh
  have y14 := nX14 P h1 h3 hh
  rw [x03] at y03
  rw [x14] at y14
  simp only [Lw, Fin.sum_univ_seven, GB, X, BB, ha, hb, hf0, hf1, hf3, hp] at y03 y14 hB hL ⊢
  linear_combination (P.ga*(2*P.q^3*(6*P.q^4-6*P.q^3*P.r+14*P.q^2*P.r^2-7*P.q*P.r^3+7*P.r^4))) * y03
    + (P.ga*(2*P.r*(7*P.q^4-7*P.q^3*P.r+14*P.q^2*P.r^2-6*P.q*P.r^3+6*P.r^4))) * y14
    + (P.ga*(4*(P.q-P.r)*(3*P.q^4-4*P.q^3*P.r+7*P.q^2*P.r^2-3*P.q*P.r^3+3*P.r^4))) * hB
    - ((P.q-P.r)*(3*P.q^2-2*P.q*P.r+3*P.r^2)) * hL
    + (4*P.et*P.q*P.r*(P.q - P.r)^2*(P.q + P.r)*(12*P.q^6 - 48*P.q^5*P.r + 115*P.q^4*P.r^2 - 134*P.q^3*P.r^3 + 115*P.q^2*P.r^4 - 48*P.q*P.r^5 + 12*P.r^6)) * hce

end Ring

section Real

/-- N = q² − qr + r² > 0 -/
theorem N_pos {q r : ℝ} (hr : r ≠ 0) : 0 < q^2 - q*r + r^2 := by
  have e : q^2 - q*r + r^2 = ((2*q - r)^2 + 3*r^2)/4 := by ring
  rw [e]
  positivity

theorem M_pos {q r : ℝ} (hr : r ≠ 0) : 0 < 2*q^2 + 3*q*r + 2*r^2 := by
  have e : 2*q^2 + 3*q*r + 2*r^2 = ((4*q + 3*r)^2 + 7*r^2)/8 := by ring
  rw [e]
  positivity

/-- 6 次式 A₁ > 0（平方の和） -/
theorem A_pos {q r : ℝ} (hr : r ≠ 0) : 0 < 22*q^6 + 56*q^4*r^2 - 69*q^3*r^3 + 181*q^2*r^4 - 126*q*r^5 + 90*r^6 := by
  have e : 22*q^6 + 56*q^4*r^2 - 69*q^3*r^3 + 181*q^2*r^4 - 126*q*r^5 + 90*r^6
      = 22*q^6 + q^2*r^2*((112*q - 69*r)^2 + 167*r^2)/224 + r^4*((318*q - 126*r)^2 + 41364*r^2)/636 := by ring
  rw [e]
  positivity

variable (P : Pt ℝ) (hp : P.p = P.q - P.r) (h1 : P.p * P.ip = 1) (h2 : P.q * P.iq = 1) (h3 : P.r * P.ir = 1) (hh : 2 * P.h = 1)
  (hc : P.ga = 0) (he : P.et = 0) (hf2 : P.f2 = 0) (hf3 : P.f3 = 0)
  (hB : BB P = 0) (hL0 : Lw P 0 = 0) (hL1 : Lw P 1 = 0)
include hp h1 h2 h3 hh hc he hf2 hf3 hB hL0 hL1

/-- 補題（重）：γ = η = 0 のときの α² の式 -/
theorem double_a : P.al*P.be*(-48*P.q*P.p^7*(P.q^2 - P.q*P.r + P.r^2)^2*(2*P.q^2 + 3*P.q*P.r + 2*P.r^2)*P.al^2
    - P.q*P.r^2*P.p^2*(22*P.q^6 + 56*P.q^4*P.r^2 - 69*P.q^3*P.r^3 + 181*P.q^2*P.r^4 - 126*P.q*P.r^5 + 90*P.r^6)) = 0 := by
  have y03 := nX03 P h1 hh
  have y14 := nX14 P h1 h3 hh
  have y04 := nX04 P h1
  have y13 := nX13 P h1
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, -⟩ := Xl P
  simp only [Lw, Fin.sum_univ_seven, GB, BB, a0, b0, c0, a1, b1, c1, hc, he, hf2, hf3, hp] at y03 y14 y04 y13 hB hL0 hL1 ⊢
  linear_combination (P.al*P.be*(-2*(P.q - P.r)*(16*P.q^7 - 62*P.q^6*P.r + 120*P.q^5*P.r^2 - 122*P.q^4*P.r^3 + 59*P.q^3*P.r^4 + 21*P.q^2*P.r^5 - 36*P.q*P.r^6 + 18*P.r^7))) * hB
    + (P.be*(P.q*P.r*(6*P.q^4 - 18*P.q^3*P.r + 32*P.q^2*P.r^2 - 27*P.q*P.r^3 + 14*P.r^4))/2) * (2*hL0 - (4*P.al*P.q^2*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*y03 - (2*(4*P.be*P.r^2*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2)))*y04)
    + (P.al*(-4*P.q^6 + 18*P.q^5*P.r - 28*P.q^4*P.r^2 + 24*P.q^3*P.r^3 - 3*P.q^2*P.r^4 - 6*P.q*P.r^5 + 6*P.r^6)/2) * (2*hL1 - (2*(4*P.al*P.q^2*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2)))*y13 - (4*P.be*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2))*y14)

/-- 補題（重）：γ = η = 0 のときの β² の式 -/
theorem double_b : P.al*P.be*(-48*P.r*P.p^7*(P.q^2 - P.q*P.r + P.r^2)^2*(2*P.q^2 + 3*P.q*P.r + 2*P.r^2)*P.be^2
    + P.q^2*P.r*P.p^2*(90*P.q^6 - 126*P.q^5*P.r + 181*P.q^4*P.r^2 - 69*P.q^3*P.r^3 + 56*P.q^2*P.r^4 + 22*P.r^6)) = 0 := by
  have y03 := nX03 P h1 hh
  have y14 := nX14 P h1 h3 hh
  have y04 := nX04 P h1
  have y13 := nX13 P h1
  obtain ⟨⟨a0, b0, c0⟩, ⟨a1, b1, c1⟩, -⟩ := Xl P
  simp only [Lw, Fin.sum_univ_seven, GB, BB, a0, b0, c0, a1, b1, c1, hc, he, hf2, hf3, hp] at y03 y14 y04 y13 hB hL0 hL1 ⊢
  linear_combination (P.al*P.be*(2*P.q*(P.q - P.r)*(18*P.q^6 - 56*P.q^5*P.r + 121*P.q^4*P.r^2 - 153*P.q^3*P.r^3 + 130*P.q^2*P.r^4 - 64*P.q*P.r^5 + 18*P.r^6))) * hB
    + (P.be*(-6*P.q^6 + 6*P.q^5*P.r + 3*P.q^4*P.r^2 - 24*P.q^3*P.r^3 + 28*P.q^2*P.r^4 - 18*P.q*P.r^5 + 4*P.r^6)/2) * (2*hL0 - (4*P.al*P.q^2*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2))*y03 - (2*(4*P.be*P.r^2*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2)))*y04)
    + (P.al*(-P.q*P.r*(14*P.q^4 - 27*P.q^3*P.r + 32*P.q^2*P.r^2 - 18*P.q*P.r^3 + 6*P.r^4))/2) * (2*hL1 - (2*(4*P.al*P.q^2*(3*P.q^2 - 3*P.q*P.r + 2*P.r^2)))*y13 - (4*P.be*(2*P.q^2 - 3*P.q*P.r + 3*P.r^2))*y14)

/-- 種類：定理（重）。実数で γ = η = 0、f₂ = f₃ = 0、B = 0、e₀B = e₁B = 0 なら αβ = 0。α² と β² が p の符号について逆の符号を要求する -/
theorem double_alg : P.al * P.be = 0 := by
  by_contra hab
  have p0 : P.p ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have q0 : P.q ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have r0 : P.r ≠ 0 := left_ne_zero_of_mul_eq_one h3
  have ea := (mul_eq_zero.1 (double_a P hp h1 h2 h3 hh hc he hf2 hf3 hB hL0 hL1)).resolve_left hab
  have eb := (mul_eq_zero.1 (double_b P hp h1 h2 h3 hh hc he hf2 hf3 hB hL0 hL1)).resolve_left hab
  have hN := N_pos (q := P.q) r0
  have hM := M_pos (q := P.q) r0
  have hA := A_pos (q := P.q) r0
  have hA' := A_pos (q := P.r) q0
  have a0 : P.al ≠ 0 := left_ne_zero_of_mul hab
  have b0 : P.be ≠ 0 := right_ne_zero_of_mul hab
  have ea' : P.p^5*(48*(P.q^2 - P.q*P.r + P.r^2)^2*(2*P.q^2 + 3*P.q*P.r + 2*P.r^2)*P.al^2)
      = -(P.r^2*(22*P.q^6 + 56*P.q^4*P.r^2 - 69*P.q^3*P.r^3 + 181*P.q^2*P.r^4 - 126*P.q*P.r^5 + 90*P.r^6)) := by
    refine mul_left_cancel₀ (mul_ne_zero q0 (pow_ne_zero 2 p0)) ?_
    linear_combination -ea
  have eb' : P.p^5*(48*(P.q^2 - P.q*P.r + P.r^2)^2*(2*P.q^2 + 3*P.q*P.r + 2*P.r^2)*P.be^2)
      = P.q^2*(22*P.r^6 + 56*P.r^4*P.q^2 - 69*P.r^3*P.q^3 + 181*P.r^2*P.q^4 - 126*P.r*P.q^5 + 90*P.q^6) := by
    refine mul_left_cancel₀ (mul_ne_zero r0 (pow_ne_zero 2 p0)) ?_
    linear_combination -eb
  have s1 : 0 < 48*(P.q^2 - P.q*P.r + P.r^2)^2*(2*P.q^2 + 3*P.q*P.r + 2*P.r^2)*P.al^2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hN 2)) hM) (by positivity)
  have s2 : 0 < 48*(P.q^2 - P.q*P.r + P.r^2)^2*(2*P.q^2 + 3*P.q*P.r + 2*P.r^2)*P.be^2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hN 2)) hM) (by positivity)
  have t1 : 0 < P.r^2*(22*P.q^6 + 56*P.q^4*P.r^2 - 69*P.q^3*P.r^3 + 181*P.q^2*P.r^4 - 126*P.q*P.r^5 + 90*P.r^6) := mul_pos (by positivity) hA
  have t2 : 0 < P.q^2*(22*P.r^6 + 56*P.r^4*P.q^2 - 69*P.r^3*P.q^3 + 181*P.r^2*P.q^4 - 126*P.r*P.q^5 + 90*P.q^6) := mul_pos (by positivity) hA'
  have u1 : P.p^5 < 0 := by
    by_contra hc'
    have := mul_nonneg (not_lt.1 hc') s1.le
    linarith
  have u2 : 0 < P.p^5 := by
    by_contra hc'
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc') s2.le
    linarith
  exact lt_asymm u1 u2

end Real

end CFT.Cartan.Jet

