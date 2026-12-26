/-
  II.5 の段 2c（続き）：γ、η、λ の行と e₀B の短い式。
-/
import CFT.Cartan.SecondStageJetTorsionA

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K]

variable [CharZero K]

theorem TP_6 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    2 * P.p ^ 0 * P.q ^ 2 * P.r ^ 3 * Tw P E 0 1 5 = NN P E 6 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-2*q^3*r^4*(q^2 + 3*r^2)*(3*q^2 - 3*q*r + 2*r^2))*(et*ga^2)) * u 2 1 0 + ((-2*(q - r)^3*q^5*r*(6*q^2 - 6*q*r + 5*r^2))*(al^2*et) + (-2*(q - r)^3*q^3*r^2*(2*q - r)*(2*q^2 - 3*q*r + 3*r^2))*(al*be*ga) + (-2*(q - r)^4*q^2*r^2*(2*q - r))*(be*f0)) * u 0 0 2 + ((-2*(q - r)^2*q^2*r^3*(3*q^4 + 3*q^3*r + 3*q^2*r^2 - q*r^3 + r^4))*(et*ga^2) + (4*(q - r)^2*q^4*r^5)*(et^3) + (2*(q - r)^2*q^2*r^3*(q^2 + q*r + r^2))*(et*f2)) * u 2 0 0 + ((2*q^3*r^4*(3*q^2 + r^2)*(2*q^2 - 3*q*r + 3*r^2))*(et*ga^2)) * u 2 0 1 + ((2*(q - r)^3*q*r^4*(q - 2*r)*(3*q^2 - 3*q*r + 2*r^2))*(al*be*ga) + (2*(q - r)^4*q*r^3*(q - 2*r))*(al*f1)) * u 0 2 0 + ((-2*(q - r)^2*q*r^3*(6*q^5 - 3*q^4*r + 5*q^3*r^2 + 2*q^2*r^3 + 2*r^5))*(al*be*ga) + (2*(q - r)^3*q*r^4*(q + r))*(al*f1) + (2*(q - r)^3*q^2*r^5*(3*q - 2*r))*(be^2*et) + (-2*(q - r)^3*q*r^3)*(E 0 1)) * u 0 1 0 + ((-2*(q - r)^3*q^4*r^3*(2*q - 3*r))*(al^2*et) + (2*(q - r)^2*q^2*r^2*(2*q^5 + 2*q^3*r^2 + 5*q^2*r^3 - 3*q*r^4 + 6*r^5))*(al*be*ga) + (-2*(q - r)^3*q^3*r^2*(q + r))*(be*f0) + (2*(q - r)^3*q^2*r^2)*(E 1 0)) * u 0 0 1 + ((-4*(q - r)^2*q^4*r^3*(3*q^2 - 3*q*r + r^2))*(et^3)) * u 1 0 0 + ((-2*(q - r)*q^3*r*(2*q^2 - 2*q*r + r^2))*(et*l2) + (-2*(q - r)^2*q^3*r*(2*q^2 - r^2))*(et)) * h * u 2 0 2 + ((-(q - r)*q^3*r*(2*q^2 - 2*q*r + r^2))*(et*l2) + (-(q - r)^2*q^3*r*(2*q^2 - r^2))*(et)) * hh + ((-2*(q - r)^3*q^2*r^2*(2*q^2 - 3*q*r + 3*r^2))*(al*f1) + (2*(q - r)^3*q*r^3*(3*q^2 - 3*q*r + 2*r^2))*(be*f0)) * u 0 1 1 + ((-2*(q - r)*q^2*r^4*(3*q^2 - 3*q*r + 2*r^2))*(f3*ga)) * u 1 1 0 + ((2*(q - r)*q^3*r^3*(2*q^2 - 3*q*r + 3*r^2))*(f3*ga)) * u 1 0 1 + ((2*(q - r)*q^2*r^4)*(et*l2) + (2*(q - r)^2*q^2*r^4)*(et)) * h * u 2 0 0 + (((q - r)*q^2*r^4)*(et*l2) + ((q - r)^2*q^2*r^4)*(et)) * hh

theorem TP_7 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 1 * Tw P E 0 2 5 = NN P E 7 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((q^2*(2*q - r)*(2*q^2 - 3*q*r + 3*r^2))*(al*ga^2) + ((q - r)*q*(2*q - r))*(f0*ga)) * u 0 0 2 + ((q*r^2*(3*q^2 - 3*q*r + 2*r^2))*(be*et*ga) + ((q - r)*q*r)*(et*f1)) * u 0 1 0 + ((q*r^2*(q^2 - 6*q*r + 3*r^2))*(al*ga^2) + (q*(2*q^2 - 3*q*r + 3*r^2))*(al*f2) + (2*q^3 - 2*q^2*r + 3*q*r^2 + r^3)*(f0*ga) + ((q - r))*(E 2 0)) * u 0 0 1

theorem TP_8 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 1 * P.r ^ 0 * Tw P E 1 2 5 = NN P E 8 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((r^2*(q - 2*r)*(3*q^2 - 3*q*r + 2*r^2))*(be*ga^2) + ((q - r)*r*(q - 2*r))*(f1*ga)) * u 0 2 0 + ((-q^2*r*(3*q^2 - 6*q*r + r^2))*(be*ga^2) + (r*(3*q^2 - 3*q*r + 2*r^2))*(be*f2) + (q^3 + 3*q^2*r - 2*q*r^2 + 2*r^3)*(f1*ga) + ((q - r))*(E 2 1)) * u 0 1 0 + ((-q^2*r*(2*q^2 - 3*q*r + 3*r^2))*(al*et*ga) + (-(q - r)*q*r)*(et*f0)) * u 0 0 1

theorem TP_9 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 2 * P.q ^ 2 * P.r ^ 2 * Tw P E 0 1 6 = NN P E 9 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-(q - r)^2*q^3*r*(5*q^2 - 4*q*r + 2*r^2)*(6*q^2 - 6*q*r + 5*r^2))*(al^2*ga)) * u 0 1 2 + ((-3*q^5*r^3*(5*q^2 - 4*q*r + 2*r^2))*(ga^3) + (-q^3*r^3*(q^2 + 3*r^2)*(3*q^2 - 6*q*r + 4*r^2))*(et^2*ga) + (q^3*r^3*(5*q^2 - 4*q*r + 2*r^2))*(f2*ga)) * u 2 1 0 + ((-q^3*r^3*(2*q^2 - 4*q*r + 5*r^2)*(4*q^2 - 2*q*r + r^2))*(ga^3) + (-q^3*r^2*(4*q^5 - 24*q^4*r + 36*q^3*r^2 - 23*q^2*r^3 + 6*q*r^4 - 3*r^5))*(et^2*ga) + (q^3*r^3*(2*q^2 - 4*q*r + 5*r^2))*(f2*ga)) * u 2 0 1 + (((q - r)^3*q*r^3*(q - 2*r)*(3*q^2 - 6*q*r + 4*r^2))*(al*be*et) + (-(q - r)^2*q^2*r^4*(5*q^2 - 4*q*r + 2*r^2))*(be^2*ga) + (-(q - r)^2*q*r^3*(5*q^2 - 7*q*r + 3*r^2))*(be*f1)) * u 0 2 0 + (((q - r)^2*q^4*r^2*(2*q^2 - 4*q*r + 5*r^2))*(al^2*ga) + (-(q - r)^3*q^3*r*(2*q - r)*(4*q^2 - 6*q*r + 3*r^2))*(al*be*et) + (-(q - r)^2*q^3*r*(3*q^2 - 7*q*r + 5*r^2))*(al*f0)) * u 0 0 2 + ((-2*(q - r)*q^2*r^3*(3*q^2 - 3*q*r + r^2)*(5*q^2 - 4*q*r + 2*r^2))*(et^2*ga) + (-(q - r)*q^2*r^3*(3*q^2 - 6*q*r + 4*r^2))*(et*f3)) * u 1 1 0 + ((-q*r*(2*q^2 - 2*q*r + r^2)*(5*q^2 - 4*q*r + 2*r^2))*(ga*l2) + (-(q - r)*q*r*(2*q^2 - r^2)*(5*q^2 - 4*q*r + 2*r^2))*(ga)) * h * u 2 1 2 + ((-q*r*(2*q^2 - 2*q*r + r^2)*(5*q^2 - 4*q*r + 2*r^2)/2)*(ga*l2) + (-(q - r)*q*r*(2*q^2 - r^2)*(5*q^2 - 4*q*r + 2*r^2)/2)*(ga)) * hh + ((-(q - r)^2*q^3*r*(6*q^4 - 10*q^3*r + 29*q^2*r^2 - 25*q*r^3 + 15*r^4))*(al^2*ga) + ((q - r)^2*q^2*r*(10*q^5 - 18*q^4*r + 13*q^3*r^2 + 10*q^2*r^3 - 15*q*r^4 + 6*r^5))*(al*be*et) + (-(q - r)^2*q^3*r*(2*q^2 - 3*q*r + 2*r^2))*(al*f0) + ((q - r)^2*q^3*r^3*(2*q^2 - 4*q*r + 5*r^2))*(be^2*ga) + (-(q - r)^2*q^3*r)*(E 0 0)) * u 0 0 1 + ((-(q - r)^2*q*r^2*(6*q^5 - 15*q^4*r + 10*q^3*r^2 + 13*q^2*r^3 - 18*q*r^4 + 10*r^5))*(al*be*et) + (-(q - r)^2*q*r^3*(5*q^4 - 21*q^3*r + 33*q^2*r^2 - 26*q*r^3 + 6*r^4))*(be^2*ga) + (-(q - r)^2*q*r^3*(2*q^2 - 3*q*r + 2*r^2))*(be*f1) + (-(q - r)^2*q*r^3)*(E 1 1)) * u 0 1 0 + ((-q^3*r*(2*q^2 - 4*q*r + 5*r^2))*(ga*l2) + (-(q - r)*q^3*r*(2*q^2 - 4*q*r + 5*r^2))*(ga)) * h * u 2 0 1 + ((-q^3*r*(2*q^2 - 4*q*r + 5*r^2)/2)*(ga*l2) + (-(q - r)*q^3*r*(2*q^2 - 4*q*r + 5*r^2)/2)*(ga)) * hh + (((q - r)*q^3*r^2*(4*q^2 - 6*q*r + 3*r^2))*(et*f3)) * u 1 0 1

theorem TP_10 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 2 * P.r ^ 1 * Tw P E 0 2 6 = NN P E 10 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((q^4*(2*q - r)*(4*q^2 - 6*q*r + 3*r^2))*(al*et*ga)) * u 0 0 2 + ((q^3*(2*q^4 - 4*q^3*r + 19*q^2*r^2 - 15*q*r^3 + 3*r^4))*(al*et*ga) + (q^3*(4*q^2 - 6*q*r + 3*r^2))*(al*f3) + (q^3*(5*q^2 - 6*q*r + 3*r^2))*(et*f0)) * u 0 0 1 + ((q*r^3*(q - 2*r)*(5*q^2 - 4*q*r + 2*r^2))*(be*ga^2) + (-q*r^3*(q - 2*r))*(f1*ga)) * u 0 2 0 + ((-(q - r)*q*r^2*(10*q^3 - q^2*r - 2*r^3))*(be*ga^2) + (q^3*r^2*(3*q^2 - 6*q*r + 4*r^2))*(be*et^2) + (q*r^2*(5*q^2 - 4*q*r + 2*r^2))*(be*f2) + (q*r^2*(7*q^2 - 5*q*r + 3*r^2))*(f1*ga) + (-q*r^2)*(E 2 1)) * u 0 1 0

theorem TP_11 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 1 * P.r ^ 2 * Tw P E 1 2 6 = NN P E 11 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, NN, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((q^3*r*(2*q - r)*(2*q^2 - 4*q*r + 5*r^2))*(al*ga^2) + (q^3*r*(2*q - r))*(f0*ga)) * u 0 0 2 + (((q - r)*q^2*r*(2*q^3 + q*r^2 - 10*r^3))*(al*ga^2) + (-q^2*r^3*(4*q^2 - 6*q*r + 3*r^2))*(al*et^2) + (q^2*r*(2*q^2 - 4*q*r + 5*r^2))*(al*f2) + (q^2*r*(3*q^2 - 5*q*r + 7*r^2))*(f0*ga) + (q^2*r)*(E 2 0)) * u 0 0 1 + ((r^4*(q - 2*r)*(3*q^2 - 6*q*r + 4*r^2))*(be*et*ga)) * u 0 2 0 + ((-r^3*(3*q^4 - 15*q^3*r + 19*q^2*r^2 - 4*q*r^3 + 2*r^4))*(be*et*ga) + (r^3*(3*q^2 - 6*q*r + 4*r^2))*(be*f3) + (r^3*(3*q^2 - 6*q*r + 5*r^2))*(et*f1)) * u 0 1 0

theorem TlP_010 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 1 0 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-(q - r)^2*q*r^2)*(et*ga)) * u 2 0 0

theorem TlP_011 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 1 1 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination (((q - r)^2*q^2*r)*(et*ga)) * u 2 0 0

theorem TlP_012 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 1 2 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-(q - r)^3*q*r)*(et*ga)) * u 2 0 0

theorem TlP_020 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 2 0 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-q^2*r*(2*q^2 - 3*q*r + 3*r^2))*(al*ga) + (-(q - r)*q*r)*(f0)) * u 0 0 1

theorem TlP_021 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 2 1 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((q^3*(2*q^2 - 3*q*r + 3*r^2))*(al*ga) + ((q - r)*q^2)*(f0)) * u 0 0 1

theorem TlP_022 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 0 2 2 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-(q - r)*q^2*(2*q^2 - 3*q*r + 3*r^2))*(al*ga) + (-(q - r)^2*q)*(f0)) * u 0 0 1

theorem TlP_120 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 1 2 0 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-r^3*(3*q^2 - 3*q*r + 2*r^2))*(be*ga) + (-(q - r)*r^2)*(f1)) * u 0 1 0

theorem TlP_121 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 1 2 1 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((q*r^2*(3*q^2 - 3*q*r + 2*r^2))*(be*ga) + ((q - r)*q*r)*(f1)) * u 0 1 0

theorem TlP_122 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Tw P E 1 2 2 = 0 := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Tw, DX, X, brw, Fin.sum_univ_three] at *
  subst h0
  linear_combination ((-(q - r)*r^2*(3*q^2 - 3*q*r + 2*r^2))*(be*ga) + (-(q - r)^2*r)*(f1)) * u 0 1 0

theorem LP_0 {P : Pt K} (hP : Ok P) (E : Fin 3 → Fin 4 → K) :
    1 * P.p ^ 0 * P.q ^ 0 * P.r ^ 0 * Lw P 0 = NL P := by
  obtain ⟨h0, h1, h2, h3, hh, p0, q0, r0⟩ := hP
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 0 p0) (pow_ne_zero 0 q0)) (pow_ne_zero 0 r0)) ?_
  have u := upow h1 h2 h3
  clear p0 q0 r0 h1 h2 h3
  obtain ⟨h, p, q, r, ip, iq, ir, l2, al, be, ga, et, f0, f1, f2, f3⟩ := P
  simp only [Lw, NL, GB, X, Fin.sum_univ_seven] at *
  subst h0
  linear_combination ((4*q^2*r^2*(3*q^2 - 3*q*r + 2*r^2)*(4*q^2 - 2*q*r + r^2))*(al*ga^2) + (8*(q - r)*q^4*r*(3*q^2 - 3*q*r + 2*r^2))*(al*et^2) + (-4*q^2*r^2*(3*q^2 - 3*q*r + 2*r^2))*(al*f2) + (4*q^2*r^2*(q^2 + 3*r^2)*(2*q^2 - 3*q*r + 3*r^2))*(be*et*ga)) * u 2 0 0 + ((-4*q^3*r*(2*q^2 - 3*q*r + 3*r^2)*(2*q^2 - q*r + 2*r^2))*(al*ga^2) + (-12*(q - r)^2*q^3*r*(4*q^2 - 6*q*r + 3*r^2))*(al*et^2) + (-4*(q - r)*q^2*r*(2*q^2 - q*r + 2*r^2))*(f0*ga)) * u 0 0 1 + ((4*q^2*(3*q^2 - 3*q*r + 2*r^2))*(al*l2) + (4*(q - r)*q^2*(3*q^2 - 3*q*r + 2*r^2))*(al)) * h * u 2 0 0 + ((2*q^2*(3*q^2 - 3*q*r + 2*r^2))*(al*l2) + (2*(q - r)*q^2*(3*q^2 - 3*q*r + 2*r^2))*(al)) * hh + ((-12*(q - r)^2*q*r^3*(5*q^2 - 4*q*r + 2*r^2))*(be*et*ga) + (12*(q - r)^2*q*r^3)*(et*f1)) * u 0 1 0 + ((4*(q - r)*q*r^2*(2*q^2 - 3*q*r + 3*r^2))*(be*f3)) * u 1 0 0

end CFT.Cartan.Jet
