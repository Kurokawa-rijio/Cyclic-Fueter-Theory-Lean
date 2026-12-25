import CFT.Spherical.CapKretschmannBlowup
import CFT.Quantum.ConformalTrace

/-!
# 計量 a(η)²(−dη² + dΩ₃) の曲率：Levi-Civita の公式から R・Gauss–Bonnet の密度・□ を出す（V.7 の部品）

座標 η, χ, θ, φ。a は η だけの関数、X = sin χ、Y = cos χ。N = A = a、面積半径 a sin χ の球対称な計量として、
既存の Ricci（`CFT.S4`）と Kretschmann スカラー（`CFT.S5K`）の一般の式に入れる。
E = R_abcd² − 4R_ab² + R²（Gauss–Bonnet の密度）。
-/

namespace CFT.FRWCurvature

open CFT.S4 CFT.Propagation

variable {S : Type*} [Field S] [CharZero S] (d : Fin 4 → Derivation ℤ S S)

/-- a = a(η)、X = sin χ、Y = cos χ の微分（定義） -/
structure Frame (a a1 a2 X Y : S) : Prop where
  h1 : d 0 a = a1
  h2 : d 0 a1 = a2
  ha1 : d 1 a = 0
  ha11 : d 1 a1 = 0
  hX0 : d 0 X = 0
  hX1 : d 1 X = Y
  hY0 : d 0 Y = 0
  hY1 : d 1 Y = -X
  hY : X ^ 2 + Y ^ 2 = 1

section Gen
variable (N A R s c : S)

set_option maxHeartbeats 0 in
/-- 補題（中）：角度の成分をまたぐ Ricci は 0 -/
theorem ric_off (H : SphD d N A R s c) :
    Ric d (GD d N A R s c) 0 2 = 0 ∧
    Ric d (GD d N A R s c) 0 3 = 0 ∧
    Ric d (GD d N A R s c) 1 2 = 0 ∧
    Ric d (GD d N A R s c) 1 3 = 0 ∧
    Ric d (GD d N A R s c) 2 3 = 0 ∧
    Ric d (GD d N A R s c) 2 0 = 0 ∧
    Ric d (GD d N A R s c) 3 0 = 0 ∧
    Ric d (GD d N A R s c) 2 1 = 0 ∧
    Ric d (GD d N A R s c) 3 1 = 0 ∧
    Ric d (GD d N A R s c) 3 2 = 0 := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, comm⟩ := H
  have iN := fun i => deriv_inv (d i) N hN
  have iA := fun i => deriv_inv (d i) A hA
  have iR := fun i => deriv_inv (d i) R hR
  have is := fun i => deriv_inv (d i) s hs
  have z : ∀ f, d 2 f = 0 → d 3 f = 0 → ∀ j, d 2 (d j f) = 0 ∧ d 3 (d j f) = 0 := fun f h2 h3 j =>
    ⟨by rw [comm 2 j f, h2, map_zero], by rw [comm 3 j f, h3, map_zero]⟩
  obtain ⟨zN20, zN30⟩ := z N N2 N3 0
  obtain ⟨zN21, zN31⟩ := z N N2 N3 1
  obtain ⟨zA20, zA30⟩ := z A A2 A3 0
  obtain ⟨zA21, zA31⟩ := z A A2 A3 1
  obtain ⟨zR20, zR30⟩ := z R R2 R3 0
  obtain ⟨zR21, zR31⟩ := z R R2 R3 1
  have kN := comm 1 0 N
  have kA := comm 1 0 A
  have kR := comm 1 0 R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [Ric, GD, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, map_zero,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    iN, iA, iR, is, N2, N3, A2, A3, R2, R3,
    s0, s1, s2, s3, c0, c1, c2, c3, zN20, zN30, zN21, zN31, zA20, zA30, zA21, zA31, zR20, zR30, zR21, zR31,
    kN, kA, kR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
  ring

set_option maxHeartbeats 0 in
/-- 補題（中）：Ricci の対称性（1 0 成分） -/
theorem ric_10 (H : SphD d N A R s c) : Ric d (GD d N A R s c) 1 0 = Ric d (GD d N A R s c) 0 1 := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, comm⟩ := H
  have iN := fun i => deriv_inv (d i) N hN
  have iA := fun i => deriv_inv (d i) A hA
  have iR := fun i => deriv_inv (d i) R hR
  have is := fun i => deriv_inv (d i) s hs
  have z : ∀ f, d 2 f = 0 → d 3 f = 0 → ∀ j, d 2 (d j f) = 0 ∧ d 3 (d j f) = 0 := fun f h2 h3 j =>
    ⟨by rw [comm 2 j f, h2, map_zero], by rw [comm 3 j f, h3, map_zero]⟩
  obtain ⟨zN20, zN30⟩ := z N N2 N3 0
  obtain ⟨zN21, zN31⟩ := z N N2 N3 1
  obtain ⟨zA20, zA30⟩ := z A A2 A3 0
  obtain ⟨zA21, zA31⟩ := z A A2 A3 1
  obtain ⟨zR20, zR30⟩ := z R R2 R3 0
  obtain ⟨zR21, zR31⟩ := z R R2 R3 1
  have kN := comm 1 0 N
  have kA := comm 1 0 A
  have kR := comm 1 0 R
  simp only [Ric, GD, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, map_zero,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    iN, iA, iR, is, N2, N3, A2, A3, R2, R3,
    s0, s1, s2, s3, c0, c1, c2, c3, zN20, zN30, zN21, zN31, zA20, zA30, zA21, zA31, zR20, zR30, zR21, zR31,
    kN, kA, kR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  ring

end Gen

variable (a a1 a2 X Y s c : S)

set_option maxHeartbeats 0 in
theorem ric_00 (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    Ric d (GD d a a (a * X) s c) 0 0 = -3 * a2 * a⁻¹ + 3 * a1 ^ 2 * a⁻¹ ^ 2 := by
  rw [S4.ricD_00 d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ H.hs
  generalize a⁻¹ = i at hi ⊢
  generalize X⁻¹ = x at hx ⊢
  generalize s⁻¹ = q at hq ⊢
  linear_combination (2*a1^2*i^2 - 2*a2*i) * hx

set_option maxHeartbeats 0 in
theorem ric_11 (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    Ric d (GD d a a (a * X) s c) 1 1 = a2 * a⁻¹ + a1 ^ 2 * a⁻¹ ^ 2 + 2 := by
  rw [S4.ricD_11 d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ H.hs
  generalize a⁻¹ = i at hi ⊢
  generalize X⁻¹ = x at hx ⊢
  generalize s⁻¹ = q at hq ⊢
  linear_combination (2*X*a1^2*i^2*x + 2*X*x - a1^2*i^2 + a2*i) * hi + (2*a1^2*i^2 + 2) * hx

set_option maxHeartbeats 0 in
theorem ric_22 (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    Ric d (GD d a a (a * X) s c) 2 2 = (a2 * a⁻¹ + a1 ^ 2 * a⁻¹ ^ 2 + 2) * X ^ 2 := by
  rw [S4.ricD_22 d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ H.hs
  generalize a⁻¹ = i at hi ⊢
  generalize X⁻¹ = x at hx ⊢
  generalize s⁻¹ = q at hq ⊢
  linear_combination (X^2*a*i + X^2*a2*i + X^2 - Y^2*a*i - Y^2) * hi + (-1) * hY

set_option maxHeartbeats 0 in
theorem ric_33 (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    Ric d (GD d a a (a * X) s c) 3 3 = (a2 * a⁻¹ + a1 ^ 2 * a⁻¹ ^ 2 + 2) * X ^ 2 * s ^ 2 := by
  rw [S4.ricD_33 d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ H.hs
  generalize a⁻¹ = i at hi ⊢
  generalize X⁻¹ = x at hx ⊢
  generalize s⁻¹ = q at hq ⊢
  linear_combination (X^2*a*i*s^2 + X^2*a2*i*s^2 + X^2*s^2 - Y^2*a*i*s^2 - Y^2*s^2) * hi + (-s^2) * hY

set_option maxHeartbeats 0 in
theorem scalar_curvature (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    Rsc d (giD a a (a * X) s) (GD d a a (a * X) s c) = 6 * (a2 + a) * a⁻¹ ^ 3 := by
  rw [S4.rscD d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ H.hs
  generalize a⁻¹ = i at hi ⊢
  generalize X⁻¹ = x at hx ⊢
  generalize s⁻¹ = q at hq ⊢
  linear_combination (4*X*i^2*x - 2*Y^2*a*i^3*x^2 - 2*Y^2*i^2*x^2 - 6*i^2) * hi + (2*X*a1^2*i^4*x + 2*X*i^2*x + 2*a1^2*i^4 + 4*a2*i^3 + 6*i^2) * hx + (-2*i^2*x^2) * hY

set_option maxHeartbeats 0 in
theorem kretschmann (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    S5K.KretD d ![-a ^ 2, a ^ 2, (a * X) ^ 2, (a * X) ^ 2 * s ^ 2] ![-(a⁻¹ ^ 2), a⁻¹ ^ 2, (a * X)⁻¹ ^ 2, (a * X)⁻¹ ^ 2 * s⁻¹ ^ 2]
      (GD d a a (a * X) s c) = 12 * a⁻¹ ^ 4 * ((a2 * a⁻¹ - a1 ^ 2 * a⁻¹ ^ 2) ^ 2 + (a1 ^ 2 * a⁻¹ ^ 2 + 1) ^ 2) := by
  rw [S5K.kretD d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ H.hs
  generalize a⁻¹ = i at hi ⊢
  generalize X⁻¹ = x at hx ⊢
  generalize s⁻¹ = q at hq ⊢
  linear_combination (-8*X^2*Y^2*a*a1^2*i^7*x^4 - 8*X^2*Y^2*a1^2*i^6*x^4 + 8*X^2*a*i^5*x^2 + 16*X^2*a1^2*i^6*x^2 + 8*X^2*i^4*x^2 + 4*Y^4*a^3*i^7*x^4 + 4*Y^4*a^2*i^6*x^4 + 4*Y^4*a*i^5*x^4 + 4*Y^4*i^4*x^4 - 16*Y^2*a*a1^2*i^7*x^2 - 8*Y^2*a*i^5*x^4 + 16*Y^2*a1^2*i^6*x^2 - 8*Y^2*i^4*x^4) * hi + (4*X^3*a1^4*i^8*x^3 + 4*X^2*a1^4*i^8*x^2 - 8*X*Y^2*a1^2*i^6*x^3 - 4*X*Y^2*i^4*x^3 + 20*X*a1^4*i^8*x - 16*X*a1^2*a2*i^7*x + 8*X*a1^2*i^6*x^3 + 24*X*a1^2*i^6*x + 8*X*a2^2*i^6*x + 4*X*i^4*x^3 + 12*X*i^4*x - 8*Y^2*a1^2*i^6*x^2 - 4*Y^2*i^4*x^2 + 20*a1^4*i^8 - 16*a1^2*a2*i^7 + 8*a1^2*i^6*x^2 + 24*a1^2*i^6 + 8*a2^2*i^6 + 4*i^4*x^2 + 12*i^4) * hx + (4*Y^2*i^4*x^4 - 8*a1^2*i^6*x^2 - 4*i^4*x^4 - 4*i^4*x^2) * hY

set_option maxHeartbeats 0 in
theorem ric_01 (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) : Ric d (GD d a a (a * X) s c) 0 1 = 0 := by
  rw [S4.ricD_01 d a a (a * X) s c H]
  obtain ⟨h1, h2, ha1, ha11, hX0, hX1, hY0, hY1, hY⟩ := F
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hX0, hX1, hY0, hY1, ha1, ha11, h1, h2, mul_inv, mul_zero, zero_mul,
    add_zero, zero_add, mul_neg, neg_zero, map_zero]
  field_simp
  ring

/-- Ricci テンソルの 2 乗 R_bc R^bc（対角な計量、定義） -/
def RicSq (gid : Fin 4 → S) (Γ : Fin 4 → Fin 4 → Fin 4 → S) : S := ∑ b, ∑ c, gid b * gid c * Ric d Γ b c ^ 2

theorem ric_sq (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    RicSq d ![-(a⁻¹ ^ 2), a⁻¹ ^ 2, (a * X)⁻¹ ^ 2, (a * X)⁻¹ ^ 2 * s⁻¹ ^ 2] (GD d a a (a * X) s c)
      = a⁻¹ ^ 4 * ((-3 * a2 * a⁻¹ + 3 * a1 ^ 2 * a⁻¹ ^ 2) ^ 2 + 3 * (a2 * a⁻¹ + a1 ^ 2 * a⁻¹ ^ 2 + 2) ^ 2) := by
  obtain ⟨z02, z03, z12, z13, z23, z20, z30, z21, z31, z32⟩ := ric_off d a a (a * X) s c H
  have z01 := ric_01 d a a1 a2 X Y s c H F
  have z10 := (ric_10 d a a (a * X) s c H).trans z01
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  have hs := H.hs
  simp only [RicSq, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [ric_00 d a a1 a2 X Y s c H F, ric_11 d a a1 a2 X Y s c H F, ric_22 d a a1 a2 X Y s c H F, ric_33 d a a1 a2 X Y s c H F,
    z01, z02, z03, z10, z12, z13, z20, z21, z23, z30, z31, z32, mul_inv]
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hq : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  have e1 : X ^ 2 * X⁻¹ ^ 2 = 1 := by rw [← mul_pow, hx, one_pow]
  have e2 : s ^ 2 * s⁻¹ ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  generalize a⁻¹ = i
  have e3 : ∀ j x' : S, (j * x') ^ 2 = j ^ 2 * x' ^ 2 := fun j x' => mul_pow j x' 2
  simp only [e3]
  generalize X⁻¹ ^ 2 = x at e1 ⊢
  generalize s⁻¹ ^ 2 = q at e2 ⊢
  linear_combination (i ^ 4 * (a2 * i + a1 ^ 2 * i ^ 2 + 2) ^ 2) * ((X ^ 2 * x + 1) * e1 + (s ^ 2 * q + 1) * (X ^ 2 * x) ^ 2 * e2 + (X ^ 2 * x + 1) * e1)

/-- Gauss–Bonnet の密度 E = R_abcd² − 4R_ab² + R²（定義） -/
def gaussBonnet (gd gid : Fin 4 → S) (gi : Fin 4 → Fin 4 → S) (Γ : Fin 4 → Fin 4 → Fin 4 → S) : S :=
  S5K.KretD d gd gid Γ - 4 * RicSq d gid Γ + Rsc d gi Γ ^ 2

/-- 時間だけの関数 f の d'Alembert 作用素 (1/√−g)∂_η(√−g g^ηη ∂_η f)、√−g = N·A·R²·s（定義） -/
def boxT (f : S) : S :=
  d 0 (a * a * (a * X) ^ 2 * s * (-(a⁻¹ ^ 2)) * d 0 f) * (a * a * (a * X) ^ 2 * s)⁻¹

/-- 定理（重・主）：計量 a(η)²(−dη² + dΩ₃) の曲率。R = 6(a″ + a)/a³、
    E = 24((a a″ − a′²)/a²)(a′²/a² + 1)/a⁴、□f = −(a²f′)′/a⁴ -/
theorem curvature (H : SphD d a a (a * X) s c) (F : Frame d a a1 a2 X Y) :
    Rsc d (giD a a (a * X) s) (GD d a a (a * X) s c) = 6 * (a2 + a) / a ^ 3 ∧
    gaussBonnet d ![-a ^ 2, a ^ 2, (a * X) ^ 2, (a * X) ^ 2 * s ^ 2] ![-(a⁻¹ ^ 2), a⁻¹ ^ 2, (a * X)⁻¹ ^ 2, (a * X)⁻¹ ^ 2 * s⁻¹ ^ 2]
      (giD a a (a * X) s) (GD d a a (a * X) s c) = 24 * ((a * a2 - a1 ^ 2) / a ^ 2) * (a1 ^ 2 / a ^ 2 + 1) / a ^ 4 ∧
    ∀ f : S, boxT d a X s f = -d 0 (a ^ 2 * d 0 f) / a ^ 4 := by
  have ha := H.hN
  have hX : X ≠ 0 := right_ne_zero_of_mul H.hR
  have hs := H.hs
  have hR := scalar_curvature d a a1 a2 X Y s c H F
  refine ⟨?_, ?_, fun f => ?_⟩
  · rw [hR]; field_simp
  · unfold gaussBonnet
    rw [kretschmann d a a1 a2 X Y s c H F, ric_sq d a a1 a2 X Y s c H F, hR]
    have e : 24 * ((a * a2 - a1 ^ 2) / a ^ 2) * (a1 ^ 2 / a ^ 2 + 1) / a ^ 4
        = 24 * ((a * a2 - a1 ^ 2) * a⁻¹ ^ 2) * (a1 ^ 2 * a⁻¹ ^ 2 + 1) * a⁻¹ ^ 4 := by
      simp only [div_eq_mul_inv, inv_pow]
    rw [e]
    have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    generalize a⁻¹ = i at hi ⊢
    linear_combination (36 * a * i ^ 5 + 72 * a2 * i ^ 5 + 36 * i ^ 4 - 24 * a2 * i ^ 5 * (a1 ^ 2 * i ^ 2 + 1)) * hi
  · unfold boxT
    have e : a * a * (a * X) ^ 2 * s * (-(a⁻¹ ^ 2)) * d 0 f = (-(X ^ 2 * s)) * (a ^ 2 * d 0 f) := by
      field_simp
      ring
    have z : d 0 (-(X ^ 2 * s)) = 0 := by
      simp [Derivation.leibniz, Derivation.leibniz_pow, F.hX0, H.s0]
    rw [e, Derivation.leibniz, z, smul_zero, add_zero, smul_eq_mul]
    field_simp
    ring

end CFT.FRWCurvature
