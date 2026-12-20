/-
  超静的な S³ 相は宇宙定数なしでは静的でないことを、可換環の上と
  開集合上の C^∞ 関数の上で述べる。

  体の上の抽象版（`CFT.VIStatic.static_S3_YM_impossible`）で体が要るのは、
  計量の成分 N、A、R、s の逆数と係数 1/2、1/4 である。ここでは逆数を
  明示的な元 iN、iA、iR、is（N·iN = 1 など）として、係数を h2（2h2 = 1）、
  k4（4k4 = 1）として置き、可換環の上で同じ計算を行う。
  実関数版では、sin χ と sin θ が消えない開集合
  U = {x | sin(x¹) ≠ 0 ∧ sin(x²) ≠ 0} 上の C^∞ 関数の環 `SmOn U` に下ろす。
  そこでは sin χ、sin θ の逆数が環の元として存在する。
  計算の道筋は体の上の版と同じである：スカラー曲率は 6/ℓ²、
  Einstein テンソルの跡は −R、YM 応力は跡ゼロなので、Einstein 方程式の
  跡を取ると矛盾する。
-/
import CFT.Foundations.SmoothOnOpenSet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace CFT.VIStaticCommRing

variable {S : Type*} [CommRing S] (d : Fin 4 → Derivation ℤ S S)

/-- Ricci テンソル R_bc（Christoffel 記号 Γ を与えて） -/
def RicU (Γ : Fin 4 → Fin 4 → Fin 4 → S) (b c : Fin 4) : S :=
  ∑ a, (d a (Γ a b c) - d c (Γ a b a)) + ∑ a, ∑ e, (Γ a a e * Γ e b c - Γ a c e * Γ e b a)

/-- スカラー曲率 R = g^{bc}R_bc -/
def RscU (gi : Fin 4 → Fin 4 → S) (Γ : Fin 4 → Fin 4 → Fin 4 → S) : S :=
  ∑ b, ∑ c, gi b c * RicU d Γ b c

/-- Einstein テンソル G_bc = R_bc − h2·g_bc·R（h2 = 1/2 で通常の形） -/
def EinU (h2 : S) (g gi : Fin 4 → Fin 4 → S) (Γ : Fin 4 → Fin 4 → Fin 4 → S)
    (b c : Fin 4) : S :=
  RicU d Γ b c - h2 * g b c * RscU d gi Γ

/-- 対角の計量 −N²dt² + A²dx² + R²(dθ² + s²dφ²) -/
def gDU (N A R s : S) : Fin 4 → Fin 4 → S :=
  ![![-N ^ 2, 0, 0, 0], ![0, A ^ 2, 0, 0], ![0, 0, R ^ 2, 0], ![0, 0, 0, R ^ 2 * s ^ 2]]

/-- 逆計量（逆数を明示的な元 iN、iA、iR、is として） -/
def giDU (N A R s iN iA iR is : S) : Fin 4 → Fin 4 → S :=
  ![![-(iN ^ 2), 0, 0, 0], ![0, iA ^ 2, 0, 0], ![0, 0, iR ^ 2, 0],
    ![0, 0, 0, iR ^ 2 * is ^ 2]]

/-- Christoffel 記号の表（逆数を明示的な元として） -/
def GDU (N A R s c iN iA iR is : S) : Fin 4 → Fin 4 → Fin 4 → S :=
  ![![![d 0 N * iN, d 1 N * iN, 0, 0], ![d 1 N * iN, d 0 A * A * iN ^ 2, 0, 0],
      ![0, 0, d 0 R * R * iN ^ 2, 0], ![0, 0, 0, d 0 R * R * s ^ 2 * iN ^ 2]],
    ![![d 1 N * N * iA ^ 2, d 0 A * iA, 0, 0], ![d 0 A * iA, d 1 A * iA, 0, 0],
      ![0, 0, -(d 1 R * R * iA ^ 2), 0], ![0, 0, 0, -(d 1 R * R * s ^ 2 * iA ^ 2)]],
    ![![0, 0, d 0 R * iR, 0], ![0, 0, d 1 R * iR, 0], ![d 0 R * iR, d 1 R * iR, 0, 0],
      ![0, 0, 0, -(s * c)]],
    ![![0, 0, 0, d 0 R * iR], ![0, 0, 0, d 1 R * iR], ![0, 0, 0, c * is],
      ![d 0 R * iR, d 1 R * iR, c * is, 0]]]

/-- 球対称の座標の仮定（逆数の存在を明示した形）。
    s = sin θ、c = cos θ で、座標 2 についての微分が ∂₂s = c、∂₂c = −s、
    他の座標については定数であること、偏微分が可換であることを含む -/
structure SphU (N A R s c iN iA iR is : S) : Prop where
  invN : N * iN = 1
  invA : A * iA = 1
  invR : R * iR = 1
  invS : s * is = 1
  N2 : d 2 N = 0
  N3 : d 3 N = 0
  A2 : d 2 A = 0
  A3 : d 3 A = 0
  R2 : d 2 R = 0
  R3 : d 3 R = 0
  s0 : d 0 s = 0
  s1 : d 1 s = 0
  s2 : d 2 s = c
  s3 : d 3 s = 0
  c0 : d 0 c = 0
  c1 : d 1 c = 0
  c2 : d 2 c = -s
  c3 : d 3 c = 0
  comm : ∀ i j f, d i (d j f) = d j (d i f)

/-- 逆数の微分：a·ia = 1 なら ∂ia = −ia²∂a。
    種類: 補題 ／ 強さ: 体の上の逆数の微分公式の可換環版 ／ 仮定: a·ia = 1 -/
theorem deriv_invU (d0 : Derivation ℤ S S) (a ia : S) (h : a * ia = 1) :
    d0 ia = -(ia ^ 2 * d0 a) := by
  have hh : d0 (a * ia) = 0 := by
    rw [h]
    exact d0.map_one_eq_zero
  rw [Derivation.leibniz] at hh
  simp only [smul_eq_mul] at hh
  have e : d0 ia = ia * (a * d0 ia) := by
    rw [← mul_assoc, show ia * a = 1 by rw [mul_comm]; exact h, one_mul]
  rw [e, show a * d0 ia = -(ia * d0 a) by linear_combination hh]
  ring

set_option maxHeartbeats 0 in
theorem ricDU_00 (N A R s c iN iA iR is : S) (H : SphU d N A R s c iN iA iR is) : RicU d (GDU d N A R s c iN iA iR is) 0 0 =
    (1 : S) * (d 0 A) * (d 0 N) * iA * iN + (-1 : S) * (d 0 (d 0 A)) * iA + (-1 : S) * (d 1 A) * N * (d 1 N) * iA ^ 3 + (2 : S) * N * (d 1 N) * (d 1 R) * iA ^ 2 * iR + (1 : S) * N * (d 1 (d 1 N)) * iA ^ 2 + (2 : S) * (d 0 N) * (d 0 R) * iN * iR + (-2 : S) * (d 0 (d 0 R)) * iR := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, comm⟩ := H
  have diN := fun i => deriv_invU (d i) N iN hN
  have diA := fun i => deriv_invU (d i) A iA hA
  have diR := fun i => deriv_invU (d i) R iR hR
  have dis := fun i => deriv_invU (d i) s is hs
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
  simp only [RicU, GDU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, map_zero,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    diN, diA, diR, dis, N2, N3, A2, A3, R2, R3,
    s0, s1, s2, s3, c0, c1, c2, c3, zN20, zN30, zN21, zN31, zA20, zA30, zA21, zA31, zR20, zR30, zR21, zR31,
    kN, kA, kR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  have hiN : N * iN = 1 := hN
  have hiA : A * iA = 1 := hA
  have hiR : R * iR = 1 := hR
  have his : s * is = 1 := hs
  linear_combination ((-1 : S) * (d 1 N) ^ 2 * iA ^ 2) * hiN

set_option maxHeartbeats 0 in
theorem ricDU_11 (N A R s c iN iA iR is : S) (H : SphU d N A R s c iN iA iR is) : RicU d (GDU d N A R s c iN iA iR is) 1 1 =
    (-1 : S) * A * (d 0 A) * (d 0 N) * iN ^ 3 + (2 : S) * A * (d 0 A) * (d 0 R) * iN ^ 2 * iR + (1 : S) * A * (d 0 (d 0 A)) * iN ^ 2 + (1 : S) * (d 1 A) * (d 1 N) * iA * iN + (2 : S) * (d 1 A) * (d 1 R) * iA * iR + (-1 : S) * (d 1 (d 1 N)) * iN + (-2 : S) * (d 1 (d 1 R)) * iR := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, comm⟩ := H
  have diN := fun i => deriv_invU (d i) N iN hN
  have diA := fun i => deriv_invU (d i) A iA hA
  have diR := fun i => deriv_invU (d i) R iR hR
  have dis := fun i => deriv_invU (d i) s is hs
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
  simp only [RicU, GDU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, map_zero,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    diN, diA, diR, dis, N2, N3, A2, A3, R2, R3,
    s0, s1, s2, s3, c0, c1, c2, c3, zN20, zN30, zN21, zN31, zA20, zA30, zA21, zA31, zR20, zR30, zR21, zR31,
    kN, kA, kR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  have hiN : N * iN = 1 := hN
  have hiA : A * iA = 1 := hA
  have hiR : R * iR = 1 := hR
  have his : s * is = 1 := hs
  linear_combination ((-1 : S) * (d 0 A) ^ 2 * iN ^ 2) * hiA

set_option maxHeartbeats 0 in
theorem ricDU_22 (N A R s c iN iA iR is : S) (H : SphU d N A R s c iN iA iR is) : RicU d (GDU d N A R s c iN iA iR is) 2 2 =
    (1 : S) * (d 0 A) * R * (d 0 R) * iA * iN ^ 2 + (1 : S) * (d 1 A) * R * (d 1 R) * iA ^ 3 + (-1 : S) * (d 0 N) * R * (d 0 R) * iN ^ 3 + (-1 : S) * (d 1 N) * R * (d 1 R) * iA ^ 2 * iN + (1 : S) * R * (d 0 (d 0 R)) * iN ^ 2 + (-1 : S) * R * (d 1 (d 1 R)) * iA ^ 2 + (1 : S) * (d 0 R) ^ 2 * iN ^ 2 + (-1 : S) * (d 1 R) ^ 2 * iA ^ 2 + (1 : S) := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, comm⟩ := H
  have diN := fun i => deriv_invU (d i) N iN hN
  have diA := fun i => deriv_invU (d i) A iA hA
  have diR := fun i => deriv_invU (d i) R iR hR
  have dis := fun i => deriv_invU (d i) s is hs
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
  simp only [RicU, GDU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, map_zero,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    diN, diA, diR, dis, N2, N3, A2, A3, R2, R3,
    s0, s1, s2, s3, c0, c1, c2, c3, zN20, zN30, zN21, zN31, zA20, zA30, zA21, zA31, zR20, zR30, zR21, zR31,
    kN, kA, kR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  have hiN : N * iN = 1 := hN
  have hiA : A * iA = 1 := hA
  have hiR : R * iR = 1 := hR
  have his : s * is = 1 := hs
  linear_combination ((1 : S)) * his

set_option maxHeartbeats 0 in
theorem ricDU_33 (N A R s c iN iA iR is : S) (H : SphU d N A R s c iN iA iR is) : RicU d (GDU d N A R s c iN iA iR is) 3 3 =
    (1 : S) * (d 0 A) * R * (d 0 R) * iA * iN ^ 2 * s ^ 2 + (1 : S) * (d 1 A) * R * (d 1 R) * iA ^ 3 * s ^ 2 + (-1 : S) * (d 0 N) * R * (d 0 R) * iN ^ 3 * s ^ 2 + (-1 : S) * (d 1 N) * R * (d 1 R) * iA ^ 2 * iN * s ^ 2 + (1 : S) * R * (d 0 (d 0 R)) * iN ^ 2 * s ^ 2 + (-1 : S) * R * (d 1 (d 1 R)) * iA ^ 2 * s ^ 2 + (1 : S) * (d 0 R) ^ 2 * iN ^ 2 * s ^ 2 + (-1 : S) * (d 1 R) ^ 2 * iA ^ 2 * s ^ 2 + (1 : S) * s ^ 2 := by
  obtain ⟨hN, hA, hR, hs, N2, N3, A2, A3, R2, R3, s0, s1, s2, s3, c0, c1, c2, c3, comm⟩ := H
  have diN := fun i => deriv_invU (d i) N iN hN
  have diA := fun i => deriv_invU (d i) A iA hA
  have diR := fun i => deriv_invU (d i) R iR hR
  have dis := fun i => deriv_invU (d i) s is hs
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
  simp only [RicU, GDU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, map_add, map_sub, map_neg, map_mul, map_zero,
    Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    diN, diA, diR, dis, N2, N3, A2, A3, R2, R3,
    s0, s1, s2, s3, c0, c1, c2, c3, zN20, zN30, zN21, zN31, zA20, zA30, zA21, zA31, zR20, zR30, zR21, zR31,
    kN, kA, kR, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
  have hiN : N * iN = 1 := hN
  have hiA : A * iA = 1 := hA
  have hiR : R * iR = 1 := hR
  have his : s * is = 1 := hs
  linear_combination ((1 : S) * c ^ 2) * his

set_option maxHeartbeats 0 in
theorem rscDU (N A R s c iN iA iR is : S) (H : SphU d N A R s c iN iA iR is) : RscU d (giDU N A R s iN iA iR is) (GDU d N A R s c iN iA iR is) =
    (-2 : S) * (d 0 A) * (d 0 N) * iA * iN ^ 3 + (4 : S) * (d 0 A) * (d 0 R) * iA * iN ^ 2 * iR + (2 : S) * (d 0 (d 0 A)) * iA * iN ^ 2 + (2 : S) * (d 1 A) * (d 1 N) * iA ^ 3 * iN + (4 : S) * (d 1 A) * (d 1 R) * iA ^ 3 * iR + (-4 : S) * (d 0 N) * (d 0 R) * iN ^ 3 * iR + (-4 : S) * (d 1 N) * (d 1 R) * iA ^ 2 * iN * iR + (-2 : S) * (d 1 (d 1 N)) * iA ^ 2 * iN + (2 : S) * (d 0 R) ^ 2 * iN ^ 2 * iR ^ 2 + (4 : S) * (d 0 (d 0 R)) * iN ^ 2 * iR + (-2 : S) * (d 1 R) ^ 2 * iA ^ 2 * iR ^ 2 + (-4 : S) * (d 1 (d 1 R)) * iA ^ 2 * iR + (2 : S) * iR ^ 2 := by
  have h00 := ricDU_00 d N A R s c iN iA iR is H
  have h11 := ricDU_11 d N A R s c iN iA iR is H
  have h22 := ricDU_22 d N A R s c iN iA iR is H
  have h33 := ricDU_33 d N A R s c iN iA iR is H
  obtain ⟨hN, hA, hR, hs, -⟩ := H
  simp only [RscU, giDU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, zero_mul, add_zero, zero_add]
  rw [h00, h11, h22, h33]
  have hiN : N * iN = 1 := hN
  have hiA : A * iA = 1 := hA
  have hiR : R * iR = 1 := hR
  have his : s * is = 1 := hs
  linear_combination ((1 : S) * (d 1 A) * (d 1 N) * iA ^ 3 * iN + (-2 : S) * (d 1 N) * (d 1 R) * iA ^ 2 * iN * iR + (-1 : S) * (d 1 (d 1 N)) * iA ^ 2 * iN) * hiN + ((-1 : S) * (d 0 A) * (d 0 N) * iA * iN ^ 3 + (2 : S) * (d 0 A) * (d 0 R) * iA * iN ^ 2 * iR + (1 : S) * (d 0 (d 0 A)) * iA * iN ^ 2) * hiA + ((1 : S) * (d 0 A) * (d 0 R) * iA * iN ^ 2 * iR * is ^ 2 * s ^ 2 + (1 : S) * (d 0 A) * (d 0 R) * iA * iN ^ 2 * iR + (1 : S) * (d 1 A) * (d 1 R) * iA ^ 3 * iR * is ^ 2 * s ^ 2 + (1 : S) * (d 1 A) * (d 1 R) * iA ^ 3 * iR + (-1 : S) * (d 0 N) * (d 0 R) * iN ^ 3 * iR * is ^ 2 * s ^ 2 + (-1 : S) * (d 0 N) * (d 0 R) * iN ^ 3 * iR + (-1 : S) * (d 1 N) * (d 1 R) * iA ^ 2 * iN * iR * is ^ 2 * s ^ 2 + (-1 : S) * (d 1 N) * (d 1 R) * iA ^ 2 * iN * iR + (1 : S) * (d 0 (d 0 R)) * iN ^ 2 * iR * is ^ 2 * s ^ 2 + (1 : S) * (d 0 (d 0 R)) * iN ^ 2 * iR + (-1 : S) * (d 1 (d 1 R)) * iA ^ 2 * iR * is ^ 2 * s ^ 2 + (-1 : S) * (d 1 (d 1 R)) * iA ^ 2 * iR) * hiR + ((1 : S) * (d 0 A) * (d 0 R) * iA * iN ^ 2 * iR * is * s + (1 : S) * (d 0 A) * (d 0 R) * iA * iN ^ 2 * iR + (1 : S) * (d 1 A) * (d 1 R) * iA ^ 3 * iR * is * s + (1 : S) * (d 1 A) * (d 1 R) * iA ^ 3 * iR + (-1 : S) * (d 0 N) * (d 0 R) * iN ^ 3 * iR * is * s + (-1 : S) * (d 0 N) * (d 0 R) * iN ^ 3 * iR + (-1 : S) * (d 1 N) * (d 1 R) * iA ^ 2 * iN * iR * is * s + (-1 : S) * (d 1 N) * (d 1 R) * iA ^ 2 * iN * iR + (1 : S) * (d 0 R) ^ 2 * iN ^ 2 * iR ^ 2 * is * s + (1 : S) * (d 0 R) ^ 2 * iN ^ 2 * iR ^ 2 + (1 : S) * (d 0 (d 0 R)) * iN ^ 2 * iR * is * s + (1 : S) * (d 0 (d 0 R)) * iN ^ 2 * iR + (-1 : S) * (d 1 R) ^ 2 * iA ^ 2 * iR ^ 2 * is * s + (-1 : S) * (d 1 R) ^ 2 * iA ^ 2 * iR ^ 2 + (-1 : S) * (d 1 (d 1 R)) * iA ^ 2 * iR * is * s + (-1 : S) * (d 1 (d 1 R)) * iA ^ 2 * iR + (1 : S) * iR ^ 2 * is * s + (1 : S) * iR ^ 2) * his

/-- 対角の計量では Einstein テンソルの跡は −R：Σ_a g^{aa}G_aa = −R。
    種類: 補題 ／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 逆数の存在（N·iN = 1 など）、2h2 = 1 -/
theorem trace_einDU (N A R s iN iA iR is h2 : S)
    (hiN : N * iN = 1) (hiA : A * iA = 1) (hiR : R * iR = 1) (his : s * is = 1)
    (hh2 : 2 * h2 = 1) (Γ : Fin 4 → Fin 4 → Fin 4 → S) :
    giDU N A R s iN iA iR is 0 0
        * EinU d h2 (gDU N A R s) (giDU N A R s iN iA iR is) Γ 0 0
      + giDU N A R s iN iA iR is 1 1
        * EinU d h2 (gDU N A R s) (giDU N A R s iN iA iR is) Γ 1 1
      + giDU N A R s iN iA iR is 2 2
        * EinU d h2 (gDU N A R s) (giDU N A R s iN iA iR is) Γ 2 2
      + giDU N A R s iN iA iR is 3 3
        * EinU d h2 (gDU N A R s) (giDU N A R s iN iA iR is) Γ 3 3
      = -RscU d (giDU N A R s iN iA iR is) Γ := by
  have hRs : RscU d (giDU N A R s iN iA iR is) Γ
      = -(iN ^ 2) * RicU d Γ 0 0 + iA ^ 2 * RicU d Γ 1 1
        + iR ^ 2 * RicU d Γ 2 2 + iR ^ 2 * is ^ 2 * RicU d Γ 3 3 := by
    simp only [RscU, giDU, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      zero_mul, add_zero, zero_add]
    try ring
  simp only [EinU]
  generalize RscU d (giDU N A R s iN iA iR is) Γ = X at hRs ⊢
  simp only [gDU, giDU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  linear_combination (-1 : S) * hRs + (-(h2 * X * (N * iN + 1))) * hiN
    + (-(h2 * X * (A * iA + 1))) * hiA + (-X * (R * iR + 1)) * hiR
    + (-(h2 * X * (R * iR) ^ 2 * (s * is + 1))) * his + (-2 * X) * hh2
    + (X - X * iR ^ 2 * R ^ 2) * hh2

/-- 超静的な S³（半径 ℓ、R = ℓσ、σ = sin χ、κ = cos χ）のスカラー曲率は 6/ℓ²。
    種類: 補題 ／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 球対称の座標の仮定、ℓ は定数、∂₀σ = 0、∂₁σ = κ、∂₁κ = −σ、
    σ² + κ² = 1、逆数の存在（ℓ·il = 1、σ·iσ = 1） -/
theorem rsc_static_S3U (l σ κ s c il iσ is : S)
    (H : SphU d 1 l (l * σ) s c 1 il (il * iσ) is)
    (hl : ∀ i, d i l = 0) (hσ0 : d 0 σ = 0) (hσ1 : d 1 σ = κ)
    (hκ1 : d 1 κ = -σ) (pyth : σ ^ 2 + κ ^ 2 = 1)
    (hil : l * il = 1) (hiσ : σ * iσ = 1) :
    RscU d (giDU 1 l (l * σ) s 1 il (il * iσ) is)
        (GDU d 1 l (l * σ) s c 1 il (il * iσ) is)
      = 6 * il ^ 2 := by
  rw [rscDU d 1 l (l * σ) s c 1 il (il * iσ) is H]
  have e0R : d 0 (l * σ) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hσ0, hl 0]; ring
  have e1R : d 1 (l * σ) = l * κ := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hσ1, hl 1]; ring
  have e1k : d 1 (l * κ) = -(l * σ) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hκ1, hl 1]; ring
  have e1 : d 0 (1 : S) = 0 := (d 0).map_one_eq_zero
  have e1' : d 1 (1 : S) = 0 := (d 1).map_one_eq_zero
  simp only [e0R, e1R, e1k, e1, e1', hl 0, hl 1, map_zero, mul_pow, one_pow,
    zero_mul, mul_zero, zero_add, add_zero, mul_one, one_mul]
  linear_combination (-2 * κ ^ 2 * il ^ 2 * iσ ^ 2 * (l * il + 1) + 4 * il ^ 2) * hil
    + (4 * il ^ 2 * (l * il) + 2 * il ^ 2 * (σ * iσ + 1)) * hiσ
    + (-2 * il ^ 2 * iσ ^ 2) * pyth

/-- YM 応力 T̂_{μν} = F^a_{μλ}F^a_ν^λ − k4·g_{μν}F^a_{αβ}F^{aαβ}
    （k4 = 1/4 で通常の形） -/
def TymU (k4 : S) (g gi : Fin 4 → Fin 4 → S) (F : Fin 3 → Fin 4 → Fin 4 → S)
    (m n : Fin 4) : S :=
  ∑ a, ∑ l, ∑ k, F a m l * gi l k * F a n k
    - k4 * g m n * ∑ a, ∑ al, ∑ be, ∑ ga, ∑ de,
        F a al be * gi al ga * gi be de * F a ga de

set_option maxHeartbeats 0 in
/-- 4 次元の YM 応力は跡ゼロ：対角の計量で Σ_m g^{mm}T̂_mm = 0。
    種類: 補題 ／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 逆数の存在（N·iN = 1 など）、4k4 = 1。F は任意の成分の表 -/
theorem tym_tracelessU (N A R s iN iA iR is k4 : S)
    (hiN : N * iN = 1) (hiA : A * iA = 1) (hiR : R * iR = 1) (his : s * is = 1)
    (hk4 : 4 * k4 = 1) (F : Fin 3 → Fin 4 → Fin 4 → S) :
    giDU N A R s iN iA iR is 0 0
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 0 0
      + giDU N A R s iN iA iR is 1 1
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 1 1
      + giDU N A R s iN iA iR is 2 2
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 2 2
      + giDU N A R s iN iA iR is 3 3
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 3 3
      = 0 := by
  have hX : ∑ m, giDU N A R s iN iA iR is m m
        * (∑ a, ∑ l, ∑ k, F a m l * giDU N A R s iN iA iR is l k * F a m k)
      = ∑ a, ∑ al, ∑ be, ∑ ga, ∑ de,
          F a al be * giDU N A R s iN iA iR is al ga
            * giDU N A R s iN iA iR is be de * F a ga de := by
    simp only [giDU, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hB : ∑ m, giDU N A R s iN iA iR is m m * gDU N A R s m m = 4 := by
    have h1 : iN ^ 2 * N ^ 2 = 1 := by
      rw [← mul_pow, show iN * N = 1 by rw [mul_comm]; exact hiN, one_pow]
    have h2 : iA ^ 2 * A ^ 2 = 1 := by
      rw [← mul_pow, show iA * A = 1 by rw [mul_comm]; exact hiA, one_pow]
    have h3 : iR ^ 2 * R ^ 2 = 1 := by
      rw [← mul_pow, show iR * R = 1 by rw [mul_comm]; exact hiR, one_pow]
    have h4 : is ^ 2 * s ^ 2 = 1 := by
      rw [← mul_pow, show is * s = 1 by rw [mul_comm]; exact his, one_pow]
    simp only [giDU, gDU, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons]
    linear_combination h1 + h2 + h3 + (is ^ 2 * s ^ 2) * h3 + h4
  have e : giDU N A R s iN iA iR is 0 0
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 0 0
      + giDU N A R s iN iA iR is 1 1
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 1 1
      + giDU N A R s iN iA iR is 2 2
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 2 2
      + giDU N A R s iN iA iR is 3 3
        * TymU k4 (gDU N A R s) (giDU N A R s iN iA iR is) F 3 3
      = ∑ m, giDU N A R s iN iA iR is m m
          * (∑ a, ∑ l, ∑ k, F a m l * giDU N A R s iN iA iR is l k * F a m k)
        - k4 * (∑ m, giDU N A R s iN iA iR is m m * gDU N A R s m m)
          * (∑ a, ∑ al, ∑ be, ∑ ga, ∑ de,
              F a al be * giDU N A R s iN iA iR is al ga
                * giDU N A R s iN iA iR is be de * F a ga de) := by
    simp only [TymU, Fin.sum_univ_four]
    ring
  rw [e, hX, hB]
  linear_combination
    (-(∑ a, ∑ al, ∑ be, ∑ ga, ∑ de,
        F a al be * giDU N A R s iN iA iR is al ga
          * giDU N A R s iN iA iR is be de * F a ga de)) * hk4

/-- 超静的な S³（半径 ℓ）は、跡ゼロの物質と Einstein 方程式 G_aa = κ_G T_aa を
    同時にはみたせない（可換環版）。
    種類: 定理 ／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 球対称の座標の仮定、ℓ は定数、σ・κ の微分と σ² + κ² = 1、
    逆数の存在、2h2 = 1、6 ≠ 0、Einstein 方程式の対角成分、物質の跡ゼロ -/
theorem static_S3_impossible_comm (l σ κ s c il iσ is h2 κG : S)
    (H : SphU d 1 l (l * σ) s c 1 il (il * iσ) is)
    (hl : ∀ i, d i l = 0) (hσ0 : d 0 σ = 0) (hσ1 : d 1 σ = κ)
    (hκ1 : d 1 κ = -σ) (pyth : σ ^ 2 + κ ^ 2 = 1)
    (hil : l * il = 1) (hiσ : σ * iσ = 1) (his : s * is = 1)
    (hh2 : 2 * h2 = 1) (h6 : (6 : S) ≠ 0) (T : Fin 4 → Fin 4 → S)
    (E : ∀ a, EinU d h2 (gDU 1 l (l * σ) s) (giDU 1 l (l * σ) s 1 il (il * iσ) is)
        (GDU d 1 l (l * σ) s c 1 il (il * iσ) is) a a
      = κG * T a a)
    (traceless : giDU 1 l (l * σ) s 1 il (il * iσ) is 0 0 * T 0 0
      + giDU 1 l (l * σ) s 1 il (il * iσ) is 1 1 * T 1 1
      + giDU 1 l (l * σ) s 1 il (il * iσ) is 2 2 * T 2 2
      + giDU 1 l (l * σ) s 1 il (il * iσ) is 3 3 * T 3 3 = 0) : False := by
  have htr := trace_einDU d 1 l (l * σ) s 1 il (il * iσ) is h2
    (one_mul 1) hil (by
      calc (l * σ) * (il * iσ) = (l * il) * (σ * iσ) := by ring
        _ = 1 := by rw [hil, hiσ, mul_one])
    his hh2 (GDU d 1 l (l * σ) s c 1 il (il * iσ) is)
  rw [E 0, E 1, E 2, E 3,
    rsc_static_S3U d l σ κ s c il iσ is H hl hσ0 hσ1 hκ1 pyth hil hiσ] at htr
  have h0 : (6 : S) * il ^ 2 = 0 := by linear_combination htr - κG * traceless
  have h6' : (6 : S) = 0 := by
    linear_combination l ^ 2 * h0 + (-6 * (l * il + 1)) * hil
  exact h6 h6'

/-- Einstein–Yang–Mills（可換環版）：超静的な S³ に YM 応力 T̂（任意の F）を置いた
    Einstein 方程式 G_aa = κ_G T̂_aa は解をもたない。
    種類: 定理 ／ 強さ: 体の仮定を可換環に弱めた形 ／
    仮定: 球対称の座標の仮定、ℓ は定数、σ・κ の微分と σ² + κ² = 1、
    逆数の存在、2h2 = 1、4k4 = 1、6 ≠ 0、Einstein 方程式の対角成分 -/
theorem static_S3_YM_impossible_comm (l σ κ s c il iσ is h2 k4 κG : S)
    (H : SphU d 1 l (l * σ) s c 1 il (il * iσ) is)
    (hl : ∀ i, d i l = 0) (hσ0 : d 0 σ = 0) (hσ1 : d 1 σ = κ)
    (hκ1 : d 1 κ = -σ) (pyth : σ ^ 2 + κ ^ 2 = 1)
    (hil : l * il = 1) (hiσ : σ * iσ = 1) (his : s * is = 1)
    (hh2 : 2 * h2 = 1) (hk4 : 4 * k4 = 1) (h6 : (6 : S) ≠ 0)
    (F : Fin 3 → Fin 4 → Fin 4 → S)
    (E : ∀ a, EinU d h2 (gDU 1 l (l * σ) s) (giDU 1 l (l * σ) s 1 il (il * iσ) is)
        (GDU d 1 l (l * σ) s c 1 il (il * iσ) is) a a
      = κG * TymU k4 (gDU 1 l (l * σ) s) (giDU 1 l (l * σ) s 1 il (il * iσ) is)
          F a a) : False :=
  static_S3_impossible_comm d l σ κ s c il iσ is h2 κG H hl hσ0 hσ1 hκ1 pyth
    hil hiσ his hh2 h6
    (fun a b => TymU k4 (gDU 1 l (l * σ) s) (giDU 1 l (l * σ) s 1 il (il * iσ) is)
      F a b) E
    (tym_tracelessU 1 l (l * σ) s 1 il (il * iσ) is k4 (one_mul 1) hil (by
      calc (l * σ) * (il * iσ) = (l * il) * (σ * iσ) := by ring
        _ = 1 := by rw [hil, hiσ, mul_one])
      his hk4 F)

end CFT.VIStaticCommRing

namespace CFT.SmoothBridge

open CFT.VIStaticCommRing

/-- 球座標の特異点を除いた開集合：sin χ ≠ 0 かつ sin θ ≠ 0
    （座標は (t, χ, θ, φ)）。 -/
def sphereChartDomain : Set (Fin 4 → ℝ) :=
  {x | Real.sin (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

theorem isOpen_sphereChartDomain : IsOpen sphereChartDomain := by
  have h1 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 1) ≠ 0} :=
    isOpen_compl_singleton.preimage
      (Real.continuous_sin.comp (continuous_apply 1))
  have h2 : IsOpen {x : Fin 4 → ℝ | Real.sin (x 2) ≠ 0} :=
    isOpen_compl_singleton.preimage
      (Real.continuous_sin.comp (continuous_apply 2))
  exact h1.inter h2

/-- 座標関数 sin(xʲ) を、球座標の開集合上の C^∞ 関数として。 -/
noncomputable def sinCoordOn (j : Fin 4) : SmOn sphereChartDomain :=
  ⟨fun x => Real.sin (x.1 j), by
    intro k
    refine (Real.contDiff_sin.comp (contDiff_apply ℝ ℝ j)).contDiffOn.congr
      fun x hx => ?_
    simp [extOn, hx]⟩

/-- 座標関数 cos(xʲ) を、球座標の開集合上の C^∞ 関数として。 -/
noncomputable def cosCoordOn (j : Fin 4) : SmOn sphereChartDomain :=
  ⟨fun x => Real.cos (x.1 j), by
    intro k
    refine (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ j)).contDiffOn.congr
      fun x hx => ?_
    simp [extOn, hx]⟩

/-- ∂ᵢ sin(xʲ) = δᵢⱼ cos(xʲ)。
    種類: 補題 ／ 強さ: 実際の偏微分の計算 ／ 仮定: なし -/
theorem pdOn_sinCoordOn (i j : Fin 4) :
    pdOn isOpen_sphereChartDomain i (sinCoordOn j)
      = if i = j then cosCoordOn j else 0 := by
  apply Subtype.ext
  funext x
  rw [pdOn_apply]
  have hEq : Set.EqOn (extOn ((sinCoordOn j : SmOn sphereChartDomain)
        : sphereChartDomain → ℝ)) (fun y => Real.sin (y j)) sphereChartDomain := by
    intro y hy
    rw [extOn_apply_of_mem hy]
    rfl
  rw [fderivWithin_congr' hEq x.2,
    fderivWithin_of_isOpen isOpen_sphereChartDomain x.2]
  have hder : HasFDerivAt (fun y : Fin 4 → ℝ => Real.sin (y j))
      (Real.cos (x.1 j)
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) x.1 :=
    HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (h₂ := Real.sin)
      (h₂' := Real.cos (x.1 j)) x.1 (Real.hasDerivAt_sin (x.1 j))
      (hasFDerivAt_apply j x.1)
  rw [hder.fderiv]
  by_cases h : i = j
  · subst h
    simp [cosCoordOn, Pi.single_eq_same, smul_eq_mul]
  · simp [h, Pi.single_eq_of_ne h, smul_eq_mul]

/-- ∂ᵢ cos(xʲ) = −δᵢⱼ sin(xʲ)。
    種類: 補題 ／ 強さ: 実際の偏微分の計算 ／ 仮定: なし -/
theorem pdOn_cosCoordOn (i j : Fin 4) :
    pdOn isOpen_sphereChartDomain i (cosCoordOn j)
      = if i = j then -sinCoordOn j else 0 := by
  apply Subtype.ext
  funext x
  rw [pdOn_apply]
  have hEq : Set.EqOn (extOn ((cosCoordOn j : SmOn sphereChartDomain)
        : sphereChartDomain → ℝ)) (fun y => Real.cos (y j)) sphereChartDomain := by
    intro y hy
    rw [extOn_apply_of_mem hy]
    rfl
  rw [fderivWithin_congr' hEq x.2,
    fderivWithin_of_isOpen isOpen_sphereChartDomain x.2]
  have hder : HasFDerivAt (fun y : Fin 4 → ℝ => Real.cos (y j))
      (-Real.sin (x.1 j)
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) x.1 :=
    HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (h₂ := Real.cos)
      (h₂' := -Real.sin (x.1 j)) x.1 (Real.hasDerivAt_cos (x.1 j))
      (hasFDerivAt_apply j x.1)
  rw [hder.fderiv]
  by_cases h : i = j
  · subst h
    simp [sinCoordOn, Pi.single_eq_same, smul_eq_mul]
  · simp [h, Pi.single_eq_of_ne h, smul_eq_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
/-- 超静的な S³ 相（半径 ℓ ≠ 0）は宇宙定数なしでは静的でない：
    sin χ、sin θ が消えない開集合上の C^∞ 関数として計量
    −dt² + ℓ²(dχ² + sin²χ dθ² + sin²χ sin²θ dφ²) を置き、
    YM 応力 T̂（任意の場の強さの成分 F）を置いた Einstein 方程式
    G_aa = κ_G T̂_aa（対角成分、すべての a）は解をもたない。
    種類: 定理 ／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: ℓ ≠ 0、Einstein 方程式の対角成分。κ_G と F は開集合上の C^∞ 関数。
    宇宙定数の項は置いていない -/
theorem static_S3_YM_impossible_smooth (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    (κG : SmOn sphereChartDomain)
    (F : Fin 3 → Fin 4 → Fin 4 → SmOn sphereChartDomain)
    (E : ∀ a, EinU (fun i => pdOn isOpen_sphereChartDomain i) (constOn (1 / 2))
        (gDU 1 (constOn ℓ) (constOn ℓ * sinCoordOn 1) (sinCoordOn 2))
        (giDU 1 (constOn ℓ) (constOn ℓ * sinCoordOn 1) (sinCoordOn 2)
          1 (constOn ℓ⁻¹)
          (constOn ℓ⁻¹ * invOn (sinCoordOn 1) (fun x => x.2.1))
          (invOn (sinCoordOn 2) (fun x => x.2.2)))
        (GDU (fun i => pdOn isOpen_sphereChartDomain i)
          1 (constOn ℓ) (constOn ℓ * sinCoordOn 1) (sinCoordOn 2) (cosCoordOn 2)
          1 (constOn ℓ⁻¹)
          (constOn ℓ⁻¹ * invOn (sinCoordOn 1) (fun x => x.2.1))
          (invOn (sinCoordOn 2) (fun x => x.2.2))) a a
      = κG * TymU (constOn (1 / 4))
          (gDU 1 (constOn ℓ) (constOn ℓ * sinCoordOn 1) (sinCoordOn 2))
          (giDU 1 (constOn ℓ) (constOn ℓ * sinCoordOn 1) (sinCoordOn 2)
            1 (constOn ℓ⁻¹)
            (constOn ℓ⁻¹ * invOn (sinCoordOn 1) (fun x => x.2.1))
            (invOn (sinCoordOn 2) (fun x => x.2.2))) F a a) : False := by
  have hU := isOpen_sphereChartDomain
  have hσ0 : pdOn hU 0 (sinCoordOn 1) = 0 := by
    rw [pdOn_sinCoordOn, if_neg (by decide)]
  have hσ1 : pdOn hU 1 (sinCoordOn 1) = cosCoordOn 1 := by
    rw [pdOn_sinCoordOn, if_pos rfl]
  have hσ2 : pdOn hU 2 (sinCoordOn 1) = 0 := by
    rw [pdOn_sinCoordOn, if_neg (by decide)]
  have hσ3 : pdOn hU 3 (sinCoordOn 1) = 0 := by
    rw [pdOn_sinCoordOn, if_neg (by decide)]
  have hκ1 : pdOn hU 1 (cosCoordOn 1) = -sinCoordOn 1 := by
    rw [pdOn_cosCoordOn, if_pos rfl]
  have hs0 : pdOn hU 0 (sinCoordOn 2) = 0 := by
    rw [pdOn_sinCoordOn, if_neg (by decide)]
  have hs1 : pdOn hU 1 (sinCoordOn 2) = 0 := by
    rw [pdOn_sinCoordOn, if_neg (by decide)]
  have hs2 : pdOn hU 2 (sinCoordOn 2) = cosCoordOn 2 := by
    rw [pdOn_sinCoordOn, if_pos rfl]
  have hs3 : pdOn hU 3 (sinCoordOn 2) = 0 := by
    rw [pdOn_sinCoordOn, if_neg (by decide)]
  have hc0 : pdOn hU 0 (cosCoordOn 2) = 0 := by
    rw [pdOn_cosCoordOn, if_neg (by decide)]
  have hc1 : pdOn hU 1 (cosCoordOn 2) = 0 := by
    rw [pdOn_cosCoordOn, if_neg (by decide)]
  have hc2 : pdOn hU 2 (cosCoordOn 2) = -sinCoordOn 2 := by
    rw [pdOn_cosCoordOn, if_pos rfl]
  have hc3 : pdOn hU 3 (cosCoordOn 2) = 0 := by
    rw [pdOn_cosCoordOn, if_neg (by decide)]
  have hil : constOn (U := sphereChartDomain) ℓ * constOn ℓ⁻¹ = 1 := by
    apply Subtype.ext
    funext x
    simp [constOn, Pi.mul_apply, mul_inv_cancel₀ hℓ]
  have hiσ : sinCoordOn 1 * invOn (sinCoordOn 1) (fun x => x.2.1) = 1 :=
    mul_invOn _ _
  have his : sinCoordOn 2 * invOn (sinCoordOn 2) (fun x => x.2.2) = 1 :=
    mul_invOn _ _
  have pyth : sinCoordOn 1 ^ 2 + cosCoordOn 1 ^ 2 = 1 := by
    apply Subtype.ext
    funext x
    show Real.sin (x.1 1) ^ 2 + Real.cos (x.1 1) ^ 2 = 1
    exact Real.sin_sq_add_cos_sq _
  have hR2 : pdOn hU 2 (constOn ℓ * sinCoordOn 1) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pdOn_constOn, hσ2]
    simp
  have hR3 : pdOn hU 3 (constOn ℓ * sinCoordOn 1) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pdOn_constOn, hσ3]
    simp
  have H : SphU (fun i => pdOn hU i) 1 (constOn ℓ) (constOn ℓ * sinCoordOn 1)
      (sinCoordOn 2) (cosCoordOn 2) 1 (constOn ℓ⁻¹)
      (constOn ℓ⁻¹ * invOn (sinCoordOn 1) (fun x => x.2.1))
      (invOn (sinCoordOn 2) (fun x => x.2.2)) := {
    invN := one_mul 1
    invA := hil
    invR := by
      calc (constOn ℓ * sinCoordOn 1)
            * (constOn ℓ⁻¹ * invOn (sinCoordOn 1) (fun x => x.2.1))
          = (constOn ℓ * constOn ℓ⁻¹)
            * (sinCoordOn 1 * invOn (sinCoordOn 1) (fun x => x.2.1)) := by ring
        _ = 1 := by rw [hil, hiσ, mul_one]
    invS := his
    N2 := Derivation.map_one_eq_zero _
    N3 := Derivation.map_one_eq_zero _
    A2 := pdOn_constOn hU 2 ℓ
    A3 := pdOn_constOn hU 3 ℓ
    R2 := hR2
    R3 := hR3
    s0 := hs0
    s1 := hs1
    s2 := hs2
    s3 := hs3
    c0 := hc0
    c1 := hc1
    c2 := hc2
    c3 := hc3
    comm := fun i j f => pdOn_comm hU i j f }
  have hh2 : (2 : SmOn sphereChartDomain) * constOn (1 / 2) = 1 := by
    apply Subtype.ext
    have h2 : ((2 : SmOn sphereChartDomain) : sphereChartDomain → ℝ) = 2 :=
      map_ofNat (smoothOnSubring (U := sphereChartDomain)).subtype _
    funext x
    simp only [Subring.coe_mul, Subring.coe_one, constOn, Pi.mul_apply,
      Pi.one_apply, h2, Pi.ofNat_apply]
    norm_num
  have hk4 : (4 : SmOn sphereChartDomain) * constOn (1 / 4) = 1 := by
    apply Subtype.ext
    have h4 : ((4 : SmOn sphereChartDomain) : sphereChartDomain → ℝ) = 4 :=
      map_ofNat (smoothOnSubring (U := sphereChartDomain)).subtype _
    funext x
    simp only [Subring.coe_mul, Subring.coe_one, constOn, Pi.mul_apply,
      Pi.one_apply, h4, Pi.ofNat_apply]
    norm_num
  have h6 : (6 : SmOn sphereChartDomain) ≠ 0 := by
    intro h
    have hval := congrArg
      (fun f : SmOn sphereChartDomain =>
        (f : sphereChartDomain → ℝ)
          ⟨fun _ => Real.pi / 2, by
            simp [sphereChartDomain, Real.sin_pi_div_two]⟩) h
    have h6coe : ((6 : SmOn sphereChartDomain) : sphereChartDomain → ℝ) = 6 :=
      map_ofNat (smoothOnSubring (U := sphereChartDomain)).subtype _
    simp only [h6coe, Pi.ofNat_apply, Subring.coe_zero, Pi.zero_apply] at hval
    norm_num at hval
  exact static_S3_YM_impossible_comm (fun i => pdOn hU i)
    (constOn ℓ) (sinCoordOn 1) (cosCoordOn 1) (sinCoordOn 2) (cosCoordOn 2)
    (constOn ℓ⁻¹) (invOn (sinCoordOn 1) (fun x => x.2.1))
    (invOn (sinCoordOn 2) (fun x => x.2.2)) (constOn (1 / 2)) (constOn (1 / 4)) κG
    H (fun i => pdOn_constOn hU i ℓ) hσ0 hσ1 hκ1 pyth hil hiσ his hh2 hk4 h6 F E

end CFT.SmoothBridge
