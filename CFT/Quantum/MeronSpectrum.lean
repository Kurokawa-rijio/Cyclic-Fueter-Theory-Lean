import CFT.Foundations.Sl2Strings
import CFT.Quantum.F7MeronOneLoop
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# メロンの背景の揺らぎの作用素のスペクトル（V.7′ の部品）

S³ = SU(2) の左不変な枠 X_a（[X_a, X_b] = 2ε_abc X_c）と、随伴表現 A_a = ad(e_a)（[A_a, A_b] = 2ε_abc A_c）。
メロン（W = 0）の共変微分は D_a = X_a + ½A_a。揺らぎの作用素（背景ファインマンゲージ）は
  スカラー：L₀ = −Σ D_a²
  ベクトル：L₁ = curl_D² − G_D D_D + ℛ、(curl_D f)_d = ε_dba D_b f_a − 2f_d、(G_D D_D f)_d = D_d D_c f_c、(ℛf)_d = F(X_b, X_d) f_b。
ここで L₁ = −¼Σ(2X_a + K_a)² − ¼ΣK_a² − 2（K_a = A_a + B_a、B_a は枠の添字の随伴表現）を示し、
固有値 2l(l+1) + 2J(J+1) − 2 と重複度を、角運動量の合成（`Sl2Strings.decomposition`）から出す。
-/

open TensorProduct Matrix

namespace CFT.MeronSpectrum

section block
variable {R : Type*} [Ring R] (X1 X2 X3 A1 A2 A3 : R)

/-- 2curl_D（定義、2D_a = 2X_a + A_a） -/
def curlE : Matrix (Fin 3) (Fin 3) R := !![-4, -(2 * X3 + A3), (2 * X2 + A2); (2 * X3 + A3), -4, -(2 * X1 + A1); -(2 * X2 + A2), (2 * X1 + A1), -4]

/-- 4G_D D_D（定義） -/
def gradDiv : Matrix (Fin 3) (Fin 3) R := !![(2 * X1 + A1) * (2 * X1 + A1), (2 * X1 + A1) * (2 * X2 + A2), (2 * X1 + A1) * (2 * X3 + A3); (2 * X2 + A2) * (2 * X1 + A1), (2 * X2 + A2) * (2 * X2 + A2), (2 * X2 + A2) * (2 * X3 + A3); (2 * X3 + A3) * (2 * X1 + A1), (2 * X3 + A3) * (2 * X2 + A2), (2 * X3 + A3) * (2 * X3 + A3)]

/-- 4ℛ（定義）：(d, b) 成分は 4F(X_b, X_d) = [2D_b, 2D_d] − 4ε_bdc 2D_c -/
def curvF : Matrix (Fin 3) (Fin 3) R := !![0, (2 * X2 + A2) * (2 * X1 + A1) - (2 * X1 + A1) * (2 * X2 + A2) + 4 * (2 * X3 + A3), (2 * X3 + A3) * (2 * X1 + A1) - (2 * X1 + A1) * (2 * X3 + A3) - 4 * (2 * X2 + A2); (2 * X1 + A1) * (2 * X2 + A2) - (2 * X2 + A2) * (2 * X1 + A1) - 4 * (2 * X3 + A3), 0, (2 * X3 + A3) * (2 * X2 + A2) - (2 * X2 + A2) * (2 * X3 + A3) + 4 * (2 * X1 + A1); (2 * X1 + A1) * (2 * X3 + A3) - (2 * X3 + A3) * (2 * X1 + A1) + 4 * (2 * X2 + A2), (2 * X2 + A2) * (2 * X3 + A3) - (2 * X3 + A3) * (2 * X2 + A2) - 4 * (2 * X1 + A1), 0]

/-- K_a = A_a + B_a（定義）：(B_a f)_d = 2ε_acd f_c -/
def spinK : Fin 3 → Matrix (Fin 3) (Fin 3) R := ![!![A1, 0, 0; 0, A1, -2; 0, 2, A1], !![A2, 0, 2; 0, A2, 0; -2, 0, A2], !![A3, -2, 0; 2, A3, 0; 0, 0, A3]]

/-- 3×3 の積の成分（定義） -/
def sqE (M : Matrix (Fin 3) (Fin 3) R) (d c : Fin 3) : R := M d 0 * M 0 c + M d 1 * M 1 c + M d 2 * M 2 c

/-- −Σ(2X_a + K_a)² − ΣK_a² − 8 の成分（定義） -/
def casForm (d c : Fin 3) : R :=
  -(sqE (!![2 * X1, 0, 0; 0, 2 * X1, 0; 0, 0, 2 * X1] + spinK A1 A2 A3 0) d c) - sqE (!![2 * X2, 0, 0; 0, 2 * X2, 0; 0, 0, 2 * X2] + spinK A1 A2 A3 1) d c
    - sqE (!![2 * X3, 0, 0; 0, 2 * X3, 0; 0, 0, 2 * X3] + spinK A1 A2 A3 2) d c - sqE (spinK A1 A2 A3 0) d c - sqE (spinK A1 A2 A3 1) d c
    - sqE (spinK A1 A2 A3 2) d c + (!![-8, 0, 0; 0, -8, 0; 0, 0, -8] : Matrix (Fin 3) (Fin 3) R) d c

end block

/-- su(2) の関係 [X_a, X_b] = 2ε_abc X_c（定義） -/
structure Su2 {R : Type*} [Ring R] (X1 X2 X3 : R) : Prop where
  r12 : X1 * X2 - X2 * X1 = 2 * X3
  r23 : X2 * X3 - X3 * X2 = 2 * X1
  r31 : X3 * X1 - X1 * X3 = 2 * X2

set_option maxHeartbeats 4000000 in
/-- 定理（重・主）：4L₁ = (2curl_D)² − 4G_D D_D + 4ℛ は、カシミールの形 −Σ(2X_a + K_a)² − ΣK_a² − 8 に等しい
    （9 成分の恒等式。使うのは su(2) の関係、X と A の可換性、ΣA_a² = −8 だけ） -/
theorem vector_operator {R : Type*} [Ring R] {X1 X2 X3 A1 A2 A3 : R} (HX : Su2 X1 X2 X3) (HA : Su2 A1 A2 A3)
    (h11 : X1 * A1 = A1 * X1) (h12 : X1 * A2 = A2 * X1) (h13 : X1 * A3 = A3 * X1)
    (h21 : X2 * A1 = A1 * X2) (h22 : X2 * A2 = A2 * X2) (h23 : X2 * A3 = A3 * X2)
    (h31 : X3 * A1 = A1 * X3) (h32 : X3 * A2 = A2 * X3) (h33 : X3 * A3 = A3 * X3)
    (hq : A1 * A1 + A2 * A2 + A3 * A3 = -8) (d c : Fin 3) :
    sqE (curlE X1 X2 X3 A1 A2 A3) d c - gradDiv X1 X2 X3 A1 A2 A3 d c + curvF X1 X2 X3 A1 A2 A3 d c = casForm X1 X2 X3 A1 A2 A3 d c := by
  have er12 := sub_eq_zero.mpr HX.r12
  have er23 := sub_eq_zero.mpr HX.r23
  have er31 := sub_eq_zero.mpr HX.r31
  have es12 := sub_eq_zero.mpr HA.r12
  have es23 := sub_eq_zero.mpr HA.r23
  have es31 := sub_eq_zero.mpr HA.r31
  have ec11 := sub_eq_zero.mpr h11
  have ec12 := sub_eq_zero.mpr h12
  have ec13 := sub_eq_zero.mpr h13
  have ec21 := sub_eq_zero.mpr h21
  have ec22 := sub_eq_zero.mpr h22
  have ec23 := sub_eq_zero.mpr h23
  have ec31 := sub_eq_zero.mpr h31
  have ec32 := sub_eq_zero.mpr h32
  have ec33 := sub_eq_zero.mpr h33
  have eq : A1 * A1 + A2 * A2 + A3 * A3 + 8 = 0 := by rw [hq]; exact neg_add_cancel 8
  rw [← sub_eq_zero]
  fin_cases d <;> fin_cases c
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 0 0 - gradDiv X1 X2 X3 A1 A2 A3 0 0 + curvF X1 X2 X3 A1 A2 A3 0 0 - casForm X1 X2 X3 A1 A2 A3 0 0 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 0 0 - gradDiv X1 X2 X3 A1 A2 A3 0 0 + curvF X1 X2 X3 A1 A2 A3 0 0
        - casForm X1 X2 X3 A1 A2 A3 0 0 = (1) * (A1 * A1 + A2 * A2 + A3 * A3 + 8) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
      have n1 : (4 : R) * 4 = 8 + 8 := by norm_num
      have n2 : (-8 : R) * 2 = -8 + -8 := by norm_num
      simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_neg, n1, n2]
      abel
    rw [eq] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 0 1 - gradDiv X1 X2 X3 A1 A2 A3 0 1 + curvF X1 X2 X3 A1 A2 A3 0 1 - casForm X1 X2 X3 A1 A2 A3 0 1 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 0 1 - gradDiv X1 X2 X3 A1 A2 A3 0 1 + curvF X1 X2 X3 A1 A2 A3 0 1
        - casForm X1 X2 X3 A1 A2 A3 0 1 = (-8) * (X1 * X2 - X2 * X1 - 2 * X3) + (-2) * (A1 * A2 - A2 * A1 - 2 * A3) + (-4) * (X1 * A2 - A2 * X1) + (4) * (X2 * A1 - A1 * X2) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
    rw [er12, es12, ec12, ec21] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 0 2 - gradDiv X1 X2 X3 A1 A2 A3 0 2 + curvF X1 X2 X3 A1 A2 A3 0 2 - casForm X1 X2 X3 A1 A2 A3 0 2 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 0 2 - gradDiv X1 X2 X3 A1 A2 A3 0 2 + curvF X1 X2 X3 A1 A2 A3 0 2
        - casForm X1 X2 X3 A1 A2 A3 0 2 = (8) * (X3 * X1 - X1 * X3 - 2 * X2) + (2) * (A3 * A1 - A1 * A3 - 2 * A2) + (-4) * (X1 * A3 - A3 * X1) + (4) * (X3 * A1 - A1 * X3) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
    rw [er31, es31, ec13, ec31] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 1 0 - gradDiv X1 X2 X3 A1 A2 A3 1 0 + curvF X1 X2 X3 A1 A2 A3 1 0 - casForm X1 X2 X3 A1 A2 A3 1 0 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 1 0 - gradDiv X1 X2 X3 A1 A2 A3 1 0 + curvF X1 X2 X3 A1 A2 A3 1 0
        - casForm X1 X2 X3 A1 A2 A3 1 0 = (8) * (X1 * X2 - X2 * X1 - 2 * X3) + (2) * (A1 * A2 - A2 * A1 - 2 * A3) + (4) * (X1 * A2 - A2 * X1) + (-4) * (X2 * A1 - A1 * X2) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
    rw [er12, es12, ec12, ec21] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 1 1 - gradDiv X1 X2 X3 A1 A2 A3 1 1 + curvF X1 X2 X3 A1 A2 A3 1 1 - casForm X1 X2 X3 A1 A2 A3 1 1 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 1 1 - gradDiv X1 X2 X3 A1 A2 A3 1 1 + curvF X1 X2 X3 A1 A2 A3 1 1
        - casForm X1 X2 X3 A1 A2 A3 1 1 = (1) * (A1 * A1 + A2 * A2 + A3 * A3 + 8) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
      have n1 : (4 : R) * 4 = 8 + 8 := by norm_num
      have n2 : (-8 : R) * 2 = -8 + -8 := by norm_num
      simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_neg, n1, n2]
      abel
    rw [eq] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 1 2 - gradDiv X1 X2 X3 A1 A2 A3 1 2 + curvF X1 X2 X3 A1 A2 A3 1 2 - casForm X1 X2 X3 A1 A2 A3 1 2 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 1 2 - gradDiv X1 X2 X3 A1 A2 A3 1 2 + curvF X1 X2 X3 A1 A2 A3 1 2
        - casForm X1 X2 X3 A1 A2 A3 1 2 = (-8) * (X2 * X3 - X3 * X2 - 2 * X1) + (-2) * (A2 * A3 - A3 * A2 - 2 * A1) + (-4) * (X2 * A3 - A3 * X2) + (4) * (X3 * A2 - A2 * X3) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
    rw [er23, es23, ec23, ec32] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 2 0 - gradDiv X1 X2 X3 A1 A2 A3 2 0 + curvF X1 X2 X3 A1 A2 A3 2 0 - casForm X1 X2 X3 A1 A2 A3 2 0 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 2 0 - gradDiv X1 X2 X3 A1 A2 A3 2 0 + curvF X1 X2 X3 A1 A2 A3 2 0
        - casForm X1 X2 X3 A1 A2 A3 2 0 = (-8) * (X3 * X1 - X1 * X3 - 2 * X2) + (-2) * (A3 * A1 - A1 * A3 - 2 * A2) + (4) * (X1 * A3 - A3 * X1) + (-4) * (X3 * A1 - A1 * X3) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
    rw [er31, es31, ec13, ec31] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 2 1 - gradDiv X1 X2 X3 A1 A2 A3 2 1 + curvF X1 X2 X3 A1 A2 A3 2 1 - casForm X1 X2 X3 A1 A2 A3 2 1 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 2 1 - gradDiv X1 X2 X3 A1 A2 A3 2 1 + curvF X1 X2 X3 A1 A2 A3 2 1
        - casForm X1 X2 X3 A1 A2 A3 2 1 = (8) * (X2 * X3 - X3 * X2 - 2 * X1) + (2) * (A2 * A3 - A3 * A2 - 2 * A1) + (4) * (X2 * A3 - A3 * X2) + (-4) * (X3 * A2 - A2 * X3) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
    rw [er23, es23, ec23, ec32] at key
    simpa only [mul_zero, add_zero] using key
  · show sqE (curlE X1 X2 X3 A1 A2 A3) 2 2 - gradDiv X1 X2 X3 A1 A2 A3 2 2 + curvF X1 X2 X3 A1 A2 A3 2 2 - casForm X1 X2 X3 A1 A2 A3 2 2 = 0
    have key : sqE (curlE X1 X2 X3 A1 A2 A3) 2 2 - gradDiv X1 X2 X3 A1 A2 A3 2 2 + curvF X1 X2 X3 A1 A2 A3 2 2
        - casForm X1 X2 X3 A1 A2 A3 2 2 = (1) * (A1 * A1 + A2 * A2 + A3 * A3 + 8) := by
      simp [curlE, gradDiv, curvF, casForm, sqE, spinK]
      noncomm_ring
      have n1 : (4 : R) * 4 = 8 + 8 := by norm_num
      have n2 : (-8 : R) * 2 = -8 + -8 := by norm_num
      simp only [zsmul_eq_mul, nsmul_eq_mul, Int.cast_ofNat, Nat.cast_ofNat, Int.cast_neg, n1, n2]
      abel
    rw [eq] at key
    simpa only [mul_zero, add_zero] using key

/-! ### sl₂ との対応 -/

section rep
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- h = iX₃、e = (i/2)X₁ − ½X₂、f = (i/2)X₁ + ½X₂（定義） -/
noncomputable def hh (X3 : Module.End ℂ V) : Module.End ℂ V := Complex.I • X3
noncomputable def ee (X1 X2 : Module.End ℂ V) : Module.End ℂ V := (Complex.I / 2) • X1 - (1 / 2 : ℂ) • X2
noncomputable def ff (X1 X2 : Module.End ℂ V) : Module.End ℂ V := (Complex.I / 2) • X1 + (1 / 2 : ℂ) • X2

theorem two_smul_end (T : Module.End ℂ V) : 2 * T = (2 : ℂ) • T := by rw [two_mul, two_smul]

variable {X1 X2 X3 : Module.End ℂ V}

theorem su2_rep (H : Su2 X1 X2 X3) : Sl2Strings.Rep (hh X3) (ee X1 X2) (ff X1 X2) where
  he := by
    have a := H.r23; have b := H.r31
    rw [sub_eq_iff_eq_add] at a b
    simp only [hh, ee, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, two_smul_end] at a b ⊢
    rw [a, b]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  hf := by
    have a := H.r23; have b := H.r31
    rw [sub_eq_iff_eq_add] at a b
    simp only [hh, ff, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, two_smul_end] at a b ⊢
    rw [a, b]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  ef := by
    have a := H.r12
    rw [sub_eq_iff_eq_add] at a
    simp only [hh, ee, ff, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, two_smul_end] at a ⊢
    rw [a]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

/-- カシミール C = −(X₁² + X₂² + X₃²) -/
theorem cas_eq (H : Su2 X1 X2 X3) : Sl2Strings.cas (hh X3) (ee X1 X2) (ff X1 X2) = -(X1 * X1 + X2 * X2 + X3 * X3) := by
  have a := H.r12
  rw [sub_eq_iff_eq_add] at a
  have h4 : ∀ T : Module.End ℂ V, 4 * T = (4 : ℂ) • T := fun T => by
    rw [show (4 : Module.End ℂ V) = 2 + 2 by norm_num, add_mul, two_smul_end, ← add_smul]; norm_num
  simp only [Sl2Strings.cas, hh, ee, ff, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, two_smul_end, h4] at a ⊢
  rw [a]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

end rep

/-! ### 随伴表現 -/

abbrev T3 := Fin 3 → ℂ

def m1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -2; 0, 2, 0]
def m2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 2; 0, 0, 0; -2, 0, 0]
def m3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -2, 0; 2, 0, 0; 0, 0, 0]

/-- A_a = ad(e_a)（定義）：(A_a t)_d = 2ε_acd t_c -/
noncomputable def ad1 : Module.End ℂ T3 := Matrix.toLinAlgEquiv' m1
noncomputable def ad2 : Module.End ℂ T3 := Matrix.toLinAlgEquiv' m2
noncomputable def ad3 : Module.End ℂ T3 := Matrix.toLinAlgEquiv' m3

theorem ad1_apply (t : T3) : ad1 t = ![0, -2 * t 2, 2 * t 1] := by
  funext i; fin_cases i <;> simp [ad1, m1, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem ad2_apply (t : T3) : ad2 t = ![2 * t 2, 0, -2 * t 0] := by
  funext i; fin_cases i <;> simp [ad2, m2, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
theorem ad3_apply (t : T3) : ad3 t = ![-2 * t 1, 2 * t 0, 0] := by
  funext i; fin_cases i <;> simp [ad3, m3, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem two_end {V : Type*} [AddCommGroup V] [Module ℂ V] (w : V) : (2 : Module.End ℂ V) w = (2 : ℂ) • w := Sl2Strings.two_app w

theorem ad_su2 : Su2 ad1 ad2 ad3 where
  r12 := by
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end, ad1_apply, ad2_apply, ad3_apply]
    funext i; fin_cases i <;> simp <;> ring
  r23 := by
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end, ad1_apply, ad2_apply, ad3_apply]
    funext i; fin_cases i <;> simp <;> ring
  r31 := by
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end, ad1_apply, ad2_apply, ad3_apply]
    funext i; fin_cases i <;> simp <;> ring

theorem ad_sq (t : T3) : ad1 (ad1 t) + ad2 (ad2 t) + ad3 (ad3 t) = (-8 : ℂ) • t := by
  simp only [ad1_apply, ad2_apply, ad3_apply]
  funext i; fin_cases i <;> simp <;> ring

/-- 随伴表現の最高の重さは 2 -/
theorem ad_prim : Sl2Strings.Prim (hh ad3) (ee ad1 ad2) (![1, Complex.I, 0] : T3) 2 where
  ne := fun h => by simpa using congrFun h 0
  hv := by
    simp only [hh, LinearMap.smul_apply, ad3_apply]
    funext i; fin_cases i <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  ev := by
    simp only [ee, LinearMap.sub_apply, LinearMap.smul_apply, ad1_apply, ad2_apply]
    funext i; fin_cases i <;> simp <;> ring_nf <;> simp [Complex.I_sq]

/-! ### 全体の作用素 -/

section total
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
open Sl2Strings

theorem tot_comm {A C E : Module.End ℂ V} {B D G : Module.End ℂ W} (h1 : A * C - C * A = 2 * E) (h2 : B * D - D * B = 2 * G) :
    tot A B * tot C D - tot C D * tot A B = 2 * tot E G := TensorProduct.ext' fun v w => by
  have a := LinearMap.congr_fun h1 v
  have b := LinearMap.congr_fun h2 w
  simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_mul, LinearMap.add_apply] at a b ⊢
  simp only [tot_tmul, map_add]
  rw [sub_eq_iff_eq_add] at a b
  rw [a, b]
  simp only [add_tmul, tmul_add]
  abel

theorem tot_su2 {X1 X2 X3 : Module.End ℂ V} {K1 K2 K3 : Module.End ℂ W} (H : Su2 X1 X2 X3) (K : Su2 K1 K2 K3) :
    Su2 (tot X1 K1) (tot X2 K2) (tot X3 K3) := ⟨tot_comm H.r12 K.r12, tot_comm H.r23 K.r23, tot_comm H.r31 K.r31⟩

theorem tot_hh (X3 : Module.End ℂ V) (K3 : Module.End ℂ W) : tot (hh X3) (hh K3) = hh (tot X3 K3) := TensorProduct.ext' fun v w => by
  simp only [tot_tmul, hh, LinearMap.smul_apply, smul_add, smul_tmul', tmul_smul]
theorem tot_ee (X1 X2 : Module.End ℂ V) (K1 K2 : Module.End ℂ W) : tot (ee X1 X2) (ee K1 K2) = ee (tot X1 K1) (tot X2 K2) :=
  TensorProduct.ext' fun v w => by
    simp only [tot_tmul, ee, LinearMap.smul_apply, LinearMap.sub_apply, smul_add, sub_tmul, tmul_sub, ← smul_tmul', tmul_smul]
    abel
theorem tot_ff (X1 X2 : Module.End ℂ V) (K1 K2 : Module.End ℂ W) : tot (ff X1 X2) (ff K1 K2) = ff (tot X1 K1) (tot X2 K2) :=
  TensorProduct.ext' fun v w => by
    simp only [tot_tmul, ff, LinearMap.smul_apply, LinearMap.add_apply, smul_add, add_tmul, tmul_add, ← smul_tmul', tmul_smul]
    abel

/-- 水準 k の関数の空間（定義）：X_a の表現で、最高の重さ k、次元 k + 1（右の重複の一つ分） -/
structure Level (X1 X2 X3 : Module.End ℂ V) (k : ℕ) : Prop where
  su2 : Su2 X1 X2 X3
  dim : Module.finrank ℂ V = k + 1
  prim : ∃ x, Prim (hh X3) (ee X1 X2) x k

variable {X1 X2 X3 : Module.End ℂ V} {k : ℕ}

theorem Level.fin (H : Level X1 X2 X3 k) : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [H.dim]; omega)

theorem Level.sq (H : Level X1 X2 X3 k) (v : V) : X1 (X1 v) + X2 (X2 v) + X3 (X3 v) = (-((k : ℂ) * (k + 2))) • v := by
  haveI := H.fin
  obtain ⟨x, hx⟩ := H.prim
  have h := cas_scalar (su2_rep H.su2) hx H.dim v
  rw [cas_eq H.su2] at h
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.mul_apply] at h
  rw [neg_smul, ← h, neg_neg]

/-- 定理（中）：V ⊗ W の基底で、Σ(X_a + K_a)² が −n(n + 2) になるもの -/
theorem total_basis [FiniteDimensional ℂ W] (H : Level X1 X2 X3 k) {K1 K2 K3 : Module.End ℂ W} (K : Su2 K1 K2 K3) {Q : Type*} [Fintype Q] [Nonempty Q]
    {w : Q → W} {b : Q → ℕ} (hb : Function.Injective b) (Pw : ∀ q, Prim (hh K3) (ee K1 K2) (w q) (b q))
    (hW : Module.finrank ℂ W = ∑ q, (b q + 1)) :
    ∃ B : Basis (Idx k b) ℂ (V ⊗[ℂ] W), ∀ j, tot X1 K1 (tot X1 K1 (B j)) + tot X2 K2 (tot X2 K2 (B j)) + tot X3 K3 (tot X3 K3 (B j))
      = (-((wt k b j : ℂ) * (wt k b j + 2))) • B j := by
  haveI := H.fin
  obtain ⟨x, hx⟩ := H.prim
  obtain ⟨B, hB⟩ := decomposition (su2_rep H.su2) (su2_rep K) hx H.dim hb Pw hW
  refine ⟨B, fun j => ?_⟩
  have h := hB j
  rw [tot_hh, tot_ee, tot_ff, cas_eq (tot_su2 H.su2 K)] at h
  simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.mul_apply] at h
  rw [neg_smul, ← h, neg_neg]

/-! ### スカラー -/

/-- 2D_a = 2X_a + A_a（定義、V ⊗ T の上） -/
noncomputable def E2 (X : Module.End ℂ V) (A : Module.End ℂ W) : Module.End ℂ (V ⊗[ℂ] W) := 2 * X.rTensor W + A.lTensor V

/-- L₀ = −Σ D_a²（定義） -/
noncomputable def L0 (X1 X2 X3 : Module.End ℂ V) : Module.End ℂ (V ⊗[ℂ] T3) :=
  (-(1 / 4) : ℂ) • (E2 X1 ad1 * E2 X1 ad1 + E2 X2 ad2 * E2 X2 ad2 + E2 X3 ad3 * E2 X3 ad3)

theorem rTensor_sq (H : Level X1 X2 X3 k) (z : V ⊗[ℂ] W) : X1.rTensor W (X1.rTensor W z) + X2.rTensor W (X2.rTensor W z)
    + X3.rTensor W (X3.rTensor W z) = (-((k : ℂ) * (k + 2))) • z := by
  induction z with
  | zero => simp
  | add p q hp hq => rw [smul_add, ← hp, ← hq]; simp only [map_add]; abel
  | tmul v w => simp only [LinearMap.rTensor_tmul]; rw [← add_tmul, ← add_tmul, H.sq, smul_tmul']

theorem ad_lTensor_sq (z : V ⊗[ℂ] T3) : ad1.lTensor V (ad1.lTensor V z) + ad2.lTensor V (ad2.lTensor V z) + ad3.lTensor V (ad3.lTensor V z)
    = (-8 : ℂ) • z := by
  induction z with
  | zero => simp
  | add p q hp hq => rw [smul_add, ← hp, ← hq]; simp only [map_add]; abel
  | tmul v w => simp only [LinearMap.lTensor_tmul]; rw [← tmul_add, ← tmul_add, ad_sq, tmul_smul]

/-- 補題（易）：(2X + A)² = 2X² + 2(X + A)² − A² を元に作用させたもの -/
theorem E2_sq (X : Module.End ℂ V) (A : Module.End ℂ W) (z : V ⊗[ℂ] W) : E2 X A (E2 X A z)
    = (2 : ℂ) • X.rTensor W (X.rTensor W z) + (2 : ℂ) • tot X A (tot X A z) - A.lTensor V (A.lTensor V z) := by
  have h := LinearMap.congr_fun (CFT.F7Meron.scalar_casimir_form (X.rTensor W) (A.lTensor V)) z
  simpa only [E2, tot, LinearMap.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, two_end] using h

/-- 定理（重・主）：スカラーのスペクトル。水準 k の空間 ⊗ 随伴表現の上で、L₀ は固有ベクトルの基底をもち、
    固有値は ½k(k+2) + ½n(n+2) − 2（l = k/2、J = n/2 で 2l(l+1) + 2J(J+1) − 2）、n = k + 2 − 2s（s ≤ min(k, 2)）が n + 1 本ずつ -/
theorem scalar_spectrum (H : Level X1 X2 X3 k) : ∃ B : Basis (Idx k (fun _ : Unit => 2)) ℂ (V ⊗[ℂ] T3), ∀ j,
    L0 X1 X2 X3 (B j) = ((k : ℂ) * (k + 2) / 2 + (wt k (fun _ : Unit => 2) j : ℂ) * (wt k (fun _ : Unit => 2) j + 2) / 2 - 2) • B j := by
  obtain ⟨B, hB⟩ := total_basis H ad_su2 (Q := Unit) (b := fun _ => 2) (fun _ _ _ => rfl) (fun _ => ad_prim) (by simp)
  refine ⟨B, fun j => ?_⟩
  have a := rTensor_sq H (B j)
  have b := ad_lTensor_sq (B j)
  have c := hB j
  simp only [L0, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mul_apply, E2_sq]
  have e : ∀ p1 p2 p3 q1 q2 q3 r1 r2 r3 : V ⊗[ℂ] T3, (2 : ℂ) • p1 + (2 : ℂ) • q1 - r1 + ((2 : ℂ) • p2 + (2 : ℂ) • q2 - r2)
      + ((2 : ℂ) • p3 + (2 : ℂ) • q3 - r3) = (2 : ℂ) • (p1 + p2 + p3) + (2 : ℂ) • (q1 + q2 + q3) - (r1 + r2 + r3) := fun _ _ _ _ _ _ _ _ _ => by module
  rw [e, a, b, c]
  module

/-! ### ベクトル -/

section vector
variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- 作用素を成分とする行列の作用（定義） -/
noncomputable def act (M : Fin 3 → Fin 3 → Module.End ℂ N) : Module.End ℂ (Fin 3 → N) :=
  LinearMap.pi fun d => ∑ c, M d c ∘ₗ LinearMap.proj c

theorem act_apply (M : Fin 3 → Fin 3 → Module.End ℂ N) (f : Fin 3 → N) (d : Fin 3) : act M f d = M d 0 (f 0) + M d 1 (f 1) + M d 2 (f 2) := by
  simp [act, Fin.sum_univ_three]

theorem act_sq (M : Matrix (Fin 3) (Fin 3) (Module.End ℂ N)) (f : Fin 3 → N) : act M (act M f) = act (sqE M) f := by
  funext d
  simp only [act_apply, sqE, map_add, LinearMap.add_apply, LinearMap.mul_apply]
  abel

end vector

/-- 4L₁ の成分（定義）：(2curl_D)² − 4G_D D_D + 4ℛ -/
noncomputable def L1mat (X1 X2 X3 : Module.End ℂ V) (d c : Fin 3) : Module.End ℂ (V ⊗[ℂ] T3) :=
  sqE (curlE (X1.rTensor T3) (X2.rTensor T3) (X3.rTensor T3) (ad1.lTensor V) (ad2.lTensor V) (ad3.lTensor V)) d c
    - gradDiv (X1.rTensor T3) (X2.rTensor T3) (X3.rTensor T3) (ad1.lTensor V) (ad2.lTensor V) (ad3.lTensor V) d c
    + curvF (X1.rTensor T3) (X2.rTensor T3) (X3.rTensor T3) (ad1.lTensor V) (ad2.lTensor V) (ad3.lTensor V) d c

/-- L₁ = curl_D² − G_D D_D + ℛ（定義） -/
noncomputable def L1 (X1 X2 X3 : Module.End ℂ V) : Module.End ℂ (Fin 3 → V ⊗[ℂ] T3) := (1 / 4 : ℂ) • act (L1mat X1 X2 X3)

/-- V ⊗ (T ⊗ S) ≃ (V ⊗ T)³（定義）：Φ(v ⊗ (t ⊗ s))_d = s_d v ⊗ t -/
noncomputable def Φ (V : Type*) [AddCommGroup V] [Module ℂ V] : V ⊗[ℂ] (T3 ⊗[ℂ] T3) ≃ₗ[ℂ] (Fin 3 → V ⊗[ℂ] T3) :=
  (TensorProduct.assoc ℂ V T3 T3).symm ≪≫ₗ TensorProduct.piScalarRight ℂ ℂ (V ⊗[ℂ] T3) (Fin 3)

theorem Φ_tmul (v : V) (t s : T3) (d : Fin 3) : Φ V (v ⊗ₜ (t ⊗ₜ s)) d = s d • (v ⊗ₜ[ℂ] t) := by
  simp [Φ, TensorProduct.piScalarRight]

/-- 補題（中）：K_a は Φ でベクトルの添字と随伴表現の合成になる -/
theorem Φ_spin (a : Fin 3) (z : V ⊗[ℂ] (T3 ⊗[ℂ] T3)) :
    act (spinK (ad1.lTensor V) (ad2.lTensor V) (ad3.lTensor V) a) (Φ V z)
      = Φ V ((tot ((![ad1, ad2, ad3] : Fin 3 → Module.End ℂ T3) a) ((![ad1, ad2, ad3] : Fin 3 → Module.End ℂ T3) a)).lTensor V z) := by
  induction z with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul v y =>
    induction y with
    | zero => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | tmul t s =>
      funext d
      rw [act_apply, LinearMap.lTensor_tmul, tot_tmul, tmul_add, map_add, Pi.add_apply]
      simp only [Φ_tmul]
      fin_cases a <;> fin_cases d <;>
        simp [spinK, ad1_apply, ad2_apply, ad3_apply, two_end, smul_smul, tmul_smul] <;> module

theorem Φ_X (X : Module.End ℂ V) (z : V ⊗[ℂ] (T3 ⊗[ℂ] T3)) (d : Fin 3) : Φ V (X.rTensor (T3 ⊗[ℂ] T3) z) d = X.rTensor T3 (Φ V z d) := by
  induction z with
  | zero => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq]
  | tmul v y =>
    induction y with
    | zero => simp
    | add p q hp hq => simp only [tmul_add, map_add, Pi.add_apply, hp, hq]
    | tmul t s => simp only [LinearMap.rTensor_tmul, Φ_tmul, _root_.map_smul]

/-- 2X の対角行列（定義） -/
def diag2 {R : Type*} [Ring R] (X : R) : Matrix (Fin 3) (Fin 3) R := !![2 * X, 0, 0; 0, 2 * X, 0; 0, 0, 2 * X]

theorem act_add {N : Type*} [AddCommGroup N] [Module ℂ N] (M P : Matrix (Fin 3) (Fin 3) (Module.End ℂ N)) (f : Fin 3 → N) :
    act (M + P) f = act M f + act P f := by
  funext d
  simp only [act_apply, Matrix.add_apply, LinearMap.add_apply, Pi.add_apply]
  abel

/-- 補題（中）：2X_a + K_a の Φ での姿 -/
theorem Φ_shift (X : Module.End ℂ V) (a : Fin 3) (z : V ⊗[ℂ] (T3 ⊗[ℂ] T3)) :
    act (diag2 (X.rTensor T3) + spinK (ad1.lTensor V) (ad2.lTensor V) (ad3.lTensor V) a) (Φ V z)
      = Φ V ((2 * X.rTensor (T3 ⊗[ℂ] T3)
        + (tot ((![ad1, ad2, ad3] : Fin 3 → Module.End ℂ T3) a) ((![ad1, ad2, ad3] : Fin 3 → Module.End ℂ T3) a)).lTensor V) z) := by
  rw [act_add, Φ_spin, LinearMap.add_apply, map_add, LinearMap.mul_apply, two_end, _root_.map_smul]
  congr 1
  funext d
  rw [Pi.smul_apply, Φ_X, act_apply]
  fin_cases d <;> simp [diag2, two_end]

/-- 補題（中）：カシミールの形の作用 -/
theorem act_cas {N : Type*} [AddCommGroup N] [Module ℂ N] (x1 x2 x3 a1 a2 a3 : Module.End ℂ N) (f : Fin 3 → N) :
    act (casForm x1 x2 x3 a1 a2 a3) f
      = -(act (diag2 x1 + spinK a1 a2 a3 0) (act (diag2 x1 + spinK a1 a2 a3 0) f)) - act (diag2 x2 + spinK a1 a2 a3 1) (act (diag2 x2 + spinK a1 a2 a3 1) f)
        - act (diag2 x3 + spinK a1 a2 a3 2) (act (diag2 x3 + spinK a1 a2 a3 2) f) - act (spinK a1 a2 a3 0) (act (spinK a1 a2 a3 0) f)
        - act (spinK a1 a2 a3 1) (act (spinK a1 a2 a3 1) f) - act (spinK a1 a2 a3 2) (act (spinK a1 a2 a3 2) f) - (8 : ℂ) • f := by
  have h8 : ∀ w : N, (-8 : Module.End ℂ N) w = -((8 : ℂ) • w) := fun w => by
    rw [show (-8 : Module.End ℂ N) = algebraMap ℂ (Module.End ℂ N) (-8) by simp [map_ofNat], Module.algebraMap_end_apply, neg_smul]
  have hd : ∀ d, ((!![-8, 0, 0; 0, -8, 0; 0, 0, -8] : Matrix (Fin 3) (Fin 3) (Module.End ℂ N)) d 0) (f 0)
      + ((!![-8, 0, 0; 0, -8, 0; 0, 0, -8] : Matrix (Fin 3) (Fin 3) (Module.End ℂ N)) d 1) (f 1)
      + ((!![-8, 0, 0; 0, -8, 0; 0, 0, -8] : Matrix (Fin 3) (Fin 3) (Module.End ℂ N)) d 2) (f 2) = -((8 : ℂ) • f d) := fun d => by
    fin_cases d <;> simp [h8]
  simp only [act_sq]
  funext d
  have k := hd d
  simp only [act_apply, casForm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
  rw [sub_eq_add_neg _ ((8 : ℂ) • f d), ← k]
  simp only [diag2]
  abel

theorem lift_comm (A : Module.End ℂ V) (B : Module.End ℂ W) : A.rTensor W * B.lTensor V = B.lTensor V * A.rTensor W :=
  TensorProduct.ext' fun v w => by simp

theorem Su2.r (H : Su2 X1 X2 X3) : Su2 (X1.rTensor W) (X2.rTensor W) (X3.rTensor W) := by
  have h : ∀ A B C : Module.End ℂ V, A * B - B * A = 2 * C → A.rTensor W * B.rTensor W - B.rTensor W * A.rTensor W = 2 * C.rTensor W := fun A B C e =>
    TensorProduct.ext' fun v w => by
      have := LinearMap.congr_fun e v
      simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end, LinearMap.rTensor_tmul] at this ⊢
      rw [← sub_tmul, this, smul_tmul']
  exact ⟨h _ _ _ H.r12, h _ _ _ H.r23, h _ _ _ H.r31⟩

theorem Su2.l {K1 K2 K3 : Module.End ℂ W} (H : Su2 K1 K2 K3) : Su2 (K1.lTensor V) (K2.lTensor V) (K3.lTensor V) := by
  have h : ∀ A B C : Module.End ℂ W, A * B - B * A = 2 * C → A.lTensor V * B.lTensor V - B.lTensor V * A.lTensor V = 2 * C.lTensor V := fun A B C e =>
    TensorProduct.ext' fun v w => by
      have := LinearMap.congr_fun e w
      simp only [LinearMap.sub_apply, LinearMap.mul_apply, two_end, LinearMap.lTensor_tmul] at this ⊢
      rw [← tmul_sub, this, tmul_smul]
  exact ⟨h _ _ _ H.r12, h _ _ _ H.r23, h _ _ _ H.r31⟩

theorem ad_lT_sq : ad1.lTensor V * ad1.lTensor V + ad2.lTensor V * ad2.lTensor V + ad3.lTensor V * ad3.lTensor V = (-8 : Module.End ℂ (V ⊗[ℂ] T3)) :=
  LinearMap.ext fun z => by
    have := ad_lTensor_sq z
    rw [show (-8 : Module.End ℂ (V ⊗[ℂ] T3)) = algebraMap ℂ (Module.End ℂ (V ⊗[ℂ] T3)) (-8) by simp [map_ofNat], Module.algebraMap_end_apply, ← this]
    rfl

/-- 二つの随伴表現の合成の重さ（定義）：4, 2, 0 -/
def bv (q : Fin 3) : ℕ := 2 + 2 - 2 * q

/-- 定理（重・主）：ベクトルのスペクトル。水準 k の空間 ⊗ 随伴表現の 3 成分の上で、L₁ は固有ベクトルの基底をもち、
    固有値は ½k(k+2) + ½n(n+2) − 2、n = k + b − 2s（b = 4, 2, 0、s ≤ min(k, b)）が n + 1 本ずつ -/
theorem vector_spectrum (H : Level X1 X2 X3 k) : ∃ B : Basis (Idx k bv) ℂ (Fin 3 → V ⊗[ℂ] T3), ∀ j,
    L1 X1 X2 X3 (B j) = ((k : ℂ) * (k + 2) / 2 + (wt k bv j : ℂ) * (wt k bv j + 2) / 2 - 2) • B j := by
  have pr : ∀ q : Fin 3, Prim (hh (tot ad3 ad3)) (ee (tot ad1 ad1) (tot ad2 ad2))
      (top (ff ad1 ad2) (ff ad1 ad2) (![1, Complex.I, 0] : T3) (![1, Complex.I, 0] : T3) 2 2 q) (bv q) := fun q => by
    rw [← tot_hh, ← tot_ee]
    exact top_prim (su2_rep ad_su2) (su2_rep ad_su2) ad_prim ad_prim (by omega) (by omega)
  have hbv : Function.Injective bv := by decide
  obtain ⟨B, hB⟩ := total_basis H (tot_su2 ad_su2 ad_su2) hbv pr (by rw [Module.finrank_tensorProduct]; simp [Fin.sum_univ_three, bv])
  refine ⟨B.map (Φ V), fun j => ?_⟩
  rw [Basis.map_apply]
  have hc : (L1mat X1 X2 X3) = casForm (X1.rTensor T3) (X2.rTensor T3) (X3.rTensor T3) (ad1.lTensor V) (ad2.lTensor V) (ad3.lTensor V) := by
    funext d c
    exact vector_operator H.su2.r ad_su2.l (lift_comm _ _) (lift_comm _ _) (lift_comm _ _) (lift_comm _ _) (lift_comm _ _) (lift_comm _ _)
      (lift_comm _ _) (lift_comm _ _) (lift_comm _ _) ad_lT_sq d c
  have v : ∀ (X : Module.End ℂ V) (K : Module.End ℂ (T3 ⊗[ℂ] T3)) (z : V ⊗[ℂ] (T3 ⊗[ℂ] T3)),
      (2 * X.rTensor (T3 ⊗[ℂ] T3) + K.lTensor V) ((2 * X.rTensor (T3 ⊗[ℂ] T3) + K.lTensor V) z)
        = (2 : ℂ) • X.rTensor (T3 ⊗[ℂ] T3) (X.rTensor (T3 ⊗[ℂ] T3) z) + (2 : ℂ) • tot X K (tot X K z) - K.lTensor V (K.lTensor V z) := fun X K z => by
    have h := LinearMap.congr_fun (CFT.F7Meron.vector_casimir_form (X.rTensor (T3 ⊗[ℂ] T3)) (K.lTensor V)) z
    rw [LinearMap.add_apply, LinearMap.mul_apply, LinearMap.mul_apply, ← eq_sub_iff_add_eq] at h
    rw [h]
    simp only [tot, LinearMap.mul_apply, LinearMap.add_apply, two_end]
  rw [L1, LinearMap.smul_apply, hc, act_cas]
  simp only [Φ_shift, Φ_spin, v]
  have a := rTensor_sq (W := T3 ⊗[ℂ] T3) H (B j)
  have c := hB j
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  have e : ∀ p1 p2 p3 q1 q2 q3 r1 r2 r3 z : V ⊗[ℂ] (T3 ⊗[ℂ] T3),
      -(Φ V ((2 : ℂ) • p1 + (2 : ℂ) • q1 - r1)) - Φ V ((2 : ℂ) • p2 + (2 : ℂ) • q2 - r2) - Φ V ((2 : ℂ) • p3 + (2 : ℂ) • q3 - r3)
        - Φ V r1 - Φ V r2 - Φ V r3 - (8 : ℂ) • Φ V z = Φ V ((-2 : ℂ) • (p1 + p2 + p3) + (-2 : ℂ) • (q1 + q2 + q3) - (8 : ℂ) • z) := fun _ _ _ _ _ _ _ _ _ _ => by
    simp only [map_add, map_sub, _root_.map_smul]
    module
  rw [e, a, c]
  simp only [map_add, map_sub, _root_.map_smul]
  module

end total

end CFT.MeronSpectrum
