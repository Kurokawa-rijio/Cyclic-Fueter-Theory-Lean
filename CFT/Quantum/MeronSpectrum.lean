import CFT.Foundations.Sl2Strings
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

end CFT.MeronSpectrum
