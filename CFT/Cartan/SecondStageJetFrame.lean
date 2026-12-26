/-
  II.5 の段 2b：任意の C2 枠で、e_k v と e_k(e_m B) が短い式で書けること。

  * `X_frame`：e_k v = X P k v。`e_X`：e_k(X P m v) = DX P (X P k) (E k) m v。
  * `e_BB_Lw`：e_k B = Lw P k。`e_Lw`：e_k(Lw P m) = Rw P E k m。どちらも連鎖律で、証明の中で B = 0 を使わない
    （仮定 C2 からは B = 0 も出るので、型だけからは読めない）。
  * `Lw_frame`：Lw P k = 0。`Rw_frame`：Rw P E k m = 0（B = 0 から）。
  断り：実の点をもつ C2 枠があるかどうかは、ここでは未解決。
-/
import CFT.Cartan.SecondStageJet
import CFT.Cartan.BjVanishesOnC2

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- 枠の点のデータ（定義） -/
noncomputable def ptF (F : Frame R) (lam : Fin 3 → R) : Pt R :=
  ⟨half, lam 0 - lam 1, lam 0 - lam 2, lam 1 - lam 2, inv01 lam, inv02 lam, inv12 lam, lam 2, alpha F lam, beta F lam, gamma F lam, eta F lam,
    F.e 2 (alpha F lam), F.e 2 (beta F lam), F.e 2 (gamma F lam), F.e 2 (eta F lam)⟩

/-- (λ₀, λ₁, λ₂, α, β, γ, η)（定義） -/
noncomputable def co (F : Frame R) (lam : Fin 3 → R) : Fin 7 → R
  | 0 => lam 0
  | 1 => lam 1
  | 2 => lam 2
  | 3 => alpha F lam
  | 4 => beta F lam
  | 5 => gamma F lam
  | 6 => eta F lam

/-- f = e₂(α, β, γ, η)（定義） -/
noncomputable def fF (F : Frame R) (lam : Fin 3 → R) : Fin 4 → R
  | 0 => F.e 2 (alpha F lam)
  | 1 => F.e 2 (beta F lam)
  | 2 => F.e 2 (gamma F lam)
  | 3 => F.e 2 (eta F lam)

variable {F : Frame R} {lam : Fin 3 → R} (H : C2 F lam)
include H

theorem unit3 (a b c : ℕ) : (lam 0 - lam 1) ^ a * (lam 0 - lam 2) ^ b * (lam 1 - lam 2) ^ c * (inv01 lam ^ a * inv02 lam ^ b * inv12 lam ^ c) = 1 := by
  calc _ = ((lam 0 - lam 1) * inv01 lam) ^ a * ((lam 0 - lam 2) * inv02 lam) ^ b * ((lam 1 - lam 2) * inv12 lam) ^ c := by
        simp only [mul_pow]
        ring
    _ = 1 := by rw [H.h01, H.h02, H.h12, one_pow, one_pow, one_pow, one_mul, one_mul]

theorem X_00 : F.e 0 (co F lam 0) = X (ptF F lam) 0 0 := by
  show F.e 0 (lam 0) = _
  rw [H.pD00]
  simp only [X, ptF]
  ring

theorem X_01 : F.e 0 (co F lam 1) = X (ptF F lam) 0 1 := by
  show F.e 0 (lam 1) = _
  rw [H.pD01]
  simp only [X, ptF]
  ring

theorem X_02 : F.e 0 (co F lam 2) = X (ptF F lam) 0 2 := by
  show F.e 0 (lam 2) = _
  rw [H.pD02]
  simp only [X, ptF]
  ring

theorem X_03 : F.e 0 (co F lam 3) = X (ptF F lam) 0 3 := by
  have u := H.unit_prod 1 2 0 0
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 1 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) ^ 0 * (lam 1 - lam 2) ^ 0 * (F.e 0 (alpha F lam) - X (ptF F lam) 0 3) = 0
  simp only [X, ptF]
  linear_combination H.fs0al - (2*(lam 2 + (lam 0 - lam 2) - (lam 1 - lam 2))) * (half : R) * unit3 H 2 0 0 - (lam 2 + (lam 0 - lam 2) - (lam 1 - lam 2)) * H.hhf - (2*(lam 1 - lam 2)*(2*(eta F lam)^2*(lam 0 - lam 2)^3 - 2*(eta F lam)^2*(lam 0 - lam 2)^2*(lam 1 - lam 2) - F.e 2 (gamma F lam)*(lam 1 - lam 2) + 4*(gamma F lam)^2*(lam 0 - lam 2)^2*(lam 1 - lam 2) - 2*(gamma F lam)^2*(lam 0 - lam 2)*(lam 1 - lam 2)^2 + (gamma F lam)^2*(lam 1 - lam 2)^3)) * unit3 H 2 0 0

theorem X_04 : F.e 0 (co F lam 4) = X (ptF F lam) 0 4 := by
  have u := H.unit_prod 0 2 0 0
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 0 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) ^ 0 * (lam 1 - lam 2) ^ 0 * (F.e 0 (beta F lam) - X (ptF F lam) 0 4) = 0
  simp only [X, ptF]
  linear_combination H.fs0be - (eta F lam*gamma F lam*(lam 0 - lam 2)^2*((lam 0 - lam 2)^2 + 3*(lam 1 - lam 2)^2)) * unit3 H 2 0 0 - (F.e 2 (eta F lam)*(lam 0 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))) * unit3 H 1 0 0

theorem X_05 : F.e 0 (co F lam 5) = X (ptF F lam) 0 5 := by
  have u := H.unit_prod 0 0 2 1
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 0 * (lam 0 - lam 1) ^ 0 * (lam 0 - lam 2) ^ 2 * (lam 1 - lam 2) ^ 1 * (F.e 0 (gamma F lam) - X (ptF F lam) 0 5) = 0
  simp only [X, ptF]
  linear_combination H.fs0ga - (-(lam 0 - lam 2)^2*(2*alpha F lam*gamma F lam*(lam 0 - lam 2)^3 - 3*alpha F lam*gamma F lam*(lam 0 - lam 2)^2*(lam 1 - lam 2) + 3*alpha F lam*gamma F lam*(lam 0 - lam 2)*(lam 1 - lam 2)^2 + F.e 2 (alpha F lam)*(lam 0 - lam 2) - F.e 2 (alpha F lam)*(lam 1 - lam 2))) * unit3 H 0 0 1

theorem X_06 : F.e 0 (co F lam 6) = X (ptF F lam) 0 6 := by
  have u := H.unit_prod 0 0 1 1
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 0 * (lam 0 - lam 1) ^ 0 * (lam 0 - lam 2) ^ 1 * (lam 1 - lam 2) ^ 1 * (F.e 0 (eta F lam) - X (ptF F lam) 0 6) = 0
  simp only [X, ptF]
  linear_combination H.fs0et - (-(lam 1 - lam 2)^2*(5*beta F lam*gamma F lam*(lam 0 - lam 2)^2 - 4*beta F lam*gamma F lam*(lam 0 - lam 2)*(lam 1 - lam 2) + 2*beta F lam*gamma F lam*(lam 1 - lam 2)^2 - F.e 2 (beta F lam))) * unit3 H 0 1 0 - (-alpha F lam*eta F lam*(lam 0 - lam 2)^2*(4*(lam 0 - lam 2)^2 - 6*(lam 0 - lam 2)*(lam 1 - lam 2) + 3*(lam 1 - lam 2)^2)) * unit3 H 0 0 1

theorem X_10 : F.e 1 (co F lam 0) = X (ptF F lam) 1 0 := by
  show F.e 1 (lam 0) = _
  rw [H.pD10]
  simp only [X, ptF]
  ring

theorem X_11 : F.e 1 (co F lam 1) = X (ptF F lam) 1 1 := by
  show F.e 1 (lam 1) = _
  rw [H.pD11]
  simp only [X, ptF]
  ring

theorem X_12 : F.e 1 (co F lam 2) = X (ptF F lam) 1 2 := by
  show F.e 1 (lam 2) = _
  rw [H.pD12]
  simp only [X, ptF]
  ring

theorem X_13 : F.e 1 (co F lam 3) = X (ptF F lam) 1 3 := by
  have u := H.unit_prod 0 2 0 0
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 0 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) ^ 0 * (lam 1 - lam 2) ^ 0 * (F.e 1 (alpha F lam) - X (ptF F lam) 1 3) = 0
  simp only [X, ptF]
  linear_combination H.fs1al - (eta F lam*gamma F lam*(lam 1 - lam 2)^2*(3*(lam 0 - lam 2)^2 + (lam 1 - lam 2)^2)) * unit3 H 2 0 0 - (F.e 2 (eta F lam)*(lam 1 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))) * unit3 H 1 0 0

theorem X_14 : F.e 1 (co F lam 4) = X (ptF F lam) 1 4 := by
  have u := H.unit_prod 1 2 0 2
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 1 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) ^ 0 * (lam 1 - lam 2) ^ 2 * (F.e 1 (beta F lam) - X (ptF F lam) 1 4) = 0
  simp only [X, ptF]
  linear_combination H.fs1be - (-2*(2*lam 2*(lam 0 - lam 2)^2 - 2*lam 2*(lam 0 - lam 2)*(lam 1 - lam 2) + lam 2*(lam 1 - lam 2)^2 + 2*(lam 0 - lam 2)^3 - 2*(lam 0 - lam 2)^2*(lam 1 - lam 2) - (lam 0 - lam 2)*(lam 1 - lam 2)^2 + (lam 1 - lam 2)^3)) * (half : R) * unit3 H 2 0 2 - (-(2*lam 2*(lam 0 - lam 2)^2 - 2*lam 2*(lam 0 - lam 2)*(lam 1 - lam 2) + lam 2*(lam 1 - lam 2)^2 + 2*(lam 0 - lam 2)^3 - 2*(lam 0 - lam 2)^2*(lam 1 - lam 2) - (lam 0 - lam 2)*(lam 1 - lam 2)^2 + (lam 1 - lam 2)^3)) * H.hhf - (-2*(lam 0 - lam 2)^2*(lam 1 - lam 2)^2*(-F.e 2 (gamma F lam) + 3*(gamma F lam)^2*(lam 0 - lam 2)^2)) * unit3 H 2 0 0 - (-4*(eta F lam)^2*(lam 0 - lam 2)*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))*(3*(lam 0 - lam 2)^2 - 3*(lam 0 - lam 2)*(lam 1 - lam 2) + (lam 1 - lam 2)^2)) * unit3 H 1 0 0 - (-2*(alpha F lam)^2*(lam 0 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^2*(6*(lam 0 - lam 2)^2 - 6*(lam 0 - lam 2)*(lam 1 - lam 2) + 5*(lam 1 - lam 2)^2)) * unit3 H 0 0 2

theorem X_15 : F.e 1 (co F lam 5) = X (ptF F lam) 1 5 := by
  have u := H.unit_prod 0 0 1 2
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 0 * (lam 0 - lam 1) ^ 0 * (lam 0 - lam 2) ^ 1 * (lam 1 - lam 2) ^ 2 * (F.e 1 (gamma F lam) - X (ptF F lam) 1 5) = 0
  simp only [X, ptF]
  linear_combination H.fs1ga - (-(lam 1 - lam 2)^2*(3*beta F lam*gamma F lam*(lam 0 - lam 2)^2*(lam 1 - lam 2) - 3*beta F lam*gamma F lam*(lam 0 - lam 2)*(lam 1 - lam 2)^2 + 2*beta F lam*gamma F lam*(lam 1 - lam 2)^3 + F.e 2 (beta F lam)*(lam 0 - lam 2) - F.e 2 (beta F lam)*(lam 1 - lam 2))) * unit3 H 0 1 0

theorem X_16 : F.e 1 (co F lam 6) = X (ptF F lam) 1 6 := by
  have u := H.unit_prod 0 0 1 1
  refine sub_eq_zero.mp (u.mul_right_eq_zero.mp ?_)
  show (2 : R) ^ 0 * (lam 0 - lam 1) ^ 0 * (lam 0 - lam 2) ^ 1 * (lam 1 - lam 2) ^ 1 * (F.e 1 (eta F lam) - X (ptF F lam) 1 6) = 0
  simp only [X, ptF]
  linear_combination H.fs1et - (-beta F lam*eta F lam*(lam 1 - lam 2)^2*(3*(lam 0 - lam 2)^2 - 6*(lam 0 - lam 2)*(lam 1 - lam 2) + 4*(lam 1 - lam 2)^2)) * unit3 H 0 1 0 - (-(lam 0 - lam 2)^2*(2*alpha F lam*gamma F lam*(lam 0 - lam 2)^2 - 4*alpha F lam*gamma F lam*(lam 0 - lam 2)*(lam 1 - lam 2) + 5*alpha F lam*gamma F lam*(lam 1 - lam 2)^2 + F.e 2 (alpha F lam))) * unit3 H 0 0 1

theorem X_20 : F.e 2 (co F lam 0) = X (ptF F lam) 2 0 := by
  show F.e 2 (lam 0) = _
  rw [H.pD20]
  simp only [X, ptF]
  ring

theorem X_21 : F.e 2 (co F lam 1) = X (ptF F lam) 2 1 := by
  show F.e 2 (lam 1) = _
  rw [H.pD21]
  simp only [X, ptF]
  ring

theorem X_22 : F.e 2 (co F lam 2) = X (ptF F lam) 2 2 := by
  show F.e 2 (lam 2) = _
  rw [H.pD22]
  simp only [X, ptF]
  ring

theorem X_23 : F.e 2 (co F lam 3) = X (ptF F lam) 2 3 := by
  rfl

theorem X_24 : F.e 2 (co F lam 4) = X (ptF F lam) 2 4 := by
  rfl

theorem X_25 : F.e 2 (co F lam 5) = X (ptF F lam) 2 5 := by
  rfl

theorem X_26 : F.e 2 (co F lam 6) = X (ptF F lam) 2 6 := by
  rfl

/-- 種類：定理。e_k v は 1 段目の解 -/
theorem X_frame (k : Fin 3) : (fun v => F.e k (co F lam v)) = X (ptF F lam) k := by
  funext v
  fin_cases k <;> fin_cases v
  · exact X_00 H
  · exact X_01 H
  · exact X_02 H
  · exact X_03 H
  · exact X_04 H
  · exact X_05 H
  · exact X_06 H
  · exact X_10 H
  · exact X_11 H
  · exact X_12 H
  · exact X_13 H
  · exact X_14 H
  · exact X_15 H
  · exact X_16 H
  · exact X_20 H
  · exact X_21 H
  · exact X_22 H
  · exact X_23 H
  · exact X_24 H
  · exact X_25 H
  · exact X_26 H

theorem e_half (k : Fin 3) : F.e k (half : R) = 0 := by
  have h := congrArg (F.e k) (H.hhf)
  rw [Derivation.leibniz, H.e_ofNat, Derivation.map_one_eq_zero, smul_zero, add_zero, smul_eq_mul] at h
  exact (two_isUnit.mul_right_eq_zero).mp h

theorem e_inv {a b : R} (h : a * b = 1) (k : Fin 3) : F.e k b = -(b ^ 2 * F.e k a) := by
  have e := congrArg (F.e k) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
  linear_combination b * e - F.e k b * h

theorem e_i01 (k : Fin 3) : F.e k (inv01 lam) = -(inv01 lam ^ 2 * (F.e k (lam 0) - F.e k (lam 1))) := by
  rw [e_inv H H.h01, map_sub]

theorem e_i02 (k : Fin 3) : F.e k (inv02 lam) = -(inv02 lam ^ 2 * (F.e k (lam 0) - F.e k (lam 2))) := by
  rw [e_inv H H.h02, map_sub]

theorem e_i12 (k : Fin 3) : F.e k (inv12 lam) = -(inv12 lam ^ 2 * (F.e k (lam 1) - F.e k (lam 2))) := by
  rw [e_inv H H.h12, map_sub]

/-- 積と冪の微分 -/
theorem e_mul (k : Fin 3) (a b : R) : F.e k (a * b) = a * F.e k b + b * F.e k a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem e_pow (k : Fin 3) (a : R) (n : ℕ) : F.e k (a ^ (n + 1)) = (n + 1 : ℕ) * a ^ n * F.e k a := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem e_p2 (k : Fin 3) (a : R) : F.e k (a ^ 2) = 2 * a ^ 1 * F.e k a := by
  rw [e_pow H k a 1]
  norm_num

theorem e_p3 (k : Fin 3) (a : R) : F.e k (a ^ 3) = 3 * a ^ 2 * F.e k a := by
  rw [e_pow H k a 2]
  norm_num

theorem e_p4 (k : Fin 3) (a : R) : F.e k (a ^ 4) = 4 * a ^ 3 * F.e k a := by
  rw [e_pow H k a 3]
  norm_num

theorem eX_00 (k : Fin 3) : F.e k (X (ptF F lam) 0 0) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 0 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_01 (k : Fin 3) : F.e k (X (ptF F lam) 0 1) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 1 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_02 (k : Fin 3) : F.e k (X (ptF F lam) 0 2) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 2 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_03 (k : Fin 3) : F.e k (X (ptF F lam) 0 3) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 3 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_04 (k : Fin 3) : F.e k (X (ptF F lam) 0 4) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 4 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_05 (k : Fin 3) : F.e k (X (ptF F lam) 0 5) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 5 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_06 (k : Fin 3) : F.e k (X (ptF F lam) 0 6) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 0 6 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_10 (k : Fin 3) : F.e k (X (ptF F lam) 1 0) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 0 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_11 (k : Fin 3) : F.e k (X (ptF F lam) 1 1) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 1 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_12 (k : Fin 3) : F.e k (X (ptF F lam) 1 2) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 2 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_13 (k : Fin 3) : F.e k (X (ptF F lam) 1 3) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 3 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_14 (k : Fin 3) : F.e k (X (ptF F lam) 1 4) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 4 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_15 (k : Fin 3) : F.e k (X (ptF F lam) 1 5) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 5 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_16 (k : Fin 3) : F.e k (X (ptF F lam) 1 6) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 1 6 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_20 (k : Fin 3) : F.e k (X (ptF F lam) 2 0) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 0 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_21 (k : Fin 3) : F.e k (X (ptF F lam) 2 1) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 1 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_22 (k : Fin 3) : F.e k (X (ptF F lam) 2 2) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 2 := by
  simp only [X, DX, ptF, co, fF, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, e_half H, e_i01 H, e_i02 H, e_i12 H, H.e_ofNat]
  ring

theorem eX_23 (k : Fin 3) : F.e k (X (ptF F lam) 2 3) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 3 := by
  rfl

theorem eX_24 (k : Fin 3) : F.e k (X (ptF F lam) 2 4) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 4 := by
  rfl

theorem eX_25 (k : Fin 3) : F.e k (X (ptF F lam) 2 5) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 5 := by
  rfl

theorem eX_26 (k : Fin 3) : F.e k (X (ptF F lam) 2 6) = DX (ptF F lam) (fun v => F.e k (co F lam v)) (fun j => F.e k (fF F lam j)) 2 6 := by
  rfl

/-- 種類：定理。e_k(e_m v) の短い式 -/
theorem e_X (k m : Fin 3) (v : Fin 7) :
    F.e k (X (ptF F lam) m v) = DX (ptF F lam) (X (ptF F lam) k) (fun j => F.e k (fF F lam j)) m v := by
  rw [← X_frame H k]
  fin_cases m <;> fin_cases v
  · exact eX_00 H k
  · exact eX_01 H k
  · exact eX_02 H k
  · exact eX_03 H k
  · exact eX_04 H k
  · exact eX_05 H k
  · exact eX_06 H k
  · exact eX_10 H k
  · exact eX_11 H k
  · exact eX_12 H k
  · exact eX_13 H k
  · exact eX_14 H k
  · exact eX_15 H k
  · exact eX_16 H k
  · exact eX_20 H k
  · exact eX_21 H k
  · exact eX_22 H k
  · exact eX_23 H k
  · exact eX_24 H k
  · exact eX_25 H k
  · exact eX_26 H k

theorem BB_frame : BB (ptF F lam) = 0 := by
  rw [← H.Bj_frame, Bj_quad]
  simp only [BB, ptF, schur]
  ring

theorem e_BB (k : Fin 3) : F.e k (BB (ptF F lam)) = ∑ v, GB (ptF F lam) v * F.e k (co F lam v) := by
  simp only [BB, GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat, Fin.sum_univ_seven]
  ring

theorem eGB_0 (k : Fin 3) : F.e k (GB (ptF F lam) 0) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 0 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem eGB_1 (k : Fin 3) : F.e k (GB (ptF F lam) 1) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 1 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem eGB_2 (k : Fin 3) : F.e k (GB (ptF F lam) 2) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 2 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem eGB_3 (k : Fin 3) : F.e k (GB (ptF F lam) 3) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 3 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem eGB_4 (k : Fin 3) : F.e k (GB (ptF F lam) 4) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 4 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem eGB_5 (k : Fin 3) : F.e k (GB (ptF F lam) 5) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 5 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem eGB_6 (k : Fin 3) : F.e k (GB (ptF F lam) 6) = dGB (ptF F lam) (fun v => F.e k (co F lam v)) 6 := by
  simp only [GB, dGB, ptF, co, map_add, map_sub, map_neg, e_mul H, e_p2 H, e_p3 H, e_p4 H, H.e_ofNat]
  ring

theorem e_GB (k : Fin 3) (v : Fin 7) : F.e k (GB (ptF F lam) v) = dGB (ptF F lam) (X (ptF F lam) k) v := by
  rw [← X_frame H k]
  fin_cases v
  · exact eGB_0 H k
  · exact eGB_1 H k
  · exact eGB_2 H k
  · exact eGB_3 H k
  · exact eGB_4 H k
  · exact eGB_5 H k
  · exact eGB_6 H k

/-- 種類：定理。連鎖律 e_k B = Lw P k（証明で B = 0 は使わない） -/
theorem e_BB_Lw (k : Fin 3) : F.e k (BB (ptF F lam)) = Lw (ptF F lam) k := by
  rw [e_BB H k]
  unfold Lw
  rw [← X_frame H k]

/-- 種類：定理。連鎖律 e_k(Lw P m) = Rw P E k m（証明で B = 0 は使わない）。先に e_m、後から e_k -/
theorem e_Lw (k m : Fin 3) :
    F.e k (Lw (ptF F lam) m) = Rw (ptF F lam) (fun k j => F.e k (fF F lam j)) k m := by
  unfold Lw Rw
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [e_mul H, e_X H, e_GB H]
  ring

/-- 種類：定理。Lw P k = 0（e_k B = 0） -/
theorem Lw_frame (k : Fin 3) : Lw (ptF F lam) k = 0 := by
  rw [← e_BB_Lw H k, BB_frame H, map_zero]

/-- 種類：定理。Rw P E k m = 0（e_k(e_m B) = 0 を短い式で） -/
theorem Rw_frame (k m : Fin 3) : Rw (ptF F lam) (fun k j => F.e k (fF F lam j)) k m = 0 := by
  rw [← e_Lw H k m, Lw_frame H m, map_zero]

end CFT.Cartan.Jet
