/-
  II.5（10 の続き）：C2 枠で、固有値がある方向に動かない場合と η = 0 の場合に、実の点で成り立つ式。
  R が整域で、実の点が R の元を分けるなら、固有値はどの方向にも動き、η も 0 でない（`c2_nondegenerate`）。

  C2 枠では σ₁・σ₂ が一定なので、e_k λ は (r, −q, p) に比例する：
      e₀λ = −αpq (r, −q, p)、e₁λ = −βpr (r, −q, p)、e₂λ = γqr (r, −q, p)。
  R は可換 ℚ 代数、φ : R → ℝ は点。N = q² − qr + r²。
  1. `eta_zero`：η = 0（R で恒等的に）なら αβγN(2q − r) = αβγN(q − 2r) = 0。だから αβγN = 0。
  2. `gamma_zero`：γ = 0 なら、どの実の点でも αβ = 0。
  3. `alpha_beta_zero`：α = β = 0 なら、どの実の点でも γ = 0。
  4. `all_zero`：α = β = γ = 0 なら N = 0。だから実の点はない。
  添字の付けかえ（`Frame.perm`・`C2_perm`）で、2 と 3 はどの方向についても成り立つ（`one_zero`・`two_zero`）。
  これらと 5 は `SecondStageNondegenerate.lean` にある。
  5. `c2_nondegenerate`：R が整域で、R の元がすべての実の点で 0 なら 0 のとき、実の C2 枠では α, β, γ, η はどれも 0 でない。
  断り：`eta_zero` と、実の点を仮定する定理には、仮定をみたす例を付けていない。
  α, β, γ, η がすべて 0 でない C2 枠があるかどうかは、ここでは未解決。だから 5 の仮定をみたす枠があるかも不明。
-/
import CFT.Cartan.SecondStageSpecialAlgebra

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {R : Type*} [CommRing R] [Algebra ℚ R] {F : Frame R} {lam : Fin 3 → R}

section Basic

variable (H : C2 F lam)
include H

/-- e_k v = X_k v（成分の形） -/
theorem ekv (k : Fin 3) (v : Fin 7) : F.e k (co F lam v) = X (ptF F lam) k v := congrFun (X_frame H k) v

omit H in
theorem hpqr : (ptF F lam).p = (ptF F lam).q - (ptF F lam).r := by
  show lam 0 - lam 1 = lam 0 - lam 2 - (lam 1 - lam 2)
  ring

theorem uq : IsUnit (ptF F lam).q := H.u02
theorem ur : IsUnit (ptF F lam).r := H.u12
theorem up : IsUnit (ptF F lam).p := H.u01
theorem up' : IsUnit ((ptF F lam).q - (ptF F lam).r) := by rw [← hpqr]; exact H.u01

theorem ekq (k : Fin 3) : F.e k (ptF F lam).q = X (ptF F lam) k 0 - X (ptF F lam) k 2 := by
  show F.e k (lam 0 - lam 2) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (ekv H k 0) (ekv H k 2)

theorem ekr (k : Fin 3) : F.e k (ptF F lam).r = X (ptF F lam) k 1 - X (ptF F lam) k 2 := by
  show F.e k (lam 1 - lam 2) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (ekv H k 1) (ekv H k 2)

theorem dq0 : F.e 0 (ptF F lam).q = -((ptF F lam).al*((ptF F lam).q - (ptF F lam).r)*(ptF F lam).q)*(2*(ptF F lam).r - (ptF F lam).q) := by
  rw [ekq H]; simp only [X, hpqr (F := F) (lam := lam)]; ring
theorem dr0 : F.e 0 (ptF F lam).r = ((ptF F lam).al*((ptF F lam).q - (ptF F lam).r)*(ptF F lam).q)*(2*(ptF F lam).q - (ptF F lam).r) := by
  rw [ekr H]; simp only [X, hpqr (F := F) (lam := lam)]; ring
theorem dq1 : F.e 1 (ptF F lam).q = -((ptF F lam).be*((ptF F lam).q - (ptF F lam).r)*(ptF F lam).r)*(2*(ptF F lam).r - (ptF F lam).q) := by
  rw [ekq H]; simp only [X, hpqr (F := F) (lam := lam)]; ring
theorem dr1 : F.e 1 (ptF F lam).r = ((ptF F lam).be*((ptF F lam).q - (ptF F lam).r)*(ptF F lam).r)*(2*(ptF F lam).q - (ptF F lam).r) := by
  rw [ekr H]; simp only [X, hpqr (F := F) (lam := lam)]; ring
theorem dq2 : F.e 2 (ptF F lam).q = (ptF F lam).ga*(ptF F lam).q*(ptF F lam).r*(2*(ptF F lam).r - (ptF F lam).q) := by
  rw [ekq H]; simp only [X, hpqr (F := F) (lam := lam)]; ring
theorem dr2 : F.e 2 (ptF F lam).r = -((ptF F lam).ga*(ptF F lam).q*(ptF F lam).r)*(2*(ptF F lam).q - (ptF F lam).r) := by
  rw [ekr H]; simp only [X, hpqr (F := F) (lam := lam)]; ring

end Basic

/-! ### 1. η = 0 -/

section Eta

variable (H : C2 F lam) (he : (ptF F lam).et = 0)
include H he

theorem eta_X (k : Fin 3) : X (ptF F lam) k 6 = 0 := by
  refine (ekv H k 6).symm.trans ?_
  show F.e k (ptF F lam).et = 0
  rw [he, map_zero]

theorem eta_f3 : (ptF F lam).f3 = 0 := eta_X H he 2

theorem eta_f1 : (ptF F lam).f1 = (5*(ptF F lam).q^2 - 4*(ptF F lam).q*(ptF F lam).r + 2*(ptF F lam).r^2)*((ptF F lam).be*(ptF F lam).ga) := by
  have y := nX06 (ptF F lam) H.h02 H.h12
  rw [eta_X H he 0, he] at y
  refine sub_eq_zero.1 (((ur H).pow 2).mul_right_eq_zero.1 ?_)
  linear_combination -y

theorem eta_f0 : (ptF F lam).f0 = -((2*(ptF F lam).q^2 - 4*(ptF F lam).q*(ptF F lam).r + 5*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).ga)) := by
  have y := nX16 (ptF F lam) H.h02 H.h12
  rw [eta_X H he 1, he] at y
  refine sub_eq_zero.1 (((uq H).pow 2).mul_right_eq_zero.1 ?_)
  linear_combination y

theorem eta_e0c : F.e 0 (ptF F lam).ga = -((3*(ptF F lam).q^2 - 6*(ptF F lam).q*(ptF F lam).r + 5*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).ga)) := by
  have y := nX05 (ptF F lam) H.h12
  rw [← ekv H 0 5, eta_f0 H he, he, hpqr] at y
  refine sub_eq_zero.1 ((ur H).mul_right_eq_zero.1 ?_)
  have y' : (ptF F lam).r * F.e 0 (ptF F lam).ga = _ := y
  linear_combination y'

theorem eta_e1c : F.e 1 (ptF F lam).ga = -((5*(ptF F lam).q^2 - 6*(ptF F lam).q*(ptF F lam).r + 3*(ptF F lam).r^2)*((ptF F lam).be*(ptF F lam).ga)) := by
  have y := nX15 (ptF F lam) H.h02
  rw [← ekv H 1 5, eta_f1 H he, he, hpqr] at y
  refine sub_eq_zero.1 ((uq H).mul_right_eq_zero.1 ?_)
  have y' : (ptF F lam).q * F.e 1 (ptF F lam).ga = _ := y
  linear_combination y'

theorem eta_e0b : F.e 0 (ptF F lam).be = (3*(ptF F lam).q^2 + 2*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).be) := by
  have y := nX04 (ptF F lam) H.h01
  rw [← ekv H 0 4, eta_f3 H he, he] at y
  refine sub_eq_zero.1 (((up H).pow 2).mul_right_eq_zero.1 ?_)
  have y' : (ptF F lam).p^2 * F.e 0 (ptF F lam).be = _ := y
  linear_combination y'

theorem eta_e1a : F.e 1 (ptF F lam).al = (2*(ptF F lam).q^2 + 3*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).be) := by
  have y := nX13 (ptF F lam) H.h01
  rw [← ekv H 1 3, eta_f3 H he, he] at y
  refine sub_eq_zero.1 (((up H).pow 2).mul_right_eq_zero.1 ?_)
  have y' : (ptF F lam).p^2 * F.e 1 (ptF F lam).al = _ := y
  linear_combination y'

theorem eta_e2a : F.e 2 (ptF F lam).al = -((2*(ptF F lam).q^2 - 4*(ptF F lam).q*(ptF F lam).r + 5*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).ga)) := eta_f0 H he
theorem eta_e2b : F.e 2 (ptF F lam).be = (5*(ptF F lam).q^2 - 4*(ptF F lam).q*(ptF F lam).r + 2*(ptF F lam).r^2)*((ptF F lam).be*(ptF F lam).ga) := eta_f1 H he

/-- 種類：定理（重）。[e₁, e₂]α から -/
theorem eta_T12 : 12*(ptF F lam).r*((ptF F lam).al*(ptF F lam).be*(ptF F lam).ga*(2*(ptF F lam).q - (ptF F lam).r)*((ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2)) = 0 := by
  have t := F.torsion 1 2 (ptF F lam).al
  rw [eta_e2a H he, eta_e1a H he, Fin.sum_univ_three, eta_e2a H he, eta_e1a H he] at t
  simp only [Gm_frame H, Gm, he, map_neg, map_add, map_sub, fe_mul, fe_p2, d_ofNat (F.e 1), d_ofNat (F.e 2), dq1 H, dr1 H, dq2 H, dr2 H,
    eta_e1a H he, eta_e2a H he, eta_e1c H he, eta_e2b H he, hpqr (F := F) (lam := lam)] at t
  linear_combination -t

/-- 種類：定理（重）。[e₀, e₂]β から -/
theorem eta_T02 : 12*(ptF F lam).q*((ptF F lam).al*(ptF F lam).be*(ptF F lam).ga*((ptF F lam).q - 2*(ptF F lam).r)*((ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2)) = 0 := by
  have t := F.torsion 0 2 (ptF F lam).be
  rw [eta_e2b H he, eta_e0b H he, Fin.sum_univ_three, eta_e2b H he, eta_e0b H he] at t
  simp only [Gm_frame H, Gm, he, map_neg, map_add, map_sub, fe_mul, fe_p2, d_ofNat (F.e 0), d_ofNat (F.e 2), dq0 H, dr0 H, dq2 H, dr2 H,
    eta_e0b H he, eta_e2b H he, eta_e0c H he, eta_e2a H he, hpqr (F := F) (lam := lam)] at t
  linear_combination -t

/-- 種類：定理（重・主）。η = 0 の C2 枠では αβγN = 0 -/
theorem eta_zero : (ptF F lam).al*(ptF F lam).be*(ptF F lam).ga*((ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2) = 0 := by
  have u12 : IsUnit (12 : R) := by exact_mod_cast natCast_isUnit (R := R) 12 (by norm_num)
  have a := (u12.mul (ur H)).mul_right_eq_zero.1 (eta_T12 H he)
  have b := (u12.mul (uq H)).mul_right_eq_zero.1 (eta_T02 H he)
  have u3 : IsUnit (3 : R) := by exact_mod_cast natCast_isUnit (R := R) 3 (by norm_num)
  refine (u3.mul (ur H)).mul_right_eq_zero.1 ?_
  linear_combination a - 2*b

end Eta

/-! ### 2. γ = 0 -/

section Gamma

variable (H : C2 F lam) (hc : (ptF F lam).ga = 0)
include H hc

theorem ga_X (k : Fin 3) : X (ptF F lam) k 5 = 0 := by
  refine (ekv H k 5).symm.trans ?_
  show F.e k (ptF F lam).ga = 0
  rw [hc, map_zero]

theorem ga_f2 : (ptF F lam).f2 = 0 := ga_X H hc 2

theorem ga_f0 : (ptF F lam).f0 = -((ptF F lam).q*(ptF F lam).r*((ptF F lam).be*(ptF F lam).et)) := by
  have y := nX05 (ptF F lam) H.h12
  rw [ga_X H hc 0, hc] at y
  refine sub_eq_zero.1 ((up H).mul_right_eq_zero.1 ?_)
  linear_combination y

theorem ga_f1 : (ptF F lam).f1 = (ptF F lam).q*(ptF F lam).r*((ptF F lam).al*(ptF F lam).et) := by
  have y := nX15 (ptF F lam) H.h02
  rw [ga_X H hc 1, hc] at y
  refine sub_eq_zero.1 ((up H).mul_right_eq_zero.1 ?_)
  linear_combination y

theorem ga_e0h : (ptF F lam).r * F.e 0 (ptF F lam).et = -((ptF F lam).al*(ptF F lam).et*(((ptF F lam).q - (ptF F lam).r)*(4*(ptF F lam).q^2 - 2*(ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2))) := by
  have y := nX06 (ptF F lam) H.h02 H.h12
  rw [← ekv H 0 6, ga_f1 H hc, hc] at y
  have y' : (ptF F lam).q*(ptF F lam).r * F.e 0 (ptF F lam).et = _ := y
  refine sub_eq_zero.1 ((uq H).mul_right_eq_zero.1 ?_)
  linear_combination y'

theorem ga_e1h : (ptF F lam).q * F.e 1 (ptF F lam).et = (ptF F lam).be*(ptF F lam).et*(((ptF F lam).q - (ptF F lam).r)*((ptF F lam).q^2 - 2*(ptF F lam).q*(ptF F lam).r + 4*(ptF F lam).r^2)) := by
  have y := nX16 (ptF F lam) H.h02 H.h12
  rw [← ekv H 1 6, ga_f0 H hc, hc] at y
  have y' : (ptF F lam).q*(ptF F lam).r * F.e 1 (ptF F lam).et = _ := y
  refine sub_eq_zero.1 ((ur H).mul_right_eq_zero.1 ?_)
  linear_combination y'

theorem ga_e1a : ((ptF F lam).q - (ptF F lam).r) * F.e 1 (ptF F lam).al = ((ptF F lam).q - (ptF F lam).r)*(2*(ptF F lam).q^2 + 3*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).be) + (ptF F lam).r*(ptF F lam).f3 := by
  have y := nX13 (ptF F lam) H.h01
  rw [← ekv H 1 3, hc] at y
  have y' : (ptF F lam).p^2 * F.e 1 (ptF F lam).al = _ := y
  rw [← hpqr]
  refine sub_eq_zero.1 ((up H).mul_right_eq_zero.1 ?_)
  linear_combination y'

theorem ga_e0b : ((ptF F lam).q - (ptF F lam).r) * F.e 0 (ptF F lam).be = ((ptF F lam).q - (ptF F lam).r)*(3*(ptF F lam).q^2 + 2*(ptF F lam).r^2)*((ptF F lam).al*(ptF F lam).be) + (ptF F lam).q*(ptF F lam).f3 := by
  have y := nX04 (ptF F lam) H.h01
  rw [← ekv H 0 4, hc] at y
  have y' : (ptF F lam).p^2 * F.e 0 (ptF F lam).be = _ := y
  rw [← hpqr]
  refine sub_eq_zero.1 ((up H).mul_right_eq_zero.1 ?_)
  linear_combination y'

/-- 種類：定理（重）。[e₀, e₁]η から：ηN(2αβ(q² − r²) + f₃) = 0 -/
theorem ga_W : (ptF F lam).et*((((ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2))*(2*((ptF F lam).al*(ptF F lam).be)*((ptF F lam).q^2 - (ptF F lam).r^2) + (ptF F lam).f3)) = 0 := by
  have t := F.torsion 0 1 (ptF F lam).et
  have k0 := ga_e0h H hc
  have k1 := ga_e1h H hc
  have k2 := ga_e1a H hc
  have k3 := ga_e0b H hc
  have d1 := congrArg (F.e 1) k0
  have d0 := congrArg (F.e 0) k1
  have f : F.e 2 (ptF F lam).et = (ptF F lam).f3 := rfl
  rw [Fin.sum_univ_three, f] at t
  simp only [Gm_frame H, Gm, hpqr (F := F) (lam := lam)] at t
  simp only [map_neg, map_add, map_sub, fe_mul, fe_p2, d_ofNat (F.e 1), dq1 H, dr1 H] at d1
  simp only [map_neg, map_add, map_sub, fe_mul, fe_p2, d_ofNat (F.e 0), dq0 H, dr0 H] at d0
  have u6 : IsUnit (6 : R) := by exact_mod_cast natCast_isUnit (R := R) 6 (by norm_num)
  refine (((u6.mul (uq H)).mul (ur H)).mul (up' H)).mul_right_eq_zero.1 ?_
  linear_combination ((ptF F lam).q - (ptF F lam).r)*(ptF F lam).q*(ptF F lam).r*t + ((ptF F lam).q - (ptF F lam).r)*(ptF F lam).q*d1 - ((ptF F lam).q - (ptF F lam).r)*(ptF F lam).r*d0
    - (ptF F lam).be*(3*(ptF F lam).q^4 - 9*(ptF F lam).q^3*(ptF F lam).r + 12*(ptF F lam).q^2*(ptF F lam).r^2 - 10*(ptF F lam).q*(ptF F lam).r^3 + 4*(ptF F lam).r^4)*k0
    - (ptF F lam).al*(4*(ptF F lam).q^4 - 10*(ptF F lam).q^3*(ptF F lam).r + 12*(ptF F lam).q^2*(ptF F lam).r^2 - 9*(ptF F lam).q*(ptF F lam).r^3 + 3*(ptF F lam).r^4)*k1
    - (ptF F lam).et*(ptF F lam).q*(4*(ptF F lam).q^3 - 6*(ptF F lam).q^2*(ptF F lam).r + 3*(ptF F lam).q*(ptF F lam).r^2 - (ptF F lam).r^3)*k2
    - (ptF F lam).et*(ptF F lam).r*((ptF F lam).q^3 - 3*(ptF F lam).q^2*(ptF F lam).r + 6*(ptF F lam).q*(ptF F lam).r^2 - 4*(ptF F lam).r^3)*k3

/-- 種類：定理（中）。e₂B = 0 から：η(αβ(q − r)(q³ + r³) − qr f₃) = 0 -/
theorem ga_V : (ptF F lam).et*((ptF F lam).al*(ptF F lam).be*(((ptF F lam).q - (ptF F lam).r)*((ptF F lam).q^3 + (ptF F lam).r^3)) - (ptF F lam).q*(ptF F lam).r*(ptF F lam).f3) = 0 := by
  have L := Lw_frame H 2
  simp only [Lw, Fin.sum_univ_seven, GB, X, hc, ga_f0 H hc, ga_f1 H hc, ga_f2 H hc, hpqr (F := F) (lam := lam)] at L
  have u12 : IsUnit (12 : R) := by exact_mod_cast natCast_isUnit (R := R) 12 (by norm_num)
  refine (((u12.mul (uq H)).mul (ur H)).mul ((up' H).pow 2)).mul_right_eq_zero.1 ?_
  linear_combination -L

/-- 種類：定理（中）。二つを合わせると αβη(q + r)(q² + qr + r²)N = 0 -/
theorem ga_Z : ((ptF F lam).q + (ptF F lam).r)*((ptF F lam).et*(ptF F lam).al*(ptF F lam).be*(((ptF F lam).q^2 + (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2)*((ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2))) = 0 := by
  refine (up' H).mul_right_eq_zero.1 ?_
  linear_combination ((ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2)*ga_V H hc + (ptF F lam).q*(ptF F lam).r*ga_W H hc

end Gamma

/-! ### 実の点の値 -/

/-- 4 次式 Q（定義） -/
def Q4 (q r : R) : R := 12*q^4 - 39*q^3*r + 50*q^2*r^2 - 39*q*r^3 + 12*r^4

section Point

variable (H : C2 F lam) (φ : R →+* ℝ)

theorem BB_mapR (P : Pt R) : φ (BB P) = BB (mapPt φ P) := by
  simp only [BB, mapPt, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

include H

theorem pq0 : φ (ptF F lam).q ≠ 0 := ((uq H).map φ).ne_zero
theorem pr0 : φ (ptF F lam).r ≠ 0 := ((ur H).map φ).ne_zero
theorem pp0 : φ (ptF F lam).p ≠ 0 := ((up H).map φ).ne_zero

/-- 種類：定理（重・主）。γ = 0 の C2 枠では、どの実の点でも αβ = 0 -/
theorem gamma_zero (hc : (ptF F lam).ga = 0) : φ (ptF F lam).al * φ (ptF F lam).be = 0 := by
  by_contra hab
  have q0 := pq0 H φ
  have r0 := pr0 H φ
  have p0 := pp0 H φ
  have a0 : φ (ptF F lam).al ≠ 0 := left_ne_zero_of_mul hab
  have b0 : φ (ptF F lam).be ≠ 0 := right_ne_zero_of_mul hab
  have hN := N_pos (q := φ (ptF F lam).q) r0
  have hN' : 0 < (φ (ptF F lam).q)^2 + φ (ptF F lam).q*φ (ptF F lam).r + (φ (ptF F lam).r)^2 := by
    have := N_pos (q := φ (ptF F lam).q) (neg_ne_zero.2 r0)
    linarith [this]
  have hpφ : φ (ptF F lam).p = φ (ptF F lam).q - φ (ptF F lam).r := by rw [hpqr, map_sub]
  -- q + r = 0 の点では η = 0
  have key : φ (ptF F lam).et = 0 := by
    by_contra h0
    have z := congrArg φ (ga_Z H hc)
    simp only [map_mul, map_add, map_sub, map_pow, map_zero] at z
    have G0 : φ (ptF F lam).et * φ (ptF F lam).al * φ (ptF F lam).be * (((φ (ptF F lam).q)^2 + φ (ptF F lam).q*φ (ptF F lam).r + (φ (ptF F lam).r)^2)*((φ (ptF F lam).q)^2 - φ (ptF F lam).q*φ (ptF F lam).r + (φ (ptF F lam).r)^2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h0 a0) b0) (mul_pos hN' hN).ne'
    have s := (mul_eq_zero.1 z).resolve_right G0
    have s' : φ ((ptF F lam).q + (ptF F lam).r) = 0 := by rw [map_add]; exact s
    have w := congrArg (F.e 0) (ga_Z H hc)
    rw [fe_mul, map_zero, map_add (F.e 0), dq0 H, dr0 H] at w
    have w1 := congrArg φ w
    rw [map_zero, map_add φ, map_mul φ, s', zero_mul, zero_add] at w1
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat] at w1
    have w' := (mul_eq_zero.1 w1).resolve_left G0
    have : 3*(φ (ptF F lam).al*(φ (ptF F lam).q - φ (ptF F lam).r)^2*φ (ptF F lam).q) = 0 := by linear_combination w'
    rw [← hpφ] at this
    exact mul_ne_zero three_ne_zero (mul_ne_zero (mul_ne_zero a0 (pow_ne_zero 2 p0)) q0) this
  have f0 : φ (ptF F lam).f3 = 0 := by
    by_contra h0
    have w := congrArg (F.e 2) (ga_W H hc)
    have v := congrArg (F.e 2) (ga_V H hc)
    rw [fe_mul, map_zero] at w v
    replace w := congrArg φ w
    replace v := congrArg φ v
    rw [map_zero, map_add φ, map_mul φ, key, zero_mul, zero_add, map_mul φ] at w v
    have f : φ (F.e 2 (ptF F lam).et) ≠ 0 := h0
    have w' := (mul_eq_zero.1 w).resolve_right f
    have v' := (mul_eq_zero.1 v).resolve_right f
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at w' v'
    have w2 := (mul_eq_zero.1 w').resolve_left hN.ne'
    have s : φ (ptF F lam).q + φ (ptF F lam).r = 0 := by
      refine (mul_eq_zero.1 (?_ : (φ (ptF F lam).al*φ (ptF F lam).be*(φ (ptF F lam).p*((φ (ptF F lam).q)^2 + φ (ptF F lam).q*φ (ptF F lam).r + (φ (ptF F lam).r)^2)))*(φ (ptF F lam).q + φ (ptF F lam).r) = 0)).resolve_left
        (mul_ne_zero hab (mul_ne_zero p0 hN'.ne'))
      rw [hpφ]
      linear_combination v' + φ (ptF F lam).q*φ (ptF F lam).r*w2
    exact h0 (by linear_combination w2 - 2*(φ (ptF F lam).al*φ (ptF F lam).be)*(φ (ptF F lam).q - φ (ptF F lam).r)*s)
  have m1 : φ (ptF F lam).p * φ (ptF F lam).ip = 1 := by rw [← map_mul, show (ptF F lam).p * (ptF F lam).ip = 1 from H.h01, map_one]
  have m2 : φ (ptF F lam).q * φ (ptF F lam).iq = 1 := by rw [← map_mul, show (ptF F lam).q * (ptF F lam).iq = 1 from H.h02, map_one]
  have m3 : φ (ptF F lam).r * φ (ptF F lam).ir = 1 := by rw [← map_mul, show (ptF F lam).r * (ptF F lam).ir = 1 from H.h12, map_one]
  have mh : 2 * φ (ptF F lam).h = 1 := by rw [← map_ofNat φ 2, ← map_mul, show 2 * (ptF F lam).h = 1 from two_mul_half, map_one]
  have mc : φ (ptF F lam).ga = 0 := by rw [hc, map_zero]
  have mf : φ (ptF F lam).f2 = 0 := by rw [ga_f2 H hc, map_zero]
  exact hab (double_alg (mapPt φ (ptF F lam)) hpφ m1 m2 m3 mh mc key mf f0
    (by rw [← BB_mapR, BB_frame H, map_zero]) (by rw [← Lw_map, Lw_frame H, map_zero]) (by rw [← Lw_map, Lw_frame H, map_zero]))

/-! ### 3. α = β = 0 -/

/-- 種類：定理（重）。α = β = 0 なら Qγ = 0 -/
theorem single_Q (ha : (ptF F lam).al = 0) (hb : (ptF F lam).be = 0) : Q4 (ptF F lam).q (ptF F lam).r * (ptF F lam).ga = 0 := by
  have xa : ∀ k, X (ptF F lam) k 3 = 0 := fun k => (ekv H k 3).symm.trans (by show F.e k (ptF F lam).al = 0; rw [ha, map_zero])
  have xb : ∀ k, X (ptF F lam) k 4 = 0 := fun k => (ekv H k 4).symm.trans (by show F.e k (ptF F lam).be = 0; rw [hb, map_zero])
  have y04 := nX04 (ptF F lam) H.h01
  have y13 := nX13 (ptF F lam) H.h01
  rw [xb 0, ha] at y04
  rw [xa 1, ha] at y13
  have ge : (ptF F lam).ga * (ptF F lam).et = 0 := by
    refine (((uq H).mul (ur H)).mul ((up H).pow 3)).mul_right_eq_zero.1 ?_
    rw [hpqr] at y04 y13 ⊢
    linear_combination -(ptF F lam).r*y04 + (ptF F lam).q*y13
  have f3 : (ptF F lam).f3 = 0 := by
    refine ((uq H).mul (up H)).mul_right_eq_zero.1 ?_
    linear_combination -y04 - (ptF F lam).q^2*((ptF F lam).q^2+3*(ptF F lam).r^2)*ge
  have e := single_alg (ptF F lam) hpqr H.h01 H.h12 two_mul_half ha hb ge (xa 2) (xb 2) f3 (xa 0) (xb 1) (BB_frame H) (Lw_frame H 2)
  refine (((uq H).mul (ur H)).mul ((up H).pow 2)).mul_right_eq_zero.1 ?_
  rw [Q4]
  linear_combination e

/-- 種類：定理（重・主）。α = β = 0 の C2 枠では、どの実の点でも γ = 0 -/
theorem alpha_beta_zero (ha : (ptF F lam).al = 0) (hb : (ptF F lam).be = 0) : φ (ptF F lam).ga = 0 := by
  by_contra c0
  have q0 := pq0 H φ
  have r0 := pr0 H φ
  have p0 := pp0 H φ
  have hpφ : φ (ptF F lam).p = φ (ptF F lam).q - φ (ptF F lam).r := by rw [hpqr, map_sub]
  have e := congrArg φ (single_Q H ha hb)
  rw [map_mul, map_zero] at e
  have e1 := (mul_eq_zero.1 e).resolve_right c0
  have w := congrArg (F.e 2) (single_Q H ha hb)
  rw [fe_mul, map_zero] at w
  replace w := congrArg φ w
  rw [map_zero, map_add φ, map_mul φ, e1, zero_mul, zero_add, map_mul φ] at w
  have w1 := (mul_eq_zero.1 w).resolve_left c0
  simp only [Q4, map_add, map_sub, d_mul (F.e 2), d_p2 (F.e 2), d_p3 (F.e 2), d_p4 (F.e 2), d_ofNat (F.e 2), dq2 H, dr2 H, map_mul, map_pow, map_neg, map_ofNat, map_zero] at w1
  simp only [Q4, map_add, map_sub, map_mul, map_pow, map_ofNat] at e1
  have w2 : (φ (ptF F lam).ga*φ (ptF F lam).q*φ (ptF F lam).r*2*φ (ptF F lam).p*(((30*φ (ptF F lam).q - 13*φ (ptF F lam).r)^2 + 731*(φ (ptF F lam).r)^2)/60))*(φ (ptF F lam).q + φ (ptF F lam).r) = 0 := by
    rw [hpφ]
    linear_combination w1
  have pos : 0 < ((30*φ (ptF F lam).q - 13*φ (ptF F lam).r)^2 + 731*(φ (ptF F lam).r)^2)/60 := by positivity
  have s := (mul_eq_zero.1 w2).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 q0) r0) two_ne_zero) p0) pos.ne')
  have sq : φ (ptF F lam).q = -φ (ptF F lam).r := by linarith
  rw [sq] at e1
  have : 152*(φ (ptF F lam).r)^4 = 0 := by linear_combination e1
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 r0) this

/-! ### 4. α = β = γ = 0 -/

/-- 種類：定理（重・主）。λ が一定の C2 枠では N = 0 -/
theorem all_zero (ha : (ptF F lam).al = 0) (hb : (ptF F lam).be = 0) (hc : (ptF F lam).ga = 0) : (ptF F lam).q^2 - (ptF F lam).q*(ptF F lam).r + (ptF F lam).r^2 = 0 := by
  have xa : ∀ k, X (ptF F lam) k 3 = 0 := fun k => (ekv H k 3).symm.trans (by show F.e k (ptF F lam).al = 0; rw [ha, map_zero])
  have xb : ∀ k, X (ptF F lam) k 4 = 0 := fun k => (ekv H k 4).symm.trans (by show F.e k (ptF F lam).be = 0; rw [hb, map_zero])
  have e := const_alg (ptF F lam) hpqr H.h01 H.h12 two_mul_half ha hb hc (ga_f2 H hc) (xa 0) (xb 1) (BB_frame H)
  have u4 : IsUnit (4 : R) := by exact_mod_cast natCast_isUnit (R := R) 4 (by norm_num)
  exact ((u4.mul ((ur H).pow 2)).mul ((up H).pow 2)).mul_right_eq_zero.1 e

include φ in
/-- λ が一定の C2 枠は、実の点をもたない -/
theorem all_zero_real (ha : (ptF F lam).al = 0) (hb : (ptF F lam).be = 0) (hc : (ptF F lam).ga = 0) : False := by
  have e := congrArg φ (all_zero H ha hb hc)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at e
  exact (N_pos (q := φ (ptF F lam).q) (pr0 H φ)).ne' e

end Point

end CFT.Cartan.Jet
