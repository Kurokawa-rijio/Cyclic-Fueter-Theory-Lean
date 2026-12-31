/-
  II.5（10 の三つめ）：2 階までの条件（下の (a)〜(c)、`SecondStage`）が E を縛る式は、21 本で尽くされる。

  記号：x = (λ₀, λ₁, λ₂, α, β, γ, η)、f = e₂(α, β, γ, η)、X_k v = `X`（e_k v の 1 段目の解）、E k j = e_k f_j。
  1. `c2_iff`：固有値の差が単元の枠では、
       C2 枠（Ric = diag λ、Codazzi、σ₁・σ₂ が一定）⇔ 1 段目の式（Γ の 27 個の式、e_k v = X_k v の 21 本、B = 0）（`FirstStage`）
     だから、C2 枠の条件は 1 段目の式で書き尽くされる（λ から α, β, γ, η、f は定義で決まる）。
  2. 1 段目の式をもう一度 e_k で微分して出る 2 階の条件は、
       (a) s_{kmv} = e_k(e_m v) の値が X_m v の微分 `DX` に等しい
       (b) 交換子 s_{kmv} − s_{mkv} = Σ_y br_y X_y v（枠の捩れが 0）
       (c) e_k(e_m B) = 0
     で、これをみたす s がある ⇔ 21 本の式 Sys(x, f, E) = 0（`exhaust_iff`）。λ の 9 本の交換子は自動的に成り立つ（`Tl_*`）。
     C2 枠の点では、本当の 2 階微分の値 s_{kmv} = φ(e_k(e_m v)) が (a)〜(c) をみたす（`second_frame`）。
  1 段目の式のうち、Γ の対角の 9 本（0 = 0）、α, β, γ, η を定める 4 本、f = e₂(α, β, γ, η) の 4 本は、定義どおりで中身がない。
  f を縛る e_k B = 0 の 3 本（`Lw`）は、`SecondStage` に含めていない。(b) は k < m だけ、(c) は s によらない式 `Rw` = 0 で書いてある。
  断り：(a)〜(c) は 2 階までの条件。3 階以上（E をさらに微分したもの）が E や (x, f) に課す条件は含まない。
  e_m v = X_m v の微分と e_k(e_m B) = 0 が (a)〜(c) と同じであることは `SecondStageProlong` の `prolong_iff`。
  Γ の式の微分と e_k B = 0 も含めた形は `prolong_full`。
  s があっても、枠があるとは言えない。
-/
import CFT.Cartan.SecondStageHeadline
import CFT.Foundations.HypothesisType

namespace CFT.Cartan.Jet

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ### 1. C2 枠 ⇔ 1 段目の式 -/

section Frame

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- 接続係数 Γ i j k の式（定義） -/
def Gm (P : Pt R) : Fin 3 → Fin 3 → Fin 3 → R
  | 0, 1, 0 => P.be*P.r^2
  | 0, 1, 1 => -(P.al*P.q^2)
  | 0, 1, 2 => P.et*(P.q*P.r)
  | 0, 2, 0 => -(P.ga*P.r^2)
  | 0, 2, 1 => P.et*(P.p*P.r)
  | 0, 2, 2 => P.al*P.p^2
  | 1, 2, 0 => P.et*(P.p*P.q)
  | 1, 2, 1 => P.ga*P.q^2
  | 1, 2, 2 => P.be*P.p^2
  | 1, 0, 0 => -(P.be*P.r^2)
  | 1, 0, 1 => P.al*P.q^2
  | 1, 0, 2 => -(P.et*(P.q*P.r))
  | 2, 0, 0 => P.ga*P.r^2
  | 2, 0, 1 => -(P.et*(P.p*P.r))
  | 2, 0, 2 => -(P.al*P.p^2)
  | 2, 1, 0 => -(P.et*(P.p*P.q))
  | 2, 1, 1 => -(P.ga*P.q^2)
  | 2, 1, 2 => -(P.be*P.p^2)
  | _, _, _ => 0

/-- 1 段目の式（定義）：Γ の式、e_k v = X_k v、B = 0 -/
def FirstStage (F : Frame R) (lam : Fin 3 → R) : Prop :=
  (∀ i j k, F.Γ i j k = Gm (ptF F lam) i j k) ∧ (∀ k v, F.e k (co F lam v) = X (ptF F lam) k v) ∧ BB (ptF F lam) = 0

/-- X の分母を払った式（計算） -/
theorem nX03 (P : Pt R) (h1 : P.p * P.ip = 1) (hh : 2 * P.h = 1) : 2*P.p^2 * X P 0 3
    = 2*P.p^2*((3*P.q^2+P.r^2)*P.al^2 - P.r^2*P.be^2) + (P.l2+P.p) + 2*(P.r^2*(4*P.q^2-2*P.q*P.r+P.r^2)*P.ga^2 + 2*P.q^2*P.r*P.p*P.et^2 - P.r^2*P.f2) := by
  simp only [X]
  linear_combination 2*(P.h*(P.l2+P.p) + P.r^2*(4*P.q^2-2*P.q*P.r+P.r^2)*P.ga^2 + 2*P.q^2*P.r*P.p*P.et^2 - P.r^2*P.f2) * (P.p*P.ip + 1) * h1 + (P.l2+P.p) * hh

theorem nX04 (P : Pt R) (h1 : P.p * P.ip = 1) : P.p^2 * X P 0 4
    = P.p^2*((3*P.q^2+2*P.r^2)*P.al*P.be) + P.q^2*(P.q^2+3*P.r^2)*P.ga*P.et + P.q*P.f3*P.p := by
  simp only [X]
  linear_combination P.q^2*(P.q^2+3*P.r^2)*P.ga*P.et * (P.p*P.ip + 1) * h1 + P.q*P.f3*P.p * h1

theorem nX05 (P : Pt R) (h3 : P.r * P.ir = 1) : P.r * X P 0 5
    = -(P.q*(2*P.q^2-3*P.q*P.r+3*P.r^2)*P.al*P.ga) - P.r*(P.q*P.p*P.be*P.et) - P.p*P.f0 := by
  simp only [X]
  linear_combination (-(P.q*(2*P.q^2-3*P.q*P.r+3*P.r^2)*P.al*P.ga) - P.p*P.f0) * h3

theorem nX06 (P : Pt R) (h2 : P.q * P.iq = 1) (h3 : P.r * P.ir = 1) : P.q*P.r * X P 0 6
    = -(P.q^2*(4*P.q^2-6*P.q*P.r+3*P.r^2)*P.al*P.et) - P.r^2*(5*P.q^2-4*P.q*P.r+2*P.r^2)*P.be*P.ga + P.r^2*P.f1 := by
  simp only [X]
  linear_combination -(P.q^2*(4*P.q^2-6*P.q*P.r+3*P.r^2)*P.al*P.et) * h3 + (-(P.r^2*(5*P.q^2-4*P.q*P.r+2*P.r^2)*P.be*P.ga) + P.r^2*P.f1) * h2

theorem nX13 (P : Pt R) (h1 : P.p * P.ip = 1) : P.p^2 * X P 1 3
    = P.p^2*((2*P.q^2+3*P.r^2)*P.al*P.be) + P.r^2*(3*P.q^2+P.r^2)*P.ga*P.et + P.r*P.f3*P.p := by
  simp only [X]
  linear_combination P.r^2*(3*P.q^2+P.r^2)*P.ga*P.et * (P.p*P.ip + 1) * h1 + P.r*P.f3*P.p * h1

theorem nX14 (P : Pt R) (h1 : P.p * P.ip = 1) (h3 : P.r * P.ir = 1) (hh : 2 * P.h = 1) : 2*P.p^2*P.r^2 * X P 1 4
    = -(2*P.p^2*(P.q^2*(6*P.q^2-6*P.q*P.r+5*P.r^2)*P.al^2)) - 2*P.p^2*P.r^2*(3*P.p^2*P.be^2) + 2*P.r^2*(-(3*P.q^4*P.ga^2) + P.q^2*P.f2)
      - 2*P.r^2*P.p*(2*P.q*(3*P.q^2-3*P.q*P.r+P.r^2)*P.et^2) - ((2*P.q^2-2*P.q*P.r+P.r^2)*P.l2 + 2*P.q^3-2*P.q^2*P.r-P.q*P.r^2+P.r^3) := by
  simp only [X]
  linear_combination -(2*P.p^2*(P.q^2*(6*P.q^2-6*P.q*P.r+5*P.r^2)*P.al^2)) * (P.r*P.ir + 1) * h3
    + 2*P.r^2*(-(3*P.q^4*P.ga^2) + P.q^2*P.f2) * (P.p*P.ip + 1) * h1 - 2*P.r^2*P.p*(2*P.q*(3*P.q^2-3*P.q*P.r+P.r^2)*P.et^2) * h1
    - ((2*P.q^2-2*P.q*P.r+P.r^2)*P.l2 + 2*P.q^3-2*P.q^2*P.r-P.q*P.r^2+P.r^3) * (2*P.h*((P.r*P.ir)^2*(P.p*P.ip + 1) * h1 + (P.r*P.ir + 1) * h3) + hh)

theorem nX15 (P : Pt R) (h2 : P.q * P.iq = 1) : P.q * X P 1 5
    = P.q*(P.r*P.p*P.al*P.et) - P.r*(3*P.q^2-3*P.q*P.r+2*P.r^2)*P.be*P.ga - P.p*P.f1 := by
  simp only [X]
  linear_combination (-(P.r*(3*P.q^2-3*P.q*P.r+2*P.r^2)*P.be*P.ga) - P.p*P.f1) * h2

theorem nX16 (P : Pt R) (h2 : P.q * P.iq = 1) (h3 : P.r * P.ir = 1) : P.q*P.r * X P 1 6
    = -(P.q^2*(2*P.q^2-4*P.q*P.r+5*P.r^2)*P.al*P.ga) - P.r^2*(3*P.q^2-6*P.q*P.r+4*P.r^2)*P.be*P.et - P.q^2*P.f0 := by
  simp only [X]
  linear_combination (-(P.q^2*(2*P.q^2-4*P.q*P.r+5*P.r^2)*P.al*P.ga) - P.q^2*P.f0) * h3 - P.r^2*(3*P.q^2-6*P.q*P.r+4*P.r^2)*P.be*P.et * h2

variable (F : Frame R) (lam : Fin 3 → R)

theorem fe_mul (k : Fin 3) (a b : R) : F.e k (a * b) = a * F.e k b + b * F.e k a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem fe_p2 (k : Fin 3) (a : R) : F.e k (a ^ 2) = 2 * a * F.e k a := by
  rw [pow_two, fe_mul]
  ring

variable {F lam}

/-- C2 枠では、Γ は `Gm` の式 -/
theorem Gm_frame (H : C2 F lam) (i j k : Fin 3) : F.Γ i j k = Gm (ptF F lam) i j k := by
  have m := F.metric
  have d := F.Γ_diag
  fin_cases i <;> fin_cases j
  · exact (d 0 k).trans (by fin_cases k <;> rfl)
  · fin_cases k
    · exact H.pG010.trans (by simp only [Gm, ptF]; ring)
    · exact H.pG011.trans (by simp only [Gm, ptF]; ring)
    · exact H.pG012.trans (by simp only [Gm, ptF]; ring)
  · fin_cases k
    · exact H.pG020.trans (by simp only [Gm, ptF]; ring)
    · exact H.pG021.trans (by simp only [Gm, ptF]; ring)
    · exact H.pG022.trans (by simp only [Gm, ptF]; ring)
  · fin_cases k
    · exact (m 1 0 0).trans (by rw [H.pG010]; simp only [Gm, ptF]; ring)
    · exact (m 1 0 1).trans (by rw [H.pG011]; simp only [Gm, ptF]; ring)
    · exact (m 1 0 2).trans (by rw [H.pG012]; simp only [Gm, ptF]; ring)
  · exact (d 1 k).trans (by fin_cases k <;> rfl)
  · fin_cases k
    · exact H.pG120.trans (by simp only [Gm, ptF]; ring)
    · exact H.pG121.trans (by simp only [Gm, ptF]; ring)
    · exact H.pG122.trans (by simp only [Gm, ptF]; ring)
  · fin_cases k
    · exact (m 2 0 0).trans (by rw [H.pG020]; simp only [Gm, ptF]; ring)
    · exact (m 2 0 1).trans (by rw [H.pG021]; simp only [Gm, ptF]; ring)
    · exact (m 2 0 2).trans (by rw [H.pG022]; simp only [Gm, ptF]; ring)
  · fin_cases k
    · exact (m 2 1 0).trans (by rw [H.pG120]; simp only [Gm, ptF]; ring)
    · exact (m 2 1 1).trans (by rw [H.pG121]; simp only [Gm, ptF]; ring)
    · exact (m 2 1 2).trans (by rw [H.pG122]; simp only [Gm, ptF]; ring)
  · exact (d 2 k).trans (by fin_cases k <;> rfl)

section Converse

variable (S : FirstStage F lam)
include S

theorem el (k : Fin 3) : F.e k (lam 0) = X (ptF F lam) k 0 ∧ F.e k (lam 1) = X (ptF F lam) k 1 ∧ F.e k (lam 2) = X (ptF F lam) k 2 :=
  ⟨S.2.1 k 0, S.2.1 k 1, S.2.1 k 2⟩

theorem fs_sig1 (k : Fin 3) : F.e k (lam 0 + lam 1 + lam 2) = 0 := by
  obtain ⟨a, b, c⟩ := el S k
  rw [map_add, map_add, a, b, c]
  fin_cases k <;> simp only [X, ptF] <;> ring

theorem fs_sig2 (k : Fin 3) : F.e k (lam 0 * lam 1 + lam 1 * lam 2 + lam 2 * lam 0) = 0 := by
  obtain ⟨a, b, c⟩ := el S k
  rw [map_add, map_add, fe_mul, fe_mul, fe_mul, a, b, c]
  fin_cases k <;> simp only [X, ptF] <;> ring

theorem fs_cod (k i j : Fin 3) : F.nablaRic lam k i j = F.nablaRic lam i k j := by
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Frame.nablaRic, ricD, Fin.sum_univ_three, G, Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, map_zero, a0, b0, c0, a1, b1, c1, a2, b2, c2] <;>
    simp only [Gm, X, ptF] <;> ring

variable (u01 : IsUnit (lam 0 - lam 1)) (u02 : IsUnit (lam 0 - lam 2)) (u12 : IsUnit (lam 1 - lam 2))
include u01 u02 u12

theorem fs_ric00 : F.Ric 0 0 = lam 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y03 := nX03 (ptF F lam) h1 hh
  rw [← S.2.1 0 3] at y03
  have y14 := nX14 (ptF F lam) h1 h3 hh
  rw [← S.2.1 1 4] at y14
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y03 y14 ⊢
  linear_combination (-(lam 0 - lam 2)*(lam 1 - lam 2)^3*(2*(lam 0 - lam 2) - (lam 1 - lam 2))) * y03 + (-(lam 0 - lam 2)*(lam 1 - lam 2)^2) * y14

theorem fs_ric01 : F.Ric 0 1 = 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y13 := nX13 (ptF F lam) h1
  rw [← S.2.1 1 3] at y13
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y13 ⊢
  linear_combination (2*(lam 0 - lam 2)*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y13

theorem fs_ric02 : F.Ric 0 2 = 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y16 := nX16 (ptF F lam) h2 h3
  rw [← S.2.1 1 6] at y16
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y16 ⊢
  linear_combination (-2*(lam 0 - lam 2)*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y16

theorem fs_ric10 : F.Ric 1 0 = 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y04 := nX04 (ptF F lam) h1
  rw [← S.2.1 0 4] at y04
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y04 ⊢
  linear_combination (2*(lam 0 - lam 2)*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y04

theorem fs_ric11 : F.Ric 1 1 = lam 1 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y03 := nX03 (ptF F lam) h1 hh
  rw [← S.2.1 0 3] at y03
  have y14 := nX14 (ptF F lam) h1 h3 hh
  rw [← S.2.1 1 4] at y14
  have hB := S.2.2
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co, BB] at y03 y14 hB ⊢
  linear_combination (-(lam 0 - lam 2)^3*(lam 1 - lam 2)^2) * y03 + ((lam 0 - lam 2)^2*((lam 0 - lam 2) - 2*(lam 1 - lam 2))) * y14 + (-2*(lam 0 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * hB

theorem fs_ric12 : F.Ric 1 2 = 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y06 := nX06 (ptF F lam) h2 h3
  rw [← S.2.1 0 6] at y06
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y06 ⊢
  linear_combination (2*(lam 0 - lam 2)*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y06

theorem fs_ric20 : F.Ric 2 0 = 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y05 := nX05 (ptF F lam) h3
  rw [← S.2.1 0 5] at y05
  have y16 := nX16 (ptF F lam) h2 h3
  rw [← S.2.1 1 6] at y16
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y05 y16 ⊢
  linear_combination (-2*(lam 0 - lam 2)^3*(lam 1 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y05 + (2*(lam 0 - lam 2)*(lam 1 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))^3) * y16

theorem fs_ric21 : F.Ric 2 1 = 0 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y06 := nX06 (ptF F lam) h2 h3
  rw [← S.2.1 0 6] at y06
  have y15 := nX15 (ptF F lam) h2
  rw [← S.2.1 1 5] at y15
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co] at y06 y15 ⊢
  linear_combination (2*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^3) * y06 + (2*(lam 1 - lam 2)^4*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y15

theorem fs_ric22 : F.Ric 2 2 = lam 2 := by
  have h1 : (ptF F lam).p * (ptF F lam).ip = 1 := Ring.mul_inverse_cancel _ u01
  have h2 : (ptF F lam).q * (ptF F lam).iq = 1 := Ring.mul_inverse_cancel _ u02
  have h3 : (ptF F lam).r * (ptF F lam).ir = 1 := Ring.mul_inverse_cancel _ u12
  have hh : 2 * (ptF F lam).h = 1 := two_mul_half
  obtain ⟨a0, b0, c0⟩ := el S 0
  obtain ⟨a1, b1, c1⟩ := el S 1
  obtain ⟨a2, b2, c2⟩ := el S 2
  have G := S.1
  have y03 := nX03 (ptF F lam) h1 hh
  rw [← S.2.1 0 3] at y03
  have y14 := nX14 (ptF F lam) h1 h3 hh
  rw [← S.2.1 1 4] at y14
  have hB := S.2.2
  have uM : IsUnit (2 * (lam 0 - lam 1) ^ 2 * (lam 0 - lam 2) * (lam 1 - lam 2) ^ 2) := ((two_isUnit.mul (u01.pow 2)).mul u02).mul (u12.pow 2)
  refine sub_eq_zero.mp (uM.mul_right_eq_zero.mp ?_)
  simp only [Frame.Ric, Frame.Riem, Frame.br, Fin.sum_univ_three, G]
  simp only [Gm, ptF, map_neg, map_zero, map_sub, fe_mul, fe_p2, a0, b0, c0, a1, b1, c1, a2, b2, c2]
  simp only [X, ptF, co, BB] at y03 y14 hB ⊢
  linear_combination ((lam 0 - lam 2)*(lam 1 - lam 2)^2*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y03 + ((lam 0 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * y14 + (-2*(lam 0 - lam 2)*((lam 0 - lam 2) - (lam 1 - lam 2))^2) * hB

end Converse

/-- 種類：定理（重・主、II.5）。固有値の差が単元の枠では、C2 枠 ⇔ 1 段目の式 -/
theorem c2_iff (u01 : IsUnit (lam 0 - lam 1)) (u02 : IsUnit (lam 0 - lam 2)) (u12 : IsUnit (lam 1 - lam 2)) : C2 F lam ↔ FirstStage F lam := by
  constructor
  · intro H
    exact ⟨Gm_frame H, fun k v => congrFun (X_frame H k) v, BB_frame H⟩
  · intro S
    refine ⟨fun j => ?_, fun j m h => ?_, fs_sig1 S, fs_sig2 S, fs_cod S, u01, u02, u12⟩
    · fin_cases j
      · exact fs_ric00 S u01 u02 u12
      · exact fs_ric11 S u01 u02 u12
      · exact fs_ric22 S u01 u02 u12
    · fin_cases j <;> fin_cases m
      · exact absurd rfl h
      · exact fs_ric01 S u01 u02 u12
      · exact fs_ric02 S u01 u02 u12
      · exact fs_ric10 S u01 u02 u12
      · exact absurd rfl h
      · exact fs_ric12 S u01 u02 u12
      · exact fs_ric20 S u01 u02 u12
      · exact fs_ric21 S u01 u02 u12
      · exact absurd rfl h

end Frame

/-! ### 2. 2 階の条件 ⇔ 21 本の式 -/

section Second

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

/-- 2 階の条件（定義）。s k m v は e_k(e_m v) の値 -/
def SecondStage (P : Pt K) (E : Fin 3 → Fin 4 → K) (s : Fin 3 → Fin 3 → Fin 7 → K) : Prop :=
  (∀ k m v, s k m v = DX P (X P k) (E k) m v) ∧ (∀ k m, k < m → ∀ v, s k m v - s m k v = ∑ y, brw P k m y * X P y v) ∧ ∀ k m, Rw P E k m = 0

/-- 交換子の 21 本 ⇔ 捩れの 12 本（λ の 9 本は自動） -/
theorem Tw_all {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    (∀ k m, k < m → ∀ v, Tw (pt x f) E k m v = 0) ↔ ∀ i : Fin 12, Sys x f E (.inl i) = 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have two : (2 : K) ≠ 0 := two_ne_zero
  have p := fun n => pow_ne_zero (M₀ := K) n hp
  have q := fun n => pow_ne_zero (M₀ := K) n hq
  have r := fun n => pow_ne_zero (M₀ := K) n hr
  have t0 : Sys x f E (.inl 0) = _ * Tw (pt x f) E 0 1 3 := T_0 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t1 : Sys x f E (.inl 1) = _ * Tw (pt x f) E 0 2 3 := T_1 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t2 : Sys x f E (.inl 2) = _ * Tw (pt x f) E 1 2 3 := T_2 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t3 : Sys x f E (.inl 3) = _ * Tw (pt x f) E 0 1 4 := T_3 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t4 : Sys x f E (.inl 4) = _ * Tw (pt x f) E 0 2 4 := T_4 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t5 : Sys x f E (.inl 5) = _ * Tw (pt x f) E 1 2 4 := T_5 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t6 : Sys x f E (.inl 6) = _ * Tw (pt x f) E 0 1 5 := T_6 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t7 : Sys x f E (.inl 7) = _ * Tw (pt x f) E 0 2 5 := T_7 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t8 : Sys x f E (.inl 8) = _ * Tw (pt x f) E 1 2 5 := T_8 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t9 : Sys x f E (.inl 9) = _ * Tw (pt x f) E 0 1 6 := T_9 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t10 : Sys x f E (.inl 10) = _ * Tw (pt x f) E 0 2 6 := T_10 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have t11 : Sys x f E (.inl 11) = _ * Tw (pt x f) E 1 2 6 := T_11 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  constructor
  · intro h i
    fin_cases i
    · exact t0.trans (by rw [h 0 1 (by decide) 3, mul_zero])
    · exact t1.trans (by rw [h 0 2 (by decide) 3, mul_zero])
    · exact t2.trans (by rw [h 1 2 (by decide) 3, mul_zero])
    · exact t3.trans (by rw [h 0 1 (by decide) 4, mul_zero])
    · exact t4.trans (by rw [h 0 2 (by decide) 4, mul_zero])
    · exact t5.trans (by rw [h 1 2 (by decide) 4, mul_zero])
    · exact t6.trans (by rw [h 0 1 (by decide) 5, mul_zero])
    · exact t7.trans (by rw [h 0 2 (by decide) 5, mul_zero])
    · exact t8.trans (by rw [h 1 2 (by decide) 5, mul_zero])
    · exact t9.trans (by rw [h 0 1 (by decide) 6, mul_zero])
    · exact t10.trans (by rw [h 0 2 (by decide) 6, mul_zero])
    · exact t11.trans (by rw [h 1 2 (by decide) 6, mul_zero])
  · intro h k m hkm v
    have c := fun {c w s : K} (hc : c ≠ 0) (e : s = c * w) (z : s = 0) => (mul_eq_zero.mp (e.symm.trans z)).resolve_left hc
    fin_cases k <;> fin_cases m
    · exact absurd hkm (by decide)
    · fin_cases v
      · exact Tl_010 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact Tl_011 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact Tl_012 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact c (mul_ne_zero (p 5) hq) t0 (h 0)
      · exact c (mul_ne_zero (p 5) (r 3)) t3 (h 3)
      · exact c (mul_ne_zero (mul_ne_zero two (q 2)) (r 3)) t6 (h 6)
      · exact c (mul_ne_zero (mul_ne_zero (p 2) (q 2)) (r 2)) t9 (h 9)
    · fin_cases v
      · exact Tl_020 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact Tl_021 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact Tl_022 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact c (mul_ne_zero two (p 5)) t1 (h 1)
      · exact c (mul_ne_zero (mul_ne_zero two (p 4)) (r 2)) t4 (h 4)
      · exact c (hr) t7 (h 7)
      · exact c (mul_ne_zero (q 2) hr) t10 (h 10)
    · exact absurd hkm (by decide)
    · exact absurd hkm (by decide)
    · fin_cases v
      · exact Tl_120 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact Tl_121 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact Tl_122 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
      · exact c (mul_ne_zero two (p 4)) t2 (h 2)
      · exact c (mul_ne_zero (mul_ne_zero two (p 5)) (r 2)) t5 (h 5)
      · exact c (hq) t8 (h 8)
      · exact c (mul_ne_zero hq (r 2)) t11 (h 11)
    · exact absurd hkm (by decide)
    · exact absurd hkm (by decide)
    · exact absurd hkm (by decide)

/-- 種類：定理（重・主、II.5）。(f, E) を延長する 2 階の値 s で、微分の式・交換子・e_k(e_m B) = 0 をみたすものがある ⇔ 21 本の式 -/
theorem exhaust_iff {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    (∃ s, SecondStage (pt x f) E s) ↔ ∀ ρ, Sys x f E ρ = 0 := by
  constructor
  · rintro ⟨s, a, b, c⟩ ρ
    rcases ρ with i | ⟨k, m⟩
    · refine (Tw_all hx f E).1 (fun k m h v => ?_) i
      have e := b k m h v
      rw [a, a] at e
      exact sub_eq_zero.2 e
    · exact c k m
  · intro h
    refine ⟨fun k m v => DX (pt x f) (X (pt x f) k) (E k) m v, fun _ _ _ => rfl, fun k m hkm v => ?_, fun k m => h (.inr (k, m))⟩
    exact sub_eq_zero.1 ((Tw_all hx f E).2 (fun i => h (.inl i)) k m hkm v)

/-- 種類：定理（重）。C2 枠の点では、2 階微分の値 φ(e_k(e_m v)) が 2 階の条件をみたす -/
theorem second_frame {R : Type*} [CommRing R] [Algebra ℚ R] {F : Frame R} {lam : Fin 3 → R} (H : C2 F lam) (φ : R →+* K) :
    SecondStage (pt (xv F lam φ) (fv F lam φ)) (Ev F lam φ) (fun k m v => φ (F.e k (F.e m (co F lam v)))) := by
  have a : ∀ k m v, φ (F.e k (F.e m (co F lam v))) = DX (pt (xv F lam φ) (fv F lam φ)) (X (pt (xv F lam φ) (fv F lam φ)) k) (Ev F lam φ k) m v := fun k m v => by
    have h1 : F.e m (co F lam v) = X (ptF F lam) m v := congrFun (X_frame H m) v
    have h2 : (fun i => φ (X (ptF F lam) k i)) = X (pt (xv F lam φ) (fv F lam φ)) k := funext fun i => by rw [X_map, pt_frame H]
    rw [h1, e_X H, DX_map, h2, pt_frame H]
    rfl
  refine ⟨a, fun k m hkm v => ?_, fun k m => Sys_frame H φ (.inr (k, m))⟩
  beta_reduce
  rw [a, a]
  exact sub_eq_zero.1 ((Tw_all (dist_frame H φ) _ _).2 (fun i => Sys_frame H φ (.inl i)) k m hkm v)

end Second

end CFT.Cartan.Jet

