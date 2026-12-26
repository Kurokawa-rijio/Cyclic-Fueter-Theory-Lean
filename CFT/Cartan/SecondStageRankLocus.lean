/-
  II.5 の段 4：係数行列の階数が 12 になる点の、正確な条件。

  p = λ₀ − λ₁、q = λ₀ − λ₂、r = λ₁ − λ₂、(a, b, c, d) = B の (α, β, γ, η) についての勾配とおく。
  捩れの行の核は 4 次元（t, u, v, w）で、残りの 9 行はそこでは 4 本の式に落ちる。その 4×4 の行列式の −1 倍が
    Δ(x) = (a²r³ + b²q³ + c²p³ + d²pqr)² − 4pr(ac·pr − bd·q²)²。
  * `rank_iff`：λ が相異なるとき、階数 12 ⇔ Δ(x) ≠ 0。
-/
import CFT.Cartan.SecondStageSystemDefs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Matrix.Rank

open scoped Matrix

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K]

/-- Δ を p, q, r, a, b, c, d で書いたもの（定義） -/
def Dl (P Q R a b c d : K) : K := (a ^ 2 * R ^ 3 + b ^ 2 * Q ^ 3 + c ^ 2 * P ^ 3 + d ^ 2 * P * Q * R) ^ 2 - 4 * P * R * (a * c * P * R - b * d * Q ^ 2) ^ 2

/-- 階数が落ちる場所の式（定義） -/
def Dlt (x : Fin 7 → K) : K := Dl (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x)

/-- 4×4 の行列（定義） -/
def M4 (P Q R a b c d : K) : Matrix (Fin 4) (Fin 4) K :=
  !![-(R ^ 2 * a), -(R * d), Q * b, P * c; Q ^ 2 * b, P * c, R * a, Q * d; P ^ 2 * c, -(Q * b), P * d, -(R * a); P * Q * R * d, -(R ^ 2 * a), -(P ^ 2 * c), Q ^ 2 * b]

/-- 種類：定理。4×4 の行列式は −Δ。仮定 h は数学的には不要（使う場面ではいつも成り立つので、付けたままにしている） -/
theorem M4_det (P Q R a b c d : K) (h : P = Q - R) : (M4 P Q R a b c d).det = -Dl P Q R a b c d := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    show Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 from rfl, show Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 from rfl, show Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 from rfl, show Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 from rfl, show Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 from rfl, show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 from rfl, show Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 from rfl, show Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 from rfl, show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 from rfl, show Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 from rfl, show Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 from rfl, show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 from rfl,
    show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((1 : Fin 4) : ℕ) = 1 from rfl, show ((2 : Fin 4) : ℕ) = 2 from rfl, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show M4 P Q R a b c d 0 0 = -(R ^ 2 * a) from rfl,
    show M4 P Q R a b c d 0 1 = -(R * d) from rfl,
    show M4 P Q R a b c d 0 2 = Q * b from rfl,
    show M4 P Q R a b c d 0 3 = P * c from rfl,
    show M4 P Q R a b c d 1 0 = Q ^ 2 * b from rfl,
    show M4 P Q R a b c d 1 1 = P * c from rfl,
    show M4 P Q R a b c d 1 2 = R * a from rfl,
    show M4 P Q R a b c d 1 3 = Q * d from rfl,
    show M4 P Q R a b c d 2 0 = P ^ 2 * c from rfl,
    show M4 P Q R a b c d 2 1 = -(Q * b) from rfl,
    show M4 P Q R a b c d 2 2 = P * d from rfl,
    show M4 P Q R a b c d 2 3 = -(R * a) from rfl,
    show M4 P Q R a b c d 3 0 = P * Q * R * d from rfl,
    show M4 P Q R a b c d 3 1 = -(R ^ 2 * a) from rfl,
    show M4 P Q R a b c d 3 2 = -(P ^ 2 * c) from rfl,
    show M4 P Q R a b c d 3 3 = Q ^ 2 * b from rfl]
  rw [h]
  unfold Dl
  ring

/-- 核の元の一般形（定義） -/
def Eof (P Q R t u v w : K) : Fin 3 → Fin 4 → K
  | 0, 0 => -(R ^ 2 * t)
  | 0, 1 => Q * v
  | 0, 2 => P * w
  | 0, 3 => -(R * u)
  | 1, 0 => R * v
  | 1, 1 => Q ^ 2 * t
  | 1, 2 => P * u
  | 1, 3 => Q * w
  | 2, 0 => -(R * w)
  | 2, 1 => -(Q * u)
  | 2, 2 => P ^ 2 * t
  | 2, 3 => P * v

/-- 捩れの行の核は Eof の形 -/
theorem ker_form {x : Fin 7 → K} (hp : x 0 - x 1 ≠ 0) (hq : x 0 - x 2 ≠ 0) (hr : x 1 - x 2 ≠ 0) (h2 : (2 : K) ≠ 0) {E : Fin 3 → Fin 4 → K}
    (h : ∀ i, AE x E (.inl i) = 0) : ∃ t u v w, E = Eof (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) t u v w := by
  have e1 := h 1
  have e5 := h 5
  have e0 := h 0
  have e8 := h 8
  have e2 := h 2
  have e4 := h 4
  have e3 := h 3
  have e7 := h 7
  simp only [AE] at e1 e5 e0 e8 e2 e4 e3 e7
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  have P2 : P ^ 2 ≠ 0 := pow_ne_zero 2 hp
  refine ⟨E 2 2 / P ^ 2, E 1 2 / P, E 2 3 / P, E 0 2 / P, funext fun k => funext fun j => ?_⟩
  fin_cases k <;> fin_cases j
  · show E 0 0 = -(R ^ 2 * (E 2 2 / P ^ 2))
    refine mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 5 hp)) ?_
    field_simp
    linear_combination P ^ 2 * e1
  · show E 0 1 = Q * (E 2 3 / P)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 4 hp)) (pow_ne_zero 2 hr)) ?_
    field_simp
    linear_combination P * e4
  · show E 0 2 = P * (E 0 2 / P)
    field_simp
  · show E 0 3 = -(R * (E 1 2 / P))
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hp) hq) hr) ?_
    field_simp
    linear_combination P * e0
  · show E 1 0 = R * (E 2 3 / P)
    refine mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 4 hp)) ?_
    field_simp
    linear_combination P * e2
  · show E 1 1 = Q ^ 2 * (E 2 2 / P ^ 2)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 5 hp)) (pow_ne_zero 2 hr)) ?_
    field_simp
    linear_combination P ^ 2 * e5
  · show E 1 2 = P * (E 1 2 / P)
    field_simp
  · show E 1 3 = Q * (E 0 2 / P)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hp) hq) (pow_ne_zero 3 hr)) ?_
    field_simp
    linear_combination -P * e3
  · show E 2 0 = -(R * (E 0 2 / P))
    refine mul_left_cancel₀ hp ?_
    linear_combination e7 + R * mul_div_cancel₀ (E 0 2) hp
  · show E 2 1 = -(Q * (E 1 2 / P))
    refine mul_left_cancel₀ hp ?_
    linear_combination e8 + Q * mul_div_cancel₀ (E 1 2) hp
  · show E 2 2 = P ^ 2 * (E 2 2 / P ^ 2)
    field_simp
  · show E 2 3 = P * (E 2 3 / P)
    field_simp

/-- 捩れの行は Eof の上で 0 -/
theorem ker_tors (x : Fin 7 → K) (t u v w : K) (i : Fin 12) : AE x (Eof (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) t u v w) (.inl i) = 0 := by
  fin_cases i <;> simp only [AE, Eof] <;> ring

/-- 4 本の式（定義） -/
def e4 (P Q R a b c d t u v w : K) : Fin 4 → K := M4 P Q R a b c d *ᵥ ![t, u, v, w]

/-- 残りの 9 行は 4 本の式の倍数 -/
theorem ker_hess {x : Fin 7 → K} (hp : x 0 - x 1 ≠ 0) (hq : x 0 - x 2 ≠ 0) (hr : x 1 - x 2 ≠ 0) (t u v w : K) :
    let g := e4 (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x) t u v w
    let A := AE x (Eof (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) t u v w)
    A (.inr (0, 2)) = g 0 ∧ A (.inr (1, 2)) = g 1 ∧ A (.inr (2, 2)) = g 2 ∧ (x 0 - x 1) * A (.inr (1, 0)) = g 3
      ∧ (x 0 - x 1) * A (.inr (0, 1)) = g 3 ∧ A (.inr (2, 0)) = g 0 ∧ A (.inr (2, 1)) = g 1
      ∧ (x 0 - x 1) * A (.inr (0, 0)) = (x 1 - x 2) * g 2 ∧ (x 0 - x 1) * A (.inr (1, 1)) = -((x 0 - x 2) * g 2) := by
  have hR : x 0 - x 1 = (x 0 - x 2) - (x 1 - x 2) := by ring
  simp only [AE, Eof, cL, e4, M4, Fin.sum_univ_four, Matrix.mulVec, Matrix.dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  generalize gA x = a
  generalize gB x = b
  generalize gC x = c
  generalize gD x = d
  generalize x 0 - x 1 = P at *
  generalize x 0 - x 2 = Q at *
  generalize x 1 - x 2 = R at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- 種類：定理。λ が相異なるとき、A E = 0 の解が 0 だけ ⇔ Δ ≠ 0 -/
theorem inj_iff [CharZero K] {x : Fin 7 → K} (hx : Dist x) : (∀ E, (∀ ρ, AE x E ρ = 0) → E = 0) ↔ Dlt x ≠ 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have hR : x 0 - x 1 = (x 0 - x 2) - (x 1 - x 2) := by ring
  have hd := M4_det (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x) hR
  constructor
  · intro h hD
    have hd0 : (M4 (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x)).det = 0 := by
      rw [hd]
      exact neg_eq_zero.mpr hD
    obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
    have ze : z = ![z 0, z 1, z 2, z 3] := by
      funext i
      fin_cases i <;> rfl
    rw [ze] at hz
    have g0 : ∀ i, e4 (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x) (z 0) (z 1) (z 2) (z 3) i = 0 := fun i => congrFun hz i
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := ker_hess hp hq hr (z 0) (z 1) (z 2) (z 3)
    rw [g0] at k1 k2 k3 k4 k5 k6 k7 k8 k9
    rw [mul_zero] at k8 k9
    rw [neg_zero] at k9
    have E0 := h _ fun ρ => by
      rcases ρ with i | ⟨k, m⟩
      · exact ker_tors x (z 0) (z 1) (z 2) (z 3) i
      · fin_cases k <;> fin_cases m
        · exact (mul_eq_zero.mp k8).resolve_left hp
        · exact (mul_eq_zero.mp k5).resolve_left hp
        · exact k1
        · exact (mul_eq_zero.mp k4).resolve_left hp
        · exact (mul_eq_zero.mp k9).resolve_left hp
        · exact k2
        · exact k6
        · exact k7
        · exact k3
    have a0 : (x 0 - x 1) ^ 2 * z 0 = 0 := congrFun (congrFun E0 2) 2
    have a1 : (x 0 - x 1) * z 1 = 0 := congrFun (congrFun E0 1) 2
    have a2 : (x 0 - x 1) * z 2 = 0 := congrFun (congrFun E0 2) 3
    have a3 : (x 0 - x 1) * z 3 = 0 := congrFun (congrFun E0 0) 2
    refine z0 (funext fun i => ?_)
    fin_cases i
    · exact (mul_eq_zero.mp a0).resolve_left (pow_ne_zero 2 hp)
    · exact (mul_eq_zero.mp a1).resolve_left hp
    · exact (mul_eq_zero.mp a2).resolve_left hp
    · exact (mul_eq_zero.mp a3).resolve_left hp
  · intro hD E h
    obtain ⟨t, u, v, w, rfl⟩ := ker_form hp hq hr two_ne_zero fun i => h (.inl i)
    obtain ⟨k1, k2, k3, k4, -⟩ := ker_hess hp hq hr t u v w
    rw [h] at k1 k2 k3 k4
    rw [mul_zero] at k4
    have z : ![t, u, v, w] = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero (M := M4 (x 0 - x 1) (x 0 - x 2) (x 1 - x 2) (gA x) (gB x) (gC x) (gD x)) ?_ (funext fun i => ?_)
      · rw [hd]
        exact neg_ne_zero.mpr hD
      · fin_cases i
        · exact k1.symm
        · exact k2.symm
        · exact k3.symm
        · exact k4.symm
    have t0 : t = 0 := congrFun z 0
    have u0 : u = 0 := congrFun z 1
    have v0 : v = 0 := congrFun z 2
    have w0 : w = 0 := congrFun z 3
    subst t0 u0 v0 w0
    funext k j
    fin_cases k <;> fin_cases j <;> simp [Eof]

/-- 種類：定理。λ が相異なるとき、階数 12 ⇔ Δ ≠ 0 -/
theorem rank_iff [CharZero K] {x : Fin 7 → K} (hx : Dist x) : (Amat x).rank = 12 ↔ Dlt x ≠ 0 := by
  rw [← inj_iff hx]
  have rn := LinearMap.finrank_range_add_finrank_ker (Amat x).mulVecLin
  have dm : Module.finrank K (Fin 3 × Fin 4 → K) = 12 := by simp
  rw [dm] at rn
  have rk : (Amat x).rank = Module.finrank K (LinearMap.range (Amat x).mulVecLin) := rfl
  have a : (Amat x).rank = 12 ↔ LinearMap.ker (Amat x).mulVecLin = ⊥ := by
    rw [rk, ← Submodule.finrank_eq_zero (R := K)]
    omega
  rw [a, LinearMap.ker_eq_bot']
  constructor
  · intro h E hE
    have := h (fun c => E c.1 c.2) (funext fun ρ => (Amat_mulVec x E ρ).trans (hE ρ))
    funext k j
    exact congrFun this (k, j)
  · intro h z hz
    have := h (fun k j => z (k, j)) fun ρ => by
      rw [← Amat_mulVec]
      exact congrFun hz ρ
    funext c
    exact congrFun (congrFun this c.1) c.2

end CFT.Cartan.Jet
