/-
  Maxwell 方程式のベクトル形：Euler–Lagrange 方程式の 4 成分すべてから
  Gauss の法則 ∇·E = ρ と Ampère–Maxwell の法則
  ∇×B = J + ∂_tE の 3 成分を出す。

  抽象的な可換導分 ∂₀, …, ∂₃ の上の定理である。E_i = F_{i0}、
  B = (F₂₃, F₃₁, F₁₂)、ρ = J⁰ という同定は定義として入っている。
  実関数の偏微分への読み替えはここでは行わない。
-/
import CFT.Unification.MaxwellFromAction

namespace CFT.Classical

section VectorMaxwell

variable {S : Type*} [Field S] [CharZero S]
variable (D : Fin 4 → Derivation ℤ S S) (A J : Fin 4 → S)

/-- Ampère–Maxwell の第 2 成分：EL₂ = ∂_tE₂ − (∇×B)₂ + J²。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem ampere_two :
    EL D A J 2 = D 0 (Ef D A 2) - (D 3 (B1 D A) - D 1 (B3 D A)) + J 2 := by
  simp only [EL, Fu, Ef, B1, B3, F, eta, Fin.sum_univ_four, map_sub, map_neg, map_mul,
    Derivation.leibniz, smul_eq_mul, Fin.isValue, if_true,
    show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, if_false,
    Derivation.map_one_eq_zero]
  ring

/-- Ampère–Maxwell の第 3 成分：EL₃ = ∂_tE₃ − (∇×B)₃ + J³。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem ampere_three :
    EL D A J 3 = D 0 (Ef D A 3) - (D 1 (B2 D A) - D 2 (B1 D A)) + J 3 := by
  simp only [EL, Fu, Ef, B1, B2, F, eta, Fin.sum_univ_four, map_sub, map_neg, map_mul,
    Derivation.leibniz, smul_eq_mul, Fin.isValue, if_true,
    show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, if_false,
    Derivation.map_one_eq_zero]
  ring

/-- Euler–Lagrange 方程式の 4 成分すべてが成り立てば、
    Gauss の法則 ∇·E = ρ（ρ = J⁰）と Ampère–Maxwell の法則
    ∇×B = J + ∂_tE の 3 成分が成り立つ。
    種類: 定理（組立て）／ 強さ: ベクトル形の全体 ／
    仮定: EL の 4 成分すべて。抽象的な導分の上での主張 -/
theorem maxwell_gauss_ampere (hEL : ∀ ν, EL D A J ν = 0) :
    D 1 (Ef D A 1) + D 2 (Ef D A 2) + D 3 (Ef D A 3) = J 0 ∧
    D 2 (B3 D A) - D 3 (B2 D A) = J 1 + D 0 (Ef D A 1) ∧
    D 3 (B1 D A) - D 1 (B3 D A) = J 2 + D 0 (Ef D A 2) ∧
    D 1 (B2 D A) - D 2 (B1 D A) = J 3 + D 0 (Ef D A 3) := by
  have g := gauss D A J
  have a1 := ampere D A J
  have a2 := ampere_two D A J
  have a3 := ampere_three D A J
  rw [hEL 0] at g
  rw [hEL 1] at a1
  rw [hEL 2] at a2
  rw [hEL 3] at a3
  refine ⟨by linear_combination g, by linear_combination a1,
    by linear_combination a2, by linear_combination a3⟩

end VectorMaxwell

end CFT.Classical
