/-
  Maxwell 方程式のベクトル形 ∇·E = ρ、∇×B = J + ∂_tE を、
  可換環の上と ℝ⁴ 上の C^∞ 関数の上で述べる。

  Euler–Lagrange 式は可換環版の `ELC`（係数 4k、k = 1/4 で通常の形
  ∂_μF^{μν} + J^ν）を使う。電場と磁場は E_i = F_{i0}、
  B = (F₂₃, F₃₁, F₁₂) という同定で定義し、ρ = J⁰ と読む。
  成分の恒等式は k についての多項式の恒等式であり、
  4k = 1 を入れると Gauss の法則と Ampère–Maxwell の法則の
  3 成分が Euler–Lagrange 方程式から従う。
-/
import CFT.Unification.MaxwellFirstVariationSmooth

namespace CFT.MaxwellCommRing

variable {S : Type*} [CommRing S] (D : Fin 4 → Derivation ℤ S S) (A J : Fin 4 → S)

/-- 電場 E_i = F_{i0} -/
def EfC (i : Fin 4) : S := FC D A i 0

/-- 磁場の第 1 成分 B₁ = F₂₃ -/
def B1C : S := FC D A 2 3

/-- 磁場の第 2 成分 B₂ = F₃₁ -/
def B2C : S := FC D A 3 1

/-- 磁場の第 3 成分 B₃ = F₁₂ -/
def B3C : S := FC D A 1 2

/-- Gauss の法則の成分（可換環版）：
    ELC₀ = −4k(∂₁E₁ + ∂₂E₂ + ∂₃E₃) + J⁰。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem gauss_comm (k : S) :
    ELC D A J k 0
      = -(4 * k) * (D 1 (EfC D A 1) + D 2 (EfC D A 2) + D 3 (EfC D A 3)) + J 0 := by
  simp only [ELC, FuC, EfC, FC, etaC, Fin.sum_univ_four, map_sub, map_neg, map_mul,
    Derivation.leibniz, smul_eq_mul, Fin.isValue, if_true,
    show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, if_false,
    Derivation.map_one_eq_zero]
  ring

/-- Ampère–Maxwell の第 1 成分（可換環版）：
    ELC₁ = 4k(∂_tE₁ − (∇×B)₁) + J¹。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem ampere_one_comm (k : S) :
    ELC D A J k 1
      = (4 * k) * (D 0 (EfC D A 1) - (D 2 (B3C D A) - D 3 (B2C D A))) + J 1 := by
  simp only [ELC, FuC, EfC, B2C, B3C, FC, etaC, Fin.sum_univ_four, map_sub, map_neg,
    map_mul, Derivation.leibniz, smul_eq_mul, Fin.isValue, if_true,
    show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, if_false,
    Derivation.map_one_eq_zero]
  ring

/-- Ampère–Maxwell の第 2 成分（可換環版）：
    ELC₂ = 4k(∂_tE₂ − (∇×B)₂) + J²。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem ampere_two_comm (k : S) :
    ELC D A J k 2
      = (4 * k) * (D 0 (EfC D A 2) - (D 3 (B1C D A) - D 1 (B3C D A))) + J 2 := by
  simp only [ELC, FuC, EfC, B1C, B3C, FC, etaC, Fin.sum_univ_four, map_sub, map_neg,
    map_mul, Derivation.leibniz, smul_eq_mul, Fin.isValue, if_true,
    show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, if_false,
    Derivation.map_one_eq_zero]
  ring

/-- Ampère–Maxwell の第 3 成分（可換環版）：
    ELC₃ = 4k(∂_tE₃ − (∇×B)₃) + J³。
    種類: 定理（成分の計算）／ 強さ: 恒等式 ／ 仮定: なし -/
theorem ampere_three_comm (k : S) :
    ELC D A J k 3
      = (4 * k) * (D 0 (EfC D A 3) - (D 1 (B2C D A) - D 2 (B1C D A))) + J 3 := by
  simp only [ELC, FuC, EfC, B1C, B2C, FC, etaC, Fin.sum_univ_four, map_sub, map_neg,
    map_mul, Derivation.leibniz, smul_eq_mul, Fin.isValue, if_true,
    show ((1 : Fin 4) = 0) = False by decide,
    show ((2 : Fin 4) = 0) = False by decide,
    show ((3 : Fin 4) = 0) = False by decide, if_false,
    Derivation.map_one_eq_zero]
  ring

/-- Euler–Lagrange 方程式の 4 成分すべてが成り立てば、
    Gauss の法則 ∇·E = ρ（ρ = J⁰）と Ampère–Maxwell の法則
    ∇×B = J + ∂_tE の 3 成分が成り立つ（可換環版）。
    種類: 定理（組立て）／ 強さ: ベクトル形の全体 ／
    仮定: 4k = 1 と ELC の 4 成分すべて -/
theorem maxwell_gauss_ampere_comm (k : S) (hk : 4 * k = 1)
    (hEL : ∀ ν, ELC D A J k ν = 0) :
    D 1 (EfC D A 1) + D 2 (EfC D A 2) + D 3 (EfC D A 3) = J 0 ∧
    D 2 (B3C D A) - D 3 (B2C D A) = J 1 + D 0 (EfC D A 1) ∧
    D 3 (B1C D A) - D 1 (B3C D A) = J 2 + D 0 (EfC D A 2) ∧
    D 1 (B2C D A) - D 2 (B1C D A) = J 3 + D 0 (EfC D A 3) := by
  have g := gauss_comm D A J k
  have a1 := ampere_one_comm D A J k
  have a2 := ampere_two_comm D A J k
  have a3 := ampere_three_comm D A J k
  simp only [hEL 0, hk, one_mul] at g
  rw [hEL 1, hk, one_mul] at a1
  rw [hEL 2, hk, one_mul] at a2
  rw [hEL 3, hk, one_mul] at a3
  refine ⟨by linear_combination g, by linear_combination a1,
    by linear_combination a2, by linear_combination a3⟩

end CFT.MaxwellCommRing

namespace CFT.SmoothBridge

open CFT.MaxwellCommRing

/-- Gauss の法則 ∇·E = ρ（ρ = J⁰）と Ampère–Maxwell の法則
    ∇×B = J + ∂_tE の 3 成分を ℝ⁴ 上の C^∞ 関数で：
    E_i = F_{i0}、B = (F₂₃, F₃₁, F₁₂) とし、∂_μ は座標方向の偏微分。
    種類: 定理（組立て）／ 強さ: 抽象的な微分（橋）から実関数へ ／
    仮定: Euler–Lagrange 方程式 ∂_μF^{μν} + J^ν = 0 の 4 成分すべて。
    A、J は C^∞ 関数 -/
theorem maxwell_gauss_ampere_smooth (A J : Fin 4 → Sm 4)
    (hEL : ∀ ν, ∑ μ, pd 4 μ (FuC (pd 4) A μ ν) + J ν = 0) :
    pd 4 1 (EfC (pd 4) A 1) + pd 4 2 (EfC (pd 4) A 2)
        + pd 4 3 (EfC (pd 4) A 3) = J 0 ∧
    pd 4 2 (B3C (pd 4) A) - pd 4 3 (B2C (pd 4) A)
        = J 1 + pd 4 0 (EfC (pd 4) A 1) ∧
    pd 4 3 (B1C (pd 4) A) - pd 4 1 (B3C (pd 4) A)
        = J 2 + pd 4 0 (EfC (pd 4) A 2) ∧
    pd 4 1 (B2C (pd 4) A) - pd 4 2 (B1C (pd 4) A)
        = J 3 + pd 4 0 (EfC (pd 4) A 3) := by
  apply maxwell_gauss_ampere_comm (pd 4) A J (constSm 4 (1 / 4))
    (four_mul_constSm_quarter 4)
  intro ν
  rw [ELC_eq_of_four_mul _ _ _ (four_mul_constSm_quarter 4) ν]
  exact hEL ν

end CFT.SmoothBridge
