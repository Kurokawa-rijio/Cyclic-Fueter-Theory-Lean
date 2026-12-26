/-
  II.5 の段 3：2 段目の 21 本の一次方程式 A(x)E + b(x, f) = 0。

  x = (λ₀, λ₁, λ₂, α, β, γ, η)、f = e₂(α, β, γ, η)、未知数 E k j = e_k f_j（12 個）。
  * `Sys`：捩れの式の分子 n_i（12 本）と e_k(e_m B)（9 本、`Rw`）。
  * `AE`：E についての一次の部分。`Amat`：その行列。係数は x だけで決まり、f によらない（`SecondStageSystem` の `Sys_affine`）。
  * `cL`：∂(e_m B)/∂f_j。e_k(e_m B) の E k j の係数がこれに等しいことは、`SecondStageSystem` の `affR_*`。
-/
import CFT.Cartan.SecondStageJetTorsionA
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped Matrix

namespace CFT.Cartan.Jet

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {K : Type*} [Field K]

/-- 点のデータ（定義） -/
def pt (x : Fin 7 → K) (f : Fin 4 → K) : Pt K := ptK (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3)

/-- 捩れの式の分子 12 本（定義） -/
def nrow [Algebra ℚ K] (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) : Fin 12 → K
  | 0 => n0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 1 => n1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 2 => n2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 3 => n3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 4 => n4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 5 => n5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 6 => n6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 7 => n7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 8 => n8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 9 => n9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 10 => n10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)
  | 11 => n11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) (E 0 0) (E 0 1) (E 0 2) (E 0 3) (E 1 0) (E 1 1) (E 1 2) (E 1 3) (E 2 0) (E 2 1) (E 2 2) (E 2 3)

/-- 行の番号：捩れの式 12 本と、(k, m) ごとの e_k(e_m B) = 0 -/
abbrev Row := Fin 12 ⊕ (Fin 3 × Fin 3)

/-- 2 段目の式 21 本（定義） -/
def Sys [Algebra ℚ K] (x : Fin 7 → K) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) : Row → K
  | .inl i => nrow x f E i
  | .inr (k, m) => Rw (pt x f) E k m

/-- B の α, β, γ, η についての偏微分（定義） -/
def gA (x : Fin 7 → K) : K := 4 * (x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (2 * (x 0 - x 1) ^ 2 - (x 0 - x 1) * (x 0 - x 2) + 2 * (x 0 - x 2) ^ 2) * x 3
def gB (x : Fin 7 → K) : K := 4 * (x 0 - x 1) ^ 2 * (x 1 - x 2) ^ 2 * (2 * (x 0 - x 1) ^ 2 + (x 0 - x 1) * (x 1 - x 2) + 2 * (x 1 - x 2) ^ 2) * x 4
def gC (x : Fin 7 → K) : K := 4 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2 * (2 * (x 0 - x 2) ^ 2 - (x 0 - x 2) * (x 1 - x 2) + 2 * (x 1 - x 2) ^ 2) * x 5
def gD (x : Fin 7 → K) : K := 12 * (x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2 * x 6

/-- ∂(e_m B)/∂f_j（定義） -/
def cL (x : Fin 7 → K) : Fin 3 → Fin 4 → K
  | 0, 0 => -((x 0 - x 1) / (x 1 - x 2) * gC x)
  | 0, 1 => (x 1 - x 2) / (x 0 - x 2) * gD x
  | 0, 2 => -((x 1 - x 2) ^ 2 / (x 0 - x 1) ^ 2 * gA x)
  | 0, 3 => (x 0 - x 2) / (x 0 - x 1) * gB x
  | 1, 0 => -((x 0 - x 2) / (x 1 - x 2) * gD x)
  | 1, 1 => -((x 0 - x 1) / (x 0 - x 2) * gC x)
  | 1, 2 => (x 0 - x 2) ^ 2 / (x 0 - x 1) ^ 2 * gB x
  | 1, 3 => (x 1 - x 2) / (x 0 - x 1) * gA x
  | 2, 0 => gA x
  | 2, 1 => gB x
  | 2, 2 => gC x
  | 2, 3 => gD x

/-- 21 本の式の、E についての一次の部分（定義） -/
def AE (x : Fin 7 → K) (E : Fin 3 → Fin 4 → K) : Row → K
  | .inl 0 => ((x 0 - x 1) ^ 4 * (x 0 - x 2) * (x 1 - x 2)) * E 0 3 + ((x 0 - x 1) ^ 3 * (x 0 - x 2) * (x 1 - x 2) ^ 2) * E 1 2
  | .inl 1 => (2 * (x 0 - x 1) ^ 5) * E 0 0 + (2 * (x 0 - x 1) ^ 3 * (x 1 - x 2) ^ 2) * E 2 2
  | .inl 2 => (2 * (x 0 - x 1) ^ 4) * E 1 0 + (-(2 * (x 0 - x 1) ^ 3 * (x 1 - x 2))) * E 2 3
  | .inl 3 => ((x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 3) * E 0 2 + (-((x 0 - x 1) ^ 4 * (x 0 - x 2) * (x 1 - x 2) ^ 3)) * E 1 3
  | .inl 4 => (2 * (x 0 - x 1) ^ 4 * (x 1 - x 2) ^ 2) * E 0 1 + (-(2 * (x 0 - x 1) ^ 3 * (x 0 - x 2) * (x 1 - x 2) ^ 2)) * E 2 3
  | .inl 5 => (2 * (x 0 - x 1) ^ 5 * (x 1 - x 2) ^ 2) * E 1 1 + (-(2 * (x 0 - x 1) ^ 3 * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2)) * E 2 2
  | .inl 6 => (-(2 * (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) ^ 3)) * E 0 1 + (2 * (x 0 - x 1) * (x 0 - x 2) ^ 2 * (x 1 - x 2) ^ 2) * E 1 0
  | .inl 7 => ((x 1 - x 2)) * E 0 2 + ((x 0 - x 1)) * E 2 0
  | .inl 8 => ((x 0 - x 2)) * E 1 2 + ((x 0 - x 1)) * E 2 1
  | .inl 9 => (-((x 0 - x 1) ^ 2 * (x 0 - x 2) ^ 3 * (x 1 - x 2))) * E 0 0 + (-((x 0 - x 1) ^ 2 * (x 0 - x 2) * (x 1 - x 2) ^ 3)) * E 1 1
  | .inl 10 => ((x 0 - x 2) ^ 2 * (x 1 - x 2)) * E 0 3 + (-((x 0 - x 2) * (x 1 - x 2) ^ 2)) * E 2 1
  | .inl 11 => ((x 0 - x 2) * (x 1 - x 2) ^ 2) * E 1 3 + ((x 0 - x 2) ^ 2 * (x 1 - x 2)) * E 2 0
  | .inr (k, m) => ∑ j, cL x m j * E k j

/-- 係数行列（21 × 12、定義）：(ρ, (k, j)) 成分は、式 ρ の E k j の係数 -/
def Amat (x : Fin 7 → K) : Matrix Row (Fin 3 × Fin 4) K :=
  fun ρ c => AE x (fun k j => if (k, j) = c then 1 else 0) ρ

theorem sum12 {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc (n := 11), Fin.sum_univ_castSucc (n := 10), Fin.sum_univ_castSucc (n := 9), Fin.sum_univ_castSucc (n := 8), Fin.sum_univ_eight]
  rfl

theorem Amat_mulVec (x : Fin 7 → K) (E : Fin 3 → Fin 4 → K) (ρ : Row) : (Amat x *ᵥ fun c => E c.1 c.2) ρ = AE x E ρ := by
  show ∑ c, AE x (fun k j => if (k, j) = c then 1 else 0) ρ * E c.1 c.2 = AE x E ρ
  rcases ρ with i | ⟨k, m⟩
  · rw [Fintype.sum_prod_type]
    fin_cases i <;> simp [Fin.sum_univ_three, Fin.sum_univ_four, AE, Prod.ext_iff] <;> ring
  · rw [Fintype.sum_prod_type]
    fin_cases k <;> simp [Fin.sum_univ_three, Fin.sum_univ_four, AE, Prod.ext_iff]

theorem GB3 (x : Fin 7 → K) (f : Fin 4 → K) : GB (pt x f) 3 = gA x := by
  simp only [GB, pt, ptK, gA]
  ring

theorem GB4 (x : Fin 7 → K) (f : Fin 4 → K) : GB (pt x f) 4 = gB x := by
  simp only [GB, pt, ptK, gB]
  ring

theorem GB5 (x : Fin 7 → K) (f : Fin 4 → K) : GB (pt x f) 5 = gC x := by
  simp only [GB, pt, ptK, gC]
  ring

theorem GB6 (x : Fin 7 → K) (f : Fin 4 → K) : GB (pt x f) 6 = gD x := by
  simp only [GB, pt, ptK, gD]
  ring

/-- 相異なる固有値（定義） -/
def Dist (x : Fin 7 → K) : Prop := x 0 - x 1 ≠ 0 ∧ x 0 - x 2 ≠ 0 ∧ x 1 - x 2 ≠ 0

/-- x での Bochner の多項式の値（定義） -/
def BjX [Algebra ℚ K] (x : Fin 7 → K) : K := Bj (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end CFT.Cartan.Jet
