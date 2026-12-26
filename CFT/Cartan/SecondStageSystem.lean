/-
  II.5 の段 3：2 段目の 21 本の一次方程式 A(x)E + b(x, f) = 0。

  x = (λ₀, λ₁, λ₂, α, β, γ, η)、f = e₂(α, β, γ, η)、未知数 E k j = e_k f_j（12 個）。
  * `Sys`：捩れの式の分子 n_i（12 本）と e_k(e_m B)（9 本、`Rw`）。
  * `AE`：E についての一次の部分。`Amat`：その行列。係数は x だけで決まり、f によらない（`Sys_affine`）。
  * `cL_eq`：e_k(e_m B) の E の係数は ∂(e_m B)/∂f_j。
-/
import CFT.Cartan.SecondStageJetTorsionB
import CFT.Cartan.SecondStageJetTorsionC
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

theorem Amat_mulVec (x : Fin 7 → K) (E : Fin 3 → Fin 4 → K) (ρ : Row) : (Amat x *ᵥ fun c => E c.1 c.2) ρ = AE x E ρ := by
  show ∑ c, AE x (fun k j => if (k, j) = c then 1 else 0) ρ * E c.1 c.2 = AE x E ρ
  rcases ρ with i | ⟨k, m⟩
  · rw [Fintype.sum_prod_type]
    fin_cases i <;> simp [Fin.sum_univ_succ, AE, Prod.ext_iff] <;> ring
  · rw [Fintype.sum_prod_type]
    fin_cases k <;> simp [Fin.sum_univ_succ, AE, Prod.ext_iff]

variable [CharZero K]

/-- 相異なる固有値（定義） -/
def Dist (x : Fin 7 → K) : Prop := x 0 - x 1 ≠ 0 ∧ x 0 - x 2 ≠ 0 ∧ x 1 - x 2 ≠ 0

theorem aff_0 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 0 = AE x E (.inl 0) + nrow x f 0 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_0 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_0 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_1 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 1 = AE x E (.inl 1) + nrow x f 0 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_1 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_1 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_2 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 2 = AE x E (.inl 2) + nrow x f 0 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_2 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_2 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_3 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 3 = AE x E (.inl 3) + nrow x f 0 3 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_3 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_3 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_4 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 4 = AE x E (.inl 4) + nrow x f 0 4 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_4 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_4 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_5 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 5 = AE x E (.inl 5) + nrow x f 0 5 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_5 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_5 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_6 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 6 = AE x E (.inl 6) + nrow x f 0 6 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_6 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_6 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_7 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 7 = AE x E (.inl 7) + nrow x f 0 7 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_7 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_7 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_8 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 8 = AE x E (.inl 8) + nrow x f 0 8 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_8 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_8 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_9 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 9 = AE x E (.inl 9) + nrow x f 0 9 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_9 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_9 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_10 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 10 = AE x E (.inl 10) + nrow x f 0 10 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_10 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_10 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem aff_11 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    nrow x f E 11 = AE x E (.inl 11) + nrow x f 0 11 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have a := T_11 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) E hp hq hr
  have b := T_11 (x 3) (x 4) (x 5) (x 6) (f 0) (f 1) (f 2) (f 3) 0 hp hq hr
  simp only [nrow]
  rw [a, b]
  simp only [Tw, DX, X, brw, ptK, AE, Fin.sum_univ_three, Pi.zero_apply]
  field_simp
  ring

theorem affR_00 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 0 0 = (∑ j, cL x 0 j * E 0 j) + Rw (pt x f) 0 0 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 0) (E 0) 0 v = DX (pt x f) (X (pt x f) 0) 0 0 v + DX (pt x 0) 0 (E 0) 0 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 0 0 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 0) 0 v) + Rw (pt x f) 0 0 0 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 0) 0 0 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_01 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 0 1 = (∑ j, cL x 1 j * E 0 j) + Rw (pt x f) 0 0 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 0) (E 0) 1 v = DX (pt x f) (X (pt x f) 0) 0 1 v + DX (pt x 0) 0 (E 0) 1 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 0 1 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 0) 1 v) + Rw (pt x f) 0 0 1 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 0) 0 1 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_02 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 0 2 = (∑ j, cL x 2 j * E 0 j) + Rw (pt x f) 0 0 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 0) (E 0) 2 v = DX (pt x f) (X (pt x f) 0) 0 2 v + DX (pt x 0) 0 (E 0) 2 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 0 2 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 0) 2 v) + Rw (pt x f) 0 0 2 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 0) 0 2 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_10 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 1 0 = (∑ j, cL x 0 j * E 1 j) + Rw (pt x f) 0 1 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 1) (E 1) 0 v = DX (pt x f) (X (pt x f) 1) 0 0 v + DX (pt x 0) 0 (E 1) 0 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 1 0 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 1) 0 v) + Rw (pt x f) 0 1 0 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 1) 0 0 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_11 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 1 1 = (∑ j, cL x 1 j * E 1 j) + Rw (pt x f) 0 1 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 1) (E 1) 1 v = DX (pt x f) (X (pt x f) 1) 0 1 v + DX (pt x 0) 0 (E 1) 1 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 1 1 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 1) 1 v) + Rw (pt x f) 0 1 1 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 1) 0 1 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_12 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 1 2 = (∑ j, cL x 2 j * E 1 j) + Rw (pt x f) 0 1 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 1) (E 1) 2 v = DX (pt x f) (X (pt x f) 1) 0 2 v + DX (pt x 0) 0 (E 1) 2 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 1 2 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 1) 2 v) + Rw (pt x f) 0 1 2 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 1) 0 2 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_20 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 2 0 = (∑ j, cL x 0 j * E 2 j) + Rw (pt x f) 0 2 0 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 2) (E 2) 0 v = DX (pt x f) (X (pt x f) 2) 0 0 v + DX (pt x 0) 0 (E 2) 0 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 2 0 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 2) 0 v) + Rw (pt x f) 0 2 0 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 2) 0 0 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_21 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 2 1 = (∑ j, cL x 1 j * E 2 j) + Rw (pt x f) 0 2 1 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 2) (E 2) 1 v = DX (pt x f) (X (pt x f) 2) 0 1 v + DX (pt x 0) 0 (E 2) 1 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 2 1 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 2) 1 v) + Rw (pt x f) 0 2 1 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 2) 0 1 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

theorem affR_22 {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) :
    Rw (pt x f) E 2 2 = (∑ j, cL x 2 j * E 2 j) + Rw (pt x f) 0 2 2 := by
  obtain ⟨hp, hq, hr⟩ := hx
  have e : ∀ v, DX (pt x f) (X (pt x f) 2) (E 2) 2 v = DX (pt x f) (X (pt x f) 2) 0 2 v + DX (pt x 0) 0 (E 2) 2 v := fun v => by
    fin_cases v <;> simp only [DX, pt, ptK, Pi.zero_apply] <;> ring
  have s : Rw (pt x f) E 2 2 = (∑ v, GB (pt x f) v * DX (pt x 0) 0 (E 2) 2 v) + Rw (pt x f) 0 2 2 := by
    unfold Rw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [e v]
    show _ = _ + (_ + _ * DX (pt x f) (X (pt x f) 2) 0 2 v)
    ring
  rw [s]
  congr 1
  simp only [DX, GB, pt, ptK, cL, gA, gB, gC, gD, Fin.sum_univ_seven, Fin.sum_univ_four, Pi.zero_apply]
  field_simp
  ring

/-- 種類：定理。21 本の式は E について一次で、係数は x だけで決まる -/
theorem Sys_affine {x : Fin 7 → K} (hx : Dist x) (f : Fin 4 → K) (E : Fin 3 → Fin 4 → K) (ρ : Row) :
    Sys x f E ρ = AE x E ρ + Sys x f 0 ρ := by
  rcases ρ with i | ⟨k, m⟩
  · fin_cases i
    · exact aff_0 hx f E
    · exact aff_1 hx f E
    · exact aff_2 hx f E
    · exact aff_3 hx f E
    · exact aff_4 hx f E
    · exact aff_5 hx f E
    · exact aff_6 hx f E
    · exact aff_7 hx f E
    · exact aff_8 hx f E
    · exact aff_9 hx f E
    · exact aff_10 hx f E
    · exact aff_11 hx f E
  · fin_cases k <;> fin_cases m
    · exact affR_00 hx f E
    · exact affR_01 hx f E
    · exact affR_02 hx f E
    · exact affR_10 hx f E
    · exact affR_11 hx f E
    · exact affR_12 hx f E
    · exact affR_20 hx f E
    · exact affR_21 hx f E
    · exact affR_22 hx f E

end CFT.Cartan.Jet
