/-
  台帳で「部（推論欠落）」だった項目のうち、部品の連言では足りなかった推論の段を補い、
  見出しの主張を一つの定理として述べる（2026-12-16 から、章の順に）。

  * I.5：q_D(p) = m/E + p/E（E = √(m² + |p|²)、m > 0）は ℝ³ から単位四元数の
    開いた上半球 {q : |q| = 1, Re q > 0} への全単射（`qD_bijOn`）。
    部品（`qD_unit`：単位四元数、`qD_upper`：実部が正）に、単射と全射の段を足す。
    逆写像は q ↦ p = m·(Im q)/Re q。
    注：台帳の見出しにある「半径 1/√2」は、このファイルの形式化には現れない（単位四元数、半径 1）。
-/
import CFT.Foundations.QuaternionBasics
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace CFT.PartAssembly

open Quaternion

/-! ## I.5 q_D の全単射 -/

/-- E = √(m² + p₀² + p₁² + p₂²)。 -/
noncomputable def energy (m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)

/-- q_D(p) = m/E + (p₀ i + p₁ j + p₂ k)/E。 -/
noncomputable def qD (m : ℝ) (p : Fin 3 → ℝ) : ℍ[ℝ] :=
  ⟨m / energy m p, p 0 / energy m p, p 1 / energy m p, p 2 / energy m p⟩

/-- 単位四元数の開いた上半球。 -/
def upperHemisphere : Set ℍ[ℝ] := {q | normSq q = 1 ∧ 0 < q.re}

theorem energy_pos (m : ℝ) (p : Fin 3 → ℝ) (hm : 0 < m) : 0 < energy m p :=
  Real.sqrt_pos.mpr (by positivity)

theorem energy_sq (m : ℝ) (p : Fin 3 → ℝ) :
    energy m p ^ 2 = m ^ 2 + p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- E = m / Re q_D（逆写像の材料）。 -/
theorem energy_eq (m : ℝ) (p : Fin 3 → ℝ) (hm : 0 < m) :
    energy m p = m / (qD m p).re := by
  have hE := (energy_pos m p hm).ne'
  show energy m p = m / (m / energy m p)
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hm.ne']

/-- 虚部の成分を並べたもの。 -/
def imVec (q : ℍ[ℝ]) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- p = (Im q_D)·E。 -/
theorem p_eq (m : ℝ) (p : Fin 3 → ℝ) (hm : 0 < m) :
    p = fun i => imVec (qD m p) i * energy m p := by
  have hE := (energy_pos m p hm).ne'
  funext i
  fin_cases i <;> simp [imVec, qD, hE]

/-- I.5 の組立て：m > 0 のとき q_D は ℝ³ から単位四元数の開いた上半球への全単射。
    種類: 定理（全単射）／ 強さ: 部品（単位・実部正）に単射と全射を足して見出しを一つの定理に ／
    仮定: m > 0 -/
theorem qD_bijOn (m : ℝ) (hm : 0 < m) : Set.BijOn (qD m) Set.univ upperHemisphere := by
  refine ⟨?_, ?_, ?_⟩
  · -- 像は開いた上半球に入る
    intro p _
    have hE := energy_pos m p hm
    have h2 := energy_sq m p
    show normSq (qD m p) = 1 ∧ 0 < (qD m p).re
    refine ⟨?_, ?_⟩
    · rw [normSq_def']
      show (m / energy m p) ^ 2 + (p 0 / energy m p) ^ 2 + (p 1 / energy m p) ^ 2
        + (p 2 / energy m p) ^ 2 = 1
      rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, ← h2]
      exact div_self (pow_ne_zero 2 hE.ne')
    · show 0 < m / energy m p
      exact div_pos hm hE
  · -- 単射
    intro p _ p' _ h
    have hE : energy m p = energy m p' := by
      rw [energy_eq m p hm, energy_eq m p' hm, h]
    rw [p_eq m p hm, p_eq m p' hm, h, hE]
  · -- 全射：逆写像 q ↦ m·(Im q)/Re q
    rintro q ⟨hq1, hq0⟩
    rw [normSq_def'] at hq1
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = m / q.re := ⟨_, rfl⟩
    have htpos : 0 < t := by rw [ht]; exact div_pos hm hq0
    have hm' : m = t * q.re := by rw [ht]; exact (div_mul_cancel₀ m hq0.ne').symm
    refine ⟨![t * q.imI, t * q.imJ, t * q.imK], Set.mem_univ _, ?_⟩
    have hE : energy m ![t * q.imI, t * q.imJ, t * q.imK] = t := by
      unfold energy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      rw [show m ^ 2 + (t * q.imI) ^ 2 + (t * q.imJ) ^ 2 + (t * q.imK) ^ 2 = t ^ 2 by
        rw [hm']; linear_combination t ^ 2 * hq1]
      exact Real.sqrt_sq htpos.le
    apply Quaternion.ext
    · show m / energy m ![t * q.imI, t * q.imJ, t * q.imK] = q.re
      rw [hE, hm']
      exact mul_div_cancel_left₀ _ htpos.ne'
    · show (![t * q.imI, t * q.imJ, t * q.imK] 0) / energy m ![t * q.imI, t * q.imJ, t * q.imK]
        = q.imI
      rw [hE]
      simp only [Matrix.cons_val_zero]
      exact mul_div_cancel_left₀ _ htpos.ne'
    · show (![t * q.imI, t * q.imJ, t * q.imK] 1) / energy m ![t * q.imI, t * q.imJ, t * q.imK]
        = q.imJ
      rw [hE]
      simp only [Matrix.cons_val_one, Matrix.head_cons]
      exact mul_div_cancel_left₀ _ htpos.ne'
    · show (![t * q.imI, t * q.imJ, t * q.imK] 2) / energy m ![t * q.imI, t * q.imJ, t * q.imK]
        = q.imK
      rw [hE]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact mul_div_cancel_left₀ _ htpos.ne'

end CFT.PartAssembly
