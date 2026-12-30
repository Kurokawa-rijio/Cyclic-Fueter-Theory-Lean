/-
  `FreeFieldForm` の仮定をみたす例（首と帽子）と、`HomogeneousWave` の値の計算。
-/
import CFT.Quantum.HomogeneousWave

namespace CFT.FreeFieldExamples -- 再

open CFT.Canon CFT.FreeField CFT.HomWave

/-- 首 Λ = 1、r = ℓ、W = 0 は仮定をみたし、U = 0 -/
theorem neck_free {l : ℝ} (hl : 0 < l) :
    (∀ k, C3 (neckZ l k)) ∧ 0 < neckZ l 0 0 ∧ 0 < neckZ l 1 0 ∧ Upot l (Real.log 1 + Real.log l / 2) (l ^ 2 / 2) 0 = 0 := by
  refine ⟨fun k => contDiff_const, by simp [neckZ], by simpa [neckZ] using hl, ?_⟩
  rw [Upot_eq l 0 one_pos hl]
  have := hl.ne'
  field_simp
  norm_num
  ring

/-- W = 1 のとき、Λ を固定して r = 0 とした値は 1 -/
theorem at_zero (l h m L : ℝ) : bB (L ^ 2 * ((0 : ℝ) ^ 2 - 2 * m * 0 + l ^ 2 * (1 - 1 ^ 2) ^ 2) / (4 * h ^ 2)) = 1 := by
  simp [bB_zero]

/-- 帽子の切り口 Λ = ℓ、r = ℓ sin x、W = cos x（0 < x < π）は仮定をみたす -/
theorem cap_free {l x : ℝ} (hl : 0 < l) (h0 : 0 < x) (h1 : x < Real.pi) :
    (∀ k, C3 (capZ l k)) ∧ 0 < capZ l 0 x ∧ 0 < capZ l 1 x := by
  refine ⟨fun k => ?_, by simpa [capZ] using hl, ?_⟩
  · fin_cases k
    · exact contDiff_const
    · exact contDiff_const.mul Real.contDiff_sin
    · exact Real.contDiff_cos
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  · simpa [capZ] using mul_pos hl (Real.sin_pos_of_pos_of_lt_pi h0 h1)

end CFT.FreeFieldExamples
