/-
  `FreeFieldForm` と `HomogeneousWave` の定理の仮定をみたす例（仮定が空でないことの確認）。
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

/-- r = 0 での値は有限で、W² = 1 なら 1 -/
theorem at_zero (l h m L : ℝ) : bB (L ^ 2 * ((0 : ℝ) ^ 2 - 2 * m * 0 + l ^ 2 * (1 - 1 ^ 2) ^ 2) / (4 * h ^ 2)) = 1 := by
  simp [bB_zero]

end CFT.FreeFieldExamples
