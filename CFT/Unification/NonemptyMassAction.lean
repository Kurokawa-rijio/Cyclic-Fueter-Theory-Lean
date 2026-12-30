/-
  `MassAction`・`MassActionSolve` の仮定をみたす例。r は 2 から 4 へ動き、m = 3/2、q₂ = 0 なので、
  途中の r = 3 で F_m = 0 になる（この場では w > 0 のまま通る）。
-/
import CFT.Quantum.MassActionSolve

namespace CFT.MassActExamples

open Set CFT.Canon CFT.MassAct

/-- Λ = 1、r = 2 + 2x（定義） -/
def hz : Fld := fun k x => ![1, 2 + 2 * x, 0, 0, 0, 0] k

theorem hz_deriv : deriv (hz 1) = fun _ => 2 := by
  funext x
  have : HasDerivAt (hz 1) 2 x := by
    have := ((hasDerivAt_id x).const_mul 2).const_add 2
    simpa [hz] using this
  exact this.deriv

theorem hz_dom : Dom (3 / 2) 0 0 1 hz := by
  have p : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Pj (3 / 2) 0 (hz 0 x) (hz 1 x) (deriv (hz 1) x) := fun x hx => by
    rw [hz_deriv]
    show 0 < ((2 + 2 * x) * 2) ^ 2 - 1 ^ 2 * ((2 + 2 * x) ^ 2 - 2 * (3 / 2) * (2 + 2 * x) + 0)
    nlinarith [hx.1]
  refine ⟨fun k => ?_, fun x _ => by simp [hz], fun x hx => ?_, p, fun x hx => ?_⟩
  · fin_cases k
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    all_goals exact contDiff_const
  · show 0 < 2 + 2 * x
    linarith [hx.1]
  · have w := Real.sqrt_pos.mpr (p x hx)
    have y : 0 ≤ hz 1 x * deriv (hz 1) x := by
      rw [hz_deriv]
      show 0 ≤ (2 + 2 * x) * 2
      linarith [hx.1]
    exact add_pos_of_nonneg_of_pos y w

/-- 定義域の場が、F_m = 0 の点（k = 0、r = 3）を通る例 -/
theorem crosses_horizon : Dom (3 / 2) 0 0 1 hz ∧ hz 1 (1 / 2) = 3 ∧ kj (3 / 2) 0 (hz 1 (1 / 2)) = 0 := by
  refine ⟨hz_dom, ?_, ?_⟩
  · show (2 : ℝ) + 2 * (1 / 2) = 3; norm_num
  · show (2 + 2 * (1 / 2 : ℝ)) ^ 2 - 2 * (3 / 2) * (2 + 2 * (1 / 2)) + 0 = 0; norm_num

end CFT.MassActExamples
