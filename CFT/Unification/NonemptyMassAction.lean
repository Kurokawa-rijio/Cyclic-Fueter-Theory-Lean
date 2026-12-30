/-
  `MassAction`・`MassActionSolve` の仮定をみたす例。
  * `crosses_horizon`：`Dom` の例。r は 2 から 4 へ動き、m = 3/2、q₂ = 0 なので、途中の r = 3 で F_m = 0 になる。
  * `flat_example`：`classical_iff` の例。Λ = 1、r = 2 + 2x、W = 1、P_Λ = √3 r、P_r = √3 は、m = 0 で拘束をみたす。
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

/-- Λ = 1、r = 2 + 2x、W = 1、P_Λ = √3 r、P_r = √3（定義） -/
noncomputable def fz : Fld := fun k x => ![1, 2 + 2 * x, 1, √3 * (2 + 2 * x), √3, 0] k

theorem fz_deriv : deriv (fz 1) = fun _ => 2 := hz_deriv

theorem flat_example (l : ℝ) : ∀ x ∈ Ioo (0 : ℝ) 1, Hd l fz x = 0 ∧ Kd fz x = 0 := by
  have s3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have q3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sm : ∀ k, C3 (fz k) := fun k => by
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · exact contDiff_const
    · exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))
    · exact contDiff_const
    · exact contDiff_const
  have v0 : ∀ x, fz 0 x = 1 := fun _ => rfl
  have v1 : ∀ x, fz 1 x = 2 + 2 * x := fun _ => rfl
  have v3 : ∀ x, fz 3 x = √3 * (2 + 2 * x) := fun _ => rfl
  have v4 : ∀ x, fz 4 x = √3 := fun _ => rfl
  have d0 : ∀ x, deriv (fz 0) x = 0 := fun x => by
    have : fz 0 = fun _ => (1 : ℝ) := rfl
    rw [this]; simp
  have d1 : ∀ x, deriv (fz 1) x = 2 := fun x => by rw [fz_deriv]
  have d2 : ∀ x, deriv (deriv (fz 1)) x = 0 := fun x => by rw [fz_deriv]; simp
  refine (classical_iff (l := l) (W := 1) sm rfl rfl fun x hx => ?_).2 ⟨0, fun x hx => ?_⟩
  · have := hx.1
    rw [v0, v1, v3, d1]
    exact ⟨one_pos, by linarith, by positivity, by positivity⟩
  · have r0 : 0 < 2 + 2 * x := by linarith [hx.1]
    have e : Pj 0 (l ^ 2 * (1 - 1 ^ 2) ^ 2) (fz 0 x) (fz 1 x) (deriv (fz 1) x) = (√3 * (2 + 2 * x)) ^ 2 := by
      rw [v0, v1, d1, mul_pow, q3]
      unfold Pj kj
      ring
    have ew : wF 0 (l ^ 2 * (1 - 1 ^ 2) ^ 2) fz x = √3 * (2 + 2 * x) := by
      unfold wF
      rw [e, Real.sqrt_sq (by positivity)]
    refine ⟨by rw [e]; positivity, ?_, ?_⟩
    · unfold CFT.MassAct.gL; rw [ew, v0, v3, div_one]
    · unfold CFT.MassAct.gR
      rw [ew, v0, v1, v4, d0, d1, d2]
      have a := s3.ne'
      have b := r0.ne'
      rw [eq_div_iff (mul_ne_zero a b)]
      linear_combination (2 + 2 * x) * q3

end CFT.MassActExamples
