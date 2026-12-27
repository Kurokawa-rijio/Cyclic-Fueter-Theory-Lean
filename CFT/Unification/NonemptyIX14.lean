import CFT.Foundations.HypothesisType
import CFT.Quantum.LongNeckHeadline

/-!
# IX.14 の定理の仮定をみたす例

円周の取り直しの例には、円でないものを使う：θ = u + sin(u)/2（周期 2π、θ′ = 1 + cos(u)/2）。
-/

namespace CFT.NonemptyIX14

open Real CFT.SchwDisk CFT.NeckBH

theorem pos (t : ℝ) : 0 < 1 + cos t / 2 := by linarith [Real.neg_one_le_cos t]

theorem dθ (t : ℝ) : HasDerivAt (fun u => u + sin u / 2) (rexp (Real.log (1 + cos t / 2))) t := by
  rw [Real.exp_log (pos t)]
  exact (hasDerivAt_id t).add ((Real.hasDerivAt_sin t).div_const 2)

theorem wθ (u : ℝ) : (u + 2 * π) + sin (u + 2 * π) / 2 = (u + sin u / 2) + 2 * π := by
  rw [Real.sin_add_two_pi]
  ring

theorem dσ (t : ℝ) : HasDerivAt (fun u => Real.log (1 + cos u / 2)) (-sin t / 2 / (1 + cos t / 2)) t :=
  (((Real.hasDerivAt_cos t).div_const 2).const_add 1).log (pos t).ne'

theorem dσ1 (t : ℝ) : HasDerivAt (fun u => -sin u / 2 / (1 + cos u / 2))
    ((-cos t / 2 * (1 + cos t / 2) - -sin t / 2 * (-sin t / 2)) / (1 + cos t / 2) ^ 2) t :=
  ((Real.hasDerivAt_sin t).neg.div_const 2).div (((Real.hasDerivAt_cos t).div_const 2).const_add 1) (pos t).ne'

theorem cσ2 : Continuous fun t => (-cos t / 2 * (1 + cos t / 2) - -sin t / 2 * (-sin t / 2)) / (1 + cos t / 2) ^ 2 := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => pow_ne_zero 2 (pos t).ne'

theorem exHeadline : hyp% CFT.LongNeck.ix14_headline := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, 1, one_pos, one_pos, 1, 1, 1, trivial⟩
  · exact ⟨1, 1, one_pos, one_pos, 2 * π, 1, _, _, _, _, two_pi_pos, dσ, dσ1, cσ2, dθ, wθ, trivial⟩
  · exact ⟨1, 1, one_pos, one_pos, 1, 1, one_pos, fun _ => 1, trivial⟩
  · exact ⟨1, 1, one_pos, one_pos, trivial⟩
  · exact ⟨1, 1, one_pos, one_pos, 1, one_pos, trivial⟩
  · refine ⟨1, 1, one_pos, one_pos, 1, _, one_pos, ?_, rfl, trivial⟩
    linarith [Real.two_le_pi]
  · exact ⟨1, 1, one_pos, one_pos, 1, 1, 1, one_pos, one_pos, trivial⟩

theorem exEmbed : hyp% CFT.NeckBH.neck_embed :=
  ⟨fun s => s, fun s => 2 * s, 1, 2, 1, hasDerivAt_id 1, ((hasDerivAt_id (1 : ℝ)).const_mul 2).congr_deriv (mul_one 2), trivial⟩

/-- 右の外側の点 -/
theorem onH : OnH 0 (5 / 4) (3 / 4) := by
  unfold OnH
  norm_num

theorem exCover : hyp% CFT.NeckBH.neck_cover := ⟨0, 5 / 4, 3 / 4, onH, by norm_num, by norm_num, trivial⟩

theorem exRegions : hyp% CFT.NeckBH.regions := ⟨0, 5 / 4, 3 / 4, onH, by norm_num, trivial⟩

theorem exMeets : hyp% CFT.NeckBH.neck_meets_all := trivial

theorem exRN : hyp% CFT.NeckBH.rn_neck_limit := ⟨1, one_pos, 2, 1, by norm_num, trivial⟩

end CFT.NonemptyIX14
