import Mathlib.Tactic

/- SV-FAR #23 : leaf d4f1a1 -- T1/T2 decomposition of
   int_prof on the c route at a = 0.835.  Replicating the v15_dump
   prof construction (JOINT = T2R2 = 0 for c) at the closing state
   from const15_c.json with Rvmax_used = 0.1508 (generator log it7),
   interval arithmetic at 50 dps (検証スクリプト)
   reproduces int_prof = 0.3370915287 (recorded 0.3370934719) as
   intT1 = 0.07402173941 (22.0%, capP term) plus
   intT2 = 0.2630697893 (78.0%, r-profile term, argmax v-cell
   j = 11 of 12 for k <= 21).  Target int_prof <= 0.238553929182
   (#22): the excess is 0.0985375995, and T2 alone already exceeds
   the target by 0.02451586008, so no T1-only sharpening can work;
   with T1 fixed T2 must fall by 37.46%.  Grid refinement of the
   same formulas (24x12 -> 192x96) gives 0.2945785373, still above
   target, with extrapolated limit near 0.289: refinement alone is
   also insufficient.  Single-factor counterfactuals (other factors
   fixed): Rvmax_used 0.1508 -> 0.129 gains 0.022940224,
   whi = sin cap only gains 0.021179727, right-endpoint sech^2/cos^6
   gains 0.028915003 (an upper bound on endpoint slack).  The
   remaining structural slack sits in T2's coefficient
   cos^6 sech^2 / rlow^4.  Details: 検証記録. -/

namespace CFT.R2SvFarIntProfDecomp

/-- Decomposition sums to the recorded int_prof (replication). -/
theorem decomp_sum :
    (0.33709 : ℚ) < 0.07402173941 + 0.2630697893 ∧
    0.07402173941 + 0.2630697893 < (0.33710 : ℚ) := by
  norm_num

/-- T2 carries more than 3/4 of int_prof. -/
theorem t2_share_gt_three_quarters :
    (3 : ℚ) / 4 * (0.07402173941 + 0.2630697893) < 0.2630697893 := by
  norm_num

/-- T2 alone exceeds the target: T1-only sharpening is impossible. -/
theorem t2_alone_exceeds_target :
    (0.238553929182 : ℚ) < 0.2630697893 ∧
    0.2630697893 - 0.238553929182 < (0.0246 : ℚ) := by
  norm_num

/-- With T1 fixed, T2 must fall by more than 37%. -/
theorem t2_cut_needed_gt_37pct :
    (0.37 : ℚ) * 0.2630697893
      < 0.07402173941 + 0.2630697893 - 0.238553929182 := by
  norm_num

/-- Grid refinement to 192x96 still exceeds the target. -/
theorem grid192_still_exceeds :
    (0.238553929182 : ℚ) < 0.2945785373 ∧
    0.2945785373 < (0.3370915287 : ℚ) := by
  norm_num

/-- Each single-factor counterfactual gain is under a third of
    the excess 0.0985375995. -/
theorem single_factor_gains_small :
    (0.022940224 : ℚ) < 0.0985375995 / 3 ∧
    (0.021179727 : ℚ) < 0.0985375995 / 3 ∧
    (0.028915003 : ℚ) < 0.0985375995 / 3 := by
  norm_num

end CFT.R2SvFarIntProfDecomp
