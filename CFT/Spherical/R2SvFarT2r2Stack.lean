import Mathlib.Tactic

/- SV-FAR #24 : leaf d4f1a1c -- T2R2 and the stack of
   known mods on the c route at a = 0.835.  Counterfactuals at the
   closing state (const15_c.json), interval arithmetic at 50 dps
   (検証スクリプト): base int_prof = 0.337091528679,
   target 0.238553929182, excess 0.0985375995.  T2R2 (the r^2
   lower bound r2low = max(rlow^2, s_lo) with lb2/lb3, off for c
   in v15_dump) gains only 0.0025468053 (2.6% of the excess);
   s_lo alone dominates lb2/lb3.  Stacking T2R2 + Rvmax_used
   0.1508 -> 0.129 + grid refinement gives 0.278106763243 at
   96x48 and 0.272527241262 at 192x96, still 0.03397331208 above
   target: a further 12.47% cut of the stacked value is needed.
   The wlo-aware w2 bound gains nothing since
   sin(a/sqrt 2) = 0.556721733574 < 1/sqrt 3 = 0.57735026919.
   Details: 検証記録. -/

namespace CFT.R2SvFarT2r2Stack

/-- T2R2 gain is under 3% of the excess. -/
theorem t2r2_gain_small :
    (0.0025468053 : ℚ) < 0.03 * 0.0985375995 ∧
    0.337091528679 - 0.0025468053 = (0.334544723379 : ℚ) := by
  norm_num

/-- s_lo dominates: lb2 and lb3 gains are each under a tenth of
    the s_lo gain. -/
theorem slo_dominates :
    (0.000013809709 : ℚ) < 0.0025468053 / 10 ∧
    (0.00023182975 : ℚ) < 0.0025468053 / 10 := by
  norm_num

/-- Stacked known mods at 192x96 still exceed the target. -/
theorem stack192_still_exceeds :
    (0.238553929182 : ℚ) < 0.272527241262 ∧
    0.272527241262 - 0.238553929182 = (0.03397331208 : ℚ) := by
  norm_num

/-- Stack gain is under two thirds of the excess. -/
theorem stack_gain_under_two_thirds :
    (0.064564287417 : ℚ) < 2 / 3 * 0.0985375995 := by
  norm_num

/-- A further cut of more than 12% of the stacked value is needed. -/
theorem further_cut_gt_12pct :
    (0.12 : ℚ) * 0.272527241262 < 0.03397331208 := by
  norm_num

/-- Recorded values: sin(a/sqrt 2) < 1/sqrt 3, so the w2 cap 4/27
    cannot be sharpened from the lower W bound. -/
theorem wlo_below_peak :
    (0.556721733574 : ℚ) < 0.57735026919 := by
  norm_num

end CFT.R2SvFarT2r2Stack
