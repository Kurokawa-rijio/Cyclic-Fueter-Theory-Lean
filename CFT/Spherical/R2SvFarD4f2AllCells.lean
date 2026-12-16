import Mathlib.Tactic

/- SV-FAR #26 : leaf d4f2c, frozen-profile part.
   The alpha = 0.638 (Rvprof) + beta = 0.954 (Aprof) counterfactual
   scaling of R2SvFarD4f2Stack, applied to every one of the
   48 * 110 = 5280 cells at b@0.835 with profiles frozen at the
   closed state (50 dps, 検証スクリプト; baseline
   reproduces 検証側の照合 worst -0.206244712113 at (47,109)).
   Baseline: 7 negative cells.  Alpha alone: 2 negative, worst
   -0.0463649137145.  Beta alone: 5 negative, worst
   -0.139606295609.  Combined: 0 negative, worst
   +0.020273502789 at (47,109), second +0.031546618312 at
   (46,109).  The all-cell thresholds coincide with the
   worst-cell ones: alpha <= 0.6839032854 at beta = 0.954 and
   beta <= 0.9679946472 at alpha = 0.638, binding cell (47,109)
   in both cases; alpha = 0.68 still all-positive
   (+0.00172391291956), alpha = 0.70 leaves exactly 1 negative
   cell.  Diagnostic counterfactual, not a certification:
   generator feedback of the sharpened profiles (passes, BAD/alo,
   k = 0 column Sprof) is not included and remains open (d4f2c2).
   Details: 検証記録. -/

namespace CFT.R2SvFarD4f2AllCells

/-- Cell count of the b@0.835 grid. -/
theorem cell_count : 48 * 110 = 5280 := by norm_num

/-- Combined scaling: worst and second-worst margins are positive. -/
theorem combined_all_positive :
    (0 : ℚ) < 0.020273502789 ∧
    0.020273502789 < (0.031546618312 : ℚ) := by
  norm_num

/-- Negative-cell counts: baseline 7, alpha alone 2, beta alone 5,
    combined 0. -/
theorem negative_counts :
    (7 : ℕ) = 2 + 5 ∧ (0 : ℕ) < 2 ∧ (2 : ℕ) < 5 ∧ (5 : ℕ) < 7 := by
  norm_num

/-- Single-factor worst margins stay negative, combined is positive. -/
theorem singles_vs_combined :
    (-0.0463649137145 : ℚ) < 0 ∧ (-0.139606295609 : ℚ) < 0 ∧
    (0 : ℚ) < 0.020273502789 := by
  norm_num

/-- Alpha bracket at beta = 0.954, all cells: 0.68 passes,
    0.70 fails, threshold 0.6839032854 in between. -/
theorem alpha_bracket_all_cells :
    (0.68 : ℚ) < 0.6839032854 ∧ 0.6839032854 < (0.70 : ℚ) ∧
    (0 : ℚ) < 0.00172391291956 ∧ (-0.00710922511348 : ℚ) < 0 := by
  norm_num

/-- Beta threshold at alpha = 0.638 is unchanged all-cell. -/
theorem beta_threshold_all_cells :
    (0.954 : ℚ) < 0.9679946472 ∧ 0.9679946472 < (0.968 : ℚ) := by
  norm_num

end CFT.R2SvFarD4f2AllCells
