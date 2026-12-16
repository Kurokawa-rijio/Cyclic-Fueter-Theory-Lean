import Mathlib.Tactic

/- Leaf d4f2c2b2: localization of the alpha/beta recovery.
   Generator-coupled experiment at b@0.835 (NU = 110 columns,
   binding cell (47,109)): alpha = 0.638 scales Rvprof and
   beta = 0.954 scales Aprof only on a column band, factor 1
   outside.  Uniform on all columns: SV worst +0.0856039967201.
   Only k >= 80 (30 columns): +0.0560609933122, all cells
   positive.  Only k >= 100 (10 columns): +0.0328311998468,
   still all cells positive.  Only k < 80 (80 columns):
   -0.169010904153, far from positive.  Against the baseline
   margin -0.206244712113 the gains are +0.2918487088 uniform,
   +0.2623057054 for k >= 80 (89.9% of the gain from 30 of 110
   columns), +0.2390759120 for k >= 100 (81.9% from 10 columns),
   and only +0.0372338080 for k < 80.  PHI min stays above the
   baseline 0.0835966 in all bands (0.088390339 for k >= 100).
   Diagnostic counterfactual (step-profile scalings extrapolated
   from a = 0.83), not a certification. -/

namespace CFT.R2SvFarD4f2Local

/-- Recovery restricted to k >= 100 (10 of 110 columns) still
    gives a positive worst SV margin. -/
theorem near100_positive :
    (0 : ℚ) < 0.0328311998468 ∧
    (0.0328311998468 : ℚ) < 0.0560609933122 ∧
    (0.0560609933122 : ℚ) < 0.0856039967201 := by
  norm_num

/-- Recovery restricted to k < 80 (80 columns) stays negative:
    the far band alone cannot close the margin. -/
theorem far80_negative :
    (-0.206244712113 : ℚ) < -0.169010904153 ∧
    (-0.169010904153 : ℚ) < 0 := by
  norm_num

/-- Gain retention: k >= 80 keeps over 89% and k >= 100 over
    81% of the uniform gain over the baseline margin. -/
theorem gain_retention :
    (89 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) <
      0.0560609933122 - (-0.206244712113) ∧
    (81 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) <
      0.0328311998468 - (-0.206244712113) := by
  norm_num

/-- The far band k < 80 contributes under 13% of the uniform
    gain, despite covering 80 of 110 columns. -/
theorem far_gain_small :
    -0.169010904153 - (-0.206244712113 : ℚ) <
      (13 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) ∧
    (80 : ℚ) / 110 > 2 / 3 := by
  norm_num

/-- Column counts: the sufficient band k >= 100 is under a
    tenth of the columns; k >= 80 under three tenths. -/
theorem band_column_fractions :
    (10 : ℚ) / 110 < 1 / 10 ∧ (30 : ℚ) / 110 < 3 / 10 := by
  norm_num

/-- PHI min stays above baseline in every localized band. -/
theorem phi_above_baseline :
    (0.0835966 : ℚ) < 0.088390339 ∧
    (0.088390339 : ℚ) < 0.095697721 ∧
    (0.095697721 : ℚ) < 0.10343887 := by
  norm_num

end CFT.R2SvFarD4f2Local
