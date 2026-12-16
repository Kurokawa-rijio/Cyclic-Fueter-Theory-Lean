import Mathlib.Tactic

/- Leaf d4f2c2b2b: row localization and alpha/beta separation.
   Generator-coupled experiment at b@0.835 (NU = 110 columns,
   NV = 48 rows, binding cell (47,109)): alpha = 0.638 scales
   Rvprof, beta = 0.954 scales Aprof.  Baseline margin
   -0.206244712113, both factors uniform +0.0856039967201.
   Alpha alone: -0.0403673145203.  Beta alone: -0.0778681295872.
   Neither factor alone closes the margin; the sum of the two
   separate gains exceeds the joint gain only slightly
   (near-additive, overlap about 0.0024).  Both factors only on
   the top 8 rows (j >= 40 of 48): +0.0298429028163, still all
   cells positive, retaining over 80% of the joint gain.
   Both factors only on the bottom 40 rows: -0.14761248585,
   far from positive.  PHI min stays above the baseline
   0.0835966 in every variant.  Diagnostic counterfactual
   (step-profile scalings extrapolated from a = 0.83), not a
   certification. -/

namespace CFT.R2SvFarD4f2RowSep

/-- Neither alpha alone nor beta alone closes the margin;
    alpha alone comes closer. -/
theorem neither_alone_positive :
    (-0.206244712113 : ℚ) < -0.0778681295872 ∧
    (-0.0778681295872 : ℚ) < -0.0403673145203 ∧
    (-0.0403673145203 : ℚ) < 0 := by
  norm_num

/-- Near-additivity: the sum of the separate gains exceeds the
    joint gain, but by less than 0.003 (overlap under 1% of
    the joint gain). -/
theorem near_additive :
    (0.0856039967201 - (-0.206244712113 : ℚ)) <
      (-0.0403673145203 - (-0.206244712113)) +
        (-0.0778681295872 - (-0.206244712113)) ∧
    (-0.0403673145203 - (-0.206244712113 : ℚ)) +
        (-0.0778681295872 - (-0.206244712113)) -
        (0.0856039967201 - (-0.206244712113)) < 3 / 1000 := by
  norm_num

/-- Recovery restricted to the top 8 of 48 rows still gives a
    positive worst SV margin, retaining over 80% of the joint
    gain. -/
theorem top8_positive :
    (0 : ℚ) < 0.0298429028163 ∧
    (80 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) <
      0.0298429028163 - (-0.206244712113) ∧
    (8 : ℚ) / 48 = 1 / 6 := by
  norm_num

/-- Recovery restricted to the bottom 40 rows stays negative
    and contributes under 21% of the joint gain, despite
    covering 40 of 48 rows. -/
theorem bottom40_negative :
    (-0.14761248585 : ℚ) < 0 ∧
    -0.14761248585 - (-0.206244712113 : ℚ) <
      (21 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) ∧
    (40 : ℚ) / 48 = 5 / 6 := by
  norm_num

/-- PHI min stays above baseline in every variant, and the
    alpha-only variant is the tightest of the four. -/
theorem phi_above_baseline :
    (0.0835966 : ℚ) < 0.085002448 ∧
    (0.085002448 : ℚ) < 0.087841067 ∧
    (0.087841067 : ℚ) < 0.11060478 ∧
    (0.11060478 : ℚ) < 0.11325757 := by
  norm_num

end CFT.R2SvFarD4f2RowSep
