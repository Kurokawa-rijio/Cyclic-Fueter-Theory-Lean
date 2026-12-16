import Mathlib.Tactic

/- Leaf d4f2c2b2c: corner-band simultaneous restriction.
   Generator-coupled experiment at b@0.835 (NU = 110 columns,
   NV = 48 rows, binding cell (47,109)): alpha = 0.638 scales
   Rvprof, beta = 0.954 scales Aprof.  Baseline margin
   -0.206244712113, both factors uniform +0.0856039967201.
   Both factors only on the corner band j >= 40, k >= 100
   (8 rows by 10 columns): +0.0134445841984, still all cells
   positive, retaining over 75% of the joint gain on 80 of
   5280 cells.  Inside the corner, alpha alone gives
   -0.0440500868052 and beta alone -0.138964387066, so neither
   factor alone closes the margin even in the corner; their
   separate gains exceed the corner joint gain by under 0.01.
   Both factors everywhere except the corner give
   -0.140750348116, under 23% of the joint gain: the corner
   band is where the recovery lives.  PHI min stays above the
   baseline 0.0835966 in every variant.  Diagnostic
   counterfactual (step-profile scalings extrapolated from
   a = 0.83), not a certification. -/

namespace CFT.R2SvFarD4f2Corner

/-- Recovery restricted to the corner band (top 8 rows, right
    10 columns) still gives a positive worst SV margin,
    retaining over 75% of the joint gain on 80 of 5280 cells. -/
theorem corner_positive :
    (0 : ℚ) < 0.0134445841984 ∧
    (75 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) <
      0.0134445841984 - (-0.206244712113) ∧
    (80 : ℚ) / 5280 = 1 / 66 := by
  norm_num

/-- The corner margin is below both one-dimensional band
    margins (top 8 rows only, right 10 columns only), which are
    in turn below the uniform margin: simultaneous restriction
    costs margin but stays positive. -/
theorem corner_below_bands :
    (0.0134445841984 : ℚ) < 0.0298429028163 ∧
    (0.0134445841984 : ℚ) < 0.0328311998468 ∧
    (0.0328311998468 : ℚ) < 0.0856039967201 := by
  norm_num

/-- Inside the corner, neither alpha alone nor beta alone
    closes the margin; alpha alone comes closer. -/
theorem corner_neither_alone :
    (-0.206244712113 : ℚ) < -0.138964387066 ∧
    (-0.138964387066 : ℚ) < -0.0440500868052 ∧
    (-0.0440500868052 : ℚ) < 0 ∧
    (0 : ℚ) < 0.0134445841984 := by
  norm_num

/-- Near-additivity inside the corner: the sum of the separate
    corner gains exceeds the corner joint gain, but by less
    than 0.01. -/
theorem corner_near_additive :
    (0.0134445841984 - (-0.206244712113 : ℚ)) <
      (-0.0440500868052 - (-0.206244712113)) +
        (-0.138964387066 - (-0.206244712113)) ∧
    (-0.0440500868052 - (-0.206244712113 : ℚ)) +
        (-0.138964387066 - (-0.206244712113)) -
        (0.0134445841984 - (-0.206244712113)) < 1 / 100 := by
  norm_num

/-- Recovery everywhere except the corner stays far from
    positive, contributing under 23% of the joint gain despite
    covering 5200 of 5280 cells; corner plus complement gains
    fall short of the uniform joint gain by under 0.007. -/
theorem complement_negative :
    (-0.140750348116 : ℚ) < 0 ∧
    -0.140750348116 - (-0.206244712113 : ℚ) <
      (23 : ℚ) / 100 * (0.0856039967201 - (-0.206244712113)) ∧
    (0.0856039967201 - (-0.206244712113 : ℚ)) -
        ((0.0134445841984 - (-0.206244712113)) +
          (-0.140750348116 - (-0.206244712113))) < 7 / 1000 ∧
    (5200 : ℚ) / 5280 = 65 / 66 := by
  norm_num

/-- PHI min stays above baseline in every variant, and the
    corner-alpha variant is the tightest of the four. -/
theorem phi_above_baseline :
    (0.0835966 : ℚ) < 0.084321976 ∧
    (0.084321976 : ℚ) < 0.087115669 ∧
    (0.087115669 : ℚ) < 0.087838497 ∧
    (0.087838497 : ℚ) < 0.11048955 := by
  norm_num

end CFT.R2SvFarD4f2Corner
