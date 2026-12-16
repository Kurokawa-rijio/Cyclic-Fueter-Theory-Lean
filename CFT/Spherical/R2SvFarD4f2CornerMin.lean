import Mathlib.Tactic

/- Leaf d4f2c2b2d: corner-band minimization.
   Generator-coupled experiment at b@0.835 (NU = 110 columns,
   NV = 48 rows): alpha = 0.638 scales Rvprof, beta = 0.954
   scales Aprof, both only on the corner j >= J0, k >= K0.
   Baseline margin -0.206244712113, both factors uniform
   +0.0856039967201, corner (40,100) on 80 cells
   +0.0134445841984.  Shrinking rows is cheap: (42,100) on
   60 cells keeps +0.0132192594777, losing under 0.0003.
   Shrinking columns is expensive: (40,102) on 64 cells is
   already -0.00127848116495, so the ten rightmost columns
   are near-essential.  At (44,100) the binding cell moves
   to (43,109), just below the corner, at -0.00903647085293.
   Once columns are cut, further row cuts barely matter:
   (40,105) and (44,105) differ by under 0.0003.  PHI min
   stays above the baseline 0.0835966 in every variant.
   Diagnostic counterfactual (step-profile scalings
   extrapolated from a = 0.83), not a certification. -/

namespace CFT.R2SvFarD4f2CornerMin

/-- The corner shrinks from 80 to 60 cells (top 6 rows, right
    10 columns) and stays positive, losing less than 0.0003
    of margin; 60 of 5280 cells is 1/88. -/
theorem corner_sixty_cells_positive :
    (0 : ℚ) < 0.0132192594777 ∧
    0.0134445841984 - (0.0132192594777 : ℚ) < 3 / 10000 ∧
    (60 : ℚ) / 5280 = 1 / 88 := by
  norm_num

/-- Cutting columns instead kills the margin already at
    64 cells: (40,102) is negative, and (40,105) is worse. -/
theorem column_cut_kills :
    (-0.0244982726374 : ℚ) < -0.00127848116495 ∧
    (-0.00127848116495 : ℚ) < 0 ∧
    (64 : ℚ) / 5280 = 4 / 330 := by
  norm_num

/-- Row threshold between J0 = 42 and J0 = 44: (44,100) on
    40 cells is negative while (42,100) is positive, with a
    gap over 0.02 across the two removed rows. -/
theorem row_threshold :
    (-0.00903647085293 : ℚ) < 0 ∧
    (0 : ℚ) < 0.0132192594777 ∧
    0.0132192594777 - (-0.00903647085293 : ℚ) > 2 / 100 := by
  norm_num

/-- Rows are cheap, columns are expensive: removing two rows
    costs under 0.0003, removing two columns costs over
    0.014, more than forty times as much. -/
theorem rows_cheap_columns_expensive :
    40 * (0.0134445841984 - (0.0132192594777 : ℚ)) <
      0.0134445841984 - (-0.00127848116495) := by
  norm_num

/-- Once columns are cut to five, cutting rows from eight to
    four changes the margin by under 0.0003: the losses are
    not additive, the column deficit dominates. -/
theorem column_deficit_dominates :
    (-0.0247397367381 : ℚ) < -0.0244982726374 ∧
    -0.0244982726374 - (-0.0247397367381 : ℚ) < 3 / 10000 := by
  norm_num

/-- PHI min stays above baseline in every shrunken variant,
    ordered by how much of the corner remains. -/
theorem phi_above_baseline :
    (0.0835966 : ℚ) < 0.08593993 ∧
    (0.08593993 : ℚ) < 0.085940234 ∧
    (0.085940234 : ℚ) < 0.087108733 ∧
    (0.087108733 : ℚ) < 0.087837369 ∧
    (0.087837369 : ℚ) < 0.087837805 := by
  norm_num

end CFT.R2SvFarD4f2CornerMin
