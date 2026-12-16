import Mathlib.Tactic

/- SV-FAR #28 : leaf d4f2c2b, first stage.
   Generator-coupled alpha+beta experiment at b@0.835: alpha = 0.638
   scales Rvprof inside Prof.row (before Ruvprof/N2/N3/upre/Aprof)
   and beta scales the finished Aprof list before assignment, so beta
   feeds back through the verification-side quantities in the
   rerun pass sequence (50 dps, 検証スクリプト;
   RvprofVal not scaled).
   alpha = 0.638, beta = 0.954 coupled: SV worst +0.0856039967201
   at (47,109), i.e. all cells positive with feedback included,
   +0.0653304939311 above the frozen-profile combined margin
   +0.020273502789 (d4f2c1).  beta = 0.968 coupled: +0.0462062681674;
   beta = 0.985 coupled: -0.000267465394666.  So the coupled beta
   threshold lies in (0.968, 0.985), interpolated about 0.9849,
   versus the frozen threshold 0.9679946472: with alpha = 0.638 the
   Aprof recovery needed is about 1.51%, not 3.20%, against a total
   Aprof looseness of 4.6% (a = 0.83).  PHI min improves to
   0.11467537 at beta = 0.954 (baseline 0.0835966).
   Diagnostic counterfactual (uniform-in-row scalings extrapolated
   from a = 0.83), not a certification.
   Details: 検証記録. -/

namespace CFT.R2SvFarD4f2CoupledAB

/-- Coupled alpha = 0.638 + beta = 0.954: SV worst margin positive,
    above the frozen combined margin. -/
theorem coupled_ab_positive :
    (0 : ℚ) < 0.020273502789 ∧
    (0.020273502789 : ℚ) < 0.0856039967201 := by
  norm_num

/-- Feedback gain over the frozen combined margin is about +0.0653,
    more than triple the frozen margin itself. -/
theorem feedback_gain_large :
    (0.0653 : ℚ) < 0.0856039967201 - 0.020273502789 ∧
    0.0856039967201 - 0.020273502789 < (0.0654 : ℚ) ∧
    3 * (0.020273502789 : ℚ) < 0.0856039967201 - 0.020273502789 := by
  norm_num

/-- Coupled beta bracket at alpha = 0.638: 0.968 still positive,
    0.985 (barely) negative. -/
theorem beta_coupled_bracket :
    (0 : ℚ) < 0.0462062681674 ∧
    (-0.000267465394666 : ℚ) < 0 ∧
    (0.9679946472 : ℚ) < 0.968 ∧ (0.968 : ℚ) < 0.985 := by
  norm_num

/-- Interpolated coupled beta threshold is about 0.9849, so the
    Aprof recovery needed is about 1.51%, under half the frozen
    requirement 3.20% and under a third of the 4.6% looseness. -/
theorem recovery_needed_small :
    (0.9848 : ℚ) < 0.968 + 0.017 * 0.0462062681674 /
      (0.0462062681674 + 0.000267465394666) ∧
    0.968 + 0.017 * 0.0462062681674 /
      (0.0462062681674 + 0.000267465394666) < (0.985 : ℚ) ∧
    2 * (1 - (0.9849 : ℚ)) < 1 - 0.9679946472 ∧
    3 * (1 - (0.9849 : ℚ)) < (0.046 : ℚ) := by
  norm_num

/-- PHI margin improves under the coupled scalings. -/
theorem phi_improves_coupled :
    (0.0835966 : ℚ) < 0.094406806 ∧
    (0.094406806 : ℚ) < 0.10539601 ∧
    (0.10539601 : ℚ) < 0.11467537 := by
  norm_num

/-- Coupled margin at beta = 0.954 exceeds the alpha-alone coupled
    deficit by a wide margin: the beta feedback, unlike the alpha
    feedback of #27, is a first-order effect. -/
theorem beta_feedback_first_order :
    (-0.0403673145203 : ℚ) < 0 ∧
    (0.12 : ℚ) < 0.0856039967201 - (-0.0403673145203) ∧
    20 * (0.0059976 : ℚ) < 0.0856039967201 - (-0.0403673145203) := by
  norm_num

end CFT.R2SvFarD4f2CoupledAB
