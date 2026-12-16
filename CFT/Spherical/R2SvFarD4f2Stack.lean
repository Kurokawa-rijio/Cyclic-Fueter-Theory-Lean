import Mathlib.Tactic

/- SV-FAR #25 : leaf d4f2 -- combined SV-margin gains
   at a = 0.835, worst cell (47,109), baseline margin
   -0.206244712113.  Counterfactual scalings (50 dps,
   検証スクリプト): alpha = Rvprof factor, beta = Aprof
   factor, gamma = omlo factor, delta = Wvlo factor.
   alpha = 0.638 alone (true-value ratio at a = 0.83) gives
   margin -0.04636491371; beta = 0.954 alone (4.6% Aprof slack
   at a = 0.83) gives -0.1396062956; combined they give
   +0.02027350279 > 0.  Thresholds: alpha <= 0.6839032854 at
   beta = 0.954; beta <= 0.9679946472 at alpha = 0.638;
   alpha <= 0.809561279 at beta = 0.954, gamma = delta = 1.02.
   Single-factor thresholds alpha <= 0.5330205158,
   gamma >= 1.135618929, delta >= 1.160881956 exceed the
   recorded reach estimates.  Diagnostic counterfactual at one
   cell, not a certification.  Details: 検証記録. -/

namespace CFT.R2SvFarD4f2Stack

/-- Combined alpha + beta counterfactual margin is positive. -/
theorem combined_margin_pos :
    (0 : ℚ) < 0.02027350279 ∧
    -0.206244712113 + 0.2265182149 = (0.020273502787 : ℚ) := by
  norm_num

/-- Each single factor at its recorded reach level falls short. -/
theorem singles_fall_short :
    (-0.04636491371 : ℚ) < 0 ∧ (-0.1396062956 : ℚ) < 0 ∧
    0.1598797984 < (0.206244712113 : ℚ) ∧
    0.0666384165 < (0.206244712113 : ℚ) := by
  norm_num

/-- Alpha threshold at beta = 0.954 lies between 0.638 and 0.70. -/
theorem alpha_threshold_bracket :
    (0.638 : ℚ) < 0.6839032854 ∧ 0.6839032854 < (0.70 : ℚ) ∧
    (-0.007109225113 : ℚ) < 0 := by
  norm_num

/-- Beta threshold at alpha = 0.638: a 3.21% Aprof cut suffices,
    less than the recorded 4.6% slack. -/
theorem beta_threshold :
    (0.954 : ℚ) < 0.9679946472 ∧ 0.9679946472 < (0.968 : ℚ) := by
  norm_num

/-- With gamma = delta = 1.02 the alpha threshold relaxes past 0.80. -/
theorem alpha_threshold_relaxed :
    (0.80 : ℚ) < 0.809561279 ∧ 0.6839032854 < (0.809561279 : ℚ) := by
  norm_num

/-- Sensitivities: omlo and Aprof dominate Rvprof per unit factor. -/
theorem sensitivity_order :
    (0.4416569017 : ℚ) < 1.335292427 ∧
    1.335292427 < (1.448661228 : ℚ) ∧
    1.448661228 < (1.520766416 : ℚ) := by
  norm_num

end CFT.R2SvFarD4f2Stack
