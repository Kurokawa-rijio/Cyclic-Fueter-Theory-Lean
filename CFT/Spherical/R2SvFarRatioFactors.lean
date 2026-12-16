import Mathlib.Tactic

/- SV-FAR #21 : factor decomposition of the a = 0.835
   c-route ratio (leaf d4f1).  Interval certification (50 dps,
   tug_interval19, pass4; 検証スクリプト reproduces
   c ratio max 1.15297526545 and b ratio max 0.830878996062).

   At the worst cell (47,109), ratio = 6*b12hi*q/(rlo*b36lo) with
   b36lo = omlo*gaplo - sub, sub = 2*rhi^2*Rumax*Rvprof.
   The b36lo factor carries 83.5% of the log gap between the c and
   b ratios, and inside b36lo the subtraction term sub (c/b =
   1.296271, driven by Rumax c/b = 1.260422 since Rvprof c/b is
   only 1.028442) is the single dominant cause: replacing sub by
   its b value alone brings the ratio to 0.8956021226 <= 1, while
   replacing any other single factor (b12hi, q, rlo, omlo, gaplo,
   or Rvprof in both places) by its b value leaves the ratio
   above 1.08.  A sub cut of more than 12.1665% (equivalently
   Rumax <= 1.11736 acting alone, other factors fixed) is needed
   at the worst cell.  Details: 検証記録. -/

namespace CFT.R2SvFarRatioFactors

/-- Worst-cell factor values reproduce the c ratio 1.152975265. -/
theorem ratio_factorisation_0835 :
    (1.1529 : ℚ) < 6 * 0.1285408086 * 0.01836518851
        / (0.6345848426 * 0.01935877995) ∧
    6 * 0.1285408086 * 0.01836518851
        / (0.6345848426 * 0.01935877995) < (1.1530 : ℚ) := by
  norm_num

/-- b36lo decomposition at the worst cell: omlo*gaplo - sub. -/
theorem b36lo_decomposition_0835 :
    (0.01935 : ℚ) < 0.2153195445 * 0.2029516742 - 0.0243406821 ∧
    0.2153195445 * 0.2029516742 - 0.0243406821 < (0.01936 : ℚ) := by
  norm_num

/-- Counterfactual: sub at its b value alone brings the ratio
    below 0.9, hence below 1 (other factors fixed). -/
theorem sub_to_b_ratio_lt_09 :
    6 * 0.1285408086 * 0.01836518851
      / (0.6345848426 * (0.2153195445 * 0.2029516742 - 0.01877746389))
      < (0.9 : ℚ) := by
  norm_num

/-- Counterfactuals: q, b12hi, or rlo at their b values alone
    leave the ratio above 1.11 (insufficient single factors). -/
theorem other_factors_to_b_insufficient :
    (1.11 : ℚ) < 1.152975265 * (0.01775963742 / 0.01836518851) ∧
    (1.13 : ℚ) < 1.152975265 * (0.1269983326 / 0.1285408086) ∧
    (1.14 : ℚ) < 1.152975265 * (0.6345848426 / 0.6400325862) := by
  norm_num

/-- A sub cut of at most 12.16% cannot raise b36lo by the factor
    1.1529 needed for ratio <= 1 at the worst cell. -/
theorem sub_cut_le_01216_insufficient {frac : ℚ}
    (hfrac : frac ≤ 0.1216) (hpos : 0 ≤ frac) :
    0.01935877995 + frac * 0.0243406821
      < 1.1529 * 0.01935877995 := by
  nlinarith

/-- The c-route Rumax exceeds the b-route Rumax by a factor
    above 1.26 (constant-table upper endpoints at a = 0.835). -/
theorem rumax_c_over_b_gt_126 :
    (1.26 : ℚ) < 1.272130947602437 / 1.0092893819064206 := by
  norm_num

end CFT.R2SvFarRatioFactors
