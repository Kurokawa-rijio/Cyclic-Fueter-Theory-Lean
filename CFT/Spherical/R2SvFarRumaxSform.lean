import Mathlib.Tactic

/- SV-FAR #22 : leaf d4f1a -- where the c-route Rumax
   inflates.  Interval certification (50 dps from const15_{b,c}.json
   endpoints at a = 0.835; 検証スクリプト).

   Rumax = min(Volterra capRu + a*Ruvmax, s-form Rumax_s) with
   Rumax_s = (capSu + a*Ommax*Emax/rmin^2)/(2*rmin) and
   capSu = max 2*sqrt2*sin*cos^3 = 3*sqrt6/8 = 0.918558653544...
   (attained at theta = pi/6 < a/sqrt2, so capSu is exact).
   On the c route the s-form binds: Volterra >= 1.3933 while
   Rumax_s = 1.26828302385 (constant-table upper endpoint
   1.2721309476).  The c/b inflation sits in the second numerator
   term a*Ommax*Emax/rmin^2 (c/b = 1.7963, driven by
   Emax c/b = 1.6801: c uses Emax = a*int_prof = 0.281473049044
   with int_prof = 0.3370934719, b uses Emax = a*int_cap <=
   0.167533939562 with int_cap <= 0.2006394486); the numerator
   carries 85.7% of the log gap, the 2*rmin denominator 14.3%.
   Target Rumax <= 1.11736 (#21, other factors fixed) needs
   Emax <= 0.199192530867 (29.23% cut, int_prof <= 0.238553929182)
   at c rmin, or rmin >= 0.655803519942 alone (c 0.61075098103,
   b 0.631305913687), while capSu would need <= 0.734205883786 --
   impossible, since capSu is the exact maximum and even its
   u-profile at u = 0.835 is 0.902639449869.  With Emax at the
   b level the s-form at c rmin is 1.05929023529 <= target.
   Details: 検証記録. -/

namespace CFT.R2SvFarRumaxSform

/-- c-route s-form value from the constant table. -/
theorem sform_c_value :
    (1.2682 : ℚ) < (0.918558653544 + 0.630651548541)
        / (2 * 0.61075098103) ∧
    (0.918558653544 + 0.630651548541) / (2 * 0.61075098103)
        < (1.2684 : ℚ) := by
  norm_num

/-- c-route Volterra branch exceeds 1.39, so the s-form binds. -/
theorem volt_c_gt_139 :
    (1.39 : ℚ) < 0.65402882195 + 0.835 * 0.885380191865 := by
  norm_num

/-- Second numerator term c/b ratio exceeds 1.79. -/
theorem second_c_over_b_gt_179 :
    (1.79 : ℚ) < 0.630651548541 / 0.351081811912 := by
  norm_num

/-- Emax <= 0.1991 at c rmin/Ommax gives s-form <= 1.11736. -/
theorem emax_le_01991_suffices :
    (0.918558653544 + 0.835 * 1.000908828236 * 0.1991
        / 0.61075098103 ^ 2) / (2 * 0.61075098103)
      ≤ (1.11736 : ℚ) := by
  norm_num

/-- capSu would need to drop below 0.7343, under its exact
    maximum 0.918558653544 and its u = 0.835 profile value. -/
theorem capsu_cut_impossible :
    2 * 0.61075098103 * 1.11736 - 0.630651548541 < (0.7343 : ℚ) ∧
    (0.7343 : ℚ) < 0.902639449869 ∧
    (0.902639449869 : ℚ) < 0.918558653544 := by
  norm_num

/-- Emax at the b level gives s-form below 1.06 at c rmin. -/
theorem emax_b_level_suffices :
    (0.918558653544 + 0.835 * 1.000908828236 * 0.167533939562
        / 0.61075098103 ^ 2) / (2 * 0.61075098103)
      < (1.06 : ℚ) := by
  norm_num

/-- rmin alone: 0.65 still exceeds the target, 0.656 meets it. -/
theorem rmin_alone_threshold :
    (1.11736 : ℚ) < (0.918558653544
        + 0.835 * 1.000908828236 * 0.281473049044 / 0.65 ^ 2)
        / (2 * 0.65) ∧
    (0.918558653544
        + 0.835 * 1.000908828236 * 0.281473049044 / 0.656 ^ 2)
        / (2 * 0.656) < (1.11736 : ℚ) := by
  norm_num

end CFT.R2SvFarRumaxSform
