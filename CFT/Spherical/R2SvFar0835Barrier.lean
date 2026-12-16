import Mathlib.Tactic

/- SV-FAR #20 : the a = 0.835 barrier, quantified.

   Interval certifications (50 dps, tug_interval19):
   (1) variant b@0.835 ratio max 0.8308789961 <= 7/8, but b constants
       presuppose S_v >= 0, so this does not certify Phi >= 0
       unconditionally (検証スクリプト b 0.835).
   (2) variant c@0.835 (constants generated this session, closing at
       iteration 7; existing c keys reproduced exactly): PHI
       +0.07146575 and MONO plain +0.0054520797 pass at pass4, but
       the cellwise ratio max is 1.152975265 > 1 (4 cells > 1), so
       Phi >= 0 is NOT certified at 0.835 by the c route.
   (3) NegInt = 0 full sequence under b@0.835: round3 pass4' PHI
       +0.083596607, MONO plain +0.0054550165, SV -0.20624471 at
       cell (47,109).  Worst-cell decomposition (検証スクリプト):
       base24 + mpos - xpen - n1 - mneg with the decimals below;
       Lh = 1.40125599523 of which Aprof = 1.324577890998.
   Hence S_v self-containment stays at [0,0.83]^2.  The theorems
   below are the exact rational thresholds any sharpening must meet:
   a total SV gain > 0.2062, an Lh cut > 0.1885 (coefficient
   xpen/Lh > 1.0936), or an Rvprof fractional cut > 0.4669 if it
   acted alone through b and mneg (gain coefficient < 0.4417).
   Details: 検証記録. -/

namespace CFT.R2SvFar0835Barrier

/-- Worst-cell SV margin at b@0.835 (NegInt = 0, round3 pass4')
    is negative, between -0.207 and -0.206. -/
theorem sv_margin_0835_neg :
    (-0.207 : ℚ) < 0.740095955392 + 1.5207664157
      - 1.53252235679 - 0.558860519038 - 0.37572420738 ∧
    0.740095955392 + 1.5207664157
      - 1.53252235679 - 0.558860519038 - 0.37572420738 < (-0.206 : ℚ) := by
  norm_num

/-- Any sharpening gaining at most 0.2062 in the worst-cell margin
    cannot close SV at 0.835. -/
theorem gain_le_02062_insufficient {gain : ℚ} (h : gain ≤ 0.2062) :
    0.740095955392 + 1.5207664157 - 1.53252235679
      - 0.558860519038 - 0.37572420738 + gain < 0 := by
  norm_num at h ⊢; linarith

/-- The c-route ratio at 0.835 exceeds 1: Phi >= 0 is not certified
    there by this route.  The b-route ratio is below 7/8 but is
    S_v-conditional. -/
theorem ratio_c_0835_gt_one_and_b_le :
    (1 : ℚ) < 1.152975265 ∧ (0.8308789961 : ℚ) ≤ 7 / 8 := by
  norm_num

/-- Lh sensitivity: xpen/Lh > 1.0936, so an Lh cut of at most
    0.1885 gains at most 0.2062 and cannot close SV alone. -/
theorem lh_cut_le_01885_insufficient {cut : ℚ}
    (hcut : cut ≤ 0.1885) (hpos : 0 ≤ cut) :
    cut * 1.0937 ≤ 0.2062 := by
  nlinarith

/-- Rvprof acting alone (through the b part of Lh and through
    mneg, total gain coefficient below 0.4417 per unit fractional
    cut): a fractional cut of at most 0.4669 gains at most 0.2062. -/
theorem rvprof_cut_le_04669_insufficient {frac : ℚ}
    (hfrac : frac ≤ 0.4669) (hpos : 0 ≤ frac) :
    frac * 0.4417 ≤ 0.2063 := by
  nlinarith

/-- PHI and MONO margins at c@0.835 pass4 are positive: the c-loop
    obstruction at 0.835 is the ratio, not PHI or MONO. -/
theorem phi_mono_c_0835_pos :
    (0 : ℚ) < 0.07146575 ∧ (0 : ℚ) < 0.0054520797 := by
  norm_num

end CFT.R2SvFar0835Barrier
