import Mathlib.Tactic
import CFT.Spherical.R2SvFar6b4a3d4b
/- SV-FAR-6b4a3d4e : Phi >= 0
   under variant-c (monotonicity-conditional) constants, and the
   NegInt = 0 closure of SV at a = 0.83.

   Sharpening: the d4b cell bound used A >= sqrt2*tan(u0/sqrt2) only.
   検証側の照合 already uses the stronger A0 = sqrt2*tan(u0/sqrt2) + Sp
   with Sp the alo_full row part (the v-integral of sech^2 - BAD,
   floored by the tanh part).  Using the same A0 in Q = |rv|/A, the
   cellwise ratio bound under variant c at a = 0.83 (pass4, 50 dps,
   検証スクリプト c 0.83) drops from 1.075706735 to
   0.9230848213 <= 1 (worst cell (47,108); min b36lo 0.0236467006;
   PHI margin +0.084400547, MONO plain +0.0054535577, ratio
   +0.69727865).  Ratio <= 1 is all Phi >= 0 needs, so Phi >= 0 on
   [0,0.83]^2 is certified without the S_v-conditional variant-b
   constants: only the monotonicity-conditional variant c, whose
   assumption MONO itself discharges (the 'c' ladder logic of
   tug_ext15).  Phi >= 0 legitimises NegInt = 0 in Omlo; the
   full-sequence run with that Omlo from pass1 (variant b,
   検証スクリプト) gives round3 pass4' PHI +0.094449322,
   MONO plain +0.0054561795 / ratio +0.70230602, SV +0.0082922055:
   all three checks PASS at a = 0.83.  Remaining audit leaf: the
   ladder/bootstrap discharge logic itself (variant-c monotonicity
   assumption and variant-b S_v assumption versus the checks), as
   for the previously self-contained ranges.  This module is the
   algebraic assembly only. -/
namespace CFT.R2SvFar6b4a3d4e

/-- General ratio assembly: |T12| <= c * T36 with c <= 1, T36 >= 0,
    T45 >= 0 gives Phi = T12 + T36 + T45 >= (1 - c) * T36 >= 0.
    (d4b is the case c = 7/8; variant c gives c = 0.9231.) -/
theorem phi_ge_of_ratio_le {T12 T36 T45 c : ℝ}
    (h36 : 0 ≤ T36) (h45 : 0 ≤ T45) (hc : c ≤ 1)
    (h : |T12| ≤ c * T36) :
    (1 - c) * T36 ≤ T12 + T36 + T45 := by
  have h1 := neg_abs_le T12
  nlinarith [h, h1, h45]

/-- Cleared pointwise form with general constant K: 
    48*Om*|rv|*B12 <= K*r*|Ov|*B36 implies |T12| <= (K/8) * T36,
    where T12 = 6*rv*B12/r^5, T36 = -Ov*B36/(Om*r^4). -/
theorem ratio_le_of_pointwise {Om r rv Ov B12 B36 K : ℝ}
    (hr : 0 < r) (hOm : 0 < Om)
    (hrv : rv ≤ 0) (hOv : Ov ≤ 0) (hB12 : 0 ≤ B12) (hB36 : 0 ≤ B36)
    (h : 48 * Om * |rv| * B12 ≤ K * r * |Ov| * B36) :
    |6 * rv * B12 / r^5| ≤ (K / 8) * (-Ov * B36 / (Om * r^4)) := by
  have hrv' : |rv| = -rv := abs_of_nonpos hrv
  have hOv' : |Ov| = -Ov := abs_of_nonpos hOv
  rw [hrv', hOv'] at h
  have hL : |6 * rv * B12 / r^5| = 6 * (-rv) * B12 / r^5 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < r^5)]
    congr 1
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (neg_nonneg.mpr hrv) hB12] :
      6 * rv * B12 ≤ 0)]
    ring
  rw [hL, div_le_iff₀ (by positivity : (0:ℝ) < r^5)]
  have heq : (K / 8) * (-Ov * B36 / (Om * r^4)) * r^5
      = K * r * (-Ov) * B36 / (8 * Om) := by
    field_simp
    ring
  rw [heq, le_div_iff₀ (by positivity : (0:ℝ) < 8 * Om)]
  nlinarith [h]

/-- The alo_full sharpening only improves Q: for Rv >= 0,
    0 < alo, Sp >= 0, Rv / (alo + Sp) <= Rv / alo. -/
theorem q_le_of_alo_sharpened {Rv alo Sp : ℝ}
    (hRv : 0 ≤ Rv) (halo : 0 < alo) (hSp : 0 ≤ Sp) :
    Rv / (alo + Sp) ≤ Rv / alo := by
  apply div_le_div_of_nonneg_left hRv halo (by linarith)

/-- Worst-cell rational instance, variant c cell (47,108):
    Q <= 1763/100000, b12hi <= 1326/10000, rlo >= 642/1000,
    b36lo >= 236/10000 (rounded from generator output
    Q = 0.017621323, b12hi = 0.1325436, rlo = 0.64200195,
    b36lo = 0.023646701): ratio <= 24/25 < 1 there.  The cellwise
    maximum over all cells is the script's 0.9230848213. -/
theorem cell_ratio_worst_cell_c :
    6 * (1326:ℝ) / 10000 * (1763 / 100000)
      ≤ 24 / 25 * ((642 / 1000) * (236 / 10000)) := by
  norm_num

/-- The certified ratio constant is below 1 with margin:
    9231/10000 <= 24/25, so Phi >= (1/25) * T36 on every cell
    (using the rounded-up cellwise maximum 0.9231). -/
theorem ratio_const_lt_one : (9231:ℝ) / 10000 ≤ 24 / 25 ∧ (24:ℝ) / 25 < 1 := by
  constructor <;> norm_num

end CFT.R2SvFar6b4a3d4e
