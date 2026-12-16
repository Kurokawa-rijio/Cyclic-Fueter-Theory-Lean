import Mathlib.Tactic
import CFT.Spherical.R2SvFar6b4a3d4
/- SV-FAR-6b4a3d4b : domination
   ratio |T1+T2|/(T3+T6) <= 7/8, cellwise assembly.

   Target correction: Phi >= 0 needs only ratio <= 1 (T4+T5 >= 0 is
   PROVED in 6b4a1, T3+T6 >= 0 from bracket36 >= 0 in d4a); the 1/8
   form recorded earlier is stronger than needed and the crude cell
   bounds do not reach it (they give 3.82/8 for the 48-form).  We
   certify <= 7/8, i.e. 48*Om*|rv|*b12 <= 7*r*|Ov|*b36.  With
   |Ov| = Om*A (A = -(log Om)_v), Om cancels.  The corner column
   k=0, where the tan lower bound for A vanishes, is covered by the
   factored bound |rv| <= u*Ruvprof <= A*Ruvprof (rv(0,v) = 0,
   A(u,v) >= A(u,0) = sqrt2*tan(u/sqrt2) >= u under A_v >= 0 from PHI).
   Generator-side cellwise evaluation (tug_interval19, variant b at
   a = 0.83, pass4, 50 dps): ratio upper bound max 0.854847152 at
   cell (47,108) <= 7/8; see 検証スクリプト.  This module is
   the algebraic assembly only; profile bounds are the generator's,
   under the same bootstrap + variant-b conditioning as d4a. -/
namespace CFT.R2SvFar6b4a3d4b

open CFT.R2SvFar6b4a3d4

/-- bracket12 upper bound on a cell: Om <= omhi, 0 <= wlo <= W <= 1,
    0 <= rlo <= r, ru <= 0, rv <= 0, and the bracket factor
    3*(1-wlo^2)^2 - rlo^2 nonnegative. -/
theorem b12_le_cell {Om r W ru rv omhi wlo rlo : ℝ}
    (hOm0 : 0 ≤ Om) (hOm : Om ≤ omhi)
    (hwlo0 : 0 ≤ wlo) (hwlo : wlo ≤ W) (hW1 : W ≤ 1)
    (hrlo0 : 0 ≤ rlo) (hrlo : rlo ≤ r)
    (hru : ru ≤ 0) (hrv : rv ≤ 0)
    (hfac : 0 ≤ 3 * (1 - wlo^2)^2 - rlo^2) :
    b12 Om r W ru rv ≤ omhi * (3 * (1 - wlo^2)^2 - rlo^2) / 2 := by
  have hW0 : 0 ≤ W := le_trans hwlo0 hwlo
  have h1 : wlo^2 ≤ W^2 := by nlinarith [hwlo0, hwlo, hW1]
  have h2 : (1 - W^2)^2 ≤ (1 - wlo^2)^2 := by
    have ha : 0 ≤ 1 - W^2 := by nlinarith [hW0, hW1]
    nlinarith [h1, ha]
  have h3 : rlo^2 ≤ r^2 := by nlinarith [hrlo0, hrlo]
  have h4 : 3 * (1 - W^2)^2 - r^2 ≤ 3 * (1 - wlo^2)^2 - rlo^2 := by
    linarith
  have h5 : Om * (3 * (1 - W^2)^2 - r^2)
      ≤ omhi * (3 * (1 - wlo^2)^2 - rlo^2) :=
    le_trans (mul_le_mul_of_nonneg_left h4 hOm0)
      (mul_le_mul_of_nonneg_right hOm hfac)
  have h6 : r^2 * ru * rv ≥ 0 := by
    have hrr : 0 ≤ ru * rv := mul_nonneg_of_nonpos_of_nonpos hru hrv
    have : r^2 * ru * rv = r^2 * (ru * rv) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg r) hrr
  unfold b12
  linarith

/-- Factored corner bound: |rv| <= u * Ruv and u <= A give
    |rv| <= Ruv * A (Ruv >= 0).  This is what covers the k=0 column
    where the tan lower bound for A is 0. -/
theorem rv_le_of_factored {rv u A Ruv : ℝ}
    (hRuv : 0 ≤ Ruv) (huA : u ≤ A) (h : |rv| ≤ u * Ruv) :
    |rv| ≤ Ruv * A := by
  calc |rv| ≤ u * Ruv := h
    _ = Ruv * u := by ring
    _ ≤ Ruv * A := mul_le_mul_of_nonneg_left huA hRuv

/-- Interior bound: |rv| <= Rv and 0 < alo <= A give
    |rv| <= (Rv / alo) * A. -/
theorem rv_le_of_alo {rv A Rv alo : ℝ}
    (halo : 0 < alo) (hA : alo ≤ A) (hRv : 0 ≤ Rv) (h : |rv| ≤ Rv) :
    |rv| ≤ (Rv / alo) * A := by
  have h1 : Rv ≤ (Rv / alo) * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ halo]
    nlinarith [mul_le_mul_of_nonneg_left hA hRv]
  linarith

/-- Cell assembly of the cleared pointwise inequality: with
    |Ov| = Om * A, |rv| <= Q * A, 0 <= B12 <= b12hi,
    0 < b36lo <= B36, 0 < rlo <= r, Om > 0, A > 0, Q >= 0, and the
    numeric cell inequality 48 * Q * b12hi <= 7 * rlo * b36lo,
    one gets 48 * Om * |rv| * B12 <= 7 * r * |Ov| * B36. -/
theorem pointwise_of_cell {Om r rv Ov A Q B12 B36 b12hi b36lo rlo : ℝ}
    (hOm : 0 < Om) (hA : 0 < A) (hQ : 0 ≤ Q)
    (hOv : |Ov| = Om * A) (hrv : |rv| ≤ Q * A)
    (hB12 : 0 ≤ B12) (hb12 : B12 ≤ b12hi)
    (hb36 : b36lo ≤ B36) (hb36lo : 0 < b36lo)
    (hrlo : 0 < rlo) (hr : rlo ≤ r)
    (hcell : 48 * Q * b12hi ≤ 7 * rlo * b36lo) :
    48 * Om * |rv| * B12 ≤ 7 * r * |Ov| * B36 := by
  have hb12hi : 0 ≤ b12hi := le_trans hB12 hb12
  have hB36 : 0 ≤ B36 := le_trans hb36lo.le hb36
  have hr0 : 0 ≤ r := le_trans hrlo.le hr
  have step1 : |rv| * B12 ≤ (Q * A) * b12hi :=
    mul_le_mul hrv hb12 hB12 (mul_nonneg hQ hA.le)
  have step2 : rlo * b36lo ≤ r * B36 :=
    mul_le_mul hr hb36 hb36lo.le hr0
  have key : 48 * (|rv| * B12) ≤ 7 * A * (r * B36) := by
    calc 48 * (|rv| * B12) ≤ 48 * ((Q * A) * b12hi) := by linarith [step1]
      _ = A * (48 * Q * b12hi) := by ring
      _ ≤ A * (7 * rlo * b36lo) :=
          mul_le_mul_of_nonneg_left hcell hA.le
      _ = 7 * A * (rlo * b36lo) := by ring
      _ ≤ 7 * A * (r * B36) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [step2]
  rw [hOv]
  nlinarith [key, hOm]

/-- Ratio <= 7/8 in cleared form: T12 = 6*rv*B12/r^5 (rv <= 0,
    B12 >= 0), T36 = -Ov*B36/(Om*r^4) (Ov <= 0); the pointwise
    inequality 48*Om*|rv|*B12 <= 7*r*|Ov|*B36 implies
    |T12| <= 7/8 * T36. -/
theorem ratio_seven_eighths_of_pointwise {Om r rv Ov B12 B36 : ℝ}
    (hr : 0 < r) (hOm : 0 < Om)
    (hrv : rv ≤ 0) (hOv : Ov ≤ 0) (hB12 : 0 ≤ B12) (hB36 : 0 ≤ B36)
    (h : 48 * Om * |rv| * B12 ≤ 7 * r * |Ov| * B36) :
    |6 * rv * B12 / r^5| ≤ 7 / 8 * (-Ov * B36 / (Om * r^4)) := by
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
  have heq : 7 / 8 * (-Ov * B36 / (Om * r^4)) * r^5
      = 7 * r * (-Ov) * B36 / (8 * Om) := by
    field_simp
    ring
  rw [heq, le_div_iff₀ (by positivity : (0:ℝ) < 8 * Om)]
  nlinarith [h]

/-- Assembly: Phi = T12 + T36 + T45 with |T12| <= 7/8 * T36,
    T36 >= 0, T45 >= 0 gives Phi >= T36/8 >= 0. -/
theorem phi_nonneg_of_seven_eighths {T12 T36 T45 : ℝ}
    (h36 : 0 ≤ T36) (h45 : 0 ≤ T45)
    (h : |T12| ≤ 7 / 8 * T36) : 0 ≤ T12 + T36 + T45 := by
  have := neg_abs_le T12
  linarith

/-- Worst-cell rational instance (cell (47,108): Q <= 21/1000,
    b12hi <= 33/250, rlo >= 16/25, b36lo >= 7/250, rounded from the
    generator output): the numeric cell inequality holds there.
    The cellwise maximum over all cells is the script's 0.8549. -/
theorem cell_ineq_worst_cell :
    48 * (201:ℝ) / 10000 * (1313 / 10000) ≤ 7 * (323 / 500) * (57 / 2000) := by
  norm_num

end CFT.R2SvFar6b4a3d4b
