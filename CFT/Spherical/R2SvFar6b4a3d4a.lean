import Mathlib.Tactic
import CFT.Spherical.R2SvFar6b4a3d4
/- SV-FAR-6b4a3d4a : cellwise
   assembly for bracket36.  On a cell with Om >= omlo >= 0,
   0 <= W <= whi <= 1, 0 <= r <= rhi, |ru| <= Ru, |rv| <= Rv and
   gaplo := 2*(1-whi^2)^2 - rhi^2 >= 0, one has
   bracket36 >= omlo*gaplo - 2*rhi^2*Ru*Rv.
   The generator-side cellwise evaluation (tug_interval19 profiles,
   variant b at a = 0.83, pass4) gives min >= 0.0285 over all cells;
   see 検証スクリプト.  This module is the algebraic assembly
   only; the profile bounds themselves are the generator's. -/
namespace CFT.R2SvFar6b4a3d4a

open CFT.R2SvFar6b4a3d4

theorem gap_ge_gaplo {W r whi rhi : ℝ}
    (hW0 : 0 ≤ W) (hW : W ≤ whi) (hwhi : whi ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ rhi) :
    2 * (1 - whi^2)^2 - rhi^2 ≤ 2 * (1 - W^2)^2 - r^2 := by
  have h1 : W^2 ≤ whi^2 := by nlinarith [hW0, hW, hwhi]
  have h2 : (1 - whi^2)^2 ≤ (1 - W^2)^2 := by
    have ha : 0 ≤ 1 - whi^2 := by nlinarith [hwhi, hW0, hW]
    nlinarith [h1, ha]
  have h3 : r^2 ≤ rhi^2 := by nlinarith [hr0, hr]
  linarith

theorem prod_le {r ru rv rhi Ru Rv : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ rhi) (hRu : |ru| ≤ Ru) (hRv : |rv| ≤ Rv)
    (hRu0 : 0 ≤ Ru) (hRv0 : 0 ≤ Rv) :
    r^2 * ru * rv ≤ rhi^2 * Ru * Rv := by
  have hrhi : 0 ≤ rhi := le_trans hr0 hr
  have h1 : r^2 ≤ rhi^2 := by nlinarith [hr0, hr]
  have h2 : ru * rv ≤ Ru * Rv := by
    calc ru * rv ≤ |ru * rv| := le_abs_self _
      _ = |ru| * |rv| := abs_mul ru rv
      _ ≤ Ru * Rv := mul_le_mul hRu hRv (abs_nonneg rv) hRu0
  have h3 : 0 ≤ Ru * Rv := mul_nonneg hRu0 hRv0
  by_cases hsign : 0 ≤ ru * rv
  · calc r^2 * ru * rv = r^2 * (ru * rv) := by ring
      _ ≤ rhi^2 * (Ru * Rv) := mul_le_mul h1 h2 hsign (sq_nonneg rhi)
      _ = rhi^2 * Ru * Rv := by ring
  · have hle : r^2 * ru * rv ≤ 0 := by
      have : r^2 * (ru * rv) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_ge hsign)
      linarith [this]
    have hge : (0:ℝ) ≤ rhi^2 * Ru * Rv := by positivity
    linarith

theorem b36_ge_cell {Om r W ru rv omlo whi rhi Ru Rv : ℝ}
    (homlo : 0 ≤ omlo) (hOm : omlo ≤ Om)
    (hW0 : 0 ≤ W) (hW : W ≤ whi) (hwhi : whi ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ rhi)
    (hRu : |ru| ≤ Ru) (hRv : |rv| ≤ Rv) (hRu0 : 0 ≤ Ru) (hRv0 : 0 ≤ Rv)
    (hgaplo : 0 ≤ 2 * (1 - whi^2)^2 - rhi^2) :
    omlo * (2 * (1 - whi^2)^2 - rhi^2) - 2 * (rhi^2 * Ru * Rv)
      ≤ b36 Om r W ru rv := by
  have hgap := gap_ge_gaplo hW0 hW hwhi hr0 hr
  have hprod := prod_le hr0 hr hRu hRv hRu0 hRv0
  unfold b36
  have h1 : omlo * (2 * (1 - whi^2)^2 - rhi^2)
      ≤ Om * (2 * (1 - W^2)^2 - r^2) :=
    mul_le_mul hOm hgap hgaplo (le_trans homlo hOm)
  linarith

/-- Worst-cell rational instance (pass4 corner cell (47,108):
    omlo >= 11/50, whi <= 16/25, rhi <= 7/10, Ru <= 1, Rv <= 1/50):
    bracket36 >= 1/40 there.  Constants are rounded from the
    generator output; the cellwise minimum over all cells is the
    script's >= 0.0285. -/
theorem b36_ge_fortieth_worst_cell {Om r W ru rv : ℝ}
    (hOm : (11:ℝ)/50 ≤ Om) (hW0 : 0 ≤ W) (hW : W ≤ 16/25)
    (hr0 : 0 ≤ r) (hr : r ≤ 7/10)
    (hRu : |ru| ≤ 1) (hRv : |rv| ≤ 1/50) :
    (1:ℝ)/40 ≤ b36 Om r W ru rv := by
  have h := b36_ge_cell (omlo := (11:ℝ)/50) (whi := (16:ℝ)/25)
    (rhi := (7:ℝ)/10) (Ru := (1:ℝ)) (Rv := (1:ℝ)/50)
    (by norm_num) hOm hW0 hW (by norm_num) hr0 hr hRu hRv
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢; linarith

/-- Hence bracket12 >= 0 on any such cell with Om >= 0
    (via two_b12), once the cell bound is nonnegative. -/
theorem b12_nonneg_cell {Om r W ru rv omlo whi rhi Ru Rv : ℝ}
    (homlo : 0 ≤ omlo) (hOm : omlo ≤ Om)
    (hW0 : 0 ≤ W) (hW : W ≤ whi) (hwhi : whi ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ rhi)
    (hRu : |ru| ≤ Ru) (hRv : |rv| ≤ Rv) (hRu0 : 0 ≤ Ru) (hRv0 : 0 ≤ Rv)
    (hgaplo : 0 ≤ 2 * (1 - whi^2)^2 - rhi^2)
    (hfin : 2 * (rhi^2 * Ru * Rv) ≤ omlo * (2 * (1 - whi^2)^2 - rhi^2)) :
    0 ≤ b12 Om r W ru rv := by
  have h := b36_ge_cell homlo hOm hW0 hW hwhi hr0 hr hRu hRv hRu0 hRv0 hgaplo
  exact b12_nonneg_of_b36 (le_trans homlo hOm) (by linarith)

end CFT.R2SvFar6b4a3d4a
