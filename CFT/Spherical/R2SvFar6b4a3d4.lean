import Mathlib.Tactic
/- SV-FAR-6b4a3d4 reduction .
   bracket12 is not an independent certification target:
   2*bracket12 = bracket36 + Om*(1-W^2)^2, so bracket36 >= 0 (Om >= 0)
   implies bracket12 >= 0.  bracket36 itself follows from three global
   bounds.  The domination ratio <= 1/8 (grid max 0.1112 < 1/8, diagnostic)
   is equivalent to one pointwise inequality. -/
namespace CFT.R2SvFar6b4a3d4

noncomputable section
variable {Om r W ru rv Ov B12 B36 T12 T36 T45 om0 d p : ℝ}

def b36 (Om r W ru rv : ℝ) : ℝ := Om * (2 * (1 - W^2)^2 - r^2) - 2 * r^2 * ru * rv
def b12 (Om r W ru rv : ℝ) : ℝ := Om * (3 * (1 - W^2)^2 - r^2) / 2 - r^2 * ru * rv

theorem two_b12 (Om r W ru rv : ℝ) :
    2 * b12 Om r W ru rv = b36 Om r W ru rv + Om * (1 - W^2)^2 := by
  unfold b12 b36; ring

theorem b12_nonneg_of_b36 (hOm : 0 ≤ Om) (h : 0 ≤ b36 Om r W ru rv) :
    0 ≤ b12 Om r W ru rv := by
  have h2 := two_b12 Om r W ru rv
  have hc : 0 ≤ Om * (1 - W^2)^2 := mul_nonneg hOm (sq_nonneg _)
  linarith

theorem b12_ge_half_b36 (hOm : 0 ≤ Om) :
    b36 Om r W ru rv / 2 ≤ b12 Om r W ru rv := by
  have h2 := two_b12 Om r W ru rv
  have hc : 0 ≤ Om * (1 - W^2)^2 := mul_nonneg hOm (sq_nonneg _)
  linarith

/-- bracket36 from three global bounds: Om ≥ om0 ≥ 0,
    2(1-W²)² - r² ≥ d ≥ 0, r²·ru·rv ≤ p. -/
theorem b36_ge_of_bounds (hom0 : 0 ≤ om0) (hd : 0 ≤ d)
    (hOm : om0 ≤ Om) (hgap : d ≤ 2 * (1 - W^2)^2 - r^2)
    (hp : r^2 * ru * rv ≤ p) :
    om0 * d - 2 * p ≤ b36 Om r W ru rv := by
  unfold b36
  have h1 : om0 * d ≤ Om * (2 * (1 - W^2)^2 - r^2) :=
    mul_le_mul hOm hgap hd (le_trans hom0 hOm)
  have h2 : 2 * (r^2 * ru * rv) ≤ 2 * p := by linarith
  linarith [h1, h2]

theorem b36_nonneg_of_bounds (hom0 : 0 ≤ om0) (hd : 0 ≤ d)
    (hOm : om0 ≤ Om) (hgap : d ≤ 2 * (1 - W^2)^2 - r^2)
    (hp : r^2 * ru * rv ≤ p) (hfin : 2 * p ≤ om0 * d) :
    0 ≤ b36 Om r W ru rv := by
  have := b36_ge_of_bounds hom0 hd hOm hgap hp
  linarith

/-- Numeric instance matching the grid diagnostic margins
    (Om ≥ 283/1000, gap ≥ 261/1000, r²·ru·rv ≤ 33/4000):
    bracket36 ≥ 57/1000.  Hypotheses are the certification targets;
    the constants themselves are diagnostic, not yet certified. -/
theorem b36_ge_57_of_grid_bounds
    (hOm : (283:ℝ)/1000 ≤ Om) (hgap : (261:ℝ)/1000 ≤ 2 * (1 - W^2)^2 - r^2)
    (hp : r^2 * ru * rv ≤ 33/4000) :
    (57:ℝ)/1000 ≤ b36 Om r W ru rv := by
  have h := b36_ge_of_bounds (om0 := (283:ℝ)/1000) (d := (261:ℝ)/1000)
    (p := (33:ℝ)/4000) (by norm_num) (by norm_num) hOm hgap hp
  norm_num at h ⊢; linarith

/-- Ratio ≤ 1/8 in cleared form: with T12 = 6·rv·b12/r⁵ (rv ≤ 0, b12 ≥ 0)
    and T36 = -Ov·b36/(Om·r⁴) (Ov ≤ 0), the single pointwise inequality
    48·Om·|rv|·b12 ≤ r·|Ov|·b36 implies |T12| ≤ T36/8. -/
theorem ratio_eighth_of_pointwise (hr : 0 < r) (hOm : 0 < Om)
    (hrv : rv ≤ 0) (hOv : Ov ≤ 0) (hb12 : 0 ≤ B12) (hb36 : 0 ≤ B36)
    (h : 48 * Om * |rv| * B12 ≤ r * |Ov| * B36) :
    |6 * rv * B12 / r^5| ≤ (-Ov * B36 / (Om * r^4)) / 8 := by
  have hrv' : |rv| = -rv := abs_of_nonpos hrv
  have hOv' : |Ov| = -Ov := abs_of_nonpos hOv
  rw [hrv', hOv'] at h
  have hL : |6 * rv * B12 / r^5| = 6 * (-rv) * B12 / r^5 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < r^5)]
    congr 1
    rw [abs_of_nonpos (by nlinarith [mul_nonneg (neg_nonneg.mpr hrv) hb12] :
      6 * rv * B12 ≤ 0)]
    ring
  rw [hL, div_div, div_le_div_iff₀ (by positivity : (0:ℝ) < r^5)
    (by positivity : (0:ℝ) < Om * r^4 * 8)]
  have key := mul_le_mul_of_nonneg_left h (pow_nonneg hr.le 4)
  nlinarith [key]

/-- Assembly: Phi = T12 + T36 + T45 with |T12| ≤ T36/8 and T45 ≥ 0, T36 ≥ 0
    gives Phi ≥ 0. -/
theorem phi_nonneg_of_eighth (h36 : 0 ≤ T36) (h45 : 0 ≤ T45)
    (h : |T12| ≤ T36 / 8) : 0 ≤ T12 + T36 + T45 := by
  have := neg_abs_le T12
  linarith

end
end CFT.R2SvFar6b4a3d4
