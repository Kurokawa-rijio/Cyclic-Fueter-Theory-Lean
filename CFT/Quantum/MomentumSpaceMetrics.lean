/-
  鍵 K2（V.1 の補足）：開球の二つの計量は、運動量空間の量子計量と質量殻の誘導計量である。

  x(p) = p/(E + m) で引き戻すと
    半球 f_S²|dx[w]|² = ½(|w|²/E² − (p·w)²/E⁴)（正エネルギーの量子計量 g^Q）
    質量殻 f_H²|dx[w]|² = (|w|² − (p·w)²/E²)/m²（Minkowski 計量の誘導計量 |dp|² − dE² を m² で割ったもの）
  鍵は |dx[w]|² = (|w|² − dE[w]²)/(E + m)²（`ballMap_speed`）。dx は実際の Fréchet 微分。仮定は m > 0 だけ。
-/
import CFT.Quantum.SpinConnectionPullback

namespace CFT.FrameDirac -- 運動量空間の計量

open CFT.BerryFueterForms
open CFT.BerryWignerSmooth (s)
open CFT.BerryWignerDerivation (energy)

/-- 計算（重）：|dx(p)[w]|² = (|w|² − dE[w]²)/(E + m)²。仮定：m > 0 -/
theorem ballMap_speed {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    fderiv ℝ (ballMap m) q w 0 * fderiv ℝ (ballMap m) q w 0 + fderiv ℝ (ballMap m) q w 1 * fderiv ℝ (ballMap m) q w 1
        + fderiv ℝ (ballMap m) q w 2 * fderiv ℝ (ballMap m) q w 2
      = (energy m q + m)⁻¹ ^ 2 * (dotr w w - dEn m q w ^ 2) := by
  have hi : (energy m q + m) * (energy m q + m)⁻¹ = 1 := mul_inv_cancel₀ (add_pos (energy_pos hm q) hm).ne'
  have hD : energy m q * dEn m q w = q 0 * w 0 + q 1 * w 1 + q 2 * w 2 := energy_dEn hm q w
  have hs : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = energy m q ^ 2 - m ^ 2 := by
    have h : energy m q ^ 2 = m ^ 2 + (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := energy_sq hm q
    linarith
  rw [ballMap_fderiv hm]
  show (w 0 * (energy m q + m)⁻¹ + q 0 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)))
        * (w 0 * (energy m q + m)⁻¹ + q 0 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)))
      + (w 1 * (energy m q + m)⁻¹ + q 1 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)))
        * (w 1 * (energy m q + m)⁻¹ + q 1 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)))
      + (w 2 * (energy m q + m)⁻¹ + q 2 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)))
        * (w 2 * (energy m q + m)⁻¹ + q 2 * (-(dEn m q w * (energy m q + m)⁻¹ ^ 2)))
    = (energy m q + m)⁻¹ ^ 2 * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2 - dEn m q w ^ 2)
  generalize (energy m q + m)⁻¹ = c at hi ⊢
  generalize dEn m q w = D at hD ⊢
  generalize energy m q = E at hi hD hs ⊢
  linear_combination (2 * D * c ^ 3) * hD + (D ^ 2 * c ^ 4) * hs + (D ^ 2 * c ^ 2 * ((E - m) * c - 1)) * hi

/-- 定理（重）：開球の二つの計量の引き戻しは、運動量空間の量子計量 ½(|w|²/E² − (p·w)²/E⁴) と、
    質量殻の誘導計量/m² (|w|² − (p·w)²/E²)/m²。仮定：m > 0 -/
theorem ballMap_metric {m : ℝ} (hm : 0 < m) (q w : Fin 3 → ℝ) :
    gm fS (ballMap m q) (fderiv ℝ (ballMap m) q w) (fderiv ℝ (ballMap m) q w)
      = 1 / 2 * (dotr w w / energy m q ^ 2 - dotr q w ^ 2 / energy m q ^ 4) ∧
    gm fH (ballMap m q) (fderiv ℝ (ballMap m) q w) (fderiv ℝ (ballMap m) q w)
      = (dotr w w - dotr q w ^ 2 / energy m q ^ 2) / m ^ 2 := by
  have hE := (energy_pos hm q).ne'
  have hc : (energy m q + m)⁻¹ ≠ 0 := inv_ne_zero (add_pos (energy_pos hm q) hm).ne'
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e1 : energy m q * (energy m q)⁻¹ = 1 := mul_inv_cancel₀ hE
  have e2 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have g1 : 2 * energy m q * (energy m q + m)⁻¹ * (2 * energy m q * (energy m q + m)⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hE) hc)
  have g2 : 2 * m * (energy m q + m)⁻¹ * (2 * m * (energy m q + m)⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hm.ne') hc)
  have hD : dEn m q w = dotr q w * (energy m q)⁻¹ := div_eq_mul_inv _ _
  unfold gm fS fH
  rw [ballMap_speed hm, (ballMap_rr hm q).1, (ballMap_rr hm q).2, hD, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, ← inv_pow, ← inv_pow, ← inv_pow]
  generalize (2 * energy m q * (energy m q + m)⁻¹)⁻¹ = g at g1 ⊢
  generalize (2 * m * (energy m q + m)⁻¹)⁻¹ = k at g2 ⊢
  generalize (energy m q + m)⁻¹ = c at g1 g2 ⊢
  generalize (energy m q)⁻¹ = i at e1 ⊢
  generalize m⁻¹ = n at e2 ⊢
  have a1 : g * c = i / 2 := by linear_combination (-(g * c)) * e1 + (i / 2) * g1
  have a2 : k * c = n / 2 := by linear_combination (-(k * c)) * e2 + (n / 2) * g2
  constructor
  · linear_combination (g ^ 2 * c ^ 2 * (dotr w w - (dotr q w * i) ^ 2)) * h2
      + (2 * (dotr w w - (dotr q w * i) ^ 2) * (g * c + i / 2)) * a1
  · linear_combination (4 * (dotr w w - (dotr q w * i) ^ 2) * (k * c + n / 2)) * a2

end CFT.FrameDirac
