/-
  Schwarzschild の空間的断面の断面曲率と条件 (I) の不成立。

  静的球対称計量の断面曲率が
    K(動径, 角) = −f′(r)/(2r)、K(角, 角) = (1 − f(r))/r²
  と書けることは入力として仮定に明示する。ここで証明するのは、
  f(r) = 1 − 2M/r の微分 f′(r) = 2M/r² の計算と、そこから
  断面曲率が (−μ, −μ, 2μ)（μ = M/r³）、Ricci 固有値が
  (−2μ, μ, μ) になること、および条件 (I) R = (ℓ²/2)|Rm|² が
  成り立たないことである。
-/
import CFT.Junction.DumbbellJunctionNecessity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace CFT.SchwarzschildCurvature

/-- f(r) = 1 − 2M/r の微分は f′(r) = 2M/r²（r ≠ 0）。
    種類: 定理（微分の計算）／ 強さ: 任意の点 r ≠ 0 ／ 仮定: r ≠ 0 -/
theorem schwarzschild_f_deriv (M r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 - 2 * M / y) (2 * M / r ^ 2) r := by
  have h := ((hasDerivAt_inv hr).const_mul (2 * M)).const_sub 1
  convert h using 1
  field_simp

/-- 断面曲率の f による式（仮定 `hKrad`、`hKang`）に
    f(r) = 1 − 2M/r とその微分を代入すると、断面曲率は
    K(動径, 角) = −M/r³、K(角, 角) = 2M/r³ となり、Ricci 固有値は
    (−2μ, μ, μ)（μ = M/r³）で、条件 (I) は成り立たない。
    種類: 定理（代入と計算）／ 強さ: 断面曲率・Ricci 固有値・(I) の否定 ／
    仮定: 静的球対称の断面曲率の f による式そのもの（`hKrad`、`hKang`）、
    M ≠ 0、r ≠ 0、ℓ ≠ 0 -/
theorem schwarzschild_not_condition_I (M r l Krad Kang : ℝ)
    (hM : M ≠ 0) (hr : r ≠ 0) (hl : l ≠ 0)
    (hKrad : Krad = -((2 * M / r ^ 2) / (2 * r)))
    (hKang : Kang = (1 - (1 - 2 * M / r)) / r ^ 2) :
    HasDerivAt (fun y : ℝ => 1 - 2 * M / y) (2 * M / r ^ 2) r ∧
    Krad = -(M / r ^ 3) ∧ Kang = 2 * (M / r ^ 3) ∧
    Krad + Krad = -2 * (M / r ^ 3) ∧ Krad + Kang = M / r ^ 3 ∧
    ¬ ((-2 * (M / r ^ 3)) + (M / r ^ 3) + (M / r ^ 3)
      = l ^ 2 / 2 * (4 * ((-(M / r ^ 3)) ^ 2 + (-(M / r ^ 3)) ^ 2
        + (2 * (M / r ^ 3)) ^ 2))) := by
  have hμ : M / r ^ 3 ≠ 0 := div_ne_zero hM (pow_ne_zero 3 hr)
  have hrad : Krad = -(M / r ^ 3) := by
    rw [hKrad]
    field_simp <;> ring
  have hang : Kang = 2 * (M / r ^ 3) := by
    rw [hKang]
    field_simp <;> ring
  refine ⟨schwarzschild_f_deriv M r hr, hrad, hang, by rw [hrad]; ring,
    by rw [hrad, hang]; ring, ?_⟩
  exact CFT.AlphaIII.schw_not_I (M / r ^ 3) l hμ hl

end CFT.SchwarzschildCurvature
