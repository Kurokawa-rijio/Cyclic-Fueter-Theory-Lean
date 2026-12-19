/-
  S 枠 S2a：静的で球対称な Euclid 計量 f(r)dτ² + dr²/f(r) + r²dΩ² の、r = R の境界の項（GHY 項）の被積分関数。

  単位法線 n = √f ∂_r、√g = r² sinθ（√(f · f⁻¹) = 1）なので、外曲率は
    K = ∇_μ n^μ = (1/r²) ∂_r(r²√f) = 2√f/r + f′/(2√f)  （= √f(2/r + f′/(2f))）。
  境界の計量 f dτ² + R²dΩ² の √h = √f R² sinθ。平坦な背景（同じ境界の計量を持つ）の外曲率は K₀ = 2/R。
  したがって τ と角度で割った被積分関数は
    √f R² (K − K₀) = 2R f + R² f′/2 − 2R√f。
  これを R → ∞ で評価して I = βM/2 を出すのが S2b（Schwarzschild）。
  文献の道筋：Gibbons–Hawking, Phys. Rev. D 15, 2752 (1977)（節・式番号は未確認）。
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace CFT.GHY

/-- S2a（計算・中）：∂_r(r²√f) = R² K、K = 2√f/R + f′/(2√f)（外曲率 K = (1/r²)∂_r(r²√f) の微分の段）。
    仮定：f は R で微分可能（微分 f′）、f(R) > 0、R ≠ 0 -/
theorem extrinsic_curvature (f : ℝ → ℝ) (f' R : ℝ) (hf : HasDerivAt f f' R) (hpos : 0 < f R)
    (hR : R ≠ 0) :
    HasDerivAt (fun r => r ^ 2 * Real.sqrt (f r))
      (R ^ 2 * (2 * Real.sqrt (f R) / R + f' / (2 * Real.sqrt (f R)))) R := by
  have hs : Real.sqrt (f R) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h := (hasDerivAt_pow 2 R).mul (hf.sqrt hpos.ne')
  refine h.congr_deriv ?_
  first
    | (field_simp; ring1)
    | (norm_num; field_simp; ring1)
    | (field_simp; done)

/-- S2a′（計算・軽）：境界の被積分関数 √f R²(K − K₀) = 2R f + R² f′/2 − 2R√f（K₀ = 2/R）。
    仮定：f(R) > 0、R ≠ 0 -/
theorem boundary_integrand (fR f' R : ℝ) (hpos : 0 < fR) (hR : R ≠ 0) :
    Real.sqrt fR * R ^ 2 * ((2 * Real.sqrt fR / R + f' / (2 * Real.sqrt fR)) - 2 / R)
      = 2 * R * fR + R ^ 2 * f' / 2 - 2 * R * Real.sqrt fR := by
  have hs : Real.sqrt fR ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt fR ^ 2 = fR := Real.sq_sqrt hpos.le
  have h : Real.sqrt fR * R ^ 2 * ((2 * Real.sqrt fR / R + f' / (2 * Real.sqrt fR)) - 2 / R)
      = 2 * R * Real.sqrt fR ^ 2 + R ^ 2 * f' / 2 - 2 * R * Real.sqrt fR := by
    first | (field_simp; ring1) | (field_simp; done)
  rw [hsq] at h
  exact h

end CFT.GHY
