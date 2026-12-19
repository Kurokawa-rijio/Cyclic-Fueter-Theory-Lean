/-
  S 枠 S2b：Schwarzschild の Euclid 作用の境界の項は βM/2。

  f = 1 − 2M/R、f′ = 2M/R² を GHY の被積分関数（`CFT.GHY.boundary_integrand`）に入れると、R > 2M で
    √f R²(K − K₀) = 2R f + R²f′/2 − 2R√f = 4M/(1 + √(1 − 2M/R)) − 3M
  （2R(1 − √f) = 2R(1 − f)/(1 + √f) = 4M/(1 + √f)）。R → ∞ で √(1 − 2M/R) → 1 なので、これは −M に近づく。
  境界の項 −(1/8π)∮√h(K − K₀) = −(1/8π)·β·4π·(被積分関数) は βM/2 に近づく。
  体積の項（真空で R_scalar = 0）は S2c。文献の道筋：Gibbons–Hawking, Phys. Rev. D 15, 2752 (1977)（節・式番号は未確認）。
-/
import CFT.Quantum.EuclideanActionBoundary
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

namespace CFT.GHY

open Filter Topology Real

/-- S2b-1（計算・中）：R > 2M > 0 で 2R(1 − 2M/R) + R²(2M/R²)/2 − 2R√(1 − 2M/R) = 4M/(1 + √(1 − 2M/R)) − 3M。
    仮定：M > 0、R > 2M -/
theorem schwarzschild_integrand (M R : ℝ) (hM : 0 < M) (hR : 2 * M < R) :
    2 * R * (1 - 2 * M / R) + R ^ 2 * (2 * M / R ^ 2) / 2 - 2 * R * Real.sqrt (1 - 2 * M / R)
      = 4 * M / (1 + Real.sqrt (1 - 2 * M / R)) - 3 * M := by
  have hR0 : R ≠ 0 := by linarith
  have hRpos : 0 < R := by linarith
  have hf : 0 ≤ 1 - 2 * M / R := by
    rw [sub_nonneg, div_le_one hRpos]; linarith
  set t := Real.sqrt (1 - 2 * M / R) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - 2 * M / R := Real.sq_sqrt hf
  have hRt : R * t ^ 2 = R - 2 * M := by rw [ht2]; field_simp
  have h1 : (1 + t) ≠ 0 := by linarith
  have key : 2 * R * (1 - 2 * M / R) + R ^ 2 * (2 * M / R ^ 2) / 2 - 2 * R * t
      = 2 * R * (1 - t) - 3 * M := by
    first | (field_simp; ring1) | (field_simp; done)
  have key2 : 2 * R * (1 - t) = 4 * M / (1 + t) := by
    rw [eq_div_iff h1]
    linear_combination (-2) * hRt
  rw [key, key2]

/-- S2b-2（計算・軽）：R > 2M なら、この被積分関数は √f R²(K − K₀)（K = 2√f/R + f′/(2√f)、K₀ = 2/R）そのもの。
    仮定：M > 0、R > 2M -/
theorem schwarzschild_integrand_is_ghy (M R : ℝ) (hM : 0 < M) (hR : 2 * M < R) :
    Real.sqrt (1 - 2 * M / R) * R ^ 2
        * ((2 * Real.sqrt (1 - 2 * M / R) / R + (2 * M / R ^ 2) / (2 * Real.sqrt (1 - 2 * M / R)))
          - 2 / R)
      = 4 * M / (1 + Real.sqrt (1 - 2 * M / R)) - 3 * M := by
  have hRpos : 0 < R := by linarith
  have hfpos : 0 < 1 - 2 * M / R := by
    rw [sub_pos, div_lt_one hRpos]; linarith
  rw [boundary_integrand (1 - 2 * M / R) (2 * M / R ^ 2) R hfpos hRpos.ne']
  exact schwarzschild_integrand M R hM hR

/-- S2b-3（定理・中）：R → ∞ で被積分関数は −M に近づく。仮定：M > 0 -/
theorem schwarzschild_integrand_limit (M : ℝ) (hM : 0 < M) :
    Tendsto (fun R => 2 * R * (1 - 2 * M / R) + R ^ 2 * (2 * M / R ^ 2) / 2
      - 2 * R * Real.sqrt (1 - 2 * M / R)) atTop (𝓝 (-M)) := by
  have h1 : Tendsto (fun R : ℝ => 2 * M / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => Real.sqrt (1 - 2 * M / R)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun R : ℝ => 1 - 2 * M / R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have := (Real.continuous_sqrt.tendsto 1).comp h4
    simpa [Function.comp_def, Real.sqrt_one] using this
  have h3 : Tendsto (fun R : ℝ => 4 * M / (1 + Real.sqrt (1 - 2 * M / R)) - 3 * M) atTop
      (𝓝 (4 * M / (1 + 1) - 3 * M)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.add h2) (by norm_num)).sub tendsto_const_nhds)
  have hv : 4 * M / (1 + 1) - 3 * M = -M := by ring1
  rw [hv] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * M)] with R hR
  exact (schwarzschild_integrand M R hM hR).symm

/-- S2b（定理・中）：Schwarzschild の境界の項 −(1/8π)·β·4π·√f R²(K − K₀) は R → ∞ で βM/2 に近づく。
    （Euclid 作用の境界の項の評価。体積の項は真空で 0（S2c）。）仮定：M > 0 -/
theorem schwarzschild_boundary_action (M β : ℝ) (hM : 0 < M) :
    Tendsto (fun R => -(1 / (8 * π)) * (β * (4 * π))
      * (2 * R * (1 - 2 * M / R) + R ^ 2 * (2 * M / R ^ 2) / 2
        - 2 * R * Real.sqrt (1 - 2 * M / R))) atTop (𝓝 (β * M / 2)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hv : -(1 / (8 * π)) * (β * (4 * π)) * (-M) = β * M / 2 := by
    first | (field_simp; ring1) | (field_simp; done)
  rw [← hv]
  exact tendsto_const_nhds.mul (schwarzschild_integrand_limit M hM)

end CFT.GHY
