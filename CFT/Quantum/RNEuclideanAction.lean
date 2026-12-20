/-
  S 枠 S2d：Reissner–Nordström の Euclid 作用は I = (β/2)(M − ΦQ)（Φ = Q/r₊、G = 1）。

  f = 1 − 2M/R + Q²/R²、f′ = 2M/R² − 2Q²/R³ を GHY の被積分関数
  （`CFT.GHY.boundary_integrand`）に入れると、R > 2M で
    √f R²(K − K₀) = 2R f + R²f′/2 − 2R√f
      = (4M − 2Q²/R)/(1 + √(1 − 2M/R + Q²/R²)) − 3M + Q²/R
  （2R(1 − √f) = 2R(1 − f)/(1 + √f) = (4M − 2Q²/R)/(1 + √f)）。
  R → ∞ でこれは −M に近づき、境界の項 −(1/8π)·β·4π·(被積分関数) は βM/2 に近づく（S2d-1）。
  スカラー曲率の f による式（入力、`staticScalar`）に実際の一階・二階微分を入れると 0 で、
  重力の体積の項は消える。Maxwell の体積の項は、電場の F² = −2Q²/r⁴（入力の同定）と
  √g の動径部分 r²、τ と角度の積分 β·4π を使って
    (1/16π)·β·4π∫_{r₊}^∞ (−2Q²/r⁴)·r² dr = −βΦQ/2
  （S2d-2。磁荷では F² の符号が逆で +βΦQ/2）。合わせて I = (β/2)(M − ΦQ)（S2d-3）。
  文献の道筋：Gibbons–Hawking, Phys. Rev. D 15, 2752 (1977)（節・式番号は未確認）。
-/
import CFT.Quantum.SchwarzschildScalarFlat
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace CFT.GHY

open Filter Topology Real MeasureTheory

/-- S2d-0（計算・軽）：f = 1 − 2M/R + Q²/R² の一階微分は 2M/R² − 2Q²/R³。仮定：R ≠ 0 -/
theorem rn_f_deriv (M Q R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 - 2 * M / x + Q ^ 2 / x ^ 2) (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) R := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * R) R := by
    simpa using hasDerivAt_pow 2 R
  have h2 := (hp.inv (pow_ne_zero 2 hR)).const_mul (Q ^ 2)
  have hf2 : (fun x : ℝ => Q ^ 2 / x ^ 2) = fun x => Q ^ 2 * (x ^ 2)⁻¹ := by
    funext x; rw [div_eq_mul_inv]
  rw [← hf2] at h2
  have h2' : HasDerivAt (fun x : ℝ => Q ^ 2 / x ^ 2) (-2 * Q ^ 2 / R ^ 3) R := by
    refine h2.congr_deriv ?_
    first | (field_simp; ring1) | (field_simp; done)
  have h := (schwarzschild_f_deriv M R hR).add h2'
  refine h.congr_deriv ?_
  ring1

/-- S2d-0′（計算・軽）：f′ = 2M/R² − 2Q²/R³ の微分は −4M/R³ + 6Q²/R⁴。仮定：R ≠ 0 -/
theorem rn_f'_deriv (M Q R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun x : ℝ => 2 * M / x ^ 2 - 2 * Q ^ 2 / x ^ 3)
      (-4 * M / R ^ 3 + 6 * Q ^ 2 / R ^ 4) R := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 3) (3 * R ^ 2) R := by
    simpa using hasDerivAt_pow 3 R
  have h2 := (hp.inv (pow_ne_zero 3 hR)).const_mul (2 * Q ^ 2)
  have hf2 : (fun x : ℝ => 2 * Q ^ 2 / x ^ 3) = fun x => 2 * Q ^ 2 * (x ^ 3)⁻¹ := by
    funext x; rw [div_eq_mul_inv]
  rw [← hf2] at h2
  have h2' : HasDerivAt (fun x : ℝ => 2 * Q ^ 2 / x ^ 3) (-6 * Q ^ 2 / R ^ 4) R := by
    refine h2.congr_deriv ?_
    first | (field_simp; ring1) | (field_simp; done)
  have h := (schwarzschild_f'_deriv M R hR).sub h2'
  refine h.congr_deriv ?_
  ring1

/-- S2d-0′′（計算・中）：f = 1 − 2M/R + Q²/R² の実際の一階・二階微分を入れると、
    スカラー曲率の式は 0（Maxwell 場の応力は跡なし）。仮定：R ≠ 0。スカラー曲率の f による式は入力 -/
theorem rn_scalar_flat (M Q R : ℝ) (hR : R ≠ 0) :
    ∃ f1 f2 : ℝ, HasDerivAt (fun x : ℝ => 1 - 2 * M / x + Q ^ 2 / x ^ 2) f1 R ∧
      HasDerivAt (fun x : ℝ => 2 * M / x ^ 2 - 2 * Q ^ 2 / x ^ 3) f2 R ∧
      f1 = 2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3 ∧
      staticScalar (1 - 2 * M / R + Q ^ 2 / R ^ 2) f1 f2 R = 0 := by
  refine ⟨2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3, -4 * M / R ^ 3 + 6 * Q ^ 2 / R ^ 4,
    rn_f_deriv M Q R hR, rn_f'_deriv M Q R hR, rfl, ?_⟩
  unfold staticScalar
  first | (field_simp; ring1) | (field_simp; done)

/-- S2d-1a（計算・中）：R > 2M > 0 で境界の被積分関数は
    (4M − 2Q²/R)/(1 + √(1 − 2M/R + Q²/R²)) − 3M + Q²/R。仮定：M > 0、R > 2M -/
theorem rn_integrand (M Q R : ℝ) (hM : 0 < M) (hR : 2 * M < R) :
    2 * R * (1 - 2 * M / R + Q ^ 2 / R ^ 2)
        + R ^ 2 * (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2
        - 2 * R * Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2)
      = (4 * M - 2 * Q ^ 2 / R) / (1 + Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2))
        - 3 * M + Q ^ 2 / R := by
  have hR0 : R ≠ 0 := by linarith
  have hRpos : 0 < R := by linarith
  have hf : 0 ≤ 1 - 2 * M / R + Q ^ 2 / R ^ 2 := by
    have h1 : 0 ≤ 1 - 2 * M / R := by
      rw [sub_nonneg, div_le_one hRpos]; linarith
    have h2 : (0 : ℝ) ≤ Q ^ 2 / R ^ 2 := by positivity
    linarith
  set t := Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 - 2 * M / R + Q ^ 2 / R ^ 2 := Real.sq_sqrt hf
  have hRt : R * t ^ 2 = R - 2 * M + Q ^ 2 / R := by
    rw [ht2]
    first | (field_simp; ring1) | (field_simp; done)
  have h1 : (1 + t) ≠ 0 := by linarith
  have key : 2 * R * (1 - 2 * M / R + Q ^ 2 / R ^ 2)
        + R ^ 2 * (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2 - 2 * R * t
      = 2 * R * (1 - t) - 3 * M + Q ^ 2 / R := by
    first | (field_simp; ring1) | (field_simp; done)
  have key2 : 2 * R * (1 - t) = (4 * M - 2 * Q ^ 2 / R) / (1 + t) := by
    rw [eq_div_iff h1]
    linear_combination (-2) * hRt
  rw [key, key2]

/-- S2d-1b（計算・軽）：R > 2M なら、この被積分関数は √f R²(K − K₀)
    （K = 2√f/R + f′/(2√f)、K₀ = 2/R）そのもの。仮定：M > 0、R > 2M -/
theorem rn_integrand_is_ghy (M Q R : ℝ) (hM : 0 < M) (hR : 2 * M < R) :
    Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2) * R ^ 2
        * ((2 * Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2) / R
            + (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3)
              / (2 * Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2)))
          - 2 / R)
      = (4 * M - 2 * Q ^ 2 / R) / (1 + Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2))
        - 3 * M + Q ^ 2 / R := by
  have hRpos : 0 < R := by linarith
  have hfpos : 0 < 1 - 2 * M / R + Q ^ 2 / R ^ 2 := by
    have h1 : 0 < 1 - 2 * M / R := by
      rw [sub_pos, div_lt_one hRpos]; linarith
    have h2 : (0 : ℝ) ≤ Q ^ 2 / R ^ 2 := by positivity
    linarith
  rw [boundary_integrand (1 - 2 * M / R + Q ^ 2 / R ^ 2)
    (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) R hfpos hRpos.ne']
  exact rn_integrand M Q R hM hR

/-- S2d-1c（定理・中）：R → ∞ で被積分関数は −M に近づく（電荷があっても Schwarzschild と同じ）。
    仮定：M > 0 -/
theorem rn_integrand_limit (M Q : ℝ) (hM : 0 < M) :
    Tendsto (fun R => 2 * R * (1 - 2 * M / R + Q ^ 2 / R ^ 2)
      + R ^ 2 * (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2
      - 2 * R * Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2)) atTop (𝓝 (-M)) := by
  have h1 : Tendsto (fun R : ℝ => 2 * M / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hQ1 : Tendsto (fun R : ℝ => Q ^ 2 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hQ1' : Tendsto (fun R : ℝ => 2 * Q ^ 2 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hQ2 : Tendsto (fun R : ℝ => Q ^ 2 / R ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have h2 : Tendsto (fun R : ℝ => Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun R : ℝ => 1 - 2 * M / R + Q ^ 2 / R ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add hQ2
    have := (Real.continuous_sqrt.tendsto 1).comp h4
    simpa [Function.comp_def, Real.sqrt_one] using this
  have h3 : Tendsto (fun R : ℝ =>
        (4 * M - 2 * Q ^ 2 / R) / (1 + Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2))
          - 3 * M + Q ^ 2 / R) atTop
      (𝓝 ((4 * M - 0) / (1 + 1) - 3 * M + 0)) :=
    (((tendsto_const_nhds.sub hQ1').div (tendsto_const_nhds.add h2)
      (by norm_num)).sub tendsto_const_nhds).add hQ1
  have hv : (4 * M - 0) / (1 + 1) - 3 * M + 0 = -M := by ring1
  rw [hv] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * M)] with R hR
  exact (rn_integrand M Q R hM hR).symm

/-- S2d-1（定理・中）：RN の境界の項 −(1/8π)·β·4π·√f R²(K − K₀) は R → ∞ で βM/2 に近づく。
    仮定：M > 0 -/
theorem rn_boundary_action (M Q β : ℝ) (hM : 0 < M) :
    Tendsto (fun R => -(1 / (8 * π)) * (β * (4 * π))
      * (2 * R * (1 - 2 * M / R + Q ^ 2 / R ^ 2)
        + R ^ 2 * (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2
        - 2 * R * Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2))) atTop (𝓝 (β * M / 2)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hv : -(1 / (8 * π)) * (β * (4 * π)) * (-M) = β * M / 2 := by
    first | (field_simp; ring1) | (field_simp; done)
  rw [← hv]
  exact tendsto_const_nhds.mul (rn_integrand_limit M Q hM)

/-- 補題（計算・軽）：∫_{r₊}^∞ dr/r² = 1/r₊。仮定：r₊ > 0 -/
theorem rn_int_inv_sq (rp : ℝ) (hp : 0 < rp) : ∫ r in Set.Ioi rp, (r ^ 2)⁻¹ = rp⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hp
  have e : ∫ r in Set.Ioi rp, (r ^ 2)⁻¹ = ∫ r in Set.Ioi rp, r ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 ≤ r := le_of_lt (lt_trans hp hr)
    show (r ^ 2)⁻¹ = r ^ (-2 : ℝ)
    rw [Real.rpow_neg hr0, Real.rpow_two]
  rw [e, h]
  norm_num [Real.rpow_neg_one]

/-- S2d-2（計算・中）：RN の Maxwell 体積項は −βΦQ/2（Φ = Q/r₊）。
    F² = −2Q²/r⁴ の同定、√g の動径部分 r²、τ と角度の積分 β·4π は入力として型に置き、
    動径積分の評価を証明する。仮定：r₊ > 0 -/
theorem rn_maxwell_volume (β rp Q : ℝ) (hp : 0 < rp) :
    1 / (16 * π) * (β * (4 * π)) * (∫ r in Set.Ioi rp, -2 * Q ^ 2 / r ^ 4 * r ^ 2)
      = -(β * (Q / rp) * Q / 2) := by
  have e : ∫ r in Set.Ioi rp, -2 * Q ^ 2 / r ^ 4 * r ^ 2
      = ∫ r in Set.Ioi rp, (-2 * Q ^ 2) * (r ^ 2)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (lt_trans hp hr).ne'
    show -2 * Q ^ 2 / r ^ 4 * r ^ 2 = (-2 * Q ^ 2) * (r ^ 2)⁻¹
    field_simp <;> ring
  rw [e, integral_mul_left, rn_int_inv_sq rp hp]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hrp : rp ≠ 0 := hp.ne'
  field_simp <;> ring

/-- S2d-3（組立て・中）：境界の項（R → ∞）と Maxwell 体積項の和は I = (β/2)(M − ΦQ)
    （Φ = Q/r₊）に近づく。重力の体積の項はスカラー曲率 0（`rn_scalar_flat`）で消える。
    仮定：M > 0、r₊ > 0。M・Q・r₊ の地平線の関係は極限の値には使わない -/
theorem rn_euclidean_action (M Q rp β : ℝ) (hM : 0 < M) (hp : 0 < rp) :
    Tendsto (fun R => -(1 / (8 * π)) * (β * (4 * π))
        * (2 * R * (1 - 2 * M / R + Q ^ 2 / R ^ 2)
          + R ^ 2 * (2 * M / R ^ 2 - 2 * Q ^ 2 / R ^ 3) / 2
          - 2 * R * Real.sqrt (1 - 2 * M / R + Q ^ 2 / R ^ 2))
      + 1 / (16 * π) * (β * (4 * π)) * (∫ r in Set.Ioi rp, -2 * Q ^ 2 / r ^ 4 * r ^ 2))
      atTop (𝓝 (β / 2 * (M - (Q / rp) * Q))) := by
  have h := (rn_boundary_action M Q β hM).add
    (tendsto_const_nhds (x := 1 / (16 * π) * (β * (4 * π))
      * (∫ r in Set.Ioi rp, -2 * Q ^ 2 / r ^ 4 * r ^ 2)))
  have hv : β * M / 2
        + 1 / (16 * π) * (β * (4 * π)) * (∫ r in Set.Ioi rp, -2 * Q ^ 2 / r ^ 4 * r ^ 2)
      = β / 2 * (M - (Q / rp) * Q) := by
    rw [rn_maxwell_volume β rp Q hp]
    ring1
  rw [hv] at h
  exact h

end CFT.GHY
