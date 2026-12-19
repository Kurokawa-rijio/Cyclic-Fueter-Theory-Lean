/-
  S 枠 S2c：Schwarzschild の Euclid 作用の体積の項は 0（真空でスカラー曲率が 0）。

  静的球対称 ds² = f dτ² + f⁻¹dR² + R²dΩ² のスカラー曲率を f の式
    𝓡 = −f″ − 4f′/R + 2(1 − f)/R²
  で表す（この式は入力。計量から導くことは Lean ではしていない。de Sitter f = 1 − R²/L² で 12/L² になることは確かめ算として下に置く）。
  f = 1 − 2M/R では f′ = 2M/R²、f″ = −4M/R³（実際の導関数として HasDerivAt で示す）なので 𝓡 = 0。
  したがって体積の項 −(1/16π)∫√g 𝓡 は 0 で、Euclid 作用は境界の項（S2b、βM/2）だけになる。
-/
import CFT.Quantum.SchwarzschildEuclideanAction

namespace CFT.GHY

/-- 静的球対称計量のスカラー曲率の f による式（入力：計量からの導出は含まない） -/
noncomputable def staticScalar (f f' f'' R : ℝ) : ℝ := -f'' - 4 * f' / R + 2 * (1 - f) / R ^ 2

/-- 確かめ算（計算・軽）：de Sitter f = 1 − R²/L² で 𝓡 = 12/L²。仮定：R ≠ 0、L ≠ 0 -/
theorem staticScalar_deSitter (R L : ℝ) (hR : R ≠ 0) (hL : L ≠ 0) :
    staticScalar (1 - R ^ 2 / L ^ 2) (-2 * R / L ^ 2) (-2 / L ^ 2) R = 12 / L ^ 2 := by
  unfold staticScalar
  first | (field_simp; ring1) | (field_simp; done)

/-- S2c-1（計算・軽）：f = 1 − 2M/R の一階微分は 2M/R²。仮定：R ≠ 0 -/
theorem schwarzschild_f_deriv (M R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 - 2 * M / x) (2 * M / R ^ 2) R := by
  have h := ((hasDerivAt_id R).inv hR).const_mul (2 * M)
  have h2 := (hasDerivAt_const R (1 : ℝ)).sub h
  convert h2 using 1
  · funext x; simp [div_eq_mul_inv]
  · first | (simp only [id_eq]; field_simp; done) | (simp only [id_eq]; field_simp; ring1)
      | (field_simp; done) | (field_simp; ring1) | (simp; field_simp; ring1)

/-- S2c-2（計算・軽）：f′ = 2M/R² の微分は −4M/R³。仮定：R ≠ 0 -/
theorem schwarzschild_f'_deriv (M R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun x : ℝ => 2 * M / x ^ 2) (-4 * M / R ^ 3) R := by
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * R) R := by
    simpa using hasDerivAt_pow 2 R
  have h := (hp.inv (pow_ne_zero 2 hR)).const_mul (2 * M)
  convert h using 1
  · funext x; simp [div_eq_mul_inv]
  · first | (field_simp; ring1) | (field_simp; done) | (simp; field_simp; ring1)

/-- S2c（計算・中）：f = 1 − 2M/R の実際の一階・二階微分を入れると、スカラー曲率の式は 0（真空）。
    仮定：R ≠ 0。スカラー曲率の f による式は入力 -/
theorem schwarzschild_scalar_flat (M R : ℝ) (hR : R ≠ 0) :
    ∃ f1 f2 : ℝ, HasDerivAt (fun x : ℝ => 1 - 2 * M / x) f1 R ∧
      HasDerivAt (fun x : ℝ => 2 * M / x ^ 2) f2 R ∧ f1 = 2 * M / R ^ 2 ∧
      staticScalar (1 - 2 * M / R) f1 f2 R = 0 := by
  refine ⟨2 * M / R ^ 2, -4 * M / R ^ 3, schwarzschild_f_deriv M R hR,
    schwarzschild_f'_deriv M R hR, rfl, ?_⟩
  unfold staticScalar
  first | (field_simp; ring1) | (field_simp; done)

end CFT.GHY
