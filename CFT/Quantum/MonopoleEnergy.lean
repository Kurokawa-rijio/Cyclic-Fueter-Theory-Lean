/-
  XI.7-B の 3 段目:Prasad–Sommerfield 解のエネルギー 4π と、遠方での磁場の流束

  エネルギー密度 e = (1/4) F_ij^a F_ij^a + (1/2) (D_i φ)^a (D_i φ)^a は、B = −Dφ を使うと (D_i φ)^a (D_i φ)^a に等しく、
    r² e = d/dr [(1 − W²) h]
  となる。(1 − W²) h は中心で 0、遠方で 1 なので、全エネルギーは 4π。

  定理:
    * eDen_dphi:e = Σ (D_i φ^a)²
    * eDen_eq:e = 2α(r²)² + (α(r²) + r²β(r²))²(α、β は MonopoleYangMills の alF、beF)
    * radE_hasDerivAt:d/dr [(1 − W²) h] = r² e(e を r で書いた radE について)
    * energy_eq:∫_{ℝ³} e = 4π(ルベーグ測度での積分。eDen_integrable:可積分)
    * flux_eq, flux_tendsto:半径 R の球面を外向きに通る Σ_i n_i φ^a B_i^a の流束は −4π (1 − W(R)²) h(R)、
      R → ∞ で −4π(向きは B = −Dφ の符号から。φ を −φ に変えると +4π)
    * higgs_norm, higgs_dir:|φ|² = h(r)²、x ≠ 0 で φ^a/|φ| = x_a/r(はりねずみ形)
    * higgs_far, psW_far:|x| → ∞ で |φ|² → 1、W → 0

  断り:平坦な ℝ³、時間によらない場、Higgs のポテンシャルが 0、結合定数と Higgs の遠方の値は 1。
  磁荷を写像度(整数)と結びつけるところは示していない。
  この解のエネルギーの値だけで、同じ磁荷をもつほかの配位と比べた最小性は示していない。重力は入っていない。
-/
import CFT.Quantum.MonopoleYangMills
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace CFT.PsMonopole

open Filter Topology Set MeasureTheory
open scoped ContDiff

/-! ### 動径の式 -/

/-- W = 1 − r²P(r²)(すべての r) -/
theorem psW_proP (r : ℝ) : psW r = 1 - r ^ 2 * proP (r ^ 2) := by
  have h := T_sq_ne r
  have h2 := T_eq (r ^ 2)
  rw [psW, proP, eq_sub_iff_add_eq, inv_eq_one_div, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq h]
  exact h2.symm

/-- エネルギー密度を r で書いた形 -/
noncomputable def radE (r : ℝ) : ℝ := 2 * alF (r ^ 2) ^ 2 + (alF (r ^ 2) + r ^ 2 * beF (r ^ 2)) ^ 2

/-- d/dr [(1 − W²) h] = r² e -/
theorem radE_hasDerivAt (r : ℝ) :
    HasDerivAt (fun t => (1 - psW t ^ 2) * psh t) (r ^ 2 * radE r) r := by
  have hh : HasDerivAt psh (deriv psh r) r :=
    ((psh_contDiff.differentiable (by simp)) r).hasDerivAt
  have h := (((psW_deriv r).pow 2).const_sub 1).mul hh
  convert h using 1
  have e1 := psh_deriv r
  have e2 : alF (r ^ 2) + r ^ 2 * beF (r ^ 2) = 2 * proP (r ^ 2) - r ^ 2 * proP (r ^ 2) ^ 2 :=
    al_be (sq_nonneg r)
  have e3 : r * alF (r ^ 2) = psW r * psh r := by
    rw [alF, psW_proP, ← proQ_eq]; ring
  have e4 : r ^ 2 * (2 * proP (r ^ 2) - r ^ 2 * proP (r ^ 2) ^ 2) = 1 - psW r ^ 2 := by
    rw [psW_proP]; ring
  rw [radE, e2]
  generalize 2 * proP (r ^ 2) - r ^ 2 * proP (r ^ 2) ^ 2 = g at *
  generalize alF (r ^ 2) = al at *
  generalize deriv psh r = d at *
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  linear_combination 2 * (r * al + psW r * psh r) * e3 + (g + d) * e4 - g * e1

theorem flux_fun_tendsto : Tendsto (fun t => (1 - psW t ^ 2) * psh t) atTop (𝓝 1) := by
  have h := ((psW_tendsto.pow 2).const_sub 1).mul psh_tendsto
  simpa using h

theorem radE_nonneg (r : ℝ) : 0 ≤ radE r := by unfold radE; positivity

theorem radE_integral : ∫ r in Ioi (0 : ℝ), r ^ 2 * radE r = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun r _ => radE_hasDerivAt r)
    (fun r _ => mul_nonneg (sq_nonneg r) (radE_nonneg r)) flux_fun_tendsto
  rw [h, ps_centre.1, ps_centre.2]; norm_num

/-! ### エネルギー -/

/-- エネルギー密度 (1/4) F_ij^a F_ij^a + (1/2) (D_i φ)^a (D_i φ)^a -/
noncomputable def eDen (x : Fin 3 → ℝ) : ℝ :=
  (1 / 4) * ∑ i, ∑ j, ∑ a, fieldF gauA i j a x ^ 2 + (1 / 2) * ∑ i, ∑ a, covD gauA higgs i a x ^ 2

/-- e = Σ (D_i φ^a)² -/
theorem eDen_dphi (x : Fin 3 → ℝ) : eDen x = ∑ i, ∑ a, covD gauA higgs i a x ^ 2 := by
  unfold eDen
  simp only [fieldF_eq]
  generalize covD gauA higgs = D
  simp [eps3, Fin.sum_univ_three]
  ring

theorem eDen_eq (x : Fin 3 → ℝ) :
    eDen x = 2 * alF (rsq x) ^ 2 + (alF (rsq x) + rsq x * beF (rsq x)) ^ 2 := by
  rw [eDen_dphi]
  simp only [dphi_eq]
  generalize alF (rsq x) = al
  generalize beF (rsq x) = be
  unfold rsq
  simp [ev_apply, Fin.sum_univ_three]
  ring

/-- ユークリッド空間 -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem rsq_norm (y : E3) : rsq (fun i => y i) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [rsq, Fin.sum_univ_three]

theorem ball_toReal : (volume (Metric.ball (0 : E3) 1)).toReal = Real.pi * 4 / 3 := by
  rw [EuclideanSpace.volume_ball_fin_three]
  simp
  positivity

/-- 全エネルギーは 4π -/
theorem energy_eq : ∫ x, eDen x = 4 * Real.pi := by
  have h1 := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)).integral_comp' eDen
  have h2 : ∀ y : E3, eDen (EuclideanSpace.measurableEquiv (Fin 3) y) = radE ‖y‖ := by
    intro y
    have e : rsq (EuclideanSpace.measurableEquiv (Fin 3) y) = ‖y‖ ^ 2 := rsq_norm y
    rw [eDen_eq, e, radE]
  rw [← h1]
  simp only [h2]
  rw [integral_fun_norm_addHaar volume radE, finrank_euclideanSpace_fin, ball_toReal]
  have h3 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • radE y = 1 := by
    simpa [smul_eq_mul] using radE_integral
  rw [h3, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- エネルギー密度は可積分 -/
theorem eDen_integrable : Integrable eDen := by
  by_contra h
  have h1 := energy_eq
  rw [integral_undef h] at h1
  have := Real.pi_pos
  linarith

/-! ### 磁場の流束 -/

/-- 半径 R の球面を外向きに通る Σ_a φ^a B^a の流束(R ≥ 0 のとき。R < 0 では式の符号が逆になる) -/
noncomputable def flux (R : ℝ) : ℝ :=
  R ^ 2 * ∫ n : Metric.sphere (0 : E3) 1,
    (∑ i, (n : E3) i * ∑ a, higgs a (fun j => R * (n : E3) j) * magB gauA i a (fun j => R * (n : E3) j))
      ∂(volume : Measure E3).toSphere

theorem flux_point (R : ℝ) (n : Metric.sphere (0 : E3) 1) :
    (∑ i, (n : E3) i * ∑ a, higgs a (fun j => R * (n : E3) j) * magB gauA i a (fun j => R * (n : E3) j))
      = -(R * proQ (R ^ 2) * (alF (R ^ 2) + R ^ 2 * beF (R ^ 2))) := by
  have hn : (n : E3) 0 ^ 2 + (n : E3) 1 ^ 2 + (n : E3) 2 ^ 2 = 1 := by
    have h := rsq_norm (n : E3)
    have h1 : ‖(n : E3)‖ = 1 := by simpa using n.2
    rw [h1, one_pow] at h
    exact h
  have hr : rsq (fun j => R * (n : E3) j) = R ^ 2 := by
    unfold rsq; linear_combination R ^ 2 * hn
  simp only [bogomolny, dphi_eq, higgs, hr]
  generalize alF (R ^ 2) = al
  generalize beF (R ^ 2) = be
  generalize proQ (R ^ 2) = Q
  simp [ev_apply, Fin.sum_univ_three]
  linear_combination (-(R * Q * al) - R ^ 3 * Q * be
    * ((n : E3) 0 ^ 2 + (n : E3) 1 ^ 2 + (n : E3) 2 ^ 2 + 1)) * hn

theorem flux_eq (R : ℝ) : flux R = -(4 * Real.pi) * ((1 - psW R ^ 2) * psh R) := by
  have hs : ((volume : Measure E3).toSphere univ).toReal = 4 * Real.pi := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_mul, ball_toReal]
    simp; ring
  unfold flux
  simp only [flux_point]
  rw [integral_const, hs, smul_eq_mul, al_be (sq_nonneg R), psW_proP, ← proQ_eq]
  ring

/-- 遠方での流束は −4π -/
theorem flux_tendsto : Tendsto flux atTop (𝓝 (-(4 * Real.pi))) := by
  have h := flux_fun_tendsto.const_mul (-(4 * Real.pi))
  rw [mul_one] at h
  exact h.congr fun R => (flux_eq R).symm

/-! ### 遠方の形 -/

/-- |φ|² = h(r)² -/
theorem higgs_norm (x : Fin 3 → ℝ) : ∑ a, higgs a x ^ 2 = psh √(rsq x) ^ 2 := by
  rw [← proQ_eq, Real.sq_sqrt (rsq_nonneg x), mul_pow, Real.sq_sqrt (rsq_nonneg x)]
  simp only [higgs, Fin.sum_univ_three]
  generalize proQ (rsq x) = Q
  unfold rsq; ring

/-- x ≠ 0 で φ^a/|φ| = x_a/r -/
theorem higgs_dir {x : Fin 3 → ℝ} (hx : 0 < rsq x) (a : Fin 3) :
    higgs a x / √(∑ b, higgs b x ^ 2) = x a / √(rsq x) := by
  have hr : 0 < √(rsq x) := Real.sqrt_pos.mpr hx
  have hh : 0 < psh √(rsq x) := (ps_bounds hr).2.2.1
  rw [higgs_norm, Real.sqrt_sq hh.le, div_eq_div_iff hh.ne' hr.ne', ← proQ_eq,
    Real.sq_sqrt (rsq_nonneg x), higgs]
  ring

theorem radius_tendsto : Tendsto (fun x : Fin 3 → ℝ => √(rsq x)) (cocompact _) atTop := by
  refine tendsto_atTop_mono (fun x => ?_) (tendsto_norm_cocompact_atTop (E := Fin 3 → ℝ))
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  unfold rsq
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  fin_cases i <;> simp <;> linarith

/-- |x| → ∞ で |φ|² → 1 -/
theorem higgs_far : Tendsto (fun x : Fin 3 → ℝ => ∑ a, higgs a x ^ 2) (cocompact _) (𝓝 1) := by
  have h := (psh_tendsto.comp radius_tendsto).pow 2
  rw [one_pow] at h
  exact h.congr fun x => (higgs_norm x).symm

/-- |x| → ∞ で W → 0 -/
theorem psW_far : Tendsto (fun x : Fin 3 → ℝ => psW √(rsq x)) (cocompact _) (𝓝 0) :=
  psW_tendsto.comp radius_tendsto

end CFT.PsMonopole
