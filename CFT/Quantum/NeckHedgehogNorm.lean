/-
  XV.22（10）：L² ノルムの対応（体積要素を含む）。

  η を固定した断面の計量は a²dρ² + ℓ²dΩ² = (ℓ/|x|)²dx²（a = ℓ/sin ρ、|x| = tan(ρ/2)）。体積要素は、球面の枠では aℓ² sin θ dρdθdφ、
  直交座標では (ℓ/|x|)³d³x で、変数変換 x = tan(ρ/2)x̂ で一致する。成分の 2 乗の和が U で 2 倍になる（`Ut_norm`）ので
      2∫(ℓ/|x|)³|Ψ|²d³x = ∫_{(0, π)×(0, π)×(0, 2π)} |UΨ|² aℓ² sin θ dρdθdφ
  が成り立つ（`xv22_norm`）。どちらも 3 次元の積分一つで、値は [0, ∞]（一方が有限 ⇔ 他方が有限）。Ψ(η, ·) が可測なら、普通の L² ノルムの等式。
  体積要素は式で与えたもので、計量からの導出は述べていない。
-/
import CFT.Quantum.NeckHedgehogFields
import CFT.Quantum.Q3SphericalFubini

namespace CFT.NeckDirac

set_option maxHeartbeats 2000000

open Real MeasureTheory CFT.TwistDirac Set CFT.Q3

/-- (0, π) × (0, π) × (0, 2π)（定義）：(ρ, θ, φ) の範囲 -/
def Pb : Set (Fin 3 → ℝ) := {y | 0 < y 0 ∧ y 0 < π ∧ 0 < y 1 ∧ y 1 < π ∧ 0 < y 2 ∧ y 2 < 2 * π}

/-- (ρ, θ, φ) ↦ (tan(ρ/2), θ, φ)（定義） -/
noncomputable def Km (y : Fin 3 → ℝ) : Fin 3 → ℝ := ![Sn (y 0), y 1, y 2]

theorem Pb_meas : MeasurableSet Pb := by
  have m : ∀ i : Fin 3, Measurable fun y : Fin 3 → ℝ => y i := fun i => measurable_pi_apply i
  have e : Pb = {y : Fin 3 → ℝ | 0 < y 0} ∩ ({y | y 0 < π} ∩ ({y | 0 < y 1} ∩ ({y | y 1 < π} ∩ ({y | 0 < y 2} ∩ {y | y 2 < 2 * π})))) := rfl
  rw [e]
  exact (measurableSet_lt measurable_const (m 0)).inter ((measurableSet_lt (m 0) measurable_const).inter ((measurableSet_lt measurable_const (m 1)).inter
    ((measurableSet_lt (m 1) measurable_const).inter ((measurableSet_lt measurable_const (m 2)).inter (measurableSet_lt (m 2) measurable_const)))))

theorem Km_image : Km '' Pb = q3Box := by
  ext x
  constructor
  · rintro ⟨y, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
    exact ⟨(neck_radial one_pos ⟨h1, h2⟩).1, h3, h4, h5, h6⟩
  · rintro ⟨h1, h3, h4, h5, h6⟩
    have r := rho_mem h1
    refine ⟨![2 * arctan (x 0), x 1, x 2], ⟨r.1, r.2, h3, h4, h5, h6⟩, ?_⟩
    funext i
    fin_cases i
    · exact Sn_rho (x 0)
    · rfl
    · rfl

theorem Km_inj : InjOn Km Pb := by
  intro x hx y hy h
  have h0 : Sn (x 0) = Sn (y 0) := congrFun h 0
  have h1 : x 1 = y 1 := congrFun h 1
  have h2 : x 2 = y 2 := congrFun h 2
  have rx : 2 * arctan (Sn (x 0)) = x 0 := (neck_radial one_pos ⟨hx.1, hx.2.1⟩).2.2.1
  have ry : 2 * arctan (Sn (y 0)) = y 0 := (neck_radial one_pos ⟨hy.1, hy.2.1⟩).2.2.1
  funext i
  fin_cases i
  · show x 0 = y 0
    rw [← rx, h0, ry]
  · exact h1
  · exact h2

/-- Km の微分（定義） -/
noncomputable def Kd (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => (![Sn (y 0) / sin (y 0), 1, 1] : Fin 3 → ℝ) i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

theorem Kd_det (y : Fin 3 → ℝ) : (Kd y).det = Sn (y 0) / sin (y 0) := by
  have e : ((Kd y : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = Matrix.toLin' (Matrix.diagonal ![Sn (y 0) / sin (y 0), 1, 1]) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rfl
  show LinearMap.det ((Kd y : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = _
  rw [e, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
  show Sn (y 0) / sin (y 0) * 1 * 1 = _
  rw [mul_one, mul_one]

theorem Km_deriv {y : Fin 3 → ℝ} (hy : y ∈ Pb) : HasFDerivAt Km (Kd y) y := by
  have p : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := fun i => hasFDerivAt_apply i y
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · have d := (neck_radial one_pos ⟨hy.1, hy.2.1⟩).2.1
    refine (d.comp_hasFDerivAt y (p 0)).congr_fderiv ?_
    ext v
    show tan (y 0 / 2) * (1 / sin (y 0)) / 1 * _ = Sn (y 0) / sin (y 0) * _
    unfold Sn
    ring_nf
    try rfl
  · refine (p 1).congr_fderiv ?_
    ext v
    exact (one_mul _).symm
  · refine (p 2).congr_fderiv ?_
    ext v
    exact (one_mul _).symm

/-- 定理（重）：変数変換 ∫F d³x = ∫∫∫ F(tan(ρ/2)x̂) |x|³ sin θ/sin ρ dρdθdφ -/
theorem cart_change (F : (Fin 3 → ℝ) → ENNReal) :
    ∫⁻ x, F x = ∫⁻ y in Pb, ENNReal.ofReal (Sn (y 0) ^ 3 * sin (y 1) / sin (y 0)) * F (Xs (Sn (y 0)) (y 1) (y 2)) := by
  have hae : ∀ᵐ y ∂(volume : Measure (Fin 3 → ℝ)), y ∈ q3SphShift 0 '' q3Box := ae_iff.2 q3SphShift_image_compl_null
  have hrest : (volume : Measure (Fin 3 → ℝ)).restrict (q3SphShift 0 '' q3Box) = volume := Measure.restrict_eq_self_of_ae_mem hae
  have s0 : ∀ x, q3SphShift 0 x = Xs (x 0) (x 1) (x 2) := fun x => by
    show q3Sph x + (0 : ℝ) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = _
    rw [zero_smul, add_zero]
    funext i
    fin_cases i
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
    · rfl
  have st1 : ∫⁻ x, F x = ∫⁻ x in q3Box, ENNReal.ofReal |(q3SphDeriv x).det| * F (q3SphShift 0 x) := by
    rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume q3Box_measurable (fun x _ => q3SphShift_hasFDerivWithinAt 0 x) (q3SphShift_injOn 0), hrest]
  have st2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Pb_meas (fun y hy => (Km_deriv hy).hasFDerivWithinAt) Km_inj
    (fun x => ENNReal.ofReal |(q3SphDeriv x).det| * F (q3SphShift 0 x))
  rw [Km_image] at st2
  rw [st1, st2]
  refine setLIntegral_congr_fun Pb_meas (Filter.Eventually.of_forall fun y hy => ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  have S0 : 0 < Sn (y 0) := (neck_radial one_pos ⟨h1, h2⟩).1
  have sρ := sin_pos_of_mem_Ioo ⟨h1, h2⟩
  have sθ := sin_pos_of_mem_Ioo ⟨h3, h4⟩
  have hdet : |(q3SphDeriv (Km y)).det| = Sn (y 0) ^ 2 * sin (y 1) := by
    have h := q3Sph_abs_det_fderiv (Km y) S0 h3 h4
    rwa [(q3Sph_hasFDerivAt (Km y)).fderiv] at h
  beta_reduce
  rw [hdet, Kd_det, abs_of_pos (div_pos S0 sρ), s0, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos S0 sρ).le]
  congr 2
  ring

/-- XV.22（定理・重・主）：L² ノルムの対応。左は直交座標（体積要素 (ℓ/|x|)³d³x）、右は球面の枠（体積要素 aℓ² sin θ dρdθdφ、a = ℓ/sin ρ） -/
theorem xv22_norm {l : ℝ} (hl : 0 < l) (Ψ : ℝ × (Fin 3 → ℝ) → V2 × V2) (η : ℝ) :
    2 * ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal ((l / nr x) ^ 3 * (∑ i, ∑ j, Complex.normSq ((Ψ (η, x)).1 i j) + ∑ i, ∑ j, Complex.normSq ((Ψ (η, x)).2 i j)))
      = ∫⁻ y in Pb, ENNReal.ofReal (l / sin (y 0) * l ^ 2 * sin (y 1) * ∑ k, ∑ i, ∑ s, Complex.normSq (UF Sn Ψ ((η, y 0), (y 1, y 2)) k i s)) := by
  rw [cart_change, ← lintegral_const_mul' _ _ ENNReal.two_ne_top]
  refine setLIntegral_congr_fun Pb_meas (Filter.Eventually.of_forall fun y hy => ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  have S0 : 0 < Sn (y 0) := (neck_radial one_pos ⟨h1, h2⟩).1
  have sρ := sin_pos_of_mem_Ioo ⟨h1, h2⟩
  have sθ := sin_pos_of_mem_Ioo ⟨h3, h4⟩
  have u := Ut_norm (y 1) (y 2) (Ψ (η, Xs (Sn (y 0)) (y 1) (y 2)))
  beta_reduce
  rw [nr_Xs S0]
  show _ = ENNReal.ofReal (l / sin (y 0) * l ^ 2 * sin (y 1) * ∑ k, ∑ i, ∑ s, Complex.normSq (Ut (y 1) (y 2) (Ψ (η, Xs (Sn (y 0)) (y 1) (y 2))) k i s))
  rw [u]
  generalize (∑ i, ∑ j, Complex.normSq ((Ψ (η, Xs (Sn (y 0)) (y 1) (y 2))).1 i j) + ∑ i, ∑ j, Complex.normSq ((Ψ (η, Xs (Sn (y 0)) (y 1) (y 2))).2 i j)) = N
  have e2 : (2 : ENNReal) = ENNReal.ofReal 2 := by rw [ENNReal.ofReal_ofNat]
  rw [e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  have := S0.ne'
  field_simp
  ring

theorem xv22_norm_nonempty : hyp% xv22_norm := ⟨1, one_pos, fun _ => 0, 0, trivial⟩

end CFT.NeckDirac

