/-
Q3:水素原子 ― 第48段(波束上の期待値としての古典対応・第15段:
⟨x̂⟩ の 3 次元期待値への接続)

等方的な場合 σ₀=σ₁=σ₂=σ, a = |x₀| について、3次元ガウス波束の
単位ベクトル期待値 ⟨x̂⟩ = ∫ (x/|x|)·密度 dx は、x₀ を z 軸に取ると
  成分 2: ⟨x₂/|x|⟩ = g(a, σ) (第47段の 1 次元核)
  成分 0, 1: φ 対称性により 0
となり、一般の中心では回転により ⟨x̂⟩ = g(a, σ)·(x₀/a) になる。
第47段の 1 次元核 (角積分・動径組立て) と第43〜46段の球座標の
変更変数+Fubini の組立てを組み合わせる。⟨A'⟩ = ⟨sym⟩ - ⟨r̂⟩ の
組立てと作用素ノルムでの一様な極限は次段以降。
sympy/scipy による照合 (/tmp/q3_48_sympy.py): 球座標での三重積分で
5 点の (a,σ) について成分 2 と g の差 ~1e-11、成分 0・1 は ~1e-17。
一般の中心 x₀=(1,2,3) でも g·(x₀/a) との差 ~1e-12。
フロートの桁は証明に使わず、Lean の定理が本体。
-/
import CFT.Quantum.Q3SphericalFubini
import CFT.Quantum.Q3UnitVectorMean

open Real MeasureTheory
open scoped Topology

namespace CFT.Q3

/-- ⟨x̂⟩ の被積分関数: 成分 i の単位ベクトル × 密度 -/
noncomputable def q3UnitVecIntegrand (σ : ℝ) (x₀ : Fin 3 → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (x i / Real.sqrt (∑ j, (x j) ^ 2)) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) *
    Real.exp (-(∑ j, (x j - x₀ j) ^ 2) / (2 * σ ^ 2))

/-- ⟨x̂⟩ の被積分関数は可積分 (|xᵢ/|x|| ≤ 1 により密度で支配される) -/
theorem q3_unitVec_integrable {σ : ℝ} (hσ : 0 < σ) (x₀ : Fin 3 → ℝ) (i : Fin 3) :
    Integrable (q3UnitVecIntegrand σ x₀ i) volume := by
  have hCpos : (0 : ℝ) < (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hgauss := q3_gauss_integrable hσ x₀
  have hdom : Integrable
      (fun y : Fin 3 → ℝ => (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2))) volume :=
    hgauss.const_mul _
  apply Integrable.mono' hdom _ _
  · have hmeas : Measurable (q3UnitVecIntegrand σ x₀ i) := by
      unfold q3UnitVecIntegrand
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards with y
    have hfac : |y i / Real.sqrt (∑ j, (y j) ^ 2)| ≤ 1 := by
      by_cases hS : (∑ j, (y j) ^ 2) = 0
      · have hyi : y i = 0 := by
          have hle : (y i) ^ 2 ≤ ∑ j, (y j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
          rw [hS] at hle
          exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hle (sq_nonneg _))
        rw [hyi, hS, Real.sqrt_zero]
        simp
      · have hSpos : 0 < ∑ j, (y j) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (y j))) (Ne.symm hS)
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
          div_le_one (Real.sqrt_pos.mpr hSpos)]
        have hle : (y i) ^ 2 ≤ ∑ j, (y j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        calc |y i| = Real.sqrt ((y i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (∑ j, (y j) ^ 2) := Real.sqrt_le_sqrt hle
    have hexp : Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (2 * σ ^ 2))
        ≤ Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) := by
      have hsplit : Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (2 * σ ^ 2))
          = Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2))
            * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      rw [hsplit]
      have hle1 : Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        apply div_nonpos_of_nonpos_of_nonneg
        · exact neg_nonpos.mpr (Finset.sum_nonneg (fun j _ => sq_nonneg (y j - x₀ j)))
        · positivity
      calc Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2))
              * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2))
          ≤ Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
        _ = Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) := mul_one _
    have hbound : ‖q3UnitVecIntegrand σ x₀ i y‖
        ≤ (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) := by
      simp only [Real.norm_eq_abs]
      unfold q3UnitVecIntegrand
      calc |y i / Real.sqrt (∑ j, (y j) ^ 2) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
              * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (2 * σ ^ 2))|
          = |y i / Real.sqrt (∑ j, (y j) ^ 2)| * ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
              * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (2 * σ ^ 2))) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hCpos.le,
              abs_of_nonneg (Real.exp_pos _).le, mul_assoc]
        _ ≤ 1 * ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
              * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2))) :=
            mul_le_mul hfac (mul_le_mul_of_nonneg_left hexp hCpos.le)
              (mul_nonneg hCpos.le (Real.exp_pos _).le) zero_le_one
        _ = (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
              * Real.exp (-(∑ j, (y j - x₀ j) ^ 2) / (4 * σ ^ 2)) := one_mul _
    exact hbound

/-- 箱の上の被積分関数 (変更変数後・成分 i) -/
noncomputable def q3UnitBoxIntegrand (a σ : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 * Real.sin (x 1) *
    ((q3SphShift a x) i / Real.sqrt ((x 0) ^ 2 + a ^ 2 + 2 * a * (x 0) * Real.cos (x 1)))
    * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-(x 0) ^ 2 / (2 * σ ^ 2))

/-- 変更変数後の被積分関数の各点での形 -/
theorem q3UnitBoxIntegrand_eq {a σ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ q3Box) (i : Fin 3) :
    |(q3SphDeriv x).det| • q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
        i (q3SphShift a x)
      = q3UnitBoxIntegrand a σ i x := by
  obtain ⟨hx0, hx1, hx1', hx2, hx2'⟩ := hx
  have hdet : |(q3SphDeriv x).det| = (x 0) ^ 2 * Real.sin (x 1) := by
    have h := q3Sph_abs_det_fderiv x hx0 hx1 hx1'
    rwa [(q3Sph_hasFDerivAt x).fderiv] at h
  have hnorm1 : ∑ j, ((q3SphShift a x) j) ^ 2
      = (x 0) ^ 2 + a ^ 2 + 2 * a * (x 0) * Real.cos (x 1) := by
    show ∑ j, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = _
    exact q3Sph_add_axis_sq x a
  have hnorm2 : ∑ j, ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2
      = (x 0) ^ 2 := by
    have e : (fun j => ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2)
        = fun j => (q3Sph x j) ^ 2 := by
      funext j
      show ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j
          - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = (q3Sph x j) ^ 2
      rw [Pi.add_apply, add_sub_cancel_right]
    rw [e]
    exact q3Sph_norm_sq x
  unfold q3UnitVecIntegrand q3UnitBoxIntegrand
  rw [hdet, hnorm1, hnorm2, smul_eq_mul]
  ring

/-- 球座標への変更変数: 3次元期待値は箱の上の積分になる (成分 i) -/
theorem q3_unitVec_change_vars {a σ : ℝ} (i : Fin 3) :
    ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i y
      = ∫ x in q3Box, q3UnitBoxIntegrand a σ i x := by
  have hae : ∀ᵐ y ∂(volume : Measure (Fin 3 → ℝ)), y ∈ q3SphShift a '' q3Box := by
    rw [MeasureTheory.ae_iff]
    have hset : {y : Fin 3 → ℝ | ¬ y ∈ q3SphShift a '' q3Box}
        = (q3SphShift a '' q3Box)ᶜ := rfl
    rw [hset]
    exact q3SphShift_image_compl_null
  have hrest : (volume : Measure (Fin 3 → ℝ)).restrict (q3SphShift a '' q3Box) = volume :=
    MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae
  calc ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i y
      = ∫ y in q3SphShift a '' q3Box,
          q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i y := by
        show ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i y
            ∂volume
          = ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i y
            ∂(volume.restrict (q3SphShift a '' q3Box))
        rw [hrest]
    _ = ∫ x in q3Box, |(q3SphDeriv x).det| • q3UnitVecIntegrand σ
          (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i (q3SphShift a x) :=
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
          q3Box_measurable (fun x _ => q3SphShift_hasFDerivWithinAt a x)
          (q3SphShift_injOn a) _
    _ = ∫ x in q3Box, q3UnitBoxIntegrand a σ i x :=
        MeasureTheory.setIntegral_congr_fun q3Box_measurable
          (fun x hx => q3UnitBoxIntegrand_eq hx i)

/-- 変更変数の可積分性: 箱上の被積分関数は可積分 (成分 i) -/
theorem q3_unit_box_integrableOn {a σ : ℝ} (hσ : 0 < σ) (i : Fin 3) :
    IntegrableOn (q3UnitBoxIntegrand a σ i) q3Box volume := by
  have hg : IntegrableOn (q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i)
      (q3SphShift a '' q3Box) volume :=
    (q3_unitVec_integrable hσ _ i).integrableOn
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
    (f := q3SphShift a) (f' := q3SphDeriv) (s := q3Box)
    (g := q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i)
    q3Box_measurable (fun x _ => q3SphShift_hasFDerivWithinAt a x) (q3SphShift_injOn a)
  have h2 : IntegrableOn (fun x => |(q3SphDeriv x).det|
      • q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i (q3SphShift a x))
      q3Box volume := hiff.mp hg
  apply IntegrableOn.congr_fun h2 _ q3Box_measurable
  intro x hx
  exact q3UnitBoxIntegrand_eq hx i

/-- (r, θ, φ) での被積分関数の値 (成分 2) -/
theorem q3_unitBoxIntegrand_vec_two {a σ r θ φ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (hφ : 0 < φ) (hφ' : φ < 2 * Real.pi) :
    q3UnitBoxIntegrand a σ 2 (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)))
      = r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
          / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
        * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
  set x : Fin 3 → ℝ := Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) with hx
  have hx0 : x 0 = r := q3_insertNth_zero r _
  have hx1 : x 1 = θ := by
    show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) 1 = θ
    rw [q3_insertNth_one]
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_zero]
  have hx2 : x 2 = φ := by
    show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) 2 = φ
    rw [q3_insertNth_two]
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_one, Fin.cons_zero]
  have hxmem : x ∈ q3Box := by
    show 0 < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi
    rw [hx0, hx1, hx2]
    exact ⟨hr, hθ, hθ', hφ, hφ'⟩
  rw [← q3UnitBoxIntegrand_eq hxmem, smul_eq_mul]
  have hdet : |(q3SphDeriv x).det| = r ^ 2 * Real.sin θ := by
    have h := q3Sph_abs_det_fderiv x (by rwa [hx0]) (by rwa [hx1]) (by rwa [hx1])
    rwa [(q3Sph_hasFDerivAt x).fderiv, hx0, hx1] at h
  rw [hdet]
  unfold q3UnitVecIntegrand
  have hnorm1 : ∑ j, ((q3SphShift a x) j) ^ 2
      = r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ := by
    show ∑ j, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = _
    rw [q3Sph_add_axis_sq, hx0, hx1]
  have hnorm2 : ∑ j, ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2
      = r ^ 2 := by
    have e : (fun j => ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2)
        = fun j => (q3Sph x j) ^ 2 := by
      funext j
      show ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j
          - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = (q3Sph x j) ^ 2
      rw [Pi.add_apply, add_sub_cancel_right]
    rw [e, q3Sph_norm_sq, hx0]
  have hcomp : (q3SphShift a x) 2 = r * Real.cos θ + a := by
    show (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 2 = _
    rw [Pi.add_apply, q3Sph_apply_two, hx0, hx1]
    simp [Pi.smul_apply]
  rw [hnorm1, hnorm2, hcomp]
  rw [show r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ
      = r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2 from by ring]
  ring

/-- (r, θ, φ) での被積分関数の値 (成分 0: cos φ が外に出る) -/
theorem q3_unitBoxIntegrand_vec_zero {a σ r θ φ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (hφ : 0 < φ) (hφ' : φ < 2 * Real.pi) :
    q3UnitBoxIntegrand a σ 0 (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)))
      = (r ^ 2 * Real.sin θ * (r * Real.sin θ
          / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
          * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * Real.cos φ := by
  set x : Fin 3 → ℝ := Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) with hx
  have hx0 : x 0 = r := q3_insertNth_zero r _
  have hx1 : x 1 = θ := by
    show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) 1 = θ
    rw [q3_insertNth_one]
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_zero]
  have hx2 : x 2 = φ := by
    show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) 2 = φ
    rw [q3_insertNth_two]
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_one, Fin.cons_zero]
  have hxmem : x ∈ q3Box := by
    show 0 < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi
    rw [hx0, hx1, hx2]
    exact ⟨hr, hθ, hθ', hφ, hφ'⟩
  rw [← q3UnitBoxIntegrand_eq hxmem, smul_eq_mul]
  have hdet : |(q3SphDeriv x).det| = r ^ 2 * Real.sin θ := by
    have h := q3Sph_abs_det_fderiv x (by rwa [hx0]) (by rwa [hx1]) (by rwa [hx1])
    rwa [(q3Sph_hasFDerivAt x).fderiv, hx0, hx1] at h
  rw [hdet]
  unfold q3UnitVecIntegrand
  have hnorm1 : ∑ j, ((q3SphShift a x) j) ^ 2
      = r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ := by
    show ∑ j, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = _
    rw [q3Sph_add_axis_sq, hx0, hx1]
  have hnorm2 : ∑ j, ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2
      = r ^ 2 := by
    have e : (fun j => ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2)
        = fun j => (q3Sph x j) ^ 2 := by
      funext j
      show ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j
          - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = (q3Sph x j) ^ 2
      rw [Pi.add_apply, add_sub_cancel_right]
    rw [e, q3Sph_norm_sq, hx0]
  have hcomp : (q3SphShift a x) 0 = r * Real.sin θ * Real.cos φ := by
    show (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0 = _
    rw [Pi.add_apply, q3Sph_apply_zero, hx0, hx1, hx2]
    simp [Pi.smul_apply]
  rw [hnorm1, hnorm2, hcomp]
  rw [show r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ
      = r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2 from by ring]
  ring

/-- (r, θ, φ) での被積分関数の値 (成分 1: sin φ が外に出る) -/
theorem q3_unitBoxIntegrand_vec_one {a σ r θ φ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (hφ : 0 < φ) (hφ' : φ < 2 * Real.pi) :
    q3UnitBoxIntegrand a σ 1 (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)))
      = (r ^ 2 * Real.sin θ * (r * Real.sin θ
          / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
          * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * Real.sin φ := by
  set x : Fin 3 → ℝ := Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) with hx
  have hx0 : x 0 = r := q3_insertNth_zero r _
  have hx1 : x 1 = θ := by
    show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) 1 = θ
    rw [q3_insertNth_one]
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_zero]
  have hx2 : x 2 = φ := by
    show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)) 2 = φ
    rw [q3_insertNth_two]
    simp [MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_one, Fin.cons_zero]
  have hxmem : x ∈ q3Box := by
    show 0 < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi
    rw [hx0, hx1, hx2]
    exact ⟨hr, hθ, hθ', hφ, hφ'⟩
  rw [← q3UnitBoxIntegrand_eq hxmem, smul_eq_mul]
  have hdet : |(q3SphDeriv x).det| = r ^ 2 * Real.sin θ := by
    have h := q3Sph_abs_det_fderiv x (by rwa [hx0]) (by rwa [hx1]) (by rwa [hx1])
    rwa [(q3Sph_hasFDerivAt x).fderiv, hx0, hx1] at h
  rw [hdet]
  unfold q3UnitVecIntegrand
  have hnorm1 : ∑ j, ((q3SphShift a x) j) ^ 2
      = r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ := by
    show ∑ j, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = _
    rw [q3Sph_add_axis_sq, hx0, hx1]
  have hnorm2 : ∑ j, ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2
      = r ^ 2 := by
    have e : (fun j => ((q3SphShift a x) j - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2)
        = fun j => (q3Sph x j) ^ 2 := by
      funext j
      show ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j
          - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j) ^ 2 = (q3Sph x j) ^ 2
      rw [Pi.add_apply, add_sub_cancel_right]
    rw [e, q3Sph_norm_sq, hx0]
  have hcomp : (q3SphShift a x) 1 = r * Real.sin θ * Real.sin φ := by
    show (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 1 = _
    rw [Pi.add_apply, q3Sph_apply_one, hx0, hx1, hx2]
    simp [Pi.smul_apply]
  rw [hnorm1, hnorm2, hcomp]
  rw [show r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ
      = r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2 from by ring]
  ring

/-- φ 積分: ∫ φ in 0..2π, cos φ = 0 -/
theorem q3_unit_phi_cos_integral :
    ∫ φ in Set.Ioo 0 (2 * Real.pi), Real.cos φ ∂volume = 0 := by
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioo'
      (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := 2 * Real.pi)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_pos])]
  simp

/-- φ 積分: ∫ φ in 0..2π, sin φ = 0 -/
theorem q3_unit_phi_sin_integral :
    ∫ φ in Set.Ioo 0 (2 * Real.pi), Real.sin φ ∂volume = 0 := by
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioo'
      (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := 2 * Real.pi)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_pos])]
  simp

/-- 箱の積分を r について分解 (成分 i) -/
theorem q3_unit_box_integral_split_r {a σ : ℝ} (hσ : 0 < σ) (i : Fin 3) :
    ∫ x in q3Box, q3UnitBoxIntegrand a σ i x ∂volume
      = ∫ r in Set.Ioi 0, ∫ y in q3Box2,
          q3UnitBoxIntegrand a σ i
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y))
            ∂volume ∂volume := by
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm with he
  have hem : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have hpre : e ⁻¹' q3Box = Set.Ioi 0 ×ˢ q3Box2 := q3_preimage_box
  have hint : IntegrableOn (q3UnitBoxIntegrand a σ i ∘ e) (e ⁻¹' q3Box) (volume.prod volume) :=
    (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr (q3_unit_box_integrableOn hσ i)
  rw [hpre] at hint
  calc ∫ x in q3Box, q3UnitBoxIntegrand a σ i x ∂volume
      = ∫ p in e ⁻¹' q3Box, q3UnitBoxIntegrand a σ i (e p) ∂(volume.prod volume) :=
        (hem.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
    _ = ∫ p in Set.Ioi 0 ×ˢ q3Box2, q3UnitBoxIntegrand a σ i (e p) ∂(volume.prod volume) := by
        rw [hpre]
    _ = ∫ r in Set.Ioi 0, ∫ y in q3Box2, q3UnitBoxIntegrand a σ i (e (r, y)) ∂volume ∂volume :=
        setIntegral_prod _ hint

/-- θ 積分を角因子に帰着 (成分 2) -/
theorem q3_unit_theta_integral {a σ r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ θ in Set.Ioo 0 Real.pi,
        (2 * Real.pi) * (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
          / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
          * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          ∂volume
      = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
              - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) := by
  have hfactor : (fun θ : ℝ => (2 * Real.pi) * (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
        / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
        * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))))
      = fun θ : ℝ => ((2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2))))
          * (Real.sin θ * (r * Real.cos θ + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)) := by
    funext θ
    ring
  rw [hfactor]
  have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioo 0 Real.pi))
    ((2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
      * Real.exp (-r ^ 2 / (2 * σ ^ 2))))
    (fun θ : ℝ => Real.sin θ * (r * Real.cos θ + a)
      / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, ← MeasureTheory.integral_Icc_eq_integral_Ioo'
    (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := Real.pi)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  have hcongr : (fun θ : ℝ => Real.sin θ * (r * Real.cos θ + a)
        / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
      = fun θ : ℝ => Real.sin θ * (r * Real.cos θ + a)
        / Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
    funext θ
    congr 1
    ring
  rw [hcongr, q3_unit_angular_integral ha hr]

/-- 固定した r での box2 積分 (成分 2: θ, φ を積分したもの) -/
theorem q3_unit_box2_integral_two {a σ r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ y in q3Box2, q3UnitBoxIntegrand a σ 2
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume
      = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
              - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) := by
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm with he
  set e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm with he2
  have hem2 : MeasurePreserving e2 volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _
  have hpre2 : e2 ⁻¹' q3Box2 = Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) :=
    q3_preimage_box2
  calc ∫ y in q3Box2, q3UnitBoxIntegrand a σ 2 (e (r, y)) ∂volume
      = ∫ p in e2 ⁻¹' q3Box2,
          q3UnitBoxIntegrand a σ 2 (e (r, e2 p)) ∂volume :=
        (hem2.setIntegral_preimage_emb e2.measurableEmbedding _ _).symm
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          q3UnitBoxIntegrand a σ 2 (e (r, e2 p)) ∂volume := by rw [hpre2]
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          (r ^ 2 * Real.sin p.1 * ((r * Real.cos p.1 + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos p.1 + a ^ 2))
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            * 1 ∂volume := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        rintro ⟨θ, φ⟩ ⟨hθ, hφ⟩
        show q3UnitBoxIntegrand a σ 2 (e (r, e2 (θ, φ)))
            = (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * 1
        have h := q3_unitBoxIntegrand_vec_two (a := a) (σ := σ) hr hθ.1 hθ.2 hφ.1 hφ.2
        rw [mul_one]
        exact h
    _ = (∫ θ in Set.Ioo 0 Real.pi,
          (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume)
        * ∫ φ in Set.Ioo 0 (2 * Real.pi), (1 : ℝ) ∂volume :=
        setIntegral_prod_mul (μ := volume) (ν := volume)
          (fun θ : ℝ => r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 Real.pi) (Set.Ioo 0 (2 * Real.pi))
    _ = ∫ θ in Set.Ioo 0 Real.pi,
          (2 * Real.pi) * (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume := by
        have hvol : (∫ φ in Set.Ioo 0 (2 * Real.pi), (1 : ℝ) ∂volume) = 2 * Real.pi := by
          rw [setIntegral_const, Real.volume_Ioo, smul_eq_mul, mul_one,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0)]
          ring
        have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioo 0 Real.pi))
          (2 * Real.pi)
          (fun θ : ℝ => r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        simp only [smul_eq_mul] at hsmul
        rw [hvol, mul_comm]
        exact hsmul.symm
    _ = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
              - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) :=
        q3_unit_theta_integral ha hr

/-- 固定した r での box2 積分 (成分 0: φ 対称性により 0) -/
theorem q3_unit_box2_integral_zero {a σ r : ℝ} (hr : 0 < r) :
    ∫ y in q3Box2, q3UnitBoxIntegrand a σ 0
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume
      = 0 := by
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm with he
  set e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm with he2
  have hem2 : MeasurePreserving e2 volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _
  have hpre2 : e2 ⁻¹' q3Box2 = Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) :=
    q3_preimage_box2
  calc ∫ y in q3Box2, q3UnitBoxIntegrand a σ 0 (e (r, y)) ∂volume
      = ∫ p in e2 ⁻¹' q3Box2,
          q3UnitBoxIntegrand a σ 0 (e (r, e2 p)) ∂volume :=
        (hem2.setIntegral_preimage_emb e2.measurableEmbedding _ _).symm
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          q3UnitBoxIntegrand a σ 0 (e (r, e2 p)) ∂volume := by rw [hpre2]
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          (r ^ 2 * Real.sin p.1 * (r * Real.sin p.1
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos p.1 + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            * Real.cos p.2 ∂volume := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        rintro ⟨θ, φ⟩ ⟨hθ, hφ⟩
        show q3UnitBoxIntegrand a σ 0 (e (r, e2 (θ, φ)))
            = (r ^ 2 * Real.sin θ * (r * Real.sin θ
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
              * Real.cos φ
        exact q3_unitBoxIntegrand_vec_zero hr hθ.1 hθ.2 hφ.1 hφ.2
    _ = (∫ θ in Set.Ioo 0 Real.pi,
          (r ^ 2 * Real.sin θ * (r * Real.sin θ
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume)
        * ∫ φ in Set.Ioo 0 (2 * Real.pi), Real.cos φ ∂volume :=
        setIntegral_prod_mul (μ := volume) (ν := volume)
          (fun θ : ℝ => r ^ 2 * Real.sin θ * (r * Real.sin θ
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          (fun φ : ℝ => Real.cos φ) (Set.Ioo 0 Real.pi) (Set.Ioo 0 (2 * Real.pi))
    _ = 0 := by
        rw [q3_unit_phi_cos_integral, mul_zero]

/-- 固定した r での box2 積分 (成分 1: φ 対称性により 0) -/
theorem q3_unit_box2_integral_one {a σ r : ℝ} (hr : 0 < r) :
    ∫ y in q3Box2, q3UnitBoxIntegrand a σ 1
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume
      = 0 := by
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm with he
  set e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm with he2
  have hem2 : MeasurePreserving e2 volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _
  have hpre2 : e2 ⁻¹' q3Box2 = Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) :=
    q3_preimage_box2
  calc ∫ y in q3Box2, q3UnitBoxIntegrand a σ 1 (e (r, y)) ∂volume
      = ∫ p in e2 ⁻¹' q3Box2,
          q3UnitBoxIntegrand a σ 1 (e (r, e2 p)) ∂volume :=
        (hem2.setIntegral_preimage_emb e2.measurableEmbedding _ _).symm
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          q3UnitBoxIntegrand a σ 1 (e (r, e2 p)) ∂volume := by rw [hpre2]
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          (r ^ 2 * Real.sin p.1 * (r * Real.sin p.1
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos p.1 + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            * Real.sin p.2 ∂volume := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        rintro ⟨θ, φ⟩ ⟨hθ, hφ⟩
        show q3UnitBoxIntegrand a σ 1 (e (r, e2 (θ, φ)))
            = (r ^ 2 * Real.sin θ * (r * Real.sin θ
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
              * Real.sin φ
        exact q3_unitBoxIntegrand_vec_one hr hθ.1 hθ.2 hφ.1 hφ.2
    _ = (∫ θ in Set.Ioo 0 Real.pi,
          (r ^ 2 * Real.sin θ * (r * Real.sin θ
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume)
        * ∫ φ in Set.Ioo 0 (2 * Real.pi), Real.sin φ ∂volume :=
        setIntegral_prod_mul (μ := volume) (ν := volume)
          (fun θ : ℝ => r ^ 2 * Real.sin θ * (r * Real.sin θ
              / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          (fun φ : ℝ => Real.sin φ) (Set.Ioo 0 Real.pi) (Set.Ioo 0 (2 * Real.pi))
    _ = 0 := by
        rw [q3_unit_phi_sin_integral, mul_zero]

/-- 箱の積分を θ, φ について分解 (成分 2: φ 積分は 2π) -/
theorem q3_unit_box_integral_split {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ x in q3Box, q3UnitBoxIntegrand a σ 2 x ∂volume
      = ∫ r in Set.Ioi 0, ∫ θ in Set.Ioo 0 Real.pi,
          (2 * Real.pi) * (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
            / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume ∂volume := by
  rw [q3_unit_box_integral_split_r hσ]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  show ∫ y in q3Box2, q3UnitBoxIntegrand a σ 2
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume
    = ∫ θ in Set.Ioo 0 Real.pi, (2 * Real.pi) * (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
        / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
        * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) ∂volume
  rw [q3_unit_box2_integral_two ha hr]
  exact (q3_unit_theta_integral ha hr).symm

/-- 極軸の場合の ⟨x̂⟩ の成分 2: 3次元波束の単位ベクトル期待値は g(a, σ) になる -/
theorem q3_unitVec_axis_two {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ y, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 2 y ∂volume
      = q3UnitG a σ := by
  rw [q3_unitVec_change_vars, q3_unit_box_integral_split ha hσ]
  have htheta : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ θ in Set.Ioo 0 Real.pi, (2 * Real.pi) * (r ^ 2 * Real.sin θ * ((r * Real.cos θ + a)
          / Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
          * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) ∂volume
        = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
            * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
                - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) :=
    fun r hr => q3_unit_theta_integral ha hr
  rw [setIntegral_congr_fun measurableSet_Ioi htheta]
  -- G の Ioi 0 上での可積分性 (Fubini 経由)
  have hprod : IntegrableOn (q3UnitBoxIntegrand a σ 2 ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm)
      (Set.Ioi 0 ×ˢ q3Box2) (volume.prod volume) := by
    have hem : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
        (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
    have h := (hem.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurableEmbedding).mpr
      (q3_unit_box_integrableOn (a := a) hσ 2)
    rwa [q3_preimage_box] at h
  have hprod2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
        q3UnitBoxIntegrand a σ 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict q3Box2)) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hprod
  have hGint : IntegrableOn (fun r : ℝ => ∫ y in q3Box2,
        q3UnitBoxIntegrand a σ 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y))
          ∂volume) (Set.Ioi 0) volume :=
    hprod2.integral_prod_left
  have hG : IntegrableOn (fun r : ℝ => (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r))) (Set.Ioi 0) volume := by
    apply IntegrableOn.congr_fun hGint _ measurableSet_Ioi
    intro r hr
    exact q3_unit_box2_integral_two ha hr
  -- r の分割: Ioi 0 = Ioo 0 a ∪ Ici a
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 a ∪ Set.Ici a := by
    ext r
    simp only [Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ici, Set.mem_union]
    constructor
    · intro h
      by_cases h' : r < a
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (le_of_not_gt h')
    · rintro (⟨h, -⟩ | h)
      · exact h
      · exact lt_of_lt_of_le ha h
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ici a) :=
    Set.disjoint_left.mpr (fun r h1 h2 => absurd (lt_of_lt_of_le h1.2 h2) (lt_irrefl r))
  have hsplit : ∫ r in Set.Ioi 0, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume
      = ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume
        + ∫ r in Set.Ici a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume := by
    rw [hunion]
    exact MeasureTheory.integral_union_ae hdisj.aedisjoint measurableSet_Ici.nullMeasurableSet
      (hG.mono_set (fun r hr => hr.1))
      (hG.mono_set (fun r hr => lt_of_lt_of_le ha hr))
  have hIci : ∫ r in Set.Ici a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume
      = ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume :=
    MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm
  rw [hsplit, hIci]
  -- 角因子の置換
  have hlt : ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume
      = ∫ r in (0 : ℝ)..a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (2 - 2 * r ^ 2 / (3 * a ^ 2)) ∂volume := by
    have hcongr : ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
              - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume
        = ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (2 - 2 * r ^ 2 / (3 * a ^ 2)) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      show (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
              - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r))
        = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (2 - 2 * r ^ 2 / (3 * a ^ 2))
      rw [q3_unit_angular_split_lt ha hr.1 hr.2]
    rw [hcongr, ← MeasureTheory.integral_Icc_eq_integral_Ioo'
      (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := a)),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha.le]
  have hgt : ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r)) ∂volume
      = ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (4 * a / (3 * r)) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    show (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((r ^ 2 - a ^ 2) * |a - r| - |a - r| ^ 3 / 3
            - ((r ^ 2 - a ^ 2) * (a + r) - (a + r) ^ 3 / 3)) / (2 * a ^ 2 * r))
      = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (4 * a / (3 * r))
    have hrlt : a < r := hr
    rw [q3_unit_angular_split_gt ha (lt_of_lt_of_le ha hrlt.le) hrlt]
  rw [hlt, hgt]
  -- 定数 (2π)·C をくくり出す
  have hfac1 : ∫ r in (0 : ℝ)..a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * (2 - 2 * r ^ 2 / (3 * a ^ 2)) ∂volume
      = ((2 * Real.pi) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
        * ∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          * (2 - 2 * r ^ 2 / (3 * a ^ 2)) ∂volume := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  have hfac2 : ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * (4 * a / (3 * r)) ∂volume
      = ((2 * Real.pi) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
        * ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          * (4 * a / (3 * r)) ∂volume := by
    have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioi a))
      ((2 * Real.pi) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
      (fun r : ℝ => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (4 * a / (3 * r)))
    simp only [smul_eq_mul] at hsmul
    rw [← hsmul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    ring
  rw [hfac1, hfac2, ← mul_add]
  linear_combination q3_unit_mean_radial ha hσ

/-- 極軸の場合の ⟨x̂⟩ の成分 0: φ 対称性により 0 -/
theorem q3_unitVec_axis_zero {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ y, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0 y ∂volume
      = 0 := by
  rw [q3_unitVec_change_vars, q3_unit_box_integral_split_r hσ]
  have hzero : ∀ r ∈ Set.Ioi (0 : ℝ), (∫ y in q3Box2,
        q3UnitBoxIntegrand a σ 0
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume) = 0 :=
    fun r hr => q3_unit_box2_integral_zero hr
  rw [setIntegral_congr_fun measurableSet_Ioi hzero]
  simp

/-- 極軸の場合の ⟨x̂⟩ の成分 1: φ 対称性により 0 -/
theorem q3_unitVec_axis_one {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ y, q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 1 y ∂volume
      = 0 := by
  rw [q3_unitVec_change_vars, q3_unit_box_integral_split_r hσ]
  have hzero : ∀ r ∈ Set.Ioi (0 : ℝ), (∫ y in q3Box2,
        q3UnitBoxIntegrand a σ 1
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume) = 0 :=
    fun r hr => q3_unit_box2_integral_one hr
  rw [setIntegral_congr_fun measurableSet_Ioi hzero]
  simp

/-- 回転: 一般の中心の ⟨x̂⟩ は軸の場合の回転像 (成分 i) -/
theorem q3_unitVec_rotation {σ : ℝ} (hσ : 0 < σ) {x₀ : Fin 3 → ℝ} {a : ℝ} (ha : 0 < a)
    (hx₀ : ∑ i, (x₀ i) ^ 2 = a ^ 2)
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : b 2 = (1 / a) • x₀) (i : Fin 3) :
    ∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ i x
      = ∑ j, (q3RotMatrix b) i j * ∫ y : Fin 3 → ℝ,
          q3UnitVecIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j y := by
  have hinj : Function.Injective (q3RotAffine b x₀ a) :=
    (q3_rotAffine_leftInverse b x₀ a).injective
  have hsurj : Function.Surjective (q3RotAffine b x₀ a) :=
    (q3_rotAffine_rightInverse b x₀ a).surjective
  have himg : q3RotAffine b x₀ a '' Set.univ = Set.univ := by
    rw [Set.image_univ, Set.range_eq_univ.mpr hsurj]
  have hdet :
      |(LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))).det| = 1 := by
    have hd : (LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b))).det
        = (q3RotMatrix b).det := by
      rw [ContinuousLinearMap.det]
      simp [LinearMap.det_toLin']
    rw [hd]
    exact q3_rotMatrix_abs_det b
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (f := q3RotAffine b x₀ a)
    (f' := fun _ => LinearMap.toContinuousLinearMap (Matrix.toLin' (q3RotMatrix b)))
    volume MeasurableSet.univ
    (fun y _ => (q3_rotAffine_hasFDerivAt b x₀ a y).hasFDerivWithinAt)
    hinj.injOn (q3UnitVecIntegrand σ x₀ i)
  rw [himg] at hcov
  simp only [MeasureTheory.setIntegral_univ, hdet, one_smul] at hcov
  have hcomp : ∀ y : Fin 3 → ℝ,
      q3UnitVecIntegrand σ x₀ i (q3RotAffine b x₀ a y)
        = ∑ j, (q3RotMatrix b) i j * q3UnitVecIntegrand σ
            (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j y := by
    intro y
    have hAy : q3RotAffine b x₀ a y = Matrix.mulVec (q3RotMatrix b) y := by
      show Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀
          = Matrix.mulVec (q3RotMatrix b) y
      have hsub : Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
          = Matrix.mulVec (q3RotMatrix b) y
            - Matrix.mulVec (q3RotMatrix b) (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) := by
        simp only [← Matrix.toLin'_apply]
        exact map_sub _ _ _
      rw [hsub, q3_rotMatrix_mulVec_axis ha hx₀ b hb, sub_add_cancel]
    have hnorm1 : ∑ k, ((q3RotAffine b x₀ a y) k) ^ 2 = ∑ k, (y k) ^ 2 := by
      rw [hAy]
      exact q3_rotMatrix_norm_sq b y
    have hnorm2 : ∑ k, ((q3RotAffine b x₀ a y) k - x₀ k) ^ 2
        = ∑ k, (y k - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) k) ^ 2 := by
      have e : (fun k => ((q3RotAffine b x₀ a y) k - x₀ k) ^ 2)
          = fun k => ((Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))) k) ^ 2 := by
        funext k
        show ((Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) + x₀) k - x₀ k) ^ 2
            = ((Matrix.mulVec (q3RotMatrix b) (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))) k) ^ 2
        simp only [Pi.add_apply, add_sub_cancel_right]
      rw [e]
      have hns := q3_rotMatrix_norm_sq b (y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
      rw [hns]
      apply Finset.sum_congr rfl
      intro k _
      rw [Pi.sub_apply]
    have hcomp_i : (q3RotAffine b x₀ a y) i
        = ∑ j, (q3RotMatrix b) i j * y j := by
      rw [hAy]
      simp only [Matrix.mulVec, dotProduct]
    unfold q3UnitVecIntegrand
    rw [hcomp_i, hnorm1, hnorm2, Finset.sum_div, mul_assoc, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc ∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ i x
      = ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ i (q3RotAffine b x₀ a y) := hcov
    _ = ∫ y : Fin 3 → ℝ, ∑ j, (q3RotMatrix b) i j * q3UnitVecIntegrand σ
          (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j y :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hcomp)
    _ = ∑ j, (q3RotMatrix b) i j * ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ
          (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j y := by
        rw [MeasureTheory.integral_finset_sum Finset.univ
          (fun j _ => (q3_unitVec_integrable hσ _ j).const_mul _)]
        apply Finset.sum_congr rfl
        intro j _
        have hsmul := MeasureTheory.integral_smul (μ := volume) ((q3RotMatrix b) i j)
          (fun y : Fin 3 → ℝ => q3UnitVecIntegrand σ
            (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j y)
        simp only [smul_eq_mul] at hsmul
        exact hsmul

/-- 主定理: 任意の中心 x₀ に対する ⟨x̂⟩ の等方的な閉形 -/
theorem q3_unitVec_isotropic {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (x₀ : Fin 3 → ℝ)
    (hx₀ : Real.sqrt (∑ i, (x₀ i) ^ 2) = a) (i : Fin 3) :
    ∫ x : Fin 3 → ℝ, q3UnitVecIntegrand σ x₀ i x
      = (x₀ i / a) * q3UnitG a σ := by
  have hsq : ∑ i, (x₀ i) ^ 2 = a ^ 2 := by
    rw [← hx₀]
    exact (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x₀ i)))).symm
  obtain ⟨b, hb⟩ := q3_exists_frame ha hsq
  have hM : (q3RotMatrix b) i 2 = (1 / a) * x₀ i := by
    have h := congrFun (q3_rotMatrix_mulVec_single b 2) i
    have hsum : (∑ j, (q3RotMatrix b) i j * (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) j)
        = (q3RotMatrix b) i 2 := by
      rw [Finset.sum_eq_single 2
        (fun j _ hj2 => by rw [Pi.single_eq_of_ne hj2, mul_zero]) (by simp)]
      simp
    rw [Matrix.mulVec, dotProduct] at h
    rw [hsum, hb, Pi.smul_apply] at h
    exact h
  rw [q3_unitVec_rotation hσ ha hsq b hb i]
  rw [Finset.sum_eq_single 2]
  · rw [q3_unitVec_axis_two ha hσ, hM]
    ring
  · intro j _ hj2
    have haxis : ∫ y : Fin 3 → ℝ, q3UnitVecIntegrand σ
        (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) j y = 0 := by
      fin_cases j
      · exact q3_unitVec_axis_zero ha hσ
      · exact q3_unitVec_axis_one ha hσ
      · exact absurd rfl hj2
    rw [haxis, mul_zero]
  · simp

end CFT.Q3
