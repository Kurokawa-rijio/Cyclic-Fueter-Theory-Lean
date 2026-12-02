import CFT.Quantum.Q3RotationFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Q3-46: ⟨r̂⟩ の球座標 Fubini 組み立て. 変更変数で箱上の積分に帰着し,
θ 積分 (角因子) と r 積分 (Ioo 0 a / Ioi a の分割) を経て erf 閉形に至る. -/

open Real MeasureTheory
open scoped Topology

namespace CFT.Q3

/-- 球座標の開直方体 (0,∞)×(0,π)×(0,2π) -/
def q3Box : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ x 1 < Real.pi ∧ 0 < x 2 ∧ x 2 < 2 * Real.pi}

/-- 球座標写像の極軸方向への平行移動: x ↦ Φ(x) + a·e₂ -/
noncomputable def q3SphShift (a : ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun x => q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)

/-- Φ(x) - a·e₂ のユークリッド長の二乗 (q3Sph_add_axis_sq に -a を代入) -/
theorem q3Sph_sub_axis_sq (x : Fin 3 → ℝ) (a : ℝ) :
    ∑ i, ((q3Sph x - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2
      = (x 0) ^ 2 + a ^ 2 - 2 * a * (x 0) * Real.cos (x 1) := by
  have h := q3Sph_add_axis_sq x (-a)
  have e : q3Sph x + (-a) • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)
      = q3Sph x - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := by
    rw [neg_smul, sub_eq_add_neg]
  rw [e] at h
  rw [h]
  ring

theorem q3Box_measurable : MeasurableSet q3Box := by
  have h0 : Measurable (fun x : Fin 3 → ℝ => x (0 : Fin 3)) := measurable_pi_apply _
  have h1 : Measurable (fun x : Fin 3 → ℝ => x (1 : Fin 3)) := measurable_pi_apply _
  have h2 : Measurable (fun x : Fin 3 → ℝ => x (2 : Fin 3)) := measurable_pi_apply _
  have hc0 : Measurable fun _ : Fin 3 → ℝ => (0 : ℝ) := measurable_const
  have hcpi : Measurable fun _ : Fin 3 → ℝ => Real.pi := measurable_const
  have hc2pi : Measurable fun _ : Fin 3 → ℝ => 2 * Real.pi := measurable_const
  have e : q3Box = {x : Fin 3 → ℝ | 0 < x 0} ∩ {x | 0 < x 1} ∩ {x | x 1 < Real.pi}
      ∩ {x | 0 < x 2} ∩ {x | x 2 < 2 * Real.pi} := by
    ext x
    simp [q3Box, and_assoc]
  rw [e]
  exact ((((measurableSet_lt hc0 h0).inter
    (measurableSet_lt hc0 h1)).inter
    (measurableSet_lt h1 hcpi)).inter
    (measurableSet_lt hc0 h2)).inter
    (measurableSet_lt h2 hc2pi)

/-- 平行移動した球座標写像の微分は Φ の微分と同じ -/
theorem q3SphShift_hasFDerivWithinAt (a : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivWithinAt (q3SphShift a) (q3SphDeriv x) q3Box x := by
  have h := (q3Sph_hasFDerivAt x).add_const (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
  exact h.hasFDerivWithinAt

/-- 平行移動した球座標写像は箱の上で単射 -/
theorem q3SphShift_injOn (a : ℝ) :
    Set.InjOn (q3SphShift a) q3Box := by
  intro x _ y _ hxy
  apply q3Sph_injOn
  · exact ‹x ∈ q3Box›
  · exact ‹y ∈ q3Box›
  · have h : q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)
        = q3Sph y + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) := hxy
    exact add_right_cancel h

/-- 平行移動した球座標写像の像は半平面の補集合 -/
theorem q3SphShift_image_box {a : ℝ} :
    q3SphShift a '' q3Box = {y : Fin 3 → ℝ | ¬ (y 1 = 0 ∧ 0 ≤ y 0)} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx0, hx1, hx1', hx2, hx2'⟩ := hx
    have hsin1 : 0 < Real.sin (x 1) := Real.sin_pos_of_pos_of_lt_pi hx1 hx1'
    have hy1 : (q3SphShift a x) 1 = x 0 * Real.sin (x 1) * Real.sin (x 2) := by
      show (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 1 = _
      rw [Pi.add_apply, q3Sph_apply_one]
      simp [Pi.smul_apply]
    have hy0 : (q3SphShift a x) 0 = x 0 * Real.sin (x 1) * Real.cos (x 2) := by
      show (q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) 0 = _
      rw [Pi.add_apply, q3Sph_apply_zero]
      simp [Pi.smul_apply]
    intro hcon
    obtain ⟨h1, h0⟩ := hcon
    rw [hy1] at h1
    rw [hy0] at h0
    have hsin2 : Real.sin (x 2) = 0 := by
      have hne : x 0 * Real.sin (x 1) ≠ 0 := ne_of_gt (mul_pos hx0 hsin1)
      have h := mul_eq_zero.mp h1
      rcases h with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin2
    have hn1 : n = 1 := by
      have hb1 : (0 : ℝ) < (n : ℝ) * Real.pi := by rw [hn]; exact hx2
      have hb2 : (n : ℝ) * Real.pi < 2 * Real.pi := by rw [hn]; exact hx2'
      have hc1 : (0 : ℝ) < (n : ℝ) := by
        rw [mul_comm] at hb1
        exact pos_of_mul_pos_right hb1 Real.pi_pos.le
      have hc2 : (n : ℝ) < 2 := by
        have h := (mul_lt_mul_right Real.pi_pos).mp hb2
        simpa using h
      have hi1 : (0 : ℤ) < n := by exact_mod_cast hc1
      have hi2 : n < 2 := by exact_mod_cast hc2
      omega
    have hx2pi : x 2 = Real.pi := by rw [← hn, hn1]; norm_num
    have hcos : Real.cos (x 2) = -1 := by rw [hx2pi, Real.cos_pi]
    rw [hcos] at h0
    have hneg : x 0 * Real.sin (x 1) * (-1) < 0 := by
      have hpos : 0 < x 0 * Real.sin (x 1) := mul_pos hx0 hsin1
      linarith
    linarith
  · intro hcon
    set w : Fin 3 → ℝ := y - a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) with hw
    have hw0 : w 0 = y 0 := by simp [hw, Pi.sub_apply, Pi.smul_apply]
    have hw1 : w 1 = y 1 := by simp [hw, Pi.sub_apply, Pi.smul_apply]
    have hw2 : w 2 = y 2 - a := by simp [hw, Pi.sub_apply, Pi.smul_apply]
    have hwcon : ¬ (w 1 = 0 ∧ 0 ≤ w 0) := by
      rw [hw1, hw0]
      intro ⟨h1, h0⟩
      exact hcon ⟨h1, by linarith⟩
    have hwne : w ≠ 0 := by
      intro h
      apply hwcon
      constructor
      · rw [h]; rfl
      · rw [h]; exact le_refl 0
    set r : ℝ := Real.sqrt (∑ i, (w i) ^ 2) with hr
    have hrpos : 0 < r := by
      rw [hr, Real.sqrt_pos]
      apply Finset.sum_pos'
      · intro i _
        exact sq_nonneg _
      · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
          by_contra h
          push_neg at h
          exact hwne (funext h)
        exact ⟨i, Finset.mem_univ i, by positivity⟩
    have hr2 : r ^ 2 = ∑ i, (w i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have hlt : (w 2) ^ 2 < ∑ i, (w i) ^ 2 := by
      have hle : (w 2) ^ 2 ≤ ∑ i, (w i) ^ 2 := by
        rw [Fin.sum_univ_three]
        linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [Fin.sum_univ_three] at h
        have h01 : (w 0) ^ 2 + (w 1) ^ 2 = 0 := by linarith
        have hw1z : w 1 = 0 := by
          have h1sq : (w 1) ^ 2 = 0 := by linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          exact (pow_eq_zero_iff (two_ne_zero)).mp h1sq
        have hw0z : w 0 = 0 := by
          have h0sq : (w 0) ^ 2 = 0 := by linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
          exact (pow_eq_zero_iff (two_ne_zero)).mp h0sq
        exact hwcon ⟨hw1z, by rw [hw0z]⟩
    have hw2lt : |w 2| < r := by
      rw [← Real.sqrt_sq_eq_abs, hr]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    set θ : ℝ := Real.arccos (w 2 / r) with hθ
    have hwr : |w 2 / r| < 1 := by
      rw [abs_div, abs_of_pos hrpos, div_lt_one hrpos]
      exact hw2lt
    have hwr' := abs_lt.mp hwr
    have hθ0 : 0 < θ := Real.arccos_pos.mpr (by linarith [hwr'.1, hwr'.2])
    have hθpi : θ < Real.pi := by
      rw [hθ]
      by_contra h
      push_neg at h
      have heq : Real.arccos (w 2 / r) = Real.pi :=
        le_antisymm (Real.arccos_le_pi _) h
      rw [Real.arccos_eq_pi] at heq
      linarith [hwr'.1]
    have hcosθ : Real.cos θ = w 2 / r :=
      Real.cos_arccos (by linarith [hwr'.1]) (by linarith [hwr'.2])
    set s : ℝ := r * Real.sin θ with hs
    have hsinθ : Real.sin θ = Real.sqrt (1 - (w 2 / r) ^ 2) := by
      rw [hθ]; exact Real.sin_arccos _
    have hs_eq : s = Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2) := by
      rw [hs, hsinθ]
      have h1 : 1 - (w 2 / r) ^ 2 = ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 := by
        rw [Fin.sum_univ_three] at hr2
        have hrne : r ≠ 0 := ne_of_gt hrpos
        field_simp
        linarith [hr2]
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hrpos.le]
      field_simp
    have hspos : 0 < s := by
      rw [hs_eq]
      apply Real.sqrt_pos.mpr
      by_contra h
      push_neg at h
      have h00 : (w 0) ^ 2 + (w 1) ^ 2 = 0 := le_antisymm h (by positivity)
      have hw1z : w 1 = 0 := by
        have h1sq : (w 1) ^ 2 = 0 := by linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
        exact (pow_eq_zero_iff (two_ne_zero)).mp h1sq
      have hw0z : w 0 = 0 := by
        have h0sq : (w 0) ^ 2 = 0 := by linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
        exact (pow_eq_zero_iff (two_ne_zero)).mp h0sq
      exact hwcon ⟨hw1z, by rw [hw0z]⟩
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hs2 : s ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
      rw [hs_eq, Real.sq_sqrt (by positivity)]
    -- φ の選択 (w 1 の符号で場合分け)
    obtain ⟨φ, hφmem, hcosφ, hsinφ⟩ :
        ∃ φ : ℝ, φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ Real.cos φ = w 0 / s
          ∧ Real.sin φ = w 1 / s := by
      by_cases h1z : w 1 = 0
      · -- w 1 = 0 のとき w 0 < 0 で、φ = π
        have hw0neg : w 0 < 0 := by
          by_contra h
          push_neg at h
          exact hwcon ⟨h1z, h⟩
        refine ⟨Real.pi, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
        · rw [Real.cos_pi]
          have hsabs : s = -w 0 := by
            rw [hs_eq, h1z]
            simp [Real.sqrt_sq_eq_abs, abs_of_neg hw0neg]
          rw [hsabs, div_neg, div_self (ne_of_lt hw0neg)]
        · rw [Real.sin_pi, h1z, zero_div]
      · -- w 1 ≠ 0 のとき |w 0 / s| < 1
        have hw1sq : 0 < (w 1) ^ 2 := sq_pos_of_ne_zero h1z
        have ht : |w 0 / s| < 1 := by
          rw [abs_div, abs_of_pos hspos, div_lt_one hspos]
          rw [← Real.sqrt_sq_eq_abs, hs_eq]
          apply Real.sqrt_lt_sqrt (sq_nonneg _)
          linarith [hw1sq]
        have ht' := abs_lt.mp ht
        have hφ0 : 0 < Real.arccos (w 0 / s) := Real.arccos_pos.mpr (by linarith [ht'.1, ht'.2])
        have hφpi : Real.arccos (w 0 / s) < Real.pi := by
          by_contra h
          push_neg at h
          have heq : Real.arccos (w 0 / s) = Real.pi :=
            le_antisymm (Real.arccos_le_pi _) h
          rw [Real.arccos_eq_pi] at heq
          linarith [ht'.1]
        by_cases h1pos : 0 < w 1
        · refine ⟨Real.arccos (w 0 / s), ⟨hφ0, by linarith [hφpi, Real.pi_pos]⟩,
            Real.cos_arccos (by linarith [ht'.1]) (by linarith [ht'.2]), ?_⟩
          rw [Real.sin_arccos]
          have h1 : 1 - (w 0 / s) ^ 2 = (w 1) ^ 2 / s ^ 2 := by
            have hsne : s ≠ 0 := ne_of_gt hspos
            field_simp
            linarith [hs2]
          rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith : (0:ℝ) ≤ w 1),
            Real.sqrt_sq hspos.le]
        · have h1neg : w 1 < 0 := lt_of_le_of_ne (le_of_not_gt h1pos) h1z
          refine ⟨2 * Real.pi - Real.arccos (w 0 / s),
              ⟨by linarith [hφpi, Real.pi_pos], by linarith [hφ0, Real.pi_pos]⟩, ?_, ?_⟩
          · rw [Real.cos_two_pi_sub,
              Real.cos_arccos (by linarith [ht'.1]) (by linarith [ht'.2])]
          · rw [Real.sin_two_pi_sub, Real.sin_arccos]
            have h1 : 1 - (w 0 / s) ^ 2 = (w 1) ^ 2 / s ^ 2 := by
              have hsne : s ≠ 0 := ne_of_gt hspos
              field_simp
              linarith [hs2]
            rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_sq hspos.le,
              abs_of_neg h1neg]
            ring
    -- 組立て
    refine ⟨![r, θ, φ], ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      exact hrpos
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      exact hθ0
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      exact hθpi
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      exact hφmem.1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      exact hφmem.2
    · have e0 : q3Sph ![r, θ, φ] 0 = w 0 := by
        rw [q3Sph_apply_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        rw [hcosφ, ← hs]
        field_simp
      have e1 : q3Sph ![r, θ, φ] 1 = w 1 := by
        rw [q3Sph_apply_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        rw [hsinφ, ← hs]
        field_simp
      have e2 : q3Sph ![r, θ, φ] 2 = w 2 := by
        rw [q3Sph_apply_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        rw [hcosθ]
        field_simp
      have hSph : q3Sph ![r, θ, φ] = w := by
        funext i
        fin_cases i
        · exact e0
        · exact e1
        · exact e2
      show q3Sph ![r, θ, φ] + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = y
      rw [hSph, hw]
      simp [sub_add_cancel]


/-- 座標平面 {y | y 1 = 0} の体積は 0 -/
theorem q3_plane_measure_zero :
    volume {y : Fin 3 → ℝ | y 1 = 0} = 0 := by
  have hset : {y : Fin 3 → ℝ | y 1 = 0}
      = Set.pi Set.univ (fun i => if i = 1 then ({0} : Set ℝ) else Set.univ) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_and]
    constructor
    · intro h i
      by_cases hi : i = 1
      · subst hi
        simp [h]
      · simp [hi]
    · intro h
      have h1 := h 1
      simpa using h1
  rw [hset, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 3))
  simp [Real.volume_singleton]

/-- 像の補集合は測度 0 -/
theorem q3SphShift_image_compl_null {a : ℝ} :
    volume (q3SphShift a '' q3Box)ᶜ = 0 := by
  apply measure_mono_null _ q3_plane_measure_zero
  intro y hy
  by_contra hne
  have hmem : y ∈ q3SphShift a '' q3Box := by
    rw [q3SphShift_image_box]
    exact fun hcon => hne hcon.1
  exact hy hmem

/-- 箱の上の被積分関数 (変更変数後) -/
noncomputable def q3BoxIntegrand (a σ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 * Real.sin (x 1)
    * Real.sqrt ((x 0) ^ 2 + a ^ 2 + 2 * a * (x 0) * Real.cos (x 1))
    * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-(x 0) ^ 2 / (2 * σ ^ 2))

/-- 変更変数後の被積分関数の各点での形 -/
theorem q3BoxIntegrand_eq {a σ : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ q3Box) :
    |(q3SphDeriv x).det| • q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ))
        (q3SphShift a x)
      = q3BoxIntegrand a σ x := by
  obtain ⟨hx0, hx1, hx1', hx2, hx2'⟩ := hx
  have hdet : |(q3SphDeriv x).det| = (x 0) ^ 2 * Real.sin (x 1) := by
    have h := q3Sph_abs_det_fderiv x hx0 hx1 hx1'
    rwa [(q3Sph_hasFDerivAt x).fderiv] at h
  have hnorm1 : ∑ i, ((q3SphShift a x) i) ^ 2
      = (x 0) ^ 2 + a ^ 2 + 2 * a * (x 0) * Real.cos (x 1) := by
    show ∑ i, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2 = _
    exact q3Sph_add_axis_sq x a
  have hnorm2 : ∑ i, ((q3SphShift a x) i - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2
      = (x 0) ^ 2 := by
    have e : (fun i => ((q3SphShift a x) i - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2)
        = fun i => (q3Sph x i) ^ 2 := by
      funext i
      show ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i
          - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2 = (q3Sph x i) ^ 2
      rw [Pi.add_apply, add_sub_cancel_right]
    rw [e]
    exact q3Sph_norm_sq x
  unfold q3RMeanIntegrand q3BoxIntegrand
  rw [hdet, hnorm1, hnorm2, smul_eq_mul]
  ring

/-- 球座標への変更変数: 3次元期待値は箱の上の積分になる -/
theorem q3_rmean_change_vars {a σ : ℝ} :
    ∫ y : Fin 3 → ℝ, q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y
      = ∫ x in q3Box, q3BoxIntegrand a σ x := by
  have hae : ∀ᵐ y ∂(volume : Measure (Fin 3 → ℝ)), y ∈ q3SphShift a '' q3Box := by
    rw [MeasureTheory.ae_iff]
    have hset : {y : Fin 3 → ℝ | ¬ y ∈ q3SphShift a '' q3Box}
        = (q3SphShift a '' q3Box)ᶜ := rfl
    rw [hset]
    exact q3SphShift_image_compl_null
  have hrest : (volume : Measure (Fin 3 → ℝ)).restrict (q3SphShift a '' q3Box) = volume :=
    MeasureTheory.Measure.restrict_eq_self_of_ae_mem hae
  calc ∫ y : Fin 3 → ℝ, q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y
      = ∫ y in q3SphShift a '' q3Box,
          q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y := by
        show ∫ y : Fin 3 → ℝ, q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y
            ∂volume
          = ∫ y : Fin 3 → ℝ, q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y
            ∂(volume.restrict (q3SphShift a '' q3Box))
        rw [hrest]
    _ = ∫ x in q3Box, |(q3SphDeriv x).det| • q3RMeanIntegrand σ
          (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) (q3SphShift a x) :=
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
          q3Box_measurable (fun x _ => q3SphShift_hasFDerivWithinAt a x)
          (q3SphShift_injOn a) _
    _ = ∫ x in q3Box, q3BoxIntegrand a σ x :=
        MeasureTheory.setIntegral_congr_fun q3Box_measurable
          (fun x hx => q3BoxIntegrand_eq hx)


/-- 明示の ℓ² ノルムの三角不等式 (Cauchy–Schwarz 経由) -/
theorem q3_sqrt_sum_sq_add_le (x y : Fin 3 → ℝ) :
    Real.sqrt (∑ i, (x i + y i) ^ 2)
      ≤ Real.sqrt (∑ i, (x i) ^ 2) + Real.sqrt (∑ i, (y i) ^ 2) := by
  have hcs : (∑ i, x i * y i) ^ 2 ≤ (∑ i, (x i) ^ 2) * (∑ i, (y i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hxy : ∑ i, x i * y i
      ≤ Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2) := by
    calc ∑ i, x i * y i ≤ |∑ i, x i * y i| := le_abs_self _
      _ = Real.sqrt ((∑ i, x i * y i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i, (x i) ^ 2) * (∑ i, (y i) ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _)) _
  have hexpand : ∑ i, (x i + y i) ^ 2
      = (∑ i, (x i) ^ 2) + 2 * (∑ i, x i * y i) + (∑ i, (y i) ^ 2) := by
    have h : ∀ i : Fin 3, (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := by
      intro i
      ring
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : (Real.sqrt (∑ i, (x i) ^ 2) + Real.sqrt (∑ i, (y i) ^ 2)) ^ 2
      = (∑ i, (x i) ^ 2) + 2 * (Real.sqrt (∑ i, (x i) ^ 2) * Real.sqrt (∑ i, (y i) ^ 2))
        + (∑ i, (y i) ^ 2) := by
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    ring
  calc Real.sqrt (∑ i, (x i + y i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, (x i) ^ 2) + Real.sqrt (∑ i, (y i) ^ 2)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hexpand, hsq]
        linarith [hxy]
    _ = Real.sqrt (∑ i, (x i) ^ 2) + Real.sqrt (∑ i, (y i) ^ 2) :=
        Real.sqrt_sq (by positivity)

/-- t ≥ 0 のとき t·exp(-t²/(4σ²)) ≤ 2σ -/
theorem q3_t_mul_exp_neg_sq_le {t σ : ℝ} (hσ : 0 < σ) :
    t * Real.exp (-t ^ 2 / (4 * σ ^ 2)) ≤ 2 * σ := by
  have hσne : (2 : ℝ) * σ ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hσ)
  have hpow : (t / (2 * σ)) ^ 2 = t ^ 2 / (4 * σ ^ 2) := by
    rw [div_pow, mul_pow]
    norm_num
  have key : t / (2 * σ) * Real.exp (-(t / (2 * σ)) ^ 2) ≤ 1 := by
    have hexp : Real.exp ((t / (2 * σ)) ^ 2) ≥ 1 + (t / (2 * σ)) ^ 2 := by
      have h := Real.add_one_le_exp ((t / (2 * σ)) ^ 2)
      linarith
    have h1 : t / (2 * σ) * Real.exp (-(t / (2 * σ)) ^ 2)
        = (t / (2 * σ)) / Real.exp ((t / (2 * σ)) ^ 2) := by
      rw [Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv]
    rw [h1, div_le_one (Real.exp_pos _)]
    have hsq : (0 : ℝ) ≤ (t / (2 * σ) - 1 / 2) ^ 2 := sq_nonneg _
    have hexpand : (t / (2 * σ) - 1 / 2) ^ 2
        = (t / (2 * σ)) ^ 2 - t / (2 * σ) + 1 / 4 := by ring
    have h2 : t / (2 * σ) ≤ 1 + (t / (2 * σ)) ^ 2 := by linarith [hsq, hexpand]
    exact h2.trans hexp
  have hscale : t * Real.exp (-t ^ 2 / (4 * σ ^ 2))
      = 2 * σ * ((t / (2 * σ)) * Real.exp (-(t / (2 * σ)) ^ 2)) := by
    rw [hpow]
    field_simp
  rw [hscale]
  have hle := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 2 * σ)
  simpa using hle

/-- 中心付きガウス関数の可積分性 -/
theorem q3_gauss_integrable {σ : ℝ} (hσ : 0 < σ) (c : Fin 3 → ℝ) :
    Integrable (fun y : Fin 3 → ℝ => Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)))
      volume := by
  have hfactor : ∀ i : Fin 3,
      Integrable (fun t : ℝ => Real.exp (-(t - c i) ^ 2 / (4 * σ ^ 2))) volume := by
    intro i
    have hb : (0 : ℝ) < 1 / (4 * σ ^ 2) := by positivity
    have hbase : Integrable (fun t : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hb
    have hmeas : Measurable (fun t : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * t ^ 2)) := by
      fun_prop
    have htrans : Integrable (fun t : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * (t - c i) ^ 2))
        volume := by
      have hmp : MeasurePreserving (fun t : ℝ => t + -(c i)) volume volume :=
        measurePreserving_add_right volume (-(c i))
      have h := (hmp.integrable_comp hmeas.aestronglyMeasurable).mpr hbase
      have e : (fun t : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * t ^ 2))
            ∘ (fun t : ℝ => t + -(c i))
          = fun t : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * (t - c i) ^ 2) := by
        funext t
        simp [Function.comp_def, sub_eq_add_neg]
      rwa [e] at h
    have e2 : (fun t : ℝ => Real.exp (-(t - c i) ^ 2 / (4 * σ ^ 2)))
        = fun t : ℝ => Real.exp (-(1 / (4 * σ ^ 2)) * (t - c i) ^ 2) := by
      funext t
      congr 1
      field_simp
    rwa [e2]
  have hprod := MeasureTheory.Integrable.fintype_prod (E := ℝ)
    (f := fun i t => Real.exp (-(t - c i) ^ 2 / (4 * σ ^ 2))) hfactor
  have e : (fun y : Fin 3 → ℝ => ∏ i, Real.exp (-(y i - c i) ^ 2 / (4 * σ ^ 2)))
      = fun y : Fin 3 → ℝ => Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)) := by
    funext y
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  rwa [e] at hprod

/-- ⟨r̂⟩ の被積分関数は可積分 -/
theorem q3_rmean_integrable {σ : ℝ} (hσ : 0 < σ) (c : Fin 3 → ℝ) :
    Integrable (q3RMeanIntegrand σ c) volume := by
  have hCpos : (0 : ℝ) < (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hgauss := q3_gauss_integrable hσ c
  have hdom : Integrable
      (fun y : Fin 3 → ℝ => ((2 * σ + Real.sqrt (∑ i, (c i) ^ 2))
        * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
        * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))) volume :=
    hgauss.const_mul _
  apply Integrable.mono' hdom _ _
  · have hcont : Continuous (q3RMeanIntegrand σ c) := by
      unfold q3RMeanIntegrand
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with y
    have hSnonneg : (0 : ℝ) ≤ ∑ i, (y i - c i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have htri : Real.sqrt (∑ i, (y i) ^ 2)
        ≤ Real.sqrt (∑ i, (y i - c i) ^ 2) + Real.sqrt (∑ i, (c i) ^ 2) := by
      have h := q3_sqrt_sum_sq_add_le (fun i => y i - c i) c
      simp only [sub_add_cancel] at h
      exact h
    have hexp : Real.exp (-(∑ i, (y i - c i) ^ 2) / (2 * σ ^ 2))
        = Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))
          * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hbound : Real.sqrt (∑ i, (y i) ^ 2)
        * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))
        ≤ 2 * σ + Real.sqrt (∑ i, (c i) ^ 2) := by
      have ht : Real.sqrt (∑ i, (y i - c i) ^ 2)
          * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)) ≤ 2 * σ := by
        have hsq : (Real.sqrt (∑ i, (y i - c i) ^ 2)) ^ 2
            = ∑ i, (y i - c i) ^ 2 := Real.sq_sqrt hSnonneg
        have h := q3_t_mul_exp_neg_sq_le
          (t := Real.sqrt (∑ i, (y i - c i) ^ 2)) hσ
        rwa [hsq] at h
      have hexp1 : Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        apply div_nonpos_of_nonpos_of_nonneg
        · exact neg_nonpos.mpr hSnonneg
        · positivity
      calc Real.sqrt (∑ i, (y i) ^ 2)
            * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))
          ≤ (Real.sqrt (∑ i, (y i - c i) ^ 2) + Real.sqrt (∑ i, (c i) ^ 2))
              * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)) :=
            mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
        _ = Real.sqrt (∑ i, (y i - c i) ^ 2)
              * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))
              + Real.sqrt (∑ i, (c i) ^ 2)
                * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)) := by ring
        _ ≤ 2 * σ + Real.sqrt (∑ i, (c i) ^ 2) :=
            add_le_add ht (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp1)
    rw [Real.norm_eq_abs]
    have hgpos : (0 : ℝ) ≤ q3RMeanIntegrand σ c y := by
      unfold q3RMeanIntegrand
      positivity
    rw [abs_of_nonneg hgpos]
    unfold q3RMeanIntegrand
    rw [hexp]
    have h1 : Real.sqrt (∑ i, (y i) ^ 2) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * (Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))
            * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)))
        = (Real.sqrt (∑ i, (y i) ^ 2) * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2)))
          * ((2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
            * Real.exp (-(∑ i, (y i - c i) ^ 2) / (4 * σ ^ 2))) := by ring
    rw [h1]
    refine (mul_le_mul_of_nonneg_right hbound
      (mul_nonneg hCpos.le (Real.exp_pos _).le)).trans_eq ?_
    ring


/-- θ, φ の箱 -/
def q3Box2 : Set (Fin 2 → ℝ) :=
  {y | 0 < y 0 ∧ y 0 < Real.pi ∧ 0 < y 1 ∧ y 1 < 2 * Real.pi}

theorem q3Box2_measurable : MeasurableSet q3Box2 := by
  have e : q3Box2 = {y : Fin 2 → ℝ | 0 < y 0} ∩ {y : Fin 2 → ℝ | y 0 < Real.pi}
      ∩ {y : Fin 2 → ℝ | 0 < y 1} ∩ {y : Fin 2 → ℝ | y 1 < 2 * Real.pi} := by
    ext y
    simp [q3Box2, and_assoc]
  rw [e]
  have hc0 : Measurable fun y : Fin 2 → ℝ => (0 : ℝ) := measurable_const
  have hcpi : Measurable fun y : Fin 2 → ℝ => Real.pi := measurable_const
  have hc2pi : Measurable fun y : Fin 2 → ℝ => 2 * Real.pi := measurable_const
  have h0 : Measurable fun y : Fin 2 → ℝ => y 0 := measurable_pi_apply 0
  have h1 : Measurable fun y : Fin 2 → ℝ => y 1 := measurable_pi_apply 1
  exact ((((measurableSet_lt hc0 h0).inter
    (measurableSet_lt h0 hcpi)).inter
    (measurableSet_lt hc0 h1)).inter
    (measurableSet_lt h1 hc2pi))

/-- 変更変数の可積分性: 箱上の被積分関数は可積分 -/
theorem q3_box_integrableOn {a σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (q3BoxIntegrand a σ) q3Box volume := by
  have hg : IntegrableOn (q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)))
      (q3SphShift a '' q3Box) volume :=
    (q3_rmean_integrable hσ _).integrableOn
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
    (f := q3SphShift a) (f' := q3SphDeriv) (s := q3Box)
    (g := q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)))
    q3Box_measurable (fun x _ => q3SphShift_hasFDerivWithinAt a x) (q3SphShift_injOn a)
  have h2 : IntegrableOn (fun x => |(q3SphDeriv x).det|
      • q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) (q3SphShift a x))
      q3Box volume := hiff.mp hg
  apply IntegrableOn.congr_fun h2 _ q3Box_measurable
  intro x hx
  exact q3BoxIntegrand_eq hx

theorem q3_insertNth_zero (r : ℝ) (y : Fin 2 → ℝ) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r y 0 = r := by simp

theorem q3_insertNth_one (r : ℝ) (y : Fin 2 → ℝ) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r y 1 = y 0 := by
  show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r y (Fin.succAbove 0 0) = y 0
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 0 r y 0

theorem q3_insertNth_two (r : ℝ) (y : Fin 2 → ℝ) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r y 2 = y 1 := by
  show Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r y (Fin.succAbove 0 1) = y 1
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => ℝ) 0 r y 1

/-- piFinSuccAbove による引き戻し: 箱は Ioi 0 ×ˢ box2 -/
theorem q3_preimage_box :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ⁻¹' q3Box
      = Set.Ioi 0 ×ˢ q3Box2 := by
  ext ⟨r, y⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, q3Box2, Set.mem_setOf_eq,
    MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, q3Box,
    Set.mem_setOf_eq]
  constructor
  · intro h
    obtain ⟨h0, h1, h1', h2, h2'⟩ := h
    rw [q3_insertNth_zero] at h0
    rw [q3_insertNth_one] at h1 h1'
    rw [q3_insertNth_two] at h2 h2'
    exact ⟨h0, h1, h1', h2, h2'⟩
  · rintro ⟨h0, h1, h1', h2, h2'⟩
    rw [q3_insertNth_zero, q3_insertNth_one, q3_insertNth_two]
    exact ⟨h0, h1, h1', h2, h2'⟩

/-- 箱の積分を r について分解 -/
theorem q3_box_integral_split_r {a σ : ℝ} (hσ : 0 < σ) :
    ∫ x in q3Box, q3BoxIntegrand a σ x ∂volume
      = ∫ r in Set.Ioi 0, ∫ y in q3Box2,
          q3BoxIntegrand a σ
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y))
            ∂volume ∂volume := by
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm with he
  have hem : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have hpre : e ⁻¹' q3Box = Set.Ioi 0 ×ˢ q3Box2 := q3_preimage_box
  have hint : IntegrableOn (q3BoxIntegrand a σ ∘ e) (e ⁻¹' q3Box) (volume.prod volume) :=
    (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr (q3_box_integrableOn hσ)
  rw [hpre] at hint
  calc ∫ x in q3Box, q3BoxIntegrand a σ x ∂volume
      = ∫ p in e ⁻¹' q3Box, q3BoxIntegrand a σ (e p) ∂(volume.prod volume) :=
        (hem.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
    _ = ∫ p in Set.Ioi 0 ×ˢ q3Box2, q3BoxIntegrand a σ (e p) ∂(volume.prod volume) := by
        rw [hpre]
    _ = ∫ r in Set.Ioi 0, ∫ y in q3Box2, q3BoxIntegrand a σ (e (r, y)) ∂volume ∂volume :=
        setIntegral_prod _ hint


/-- piFinTwo による引き戻し: box2 は Ioo 0 π ×ˢ Ioo 0 (2π) -/
theorem q3_preimage_box2 :
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm ⁻¹' q3Box2
      = Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) := by
  ext ⟨θ, φ⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, q3Box2, Set.mem_setOf_eq,
    MeasurableEquiv.piFinTwo_symm_apply, Fin.cons_zero, Fin.cons_one, and_assoc]

/-- (r, θ, φ) での被積分関数の値 -/
theorem q3_boxIntegrand_vec {a σ r θ φ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hθ' : θ < Real.pi) (hφ : 0 < φ) (hφ' : φ < 2 * Real.pi) :
    q3BoxIntegrand a σ (Fin.insertNth (α := fun _ : Fin 3 => ℝ) (0 : Fin 3) r
        ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (θ, φ)))
      = r ^ 2 * Real.sin θ * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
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
  rw [← q3BoxIntegrand_eq hxmem, smul_eq_mul]
  have hdet : |(q3SphDeriv x).det| = r ^ 2 * Real.sin θ := by
    have h := q3Sph_abs_det_fderiv x (by rwa [hx0]) (by rwa [hx1]) (by rwa [hx1])
    rwa [(q3Sph_hasFDerivAt x).fderiv, hx0, hx1] at h
  rw [hdet]
  unfold q3RMeanIntegrand
  have hnorm1 : ∑ i, ((q3SphShift a x) i) ^ 2
      = r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ := by
    show ∑ i, ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2 = _
    rw [q3Sph_add_axis_sq, hx0, hx1]
  have hnorm2 : ∑ i, ((q3SphShift a x) i - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2
      = r ^ 2 := by
    have e : (fun i => ((q3SphShift a x) i - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2)
        = fun i => (q3Sph x i) ^ 2 := by
      funext i
      show ((q3Sph x + a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i
          - (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) i) ^ 2 = (q3Sph x i) ^ 2
      rw [Pi.add_apply, add_sub_cancel_right]
    rw [e, q3Sph_norm_sq, hx0]
  rw [hnorm1, hnorm2]
  rw [show r ^ 2 + a ^ 2 + 2 * a * r * Real.cos θ
      = r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2 from by ring]
  ring

/-- θ 積分を角因子に帰着 -/
theorem q3_theta_integral {a σ r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ θ in Set.Ioo 0 Real.pi,
        (2 * Real.pi) * (r ^ 2 * Real.sin θ
          * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
          * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          ∂volume
      = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) := by
  have hfactor : (fun θ : ℝ => (2 * Real.pi) * (r ^ 2 * Real.sin θ
        * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
        * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))))
      = fun θ : ℝ => ((2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2))))
          * (Real.sin θ * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)) := by
    funext θ
    ring
  rw [hfactor]
  have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioo 0 Real.pi))
    ((2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
      * Real.exp (-r ^ 2 / (2 * σ ^ 2))))
    (fun θ : ℝ => Real.sin θ * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, ← MeasureTheory.integral_Icc_eq_integral_Ioo'
    (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := Real.pi)),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  have hcongr : (fun θ : ℝ => Real.sin θ * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2))
      = fun θ : ℝ => Real.sin θ * Real.sqrt (a ^ 2 + r ^ 2 + 2 * a * r * Real.cos θ) := by
    funext θ
    congr 1
    ring
  rw [hcongr, q3_angular_integral ha hr]

/-- 固定した r での box2 積分 (θ, φ を積分したもの) -/
theorem q3_box2_integral {a σ r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ y in q3Box2, q3BoxIntegrand a σ
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume
      = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) := by
  set e : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm with he
  set e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm with he2
  have hem2 : MeasurePreserving e2 volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).symm _
  have hpre2 : e2 ⁻¹' q3Box2 = Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi) :=
    q3_preimage_box2
  calc ∫ y in q3Box2, q3BoxIntegrand a σ (e (r, y)) ∂volume
      = ∫ p in e2 ⁻¹' q3Box2,
          q3BoxIntegrand a σ (e (r, e2 p)) ∂volume :=
        (hem2.setIntegral_preimage_emb e2.measurableEmbedding _ _).symm
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          q3BoxIntegrand a σ (e (r, e2 p)) ∂volume := by rw [hpre2]
    _ = ∫ p in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi),
          (r ^ 2 * Real.sin p.1
            * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos p.1 + a ^ 2)
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            * 1 ∂volume := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        rintro ⟨θ, φ⟩ ⟨hθ, hφ⟩
        show q3BoxIntegrand a σ (e (r, e2 (θ, φ)))
            = (r ^ 2 * Real.sin θ
              * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
              * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * 1
        have h := q3_boxIntegrand_vec (a := a) (σ := σ) hr hθ.1 hθ.2 hφ.1 hφ.2
        rw [mul_one]
        exact h
    _ = (∫ θ in Set.Ioo 0 Real.pi,
          (r ^ 2 * Real.sin θ
            * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume)
        * ∫ φ in Set.Ioo 0 (2 * Real.pi), (1 : ℝ) ∂volume :=
        setIntegral_prod_mul (μ := volume) (ν := volume)
          (fun θ : ℝ => r ^ 2 * Real.sin θ
            * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 Real.pi) (Set.Ioo 0 (2 * Real.pi))
    _ = ∫ θ in Set.Ioo 0 Real.pi,
          (2 * Real.pi) * (r ^ 2 * Real.sin θ
            * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume := by
        have hvol : (∫ φ in Set.Ioo 0 (2 * Real.pi), (1 : ℝ) ∂volume) = 2 * Real.pi := by
          rw [setIntegral_const, Real.volume_Ioo, smul_eq_mul, mul_one,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi - 0)]
          ring
        have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioo 0 Real.pi))
          (2 * Real.pi)
          (fun θ : ℝ => r ^ 2 * Real.sin θ
            * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        simp only [smul_eq_mul] at hsmul
        rw [hvol, mul_comm]
        exact hsmul.symm
    _ = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) :=
        q3_theta_integral ha hr

/-- 箱の積分を θ, φ について分解 (φ 積分は 2π) -/
theorem q3_box_integral_split {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ x in q3Box, q3BoxIntegrand a σ x ∂volume
      = ∫ r in Set.Ioi 0, ∫ θ in Set.Ioo 0 Real.pi,
          (2 * Real.pi) * (r ^ 2 * Real.sin θ
            * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
            * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            ∂volume ∂volume := by
  rw [q3_box_integral_split_r hσ]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  show ∫ y in q3Box2, q3BoxIntegrand a σ
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y)) ∂volume
    = ∫ θ in Set.Ioo 0 Real.pi, (2 * Real.pi) * (r ^ 2 * Real.sin θ
        * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
        * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) ∂volume
  rw [q3_box2_integral ha hr]
  exact (q3_theta_integral ha hr).symm

/-- 極軸の場合の ⟨r̂⟩: 3次元波束の平均半径は erf 閉形になる -/
theorem q3_rmean_axis {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ y, q3RMeanIntegrand σ (a • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ)) y ∂volume
      = Real.sqrt (2 / Real.pi) * σ * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + ((a ^ 2 + σ ^ 2) / a) * q3Erf (a / (σ * Real.sqrt 2)) := by
  rw [q3_rmean_change_vars, q3_box_integral_split ha hσ]
  have htheta : ∀ r ∈ Set.Ioi (0 : ℝ),
      ∫ θ in Set.Ioo 0 Real.pi, (2 * Real.pi) * (r ^ 2 * Real.sin θ
          * Real.sqrt (r ^ 2 + 2 * a * r * Real.cos θ + a ^ 2)
          * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * σ ^ 2))) ∂volume
        = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
            * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
            * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) :=
    fun r hr => q3_theta_integral ha hr
  rw [setIntegral_congr_fun measurableSet_Ioi htheta]
  -- G の Ioi 0 上での可積分性 (Fubini 経由)
  have hprod : IntegrableOn (q3BoxIntegrand a σ ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm)
      (Set.Ioi 0 ×ˢ q3Box2) (volume.prod volume) := by
    have hem : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
        (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
    have h := (hem.integrableOn_comp_preimage
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurableEmbedding).mpr
      (q3_box_integrableOn (a := a) hσ)
    rwa [q3_preimage_box] at h
  have hprod2 : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
        q3BoxIntegrand a σ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm p))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict q3Box2)) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hprod
  have hGint : IntegrableOn (fun r : ℝ => ∫ y in q3Box2,
        q3BoxIntegrand a σ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (r, y))
          ∂volume) (Set.Ioi 0) volume :=
    hprod2.integral_prod_left
  have hG : IntegrableOn (fun r : ℝ => (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r))) (Set.Ioi 0) volume := by
    apply IntegrableOn.congr_fun hGint _ measurableSet_Ioi
    intro r hr
    exact q3_box2_integral ha hr
  -- r の分割: Ioi 0 = Ioo 0 a ∪ Ioi a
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
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume
      = ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume
        + ∫ r in Set.Ici a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume := by
    rw [hunion]
    exact MeasureTheory.integral_union_ae hdisj.aedisjoint measurableSet_Ici.nullMeasurableSet
      (hG.mono_set (fun r hr => hr.1))
      (hG.mono_set (fun r hr => lt_of_lt_of_le ha hr))
  have hIci : ∫ r in Set.Ici a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume
      = ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume :=
    MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm
  rw [hsplit, hIci]
  -- 角因子の置換
  have hlt : ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume
      = ∫ r in (0 : ℝ)..a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (2 * a + 2 * r ^ 2 / (3 * a)) ∂volume := by
    have hcongr : ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume
        = ∫ r in Set.Ioo 0 a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (2 * a + 2 * r ^ 2 / (3 * a)) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      show (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r))
        = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
          * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
          * (2 * a + 2 * r ^ 2 / (3 * a))
      rw [q3_angular_split_lt ha hr.1 hr.2]
    rw [hcongr, ← MeasureTheory.integral_Icc_eq_integral_Ioo'
      (Real.volume_singleton (a := (0 : ℝ))) (Real.volume_singleton (a := a)),
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha.le]
  have hgt : ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r)) ∂volume
      = ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (2 * r + 2 * a ^ 2 / (3 * r)) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    show (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (((a + r) ^ 3 - |a - r| ^ 3) / (3 * a * r))
      = (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2)))
        * (2 * r + 2 * a ^ 2 / (3 * r))
    have hrlt : a < r := hr
    rw [q3_angular_split_gt ha (lt_of_lt_of_le ha hrlt.le) hrlt]
  rw [hlt, hgt]
  -- 定数 (2π)·C をくくり出す
  have hfac1 : ∫ r in (0 : ℝ)..a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * (2 * a + 2 * r ^ 2 / (3 * a)) ∂volume
      = ((2 * Real.pi) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
        * ∫ r in (0 : ℝ)..a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          * (2 * a + 2 * r ^ 2 / (3 * a)) ∂volume := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  have hfac2 : ∫ r in Set.Ioi a, (2 * Real.pi) * (r ^ 2 * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ)
        * Real.exp (-r ^ 2 / (2 * σ ^ 2))) * (2 * r + 2 * a ^ 2 / (3 * r)) ∂volume
      = ((2 * Real.pi) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
        * ∫ r in Set.Ioi a, r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
          * (2 * r + 2 * a ^ 2 / (3 * r)) ∂volume := by
    have hsmul := MeasureTheory.integral_smul (μ := volume.restrict (Set.Ioi a))
      ((2 * Real.pi) * (2 * Real.pi * σ ^ 2) ^ (-3 / 2 : ℝ))
      (fun r : ℝ => r ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2)) * (2 * r + 2 * a ^ 2 / (3 * r)))
    simp only [smul_eq_mul] at hsmul
    rw [← hsmul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    ring
  rw [hfac1, hfac2, ← mul_add]
  linear_combination q3_radial_mean_isotropic ha hσ

/-- 主定理: 任意の中心 x₀ に対する ⟨r̂⟩ の等方的な閉形 -/
theorem q3_rmean_isotropic {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (x₀ : Fin 3 → ℝ)
    (hx₀ : Real.sqrt (∑ i, (x₀ i) ^ 2) = a) :
    ∫ x : Fin 3 → ℝ, q3RMeanIntegrand σ x₀ x
      = Real.sqrt (2 / Real.pi) * σ * Real.exp (-a ^ 2 / (2 * σ ^ 2))
        + ((a ^ 2 + σ ^ 2) / a) * q3Erf (a / (σ * Real.sqrt 2)) := by
  rw [q3_rmean_rotation hσ (by rw [hx₀]; exact ha), hx₀]
  exact q3_rmean_axis ha hσ

end CFT.Q3
